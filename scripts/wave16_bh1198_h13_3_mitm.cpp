#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

using namespace std;

// ============================================================================
// WAVE 16 STRIKE 3: Exact Zero-Float Sharded 1+1 Quartic-Field MITM Decider
// Bordered 2-Circulant Quaternary BH(1198, 4) -> H(2396) on Z_598
// Subgroup: H13(3) x H23(11) (30 orbits/block = 60 quaternary variables)
//
// Zero floats throughout Stage 1 & full 598-point verification:
//   - Exact Z_2 parallelogram split (15 even + 15 odd orbits)
//   - Exact large-orbit bound S_8 in {0, +-1+-i} (20,580 -> 3,328 via L8 trace)
//   - Exact conditioning on all 206 QR_23 quotient solutions, reduced modulo
//     Y -> u*Y (u in {1,-1,i,-i}) and Gal_23 (k -> -k mod 23) to 29 canonical
//     solutions (of which exactly 13 are active with both X > 0 and Y > 0)
//   - Exact E <= O shift-by-299 symmetry on X and Y independently
//   - Exact zero-float quartic field Q(eta_1) basis (1, s13, a1, a2):
//       s13*a1 = -3*a1 + 2*a2,  s13*a2 = 2*a1 + 3*a2
//       2*a1^2 = 13 - 3*s13,    2*a2^2 = 13 + 3*s13,    2*a1*a2 = 2*s13
//   - Conservative integer interval bounds (scale 10^4 / 10^8) on all 29
//     non-trivial character PSDs (zero false negatives)
//   - Independent full 598-point Z_598 exact verifier on any MITM hit
// ============================================================================

static constexpr int8_t QR[4] = {1, -1, 0, 0};
static constexpr int8_t QI[4] = {0, 0, 1, -1};

static constexpr int64_t S13_LO = 36055, S13_HI = 36056;
static constexpr int64_t A1_LO  = 10448, A1_HI  = 10449;
static constexpr int64_t A2_LO  = 34508, A2_HI  = 34509;
static constexpr int64_t S23_LO = 47958, S23_HI = 47959;

static inline void quartic_bounds(int64_t c0, int64_t c1, int64_t c2, int64_t c3,
                                  int g, int64_t &lb, int64_t &ub) {
    int64_t v1_lo, v1_hi, v2_lo, v2_hi, v3_lo, v3_hi;
    if (g == 0) {
        v1_lo = S13_LO; v1_hi = S13_HI; v2_lo = A1_LO; v2_hi = A1_HI; v3_lo = A2_LO; v3_hi = A2_HI;
    } else if (g == 1) {
        v1_lo = -S13_HI; v1_hi = -S13_LO; v2_lo = A2_LO; v2_hi = A2_HI; v3_lo = -A1_HI; v3_hi = -A1_LO;
    } else if (g == 2) {
        v1_lo = S13_LO; v1_hi = S13_HI; v2_lo = -A1_HI; v2_hi = -A1_LO; v3_lo = -A2_HI; v3_hi = -A2_LO;
    } else {
        v1_lo = -S13_HI; v1_hi = -S13_LO; v2_lo = -A2_HI; v2_hi = -A2_LO; v3_lo = A1_LO; v3_hi = A1_HI;
    }
    lb = 10000LL * c0
       + (c1 >= 0 ? c1 * v1_lo : c1 * v1_hi)
       + (c2 >= 0 ? c2 * v2_lo : c2 * v2_hi)
       + (c3 >= 0 ? c3 * v3_lo : c3 * v3_hi);
    ub = 10000LL * c0
       + (c1 >= 0 ? c1 * v1_hi : c1 * v1_lo)
       + (c2 >= 0 ? c2 * v2_hi : c2 * v2_lo)
       + (c3 >= 0 ? c3 * v3_hi : c3 * v3_lo);
}

static inline bool quartic_all_le(int64_t c0, int64_t c1, int64_t c2, int64_t c3, int64_t bound) {
    if (c0 > bound) return false;
    int64_t lim = 10000LL * bound;
    for (int g = 0; g < 4; g++) {
        int64_t lb, ub;
        quartic_bounds(c0, c1, c2, c3, g, lb, ub);
        if (lb > lim) return false;
    }
    return true;
}

static inline bool mixed8_all_le(const int32_t m[4], const int32_t n[4], int64_t bound) {
    if (m[0] > bound) return false;
    int64_t lim = 100000000LL * bound;
    for (int g = 0; g < 4; g++) {
        int64_t mlb, mub, nlb, nub;
        quartic_bounds(m[0], m[1], m[2], m[3], g, mlb, mub);
        quartic_bounds(n[0], n[1], n[2], n[3], g, nlb, nub);
        int64_t pos_lb = (nlb >= 0) ? (nlb * S23_LO) : (nlb * S23_HI);
        if (10000LL * mlb + pos_lb > lim) return false;
        int64_t neg_n_lb = -nub;
        int64_t neg_lb = (neg_n_lb >= 0) ? (neg_n_lb * S23_LO) : (neg_n_lb * S23_HI);
        if (10000LL * mlb + neg_lb > lim) return false;
    }
    return true;
}

static inline int isqrt_exact(int n) {
    if (n < 0) return -1;
    int lo = 0, hi = n < 46340 ? n : 46340;
    while (lo <= hi) {
        int mid = lo + ((hi - lo) >> 1);
        long long sq = 1LL * mid * mid;
        if (sq == n) return mid;
        if (sq < n) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

static inline bool z23_ok(int ar, int ai, int br, int bi) {
    int c0 = ar * ar + ai * ai + 23 * (br * br + bi * bi);
    if (c0 > 4792) return false;
    int c1 = 2 * (ai * br - ar * bi);
    int64_t M = 4792 - c0;
    return 23LL * c1 * c1 <= M * M;
}

static inline void quartic_self_norm(int Pr, int Pi, int Qr, int Qi,
                                     int Ar, int Ai, int Br, int Bi, int32_t out[4]) {
    int tPP = Pr * Pr + Pi * Pi;
    int tQQ = Qr * Qr + Qi * Qi;
    int tPQ = 2 * (Pr * Qr + Pi * Qi);
    int tAA = Ar * Ar + Ai * Ai;
    int tBB = Br * Br + Bi * Bi;
    int tAB = 2 * (Ar * Br + Ai * Bi);
    int tPA = 2 * (Pi * Ar - Pr * Ai);
    int tPB = 2 * (Pi * Br - Pr * Bi);
    int tQA = 2 * (Qi * Ar - Qr * Ai);
    int tQB = 2 * (Qi * Br - Qr * Bi);
    out[0] = 2 * tPP + 26 * tQQ + 13 * (tAA + tBB);
    out[1] = 2 * tPQ - 3 * tAA + 3 * tBB + 2 * tAB;
    out[2] = 2 * tPA - 6 * tQA + 4 * tQB;
    out[3] = 2 * tPB + 4 * tQA + 6 * tQB;
}

static inline void quartic_cross_imag(int Pr, int Pi, int Qr, int Qi,
                                      int Ar, int Ai, int Br, int Bi,
                                      int P2r, int P2i, int Q2r, int Q2i,
                                      int A2r, int A2i, int B2r, int B2i, int32_t out_im[4]) {
    auto im_prod = [](int xr, int xi, int yr, int yi) { return xi * yr - xr * yi; };
    auto re_prod = [](int xr, int xi, int yr, int yi) { return xr * yr + xi * yi; };
    int iPP = im_prod(Pr, Pi, P2r, P2i);
    int iQQ = im_prod(Qr, Qi, Q2r, Q2i);
    int iPQ = im_prod(Pr, Pi, Q2r, Q2i) + im_prod(Qr, Qi, P2r, P2i);
    int iAA = im_prod(Ar, Ai, A2r, A2i);
    int iBB = im_prod(Br, Bi, B2r, B2i);
    int iAB = im_prod(Ar, Ai, B2r, B2i) + im_prod(Br, Bi, A2r, A2i);
    int iPA = re_prod(Ar, Ai, P2r, P2i) - re_prod(Pr, Pi, A2r, A2i);
    int iPB = re_prod(Br, Bi, P2r, P2i) - re_prod(Pr, Pi, B2r, B2i);
    int iQA = re_prod(Ar, Ai, Q2r, Q2i) - re_prod(Qr, Qi, A2r, A2i);
    int iQB = re_prod(Br, Bi, Q2r, Q2i) - re_prod(Qr, Qi, B2r, B2i);
    out_im[0] = 2 * iPP + 26 * iQQ + 13 * (iAA + iBB);
    out_im[1] = 2 * iPQ - 3 * iAA + 3 * iBB + 2 * iAB;
    out_im[2] = 2 * iPA - 6 * iQA + 4 * iQB;
    out_im[3] = 2 * iPB + 4 * iQA + 6 * iQB;
}

struct Key6 {
    int16_t sr, si, a23r, a23i, b23r, b23i;
    bool operator==(const Key6 &o) const {
        return sr == o.sr && si == o.si && a23r == o.a23r && a23i == o.a23i &&
               b23r == o.b23r && b23i == o.b23i;
    }
    bool operator<(const Key6 &o) const {
        if (sr != o.sr) return sr < o.sr;
        if (si != o.si) return si < o.si;
        if (a23r != o.a23r) return a23r < o.a23r;
        if (a23i != o.a23i) return a23i < o.a23i;
        if (b23r != o.b23r) return b23r < o.b23r;
        return b23i < o.b23i;
    }
};
struct Key6Hash {
    size_t operator()(const Key6 &k) const {
        uint64_t h = 0x9e3779b97f4a7c15ULL;
        int16_t v[6] = {k.sr, k.si, k.a23r, k.a23i, k.b23r, k.b23i};
        for (int i = 0; i < 6; i++) {
            h ^= static_cast<uint64_t>(static_cast<uint16_t>(v[i])) +
                 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<size_t>(h);
    }
};

struct HalfRec {
    int16_t P13r, P13i, Q13r, Q13i, A13r, A13i, B13r, B13i;
    int16_t Pur, Pui, Qur, Qui, Aur, Aui, Bur, Bui;
    int16_t Pvr, Pvi, Qvr, Qvi, Avr, Avi, Bvr, Bvi;
    uint32_t packed;
};

struct FullSig {
    int32_t v[27];
    bool operator==(const FullSig &o) const {
        return memcmp(v, o.v, sizeof(v)) == 0;
    }
};
struct FullSigHash {
    size_t operator()(const FullSig &s) const {
        uint64_t h = 0x9e3779b97f4a7c15ULL;
        for (int i = 0; i < 27; i++) {
            h ^= static_cast<uint64_t>(static_cast<uint32_t>(s.v[i])) +
                 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
        }
        return static_cast<size_t>(h);
    }
};

static inline bool eval_pair_sig(const HalfRec &E, const HalfRec &O,
                                 int p2, int odd23_c0, int odd23_c1, FullSig &out) {
    out.v[0] = p2;
    out.v[1] = odd23_c0;
    out.v[2] = odd23_c1;

    int32_t z13[4];
    quartic_self_norm(E.P13r + O.P13r, E.P13i + O.P13i, E.Q13r + O.Q13r, E.Q13i + O.Q13i,
                      E.A13r + O.A13r, E.A13i + O.A13i, E.B13r + O.B13r, E.B13i + O.B13i, z13);
    if (!quartic_all_le(z13[0], z13[1], z13[2], z13[3], 38336)) return false;
    memcpy(&out.v[3], z13, 16);

    quartic_self_norm(E.P13r - O.P13r, E.P13i - O.P13i, E.Q13r - O.Q13r, E.Q13i - O.Q13i,
                      E.A13r - O.A13r, E.A13i - O.A13i, E.B13r - O.B13r, E.B13i - O.B13i, z13);
    if (!quartic_all_le(z13[0], z13[1], z13[2], z13[3], 38336)) return false;
    memcpy(&out.v[7], z13, 16);

    int32_t ru[4], rv[4], iuv[4], m[4], n[4];
    for (int sgn_idx = 0; sgn_idx < 2; sgn_idx++) {
        int s = (sgn_idx == 0) ? 1 : -1;
        int pur = E.Pur + s * O.Pur, pui = E.Pui + s * O.Pui;
        int qur = E.Qur + s * O.Qur, qui = E.Qui + s * O.Qui;
        int aur = E.Aur + s * O.Aur, aui = E.Aui + s * O.Aui;
        int bur = E.Bur + s * O.Bur, bui = E.Bui + s * O.Bui;
        int pvr = E.Pvr + s * O.Pvr, pvi = E.Pvi + s * O.Pvi;
        int qvr = E.Qvr + s * O.Qvr, qvi = E.Qvi + s * O.Qvi;
        int avr = E.Avr + s * O.Avr, avi = E.Avi + s * O.Avi;
        int bvr = E.Bvr + s * O.Bvr, bvi = E.Bvi + s * O.Bvi;
        quartic_self_norm(pur, pui, qur, qui, aur, aui, bur, bui, ru);
        quartic_self_norm(pvr, pvi, qvr, qvi, avr, avi, bvr, bvi, rv);
        if (ru[0] + 23 * rv[0] > 153344) return false;
        quartic_cross_imag(pur, pui, qur, qui, aur, aui, bur, bui,
                           pvr, pvi, qvr, qvi, avr, avi, bvr, bvi, iuv);
        for (int k = 0; k < 4; k++) {
            m[k] = ru[k] + 23 * rv[k];
            n[k] = 2 * iuv[k];
        }
        if (!mixed8_all_le(m, n, 153344)) return false;
        int off = (sgn_idx == 0) ? 11 : 19;
        memcpy(&out.v[off], m, 16);
        memcpy(&out.v[off + 4], n, 16);
    }
    return true;
}

static int64_t verify_full_z598(uint32_t xE, uint32_t xO, uint32_t yE, uint32_t yO) {
    const int C_map[13] = {0, 1, 2, 1, 3, 2, 2, 4, 4, 1, 3, 4, 3};
    bool qr23[23] = {false};
    int cur = 1;
    for (int k = 0; k < 11; k++) { qr23[cur] = true; cur = (cur * 25) % 23; }
    auto get_idx = [&](int a13, int a23) -> int {
        if (a23 == 0) return a13;
        if (a13 == 0) return 4 + a23;
        return 7 + (a13 - 1) * 2 + (a23 - 1);
    };
    int8_t xr[598], xi[598], yr[598], yi[598];
    int64_t sxr = 0, sxi = 0, syr = 0, syi = 0;
    for (int k = 0; k < 598; k++) {
        int a13 = C_map[k % 13];
        int r23 = k % 23;
        int a23 = (r23 == 0) ? 0 : (qr23[r23] ? 1 : 2);
        int idx = get_idx(a13, a23);
        int xv = ((k % 2 == 0 ? xE : xO) >> (2 * idx)) & 3;
        int yv = ((k % 2 == 0 ? yE : yO) >> (2 * idx)) & 3;
        xr[k] = QR[xv]; xi[k] = QI[xv];
        yr[k] = QR[yv]; yi[k] = QI[yv];
        sxr += xr[k]; sxi += xi[k];
        syr += yr[k]; syi += yi[k];
    }
    int64_t err = (sxr + 1) * (sxr + 1) + (sxi - 1) * (sxi - 1) + syr * syr + syi * syi;
    for (int d = 1; d < 598; d++) {
        int64_t pr = 0, pi = 0;
        for (int k = 0; k < 598; k++) {
            int k2 = (k + d < 598) ? (k + d) : (k + d - 598);
            pr += xr[k] * xr[k2] + xi[k] * xi[k2] + yr[k] * yr[k2] + yi[k] * yi[k2];
            pi += xi[k] * xr[k2] - xr[k] * xi[k2] + yi[k] * yr[k2] - yr[k] * yi[k2];
        }
        int64_t dr = pr + 2;
        err += dr * dr + pi * pi;
    }
    return err;
}

int main(int argc, char **argv) {
    int sol_idx = -1;
    int threads = 0;
    string json_file;
    for (int i = 1; i < argc; i++) {
        string a = argv[i];
        if (a == "--sol" && i + 1 < argc) sol_idx = stoi(argv[++i]);
        else if (a == "--threads" && i + 1 < argc) threads = stoi(argv[++i]);
        else if (a == "--json" && i + 1 < argc) json_file = argv[++i];
    }
    if (threads <= 0) {
        threads = static_cast<int>(thread::hardware_concurrency());
        if (threads <= 0) threads = 2;
    }

    auto t0 = chrono::steady_clock::now();

    using Sol8 = array<int, 8>;
    set<Sol8> canon_set;
    for (int uX = -3; uX <= 3; uX++)
    for (int vX = -3; vX <= 3; vX++) {
        if ((uX + vX) & 1) continue;
        int aXr = -2 - 23 * uX, aXi = 2 - 23 * vX;
        int nX0 = aXr * aXr + aXi * aXi;
        if (nX0 > 4792) continue;
        for (int uY = -3; uY <= 3; uY++)
        for (int vY = -3; vY <= 3; vY++) {
            if ((uY + vY) & 1) continue;
            int aYr = -23 * uY, aYi = -23 * vY;
            int rem = 4792 - nX0 - (aYr * aYr + aYi * aYi);
            if (rem < 0 || rem % 23 != 0) continue;
            int q = rem / 23;
            int lim = isqrt_exact(q);
            if (lim < 0) lim = static_cast<int>(sqrt(static_cast<double>(q))) + 1;
            for (int cX = -lim; cX <= lim; cX++) {
                if ((cX - uX) & 1) continue;
                for (int dX = -lim; dX <= lim; dX++) {
                    if ((dX - vX) & 1) continue;
                    int r1 = q - cX * cX - dX * dX;
                    if (r1 < 0) continue;
                    for (int cY = -lim; cY <= lim; cY++) {
                        if ((cY - uY) & 1) continue;
                        int r2 = r1 - cY * cY;
                        int dY = isqrt_exact(r2);
                        if (dY < 0) continue;
                        int sgns[2] = {-dY, dY};
                        int ns = (dY == 0) ? 1 : 2;
                        for (int s = 0; s < ns; s++) {
                            int dy = sgns[s];
                            if ((dy - vY) & 1) continue;
                            if ((aXi * cX - aXr * dX) + (aYi * cY - aYr * dy) != 0) continue;
                            Sol8 best = {aXr, aXi, cX, dX, aYr, aYi, cY, dy};
                            for (int flip23 : {1, -1}) {
                                int bx = cX * flip23, bxi = dX * flip23;
                                int ay = aYr, ayi = aYi, by = cY * flip23, byi = dy * flip23;
                                for (int rot = 0; rot < 4; rot++) {
                                    Sol8 cand = {aXr, aXi, bx, bxi, ay, ayi, by, byi};
                                    if (cand < best) best = cand;
                                    int nay = -ayi, nayi = ay; ay = nay; ayi = nayi;
                                    int nby = -byi, nbyi = by; by = nby; byi = nbyi;
                                }
                            }
                            canon_set.insert(best);
                        }
                    }
                }
            }
        }
    }
    vector<Sol8> canon_sols(canon_set.begin(), canon_set.end());
    assert(canon_sols.size() == 29);

    struct L8 { int8_t e[8]; int8_t sr, si; };
    vector<L8> valid8;
    for (int mask = 0; mask < 65536; mask++) {
        int8_t e[8]; int sr = 0, si = 0;
        for (int i = 0; i < 8; i++) {
            e[i] = static_cast<int8_t>((mask >> (2 * i)) & 3);
            sr += QR[e[i]]; si += QI[e[i]];
        }
        if (sr * sr + si * si > 2) continue;
        int v1r = QR[e[0]] - QR[e[1]], v1i = QI[e[0]] - QI[e[1]];
        int v2r = QR[e[2]] - QR[e[3]], v2i = QI[e[2]] - QI[e[3]];
        int v3r = QR[e[4]] - QR[e[5]], v3i = QI[e[4]] - QI[e[5]];
        int v4r = QR[e[6]] - QR[e[7]], v4i = QI[e[6]] - QI[e[7]];
        int qvr = (v1r + v3r) - (v2r + v4r), qvi = (v1i + v3i) - (v2i + v4i);
        int dv13r = v1r - v3r, dv13i = v1i - v3i, dv24r = v2r - v4r, dv24i = v2i - v4i;
        if (13 * (qvr * qvr + qvi * qvi) + 26 * (dv13r * dv13r + dv13i * dv13i + dv24r * dv24r + dv24i * dv24i) > 3333) continue;
        int s1r = QR[e[0]] + QR[e[1]], s1i = QI[e[0]] + QI[e[1]];
        int s2r = QR[e[2]] + QR[e[3]], s2i = QI[e[2]] + QI[e[3]];
        int s3r = QR[e[4]] + QR[e[5]], s3i = QI[e[4]] + QI[e[5]];
        int s4r = QR[e[6]] + QR[e[7]], s4i = QI[e[6]] + QI[e[7]];
        auto min_sq = [](int a, int b, int c) { int x = max(0, 11 * abs(a) - c), y = max(0, 11 * abs(b) - c); return x * x + y * y; };
        if (13 * min_sq((s1r + s3r) - (s2r + s4r), (s1i + s3i) - (s2i + s4i), 4) +
            26 * (min_sq(s1r - s3r, s1i - s3i, 2) + min_sq(s2r - s4r, s2i - s4i, 2)) > 19168) continue;
        L8 item; for (int i = 0; i < 8; i++) item.e[i] = e[i];
        item.sr = static_cast<int8_t>(sr); item.si = static_cast<int8_t>(si);
        valid8.push_back(item);
    }

    unordered_map<Key6, vector<HalfRec>, Key6Hash> X_bkt, Y_bkt;
    X_bkt.reserve(16384); Y_bkt.reserve(16384);
    for (const auto &l8 : valid8) {
        int s1r = QR[l8.e[0]] + QR[l8.e[1]], s1i = QI[l8.e[0]] + QI[l8.e[1]];
        int s2r = QR[l8.e[2]] + QR[l8.e[3]], s2i = QI[l8.e[2]] + QI[l8.e[3]];
        int s3r = QR[l8.e[4]] + QR[l8.e[5]], s3i = QI[l8.e[4]] + QI[l8.e[5]];
        int s4r = QR[l8.e[6]] + QR[l8.e[7]], s4i = QI[l8.e[6]] + QI[l8.e[7]];
        int v1r = QR[l8.e[0]] - QR[l8.e[1]], v1i = QI[l8.e[0]] - QI[l8.e[1]];
        int v2r = QR[l8.e[2]] - QR[l8.e[3]], v2i = QI[l8.e[2]] - QI[l8.e[3]];
        int v3r = QR[l8.e[4]] - QR[l8.e[5]], v3i = QI[l8.e[4]] - QI[l8.e[5]];
        int v4r = QR[l8.e[6]] - QR[l8.e[7]], v4i = QI[l8.e[6]] - QI[l8.e[7]];
        int qvr = (v1r + v3r) - (v2r + v4r), qvi = (v1i + v3i) - (v2i + v4i);
        int dv13r = v1r - v3r, dv13i = v1i - v3i, dv24r = v2r - v4r, dv24i = v2i - v4i;
        int v_base = 13 * (qvr * qvr + qvi * qvi) + 26 * (dv13r * dv13r + dv13i * dv13i + dv24r * dv24r + dv24i * dv24i);
        int vsum_r = v1r + v2r + v3r + v4r, vsum_i = v1i + v2i + v3i + v4i;
        int t1_3r = 3 * (QR[l8.e[0]] + QR[l8.e[2]] + QR[l8.e[4]] + QR[l8.e[6]]);
        int t1_3i = 3 * (QI[l8.e[0]] + QI[l8.e[2]] + QI[l8.e[4]] + QI[l8.e[6]]);
        int t2_3r = 3 * (QR[l8.e[1]] + QR[l8.e[3]] + QR[l8.e[5]] + QR[l8.e[7]]);
        int t2_3i = 3 * (QI[l8.e[1]] + QI[l8.e[3]] + QI[l8.e[5]] + QI[l8.e[7]]);
        int s33r = 33 * l8.sr, s33i = 33 * l8.si;
        uint32_t hi_bits = 0;
        for (int i = 0; i < 8; i++) hi_bits |= (static_cast<uint32_t>(l8.e[i]) << (14 + 2 * i));

        for (int e10 = 0; e10 < 4; e10++)
        for (int e30 = 0; e30 < 4; e30++) {
            int R1r = QR[e10] + 11 * s1r, R1i = QI[e10] + 11 * s1i;
            int R3r = QR[e30] + 11 * s3r, R3i = QI[e30] + 11 * s3i;
            int dr13 = R1r - R3r, di13 = R1i - R3i;
            int n13 = 26 * (dr13 * dr13 + di13 * di13);
            if (n13 > 19168) continue;
            for (int e20 = 0; e20 < 4; e20++)
            for (int e40 = 0; e40 < 4; e40++) {
                int R2r = QR[e20] + 11 * s2r, R2i = QI[e20] + 11 * s2i;
                int R4r = QR[e40] + 11 * s4r, R4i = QI[e40] + 11 * s4i;
                int dr24 = R2r - R4r, di24 = R2i - R4i;
                int Q13r = (R1r + R3r) - (R2r + R4r), Q13i = (R1i + R3i) - (R2i + R4i);
                int z13_part = n13 + 26 * (dr24 * dr24 + di24 * di24) + 13 * (Q13r * Q13r + Q13i * Q13i);
                if (z13_part > 19168) continue;
                int u1r = 2 * QR[e10] - s1r, u1i = 2 * QI[e10] - s1i;
                int u2r = 2 * QR[e20] - s2r, u2i = 2 * QI[e20] - s2i;
                int u3r = 2 * QR[e30] - s3r, u3i = 2 * QI[e30] - s3i;
                int u4r = 2 * QR[e40] - s4r, u4i = 2 * QI[e40] - s4i;
                int qur = (u1r + u3r) - (u2r + u4r), qui = (u1i + u3i) - (u2i + u4i);
                int du13r = u1r - u3r, du13i = u1i - u3i, du24r = u2r - u4r, du24i = u2i - u4i;
                int u_base = 13 * (qur * qur + qui * qui) + 26 * (du13r * du13r + du13i * du13i + du24r * du24r + du24i * du24i);
                if (u_base + 23 * v_base > 76672) continue;
                int usum_r = u1r + u2r + u3r + u4r, usum_i = u1i + u2i + u3i + u4i;
                int r1234_r = R1r + R2r + R3r + R4r, r1234_i = R1i + R2i + R3i + R4i;
                int t0_3r = 3 * (QR[e10] + QR[e20] + QR[e30] + QR[e40]);
                int t0_3i = 3 * (QI[e10] + QI[e20] + QI[e30] + QI[e40]);
                uint32_t mid_bits = hi_bits |
                                    (static_cast<uint32_t>(e10) << 2) |
                                    (static_cast<uint32_t>(e20) << 4) |
                                    (static_cast<uint32_t>(e30) << 6) |
                                    (static_cast<uint32_t>(e40) << 8);
                for (int e00 = 0; e00 < 4; e00++)
                for (int e01 = 0; e01 < 4; e01++)
                for (int e02 = 0; e02 < 4; e02++) {
                    int T0r = QR[e00] + t0_3r, T0i = QI[e00] + t0_3i;
                    int Sr = T0r + 11 * (QR[e01] + QR[e02]) + s33r;
                    int Si = T0i + 11 * (QI[e01] + QI[e02]) + s33i;
                    bool okX = ((2 * Sr + 1) * (2 * Sr + 1) + (2 * Si - 1) * (2 * Si - 1) <= 1198);
                    bool okY = (Sr * Sr + Si * Si <= 299);
                    if (!okX && !okY) continue;
                    int T1r = QR[e01] + t1_3r, T1i = QI[e01] + t1_3i;
                    int T2r = QR[e02] + t2_3r, T2i = QI[e02] + t2_3i;
                    int a23r = 2 * T0r - T1r - T2r, a23i = 2 * T0i - T1i - T2i;
                    int b23r = T1r - T2r, b23i = T1i - T2i;
                    if (!z23_ok(a23r, a23i, b23r, b23i)) continue;
                    int R0r = QR[e00] + 11 * (QR[e01] + QR[e02]);
                    int R0i = QI[e00] + 11 * (QI[e01] + QI[e02]);
                    int P13r = 4 * R0r - r1234_r, P13i = 4 * R0i - r1234_i;
                    if (P13r * P13r + P13i * P13i + z13_part > 19168) continue;
                    int u0r = 2 * QR[e00] - QR[e01] - QR[e02], u0i = 2 * QI[e00] - QI[e01] - QI[e02];
                    int pur = 4 * u0r - usum_r, pui = 4 * u0i - usum_i;
                    int v0r = QR[e01] - QR[e02], v0i = QI[e01] - QI[e02];
                    int pvr = 4 * v0r - vsum_r, pvi = 4 * v0i - vsum_i;
                    if (pur * pur + pui * pui + u_base + 23 * (pvr * pvr + pvi * pvi + v_base) > 76672) continue;

                    HalfRec rec;
                    rec.P13r = static_cast<int16_t>(P13r); rec.P13i = static_cast<int16_t>(P13i);
                    rec.Q13r = static_cast<int16_t>(Q13r); rec.Q13i = static_cast<int16_t>(Q13i);
                    rec.A13r = static_cast<int16_t>(2 * dr13); rec.A13i = static_cast<int16_t>(2 * di13);
                    rec.B13r = static_cast<int16_t>(2 * dr24); rec.B13i = static_cast<int16_t>(2 * di24);
                    rec.Pur = static_cast<int16_t>(pur); rec.Pui = static_cast<int16_t>(pui);
                    rec.Qur = static_cast<int16_t>(qur); rec.Qui = static_cast<int16_t>(qui);
                    rec.Aur = static_cast<int16_t>(2 * du13r); rec.Aui = static_cast<int16_t>(2 * du13i);
                    rec.Bur = static_cast<int16_t>(2 * du24r); rec.Bui = static_cast<int16_t>(2 * du24i);
                    rec.Pvr = static_cast<int16_t>(pvr); rec.Pvi = static_cast<int16_t>(pvi);
                    rec.Qvr = static_cast<int16_t>(qvr); rec.Qvi = static_cast<int16_t>(qvi);
                    rec.Avr = static_cast<int16_t>(2 * dv13r); rec.Avi = static_cast<int16_t>(2 * dv13i);
                    rec.Bvr = static_cast<int16_t>(2 * dv24r); rec.Bvi = static_cast<int16_t>(2 * dv24i);
                    rec.packed = mid_bits | static_cast<uint32_t>(e00) |
                                 (static_cast<uint32_t>(e01) << 10) |
                                 (static_cast<uint32_t>(e02) << 12);

                    Key6 k{static_cast<int16_t>(Sr), static_cast<int16_t>(Si),
                           static_cast<int16_t>(a23r), static_cast<int16_t>(a23i),
                           static_cast<int16_t>(b23r), static_cast<int16_t>(b23i)};
                    if (okX) X_bkt[k].push_back(rec);
                    if (okY) Y_bkt[k].push_back(rec);
                }
            }
        }
    }

    vector<Sol8> active_sols;
    for (const auto &s : canon_sols) {
        bool hasX = false, hasY = false;
        for (const auto &kv : X_bkt) {
            const Key6 &k = kv.first;
            Key6 need{static_cast<int16_t>(-1 - k.sr), static_cast<int16_t>(1 - k.si),
                      static_cast<int16_t>(s[0] - k.a23r), static_cast<int16_t>(s[1] - k.a23i),
                      static_cast<int16_t>(s[2] - k.b23r), static_cast<int16_t>(s[3] - k.b23i)};
            if (need < k) continue;
            if (!z23_ok(k.a23r - need.a23r, k.a23i - need.a23i, k.b23r - need.b23r, k.b23i - need.b23i)) continue;
            if (X_bkt.count(need)) { hasX = true; break; }
        }
        if (!hasX) continue;
        for (const auto &kv : Y_bkt) {
            const Key6 &k = kv.first;
            Key6 need{static_cast<int16_t>(-k.sr), static_cast<int16_t>(-k.si),
                      static_cast<int16_t>(s[4] - k.a23r), static_cast<int16_t>(s[5] - k.a23i),
                      static_cast<int16_t>(s[6] - k.b23r), static_cast<int16_t>(s[7] - k.b23i)};
            if (need < k) continue;
            if (!z23_ok(k.a23r - need.a23r, k.a23i - need.a23i, k.b23r - need.b23r, k.b23i - need.b23i)) continue;
            if (Y_bkt.count(need)) { hasY = true; break; }
        }
        if (hasY) active_sols.push_back(s);
    }

    double t_prep = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "=== WAVE 16 H13(3) x H23(11) EXACT ZERO-FLOAT QUARTIC MITM ===\n";
    cout << "Prep: " << fixed << setprecision(2) << t_prep << "s | active_sols=" << active_sols.size()
         << " | threads=" << threads << " | sol_idx=" << sol_idx << "\n" << flush;

    const int32_t TGT[27] = {
        1198,
        4792, 0,
        38336, 0, 0, 0,
        38336, 0, 0, 0,
        153344, 0, 0, 0, 0, 0, 0, 0,
        153344, 0, 0, 0, 0, 0, 0, 0
    };

    int start_s = (sol_idx >= 0) ? sol_idx : 0;
    int end_s   = (sol_idx >= 0) ? (sol_idx + 1) : static_cast<int>(active_sols.size());
    assert(start_s >= 0 && end_s <= static_cast<int>(active_sols.size()));

    uint64_t grand_x_raw = 0, grand_x_valid = 0, grand_x_uniq = 0;
    uint64_t grand_y_raw = 0, grand_y_valid = 0, grand_hits = 0;

    for (int si = start_s; si < end_s; si++) {
        auto ts = chrono::steady_clock::now();
        const auto &s = active_sols[si];

        struct BktPair {
            const vector<HalfRec> *E, *O;
            bool same;
            int p2, o23_c0, o23_c1;
        };
        vector<BktPair> x_jobs, y_jobs;
        for (const auto &kv : X_bkt) {
            const Key6 &k = kv.first;
            Key6 need{static_cast<int16_t>(-1 - k.sr), static_cast<int16_t>(1 - k.si),
                      static_cast<int16_t>(s[0] - k.a23r), static_cast<int16_t>(s[1] - k.a23i),
                      static_cast<int16_t>(s[2] - k.b23r), static_cast<int16_t>(s[3] - k.b23i)};
            if (need < k) continue;
            int ar = k.a23r - need.a23r, ai = k.a23i - need.a23i;
            int br = k.b23r - need.b23r, bi = k.b23i - need.b23i;
            if (!z23_ok(ar, ai, br, bi)) continue;
            auto it = X_bkt.find(need);
            if (it == X_bkt.end()) continue;
            int p2 = (k.sr - need.sr) * (k.sr - need.sr) + (k.si - need.si) * (k.si - need.si);
            int c0 = ar * ar + ai * ai + 23 * (br * br + bi * bi);
            int c1 = 2 * (ai * br - ar * bi);
            x_jobs.push_back({&kv.second, &it->second, k == need, p2, c0, c1});
        }
        for (const auto &kv : Y_bkt) {
            const Key6 &k = kv.first;
            Key6 need{static_cast<int16_t>(-k.sr), static_cast<int16_t>(-k.si),
                      static_cast<int16_t>(s[4] - k.a23r), static_cast<int16_t>(s[5] - k.a23i),
                      static_cast<int16_t>(s[6] - k.b23r), static_cast<int16_t>(s[7] - k.b23i)};
            if (need < k) continue;
            int ar = k.a23r - need.a23r, ai = k.a23i - need.a23i;
            int br = k.b23r - need.b23r, bi = k.b23i - need.b23i;
            if (!z23_ok(ar, ai, br, bi)) continue;
            auto it = Y_bkt.find(need);
            if (it == Y_bkt.end()) continue;
            int p2 = (k.sr - need.sr) * (k.sr - need.sr) + (k.si - need.si) * (k.si - need.si);
            int c0 = ar * ar + ai * ai + 23 * (br * br + bi * bi);
            int c1 = 2 * (ai * br - ar * bi);
            y_jobs.push_back({&kv.second, &it->second, k == need, p2, c0, c1});
        }

        atomic<size_t> next_x(0);
        vector<unordered_map<FullSig, pair<uint32_t, uint32_t>, FullSigHash>> local_X(threads);
        atomic<uint64_t> x_raw(0), x_val(0);
        {
            vector<thread> pool;
            for (int t = 0; t < threads; t++) {
                pool.emplace_back([&, t]() {
                    auto &mp = local_X[t];
                    mp.reserve(1 << 17);
                    uint64_t lr = 0, lv = 0;
                    while (true) {
                        size_t ji = next_x.fetch_add(1);
                        if (ji >= x_jobs.size()) break;
                        const auto &jb = x_jobs[ji];
                        const auto &Ev = *jb.E;
                        const auto &Ov = *jb.O;
                        for (size_t i = 0; i < Ev.size(); i++) {
                            size_t j0 = jb.same ? i : 0;
                            for (size_t j = j0; j < Ov.size(); j++) {
                                lr++;
                                FullSig sig;
                                if (eval_pair_sig(Ev[i], Ov[j], jb.p2, jb.o23_c0, jb.o23_c1, sig)) {
                                    lv++;
                                    mp.emplace(sig, make_pair(Ev[i].packed, Ov[j].packed));
                                }
                            }
                        }
                    }
                    x_raw += lr; x_val += lv;
                });
            }
            for (auto &th : pool) th.join();
        }
        unordered_map<FullSig, pair<uint32_t, uint32_t>, FullSigHash> X_sigs = move(local_X[0]);
        for (int t = 1; t < threads; t++) {
            for (auto &kv : local_X[t]) X_sigs.emplace(kv.first, kv.second);
            local_X[t].clear();
        }

        atomic<size_t> next_y(0);
        atomic<uint64_t> y_raw(0), y_val(0), s_hits(0);
        mutex hit_mtx;
        {
            vector<thread> pool;
            for (int t = 0; t < threads; t++) {
                pool.emplace_back([&]() {
                    uint64_t lr = 0, lv = 0;
                    while (true) {
                        size_t ji = next_y.fetch_add(1);
                        if (ji >= y_jobs.size()) break;
                        const auto &jb = y_jobs[ji];
                        const auto &Ev = *jb.E;
                        const auto &Ov = *jb.O;
                        for (size_t i = 0; i < Ev.size(); i++) {
                            size_t j0 = jb.same ? i : 0;
                            for (size_t j = j0; j < Ov.size(); j++) {
                                lr++;
                                FullSig sig;
                                if (eval_pair_sig(Ev[i], Ov[j], jb.p2, jb.o23_c0, jb.o23_c1, sig)) {
                                    lv++;
                                    FullSig need;
                                    for (int k = 0; k < 27; k++) need.v[k] = TGT[k] - sig.v[k];
                                    auto it = X_sigs.find(need);
                                    if (it != X_sigs.end()) {
                                        int64_t err = verify_full_z598(it->second.first, it->second.second,
                                                                       Ev[i].packed, Ov[j].packed);
                                        assert(err == 0);
                                        uint64_t hc = ++s_hits;
                                        if (hc == 1) {
                                            lock_guard<mutex> lk(hit_mtx);
                                            cout << "\n!!! EXACT BH(1198,4) -> H(2396) WITNESS FOUND (sol=" << si
                                                 << ", full_Z598_err=" << err << ") !!!\n" << flush;
                                            ofstream fout("bh1198_h13_3_h23_11_sol" + to_string(si) + "_witness.txt");
                                            fout << "xE=" << it->second.first << " xO=" << it->second.second
                                                 << " yE=" << Ev[i].packed << " yO=" << Ov[j].packed << "\n";
                                            fout.close();
                                        }
                                    }
                                }
                            }
                        }
                    }
                    y_raw += lr; y_val += lv;
                });
            }
            for (auto &th : pool) th.join();
        }

        double dt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
        cout << "[sol=" << setw(2) << si << "] X(raw=" << x_raw.load() << ", val=" << x_val.load()
             << ", uniq=" << X_sigs.size() << ") | Y(raw=" << y_raw.load() << ", val=" << y_val.load()
             << ") | hits=" << s_hits.load() << " | " << fixed << setprecision(2) << dt << "s\n" << flush;

        grand_x_raw += x_raw.load();
        grand_x_valid += x_val.load();
        grand_x_uniq += X_sigs.size();
        grand_y_raw += y_raw.load();
        grand_y_valid += y_val.load();
        grand_hits += s_hits.load();
    }

    double tot_sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    string verdict = (grand_hits > 0) ? "WITNESS_FOUND_H2396_CLOSED" : "REFUTED_100PCT_ZERO_TRUNCATION";
    cout << "\n=== WAVE 16 SUMMARY (sol=" << sol_idx << ") ===\n";
    cout << "Verdict: " << verdict << " | hits=" << grand_hits
         << " | X_raw=" << grand_x_raw << " | Y_raw=" << grand_y_raw
         << " | elapsed=" << fixed << setprecision(2) << tot_sec << "s\n";

    if (!json_file.empty()) {
        ofstream jf(json_file);
        jf << "{\n"
           << "  \"sol\": " << sol_idx << ",\n"
           << "  \"x_raw\": " << grand_x_raw << ",\n"
           << "  \"x_valid\": " << grand_x_valid << ",\n"
           << "  \"x_uniq\": " << grand_x_uniq << ",\n"
           << "  \"y_raw\": " << grand_y_raw << ",\n"
           << "  \"y_valid\": " << grand_y_valid << ",\n"
           << "  \"hits\": " << grand_hits << ",\n"
           << "  \"elapsed_sec\": " << fixed << setprecision(2) << tot_sec << ",\n"
           << "  \"verdict\": \"" << verdict << "\"\n"
           << "}\n";
        jf.close();
    }
    return 0;
}
