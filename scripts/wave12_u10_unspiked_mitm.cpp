#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <functional>
#include <iomanip>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

// ============================================================================
// WAVE 12/13 AGENT 3: H(2396) u10-sym84 Exact Zero-Float 2+2 Cyclotomic MITM
// Un-Spiked Sector: max|W_f(e)| <= 13, W_f(e) != 5 (mod 10), min_cost <= 32
// All 80 inequivalent Z_6 projections (160 valid Z_6 projections modulo a->a+3)
// Exact zero-float integer arithmetic throughout Stage 1 & Stage-2 verification.
// Wave 13 Upgrade: Exact extra-bucketed streaming 2+2 MITM (per-bucket smaller-
// side hashing + precomputed integer embedding lower bounds) + --only-truncated
// and --zi-list modes for 100% zero-truncation closure.
// ============================================================================

struct Orb54 {
    int a, y, w, e18, mult;
};

static vector<Orb54> orbs54;
static int orb54_id[6][9];
static int w18[10], M18[10][10], inv_num[10][10];
static vector<pair<int, int>> e18_terms[10];
static int C_cyc[6][28][3];

struct Realization {
    int cost;
    int vals[3];
    int len;
};

static map<int, vector<Realization>> pair_reals, fixed_reals;
static map<int, int> min_cost_pair, min_cost_fixed;
static const int pair_e[5][2] = {{0, 8}, {1, 9}, {5, 2}, {6, 4}, {7, 3}};
static const int E_chars[5] = {0, 5, 1, 6, 7};
static const int O_chars[5] = {8, 2, 9, 4, 3};
static int cE[5][5], cO[5][5];

// Exact integer square root (zero-float!)
static inline int isqrt_exact(int n) {
    if (n <= 0) return 0;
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

static void init_geometry() {
    int orb18_id[6][3];
    memset(orb54_id, -1, sizeof(orb54_id));
    memset(orb18_id, -1, sizeof(orb18_id));
    vector<vector<pair<int, int>>> o18_elems;
    for (int a = 0; a < 6; a++) {
        for (int b = 0; b < 3; b++) {
            if (orb18_id[a][b] != -1) continue;
            int id = static_cast<int>(o18_elems.size());
            vector<pair<int, int>> v = {{a, b}};
            orb18_id[a][b] = id;
            int na = (6 - a) % 6, nb = (3 - b) % 3;
            if (na != a || nb != b) {
                v.push_back({na, nb});
                orb18_id[na][nb] = id;
            }
            w18[id] = static_cast<int>(v.size());
            o18_elems.push_back(v);
        }
    }
    const int cos6_x2[6] = {2, 1, -1, -2, -1, 1};
    for (int ci = 0; ci < 10; ci++) {
        int j = o18_elems[ci][0].first, k = o18_elems[ci][0].second;
        for (int ei = 0; ei < 10; ei++) {
            int s = 0;
            for (const auto &pt : o18_elems[ei]) {
                s += cos6_x2[(j * pt.first + 2 * k * pt.second) % 6];
            }
            assert(s % 2 == 0);
            M18[ci][ei] = s / 2;
        }
    }
    for (int ei = 0; ei < 10; ei++) {
        for (int ci = 0; ci < 10; ci++) {
            inv_num[ei][ci] = (w18[ci] * M18[ci][ei]) / w18[ei];
        }
    }
    for (int q = 0; q < 5; q++) {
        for (int k = 0; k < 5; k++) {
            assert(inv_num[pair_e[q][0]][E_chars[k]] == inv_num[pair_e[q][1]][E_chars[k]]);
            assert(inv_num[pair_e[q][0]][O_chars[k]] == -inv_num[pair_e[q][1]][O_chars[k]]);
            cE[q][k] = inv_num[pair_e[q][0]][E_chars[k]];
            cO[q][k] = inv_num[pair_e[q][0]][O_chars[k]];
        }
    }

    for (int a = 0; a < 6; a++) {
        for (int y = 0; y < 9; y++) {
            if (orb54_id[a][y] != -1) continue;
            int id = static_cast<int>(orbs54.size());
            orb54_id[a][y] = id;
            int na = (6 - a) % 6, ny = (9 - y) % 9, w = 1;
            if (na != a || ny != y) {
                orb54_id[na][ny] = id;
                w = 2;
            }
            int e18 = orb18_id[a][y % 3];
            orbs54.push_back({a, y, w, e18, w / w18[e18]});
            e18_terms[e18].push_back({id, w / w18[e18]});
        }
    }
    assert(orbs54.size() == 28);
    for (int e = 0; e < 10; e++) {
        sort(e18_terms[e].begin(), e18_terms[e].end(),
             [](const pair<int, int> &x, const pair<int, int> &y) {
                 return x.second < y.second;
             });
    }

    const int basis_map[10][3] = {
        {2, 0, 0},  {0, 1, 1},  {0, 1, 0},  {1, 0, 0},   {0, 0, 1},
        {0, 0, -1}, {-1, 0, 0}, {0, -1, 0}, {0, -1, -1}, {-2, 0, 0}};
    for (int j = 0; j < 6; j++) {
        for (int i = 0; i < 28; i++) {
            int m = (3 * j * orbs54[i].a + 2 * orbs54[i].y) % 18;
            int r = min(m, 18 - m);
            int c0 = basis_map[r][0], c1 = basis_map[r][1], c2 = basis_map[r][2];
            if (orbs54[i].w == 1) c0 /= 2;
            C_cyc[j][i][0] = c0;
            C_cyc[j][i][1] = c1;
            C_cyc[j][i][2] = c2;
        }
    }

    const int valsA[6] = {-11, -9, -1, 1, 9, 11};
    const int costA[6] = {3, 2, 0, 0, 2, 3};
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            for (int k = 0; k < 6; k++) {
                int s = valsA[i] + valsA[j] + valsA[k];
                int c = 2 * (costA[i] + costA[j] + costA[k]);
                pair_reals[s].push_back({c, {valsA[i], valsA[j], valsA[k]}, 3});
                if (!min_cost_pair.count(s) || c < min_cost_pair[s]) min_cost_pair[s] = c;
            }
        }
    }
    for (int i = 0; i < 6; i++) {
        for (int j = 0; j < 6; j++) {
            int s = valsA[i] + 2 * valsA[j];
            int c = costA[i] + 2 * costA[j];
            fixed_reals[s].push_back({c, {valsA[i], valsA[j], 0}, 2});
            if (!min_cost_fixed.count(s) || c < min_cost_fixed[s]) min_cost_fixed[s] = c;
        }
    }
}

// Exact zero-float interval checks on the 3 real embeddings of Z[2*cos(2*pi/9)]:
// alpha_1 = 2*cos(2pi/9) in (1.5320888, 1.5320889) -> [15320, 15321] / 10000
// alpha_2 = 2*cos(4pi/9) in (0.3472963, 0.3472964) -> [3472, 3473] / 10000
// alpha_4 = -a1 - a2     in (-1.8793853, -1.8793852) -> [-18794, -18793] / 10000
// sqrt(599) < 24.47448 -> 244745 / 10000 (strictly safe upper bound; zero false negatives)
static inline bool cyc_block_ok(int x, int y, int z) {
    int e1 = x * x + 2 * y * y + 2 * z * z - 2 * y * z;
    if (e1 > 599) return false;
    int lo1 = 10000 * x + (y >= 0 ? 15320 * y : 15321 * y) + (z >= 0 ? 3472 * z : 3473 * z);
    int hi1 = 10000 * x + (y >= 0 ? 15321 * y : 15320 * y) + (z >= 0 ? 3473 * z : 3472 * z);
    if (lo1 > 244745 || hi1 < -244745) return false;
    int lo2 = 10000 * x + (y >= 0 ? 3472 * y : 3473 * y) + (z >= 0 ? -18794 * z : -18793 * z);
    int hi2 = 10000 * x + (y >= 0 ? 3473 * y : 3472 * y) + (z >= 0 ? -18793 * z : -18794 * z);
    if (lo2 > 244745 || hi2 < -244745) return false;
    int lo3 = 10000 * x + (y >= 0 ? -18794 * y : -18793 * y) + (z >= 0 ? 15320 * z : 15321 * z);
    int hi3 = 10000 * x + (y >= 0 ? -18793 * y : -18794 * y) + (z >= 0 ? 15321 * z : 15320 * z);
    if (lo3 > 244745 || hi3 < -244745) return false;
    return true;
}

struct BlockSig {
    int8_t extra;
    int16_t E1[6], E2[6], E3[6];
    int32_t lo1[6], lo2[6], lo3[6];
    int8_t A[28];
    bool operator<(const BlockSig &o) const {
        if (extra != o.extra) return extra < o.extra;
        for (int j = 0; j < 6; j++) {
            if (E1[j] != o.E1[j]) return E1[j] < o.E1[j];
            if (E2[j] != o.E2[j]) return E2[j] < o.E2[j];
            if (E3[j] != o.E3[j]) return E3[j] < o.E3[j];
        }
        return false;
    }
    bool same_sig(const BlockSig &o) const {
        if (extra != o.extra) return false;
        for (int j = 0; j < 6; j++) {
            if (E1[j] != o.E1[j] || E2[j] != o.E2[j] || E3[j] != o.E3[j]) return false;
        }
        return true;
    }
};

static uint64_t block_extra_mask(const int W_f[10], int slack) {
    uint64_t mask = 1ULL;
    uint64_t lim_mask = (slack >= 63) ? ~0ULL : ((1ULL << (slack + 1)) - 1ULL);
    for (int e = 0; e < 10; e++) {
        int mc = (w18[e] == 1) ? min_cost_fixed[W_f[e]] : min_cost_pair[W_f[e]];
        const auto &src = (w18[e] == 1) ? fixed_reals[W_f[e]] : pair_reals[W_f[e]];
        uint64_t nmask = 0, seen_ec = 0;
        for (const auto &r : src) {
            int ec = r.cost - mc;
            if (ec <= slack && !(seen_ec & (1ULL << ec))) {
                seen_ec |= (1ULL << ec);
                nmask |= (mask << ec);
            }
        }
        mask = nmask & lim_mask;
    }
    return mask;
}

static vector<BlockSig> enum_block(const int W_f[10], int slack, uint64_t allowed_extra_mask,
                                   long long max_nodes, bool &truncated) {
    int max_ex = 0;
    for (int c = 0; c <= slack; c++) {
        if (allowed_extra_mask & (1ULL << c)) max_ex = c;
    }

    int ord[10];
    iota(ord, ord + 10, 0);
    vector<Realization> opts_raw[10];
    int mc_raw[10];
    for (int e = 0; e < 10; e++) {
        mc_raw[e] = (w18[e] == 1) ? min_cost_fixed[W_f[e]] : min_cost_pair[W_f[e]];
        const auto &src = (w18[e] == 1) ? fixed_reals[W_f[e]] : pair_reals[W_f[e]];
        for (const auto &r : src) {
            if (r.cost - mc_raw[e] <= max_ex) opts_raw[e].push_back(r);
        }
        sort(opts_raw[e].begin(), opts_raw[e].end(),
             [](const Realization &a, const Realization &b) { return a.cost < b.cost; });
    }
    sort(ord, ord + 10, [&](int a, int b) { return opts_raw[a].size() < opts_raw[b].size(); });

    struct OptDelta {
        int ec;
        int dX[6], dY[6], dZ[6];
        int vals[3], len;
    };
    vector<OptDelta> opts[10];
    for (int s = 0; s < 10; s++) {
        int e = ord[s];
        for (const auto &r : opts_raw[e]) {
            OptDelta od;
            od.ec = r.cost - mc_raw[e];
            od.len = r.len;
            for (int k = 0; k < r.len; k++) od.vals[k] = r.vals[k];
            for (int j = 0; j < 6; j++) {
                int dx = 0, dy = 0, dz = 0;
                for (int k = 0; k < r.len; k++) {
                    int i54 = e18_terms[e][k].first;
                    dx += C_cyc[j][i54][0] * r.vals[k];
                    dy += C_cyc[j][i54][1] * r.vals[k];
                    dz += C_cyc[j][i54][2] * r.vals[k];
                }
                od.dX[j] = dx;
                od.dY[j] = dy;
                od.dZ[j] = dz;
            }
            opts[s].push_back(od);
        }
    }

    uint64_t suf_mask[11];
    suf_mask[10] = 1ULL;
    uint64_t lim_mask = (max_ex >= 63) ? ~0ULL : ((1ULL << (max_ex + 1)) - 1ULL);
    int suf_minX[11][6], suf_maxX[11][6];
    int suf_minY[11][6], suf_maxY[11][6];
    int suf_minZ[11][6], suf_maxZ[11][6];
    for (int j = 0; j < 6; j++) {
        suf_minX[10][j] = suf_maxX[10][j] = 0;
        suf_minY[10][j] = suf_maxY[10][j] = 0;
        suf_minZ[10][j] = suf_maxZ[10][j] = 0;
    }
    for (int s = 9; s >= 0; s--) {
        uint64_t m = 0, seen_ec = 0;
        for (int j = 0; j < 6; j++) {
            int mnX = 1000000, mxX = -1000000;
            int mnY = 1000000, mxY = -1000000;
            int mnZ = 1000000, mxZ = -1000000;
            for (const auto &od : opts[s]) {
                mnX = min(mnX, od.dX[j]);
                mxX = max(mxX, od.dX[j]);
                mnY = min(mnY, od.dY[j]);
                mxY = max(mxY, od.dY[j]);
                mnZ = min(mnZ, od.dZ[j]);
                mxZ = max(mxZ, od.dZ[j]);
            }
            suf_minX[s][j] = suf_minX[s + 1][j] + mnX;
            suf_maxX[s][j] = suf_maxX[s + 1][j] + mxX;
            suf_minY[s][j] = suf_minY[s + 1][j] + mnY;
            suf_maxY[s][j] = suf_maxY[s + 1][j] + mxY;
            suf_minZ[s][j] = suf_minZ[s + 1][j] + mnZ;
            suf_maxZ[s][j] = suf_maxZ[s + 1][j] + mxZ;
        }
        for (const auto &od : opts[s]) {
            if (!(seen_ec & (1ULL << od.ec))) {
                seen_ec |= (1ULL << od.ec);
                m |= (suf_mask[s + 1] << od.ec);
            }
        }
        suf_mask[s] = m & lim_mask;
    }

    vector<BlockSig> res;
    int8_t curA[28];
    memset(curA, 0, sizeof(curA));
    int X[6] = {0}, Y[6] = {0}, Z[6] = {0};
    long long nodes = 0;

    function<void(int, int)> dfs = [&](int s, int cur_extra) {
        if (truncated) return;
        if (s == 10) {
            if (!(allowed_extra_mask & (1ULL << cur_extra))) return;
            BlockSig bs;
            bs.extra = static_cast<int8_t>(cur_extra);
            for (int j = 0; j < 6; j++) {
                int x = X[j] / 2, y = Y[j] / 2, z = Z[j] / 2;
                if (!cyc_block_ok(x, y, z)) return;
                int e1 = x * x + 2 * y * y + 2 * z * z - 2 * y * z;
                int e2 = 2 * x * y + 2 * y * z - z * z;
                int e3 = y * y - z * z + 2 * x * z;
                bs.E1[j] = static_cast<int16_t>(e1);
                bs.E2[j] = static_cast<int16_t>(e2);
                bs.E3[j] = static_cast<int16_t>(e3);
                // Exact zero-float lower bounds on 10000 * emb_k(E1 + a1*E2 + a2*E3)
                bs.lo1[j] = 10000 * e1 + (e2 >= 0 ? 15320 * e2 : 15321 * e2) +
                            (e3 >= 0 ? 3472 * e3 : 3473 * e3);
                bs.lo2[j] = 10000 * e1 + (e2 >= 0 ? 3472 * e2 : 3473 * e2) +
                            (e3 >= 0 ? -18794 * e3 : -18793 * e3);
                bs.lo3[j] = 10000 * e1 + (e2 >= 0 ? -18794 * e2 : -18793 * e2) +
                            (e3 >= 0 ? 15320 * e3 : 15321 * e3);
            }
            memcpy(bs.A, curA, 28);
            res.push_back(bs);
            return;
        }
        if (++nodes > max_nodes) {
            truncated = true;
            return;
        }
        if (s >= 5) {
            for (int j = 0; j < 6; j++) {
                if (X[j] + suf_minX[s][j] > 48 || X[j] + suf_maxX[s][j] < -48) return;
                if (Y[j] + suf_minY[s][j] > 38 || Y[j] + suf_maxY[s][j] < -38) return;
                if (Z[j] + suf_minZ[s][j] > 38 || Z[j] + suf_maxZ[s][j] < -38) return;
            }
        }
        int e = ord[s];
        for (const auto &od : opts[s]) {
            int nx = cur_extra + od.ec;
            if (nx > max_ex) break;
            if (((suf_mask[s + 1] << nx) & allowed_extra_mask) == 0) continue;
            for (int k = 0; k < od.len; k++) {
                curA[e18_terms[e][k].first] = static_cast<int8_t>(od.vals[k]);
            }
            for (int j = 0; j < 6; j++) {
                X[j] += od.dX[j];
                Y[j] += od.dY[j];
                Z[j] += od.dZ[j];
            }
            dfs(s + 1, nx);
            for (int j = 0; j < 6; j++) {
                X[j] -= od.dX[j];
                Y[j] -= od.dY[j];
                Z[j] -= od.dZ[j];
            }
            if (truncated) return;
        }
    };
    dfs(0, 0);
    if (truncated) return res;
    sort(res.begin(), res.end());
    vector<BlockSig> uniq;
    uniq.reserve(res.size());
    for (const auto &bs : res) {
        if (uniq.empty() || !uniq.back().same_sig(bs)) uniq.push_back(bs);
    }
    return uniq;
}

static inline uint64_t hash_sig_noextra(const int16_t E1[6], const int16_t E2[6],
                                        const int16_t E3[6]) {
    uint64_t h = 0x9e3779b97f4a7c15ULL;
    for (int j = 0; j < 6; j++) {
        uint64_t v = (static_cast<uint64_t>(static_cast<uint16_t>(E1[j])) << 32) |
                     (static_cast<uint64_t>(static_cast<uint16_t>(E2[j])) << 16) |
                     static_cast<uint64_t>(static_cast<uint16_t>(E3[j]));
        h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

struct LeftEntry {
    uint64_t h;
    int32_t i0, i1;
    bool operator<(const LeftEntry &o) const { return h < o.h; }
};

// Return codes:
//   1 = EXACT STAGE-1 WITNESS FOUND
//   0 = PROVED EXACT UNSAT (2+2 cyclotomic MITM)
//  -1 = PROVED EXACT UNSAT (cost reachability)
//  -2 = PROVED EXACT UNSAT (single-block cyclotomic PSD)
//  -3 = TRUNCATED (exceeded node/table cap -> BLOCKED)
//  -4 = SKIPPED (in --only-truncated mode, already proved UNSAT in Wave 12)
static int solve_exact_mitm(const int W_all[4][10], int8_t witnessA[4][28],
                            bool only_truncated, bool &w12_raw_cap_hit) {
    w12_raw_cap_hit = false;
    int min_tot = 0;
    for (int f = 0; f < 4; f++) {
        for (int e = 0; e < 10; e++) {
            min_tot += (w18[e] == 1) ? min_cost_fixed[W_all[f][e]] : min_cost_pair[W_all[f][e]];
        }
    }
    int slack = 49 - min_tot;
    if (slack < 0) return -1;

    uint64_t bmask[4];
    for (int f = 0; f < 4; f++) bmask[f] = block_extra_mask(W_all[f], slack);
    uint64_t allowed[4] = {0, 0, 0, 0};
    for (int c0 = 0; c0 <= slack; c0++) {
        if (!(bmask[0] & (1ULL << c0))) continue;
        for (int c1 = 0; c1 <= slack - c0; c1++) {
            if (!(bmask[1] & (1ULL << c1))) continue;
            for (int c2 = 0; c2 <= slack - c0 - c1; c2++) {
                if (!(bmask[2] & (1ULL << c2))) continue;
                int c3 = slack - c0 - c1 - c2;
                if (bmask[3] & (1ULL << c3)) {
                    allowed[0] |= (1ULL << c0);
                    allowed[1] |= (1ULL << c1);
                    allowed[2] |= (1ULL << c2);
                    allowed[3] |= (1ULL << c3);
                }
            }
        }
    }
    if (allowed[0] == 0) return -1;

    vector<BlockSig> blk[4];
    bool any_enum_trunc = false;
    for (int f = 0; f < 4; f++) {
        bool trunc = false;
        blk[f] = enum_block(W_all[f], slack, allowed[f], 80000000LL, trunc);
        if (trunc) {
            any_enum_trunc = true;
            if (!only_truncated) return -3;
            trunc = false;
            blk[f] = enum_block(W_all[f], slack, allowed[f], (1LL << 60), trunc);
            if (trunc) return -3;
        }
        if (blk[f].empty()) return -2;
    }

    // Check exact Wave 12 raw pairing cap condition
    const int pairings[3][4] = {{0, 1, 2, 3}, {0, 2, 1, 3}, {0, 3, 1, 2}};
    long long w12_best_score = (1LL << 62);
    long long w12_sL = 0, w12_sR = 0;
    for (int p = 0; p < 3; p++) {
        int a = pairings[p][0], b = pairings[p][1], c = pairings[p][2], d = pairings[p][3];
        long long sL = static_cast<long long>(blk[a].size()) * static_cast<long long>(blk[b].size());
        long long sR = static_cast<long long>(blk[c].size()) * static_cast<long long>(blk[d].size());
        if (sL > sR) swap(sL, sR);
        long long score = sL * 4 + sR;
        if (score < w12_best_score) {
            w12_best_score = score;
            w12_sL = sL;
            w12_sR = sR;
        }
    }
    w12_raw_cap_hit = any_enum_trunc || (w12_sL > 80000000LL) || (w12_sR > 400000000LL);
    if (only_truncated) {
        // Any orbit with !any_enum_trunc && w12_sL <= 25M && w12_sR <= 400M could NEVER
        // have truncated in Wave 12 (even under L.size() > 25M).
        if (!any_enum_trunc && w12_sL <= 25000000LL && w12_sR <= 400000000LL) {
            return -4;
        }
    }

    // Build exact extra-buckets for each block (blk[f] is already sorted by extra)
    vector<int> beg[4], end_idx[4];
    for (int f = 0; f < 4; f++) {
        beg[f].assign(slack + 1, 0);
        end_idx[f].assign(slack + 1, 0);
        int n = static_cast<int>(blk[f].size());
        int pos = 0;
        for (int e = 0; e <= slack; e++) {
            beg[f][e] = pos;
            while (pos < n && blk[f][pos].extra == e) pos++;
            end_idx[f][e] = pos;
        }
    }

    // Choose optimal pairing minimizing exact extra-bucketed work
    int best_p[4] = {0, 1, 2, 3};
    long long best_work = (1LL << 62);
    for (int p = 0; p < 3; p++) {
        int a = pairings[p][0], b = pairings[p][1], c = pairings[p][2], d = pairings[p][3];
        long long work = 0;
        for (int exL = 0; exL <= slack; exL++) {
            int exR = slack - exL;
            long long nL = 0, nR = 0;
            for (int e0 = 0; e0 <= exL; e0++) {
                nL += 1LL * (end_idx[a][e0] - beg[a][e0]) *
                      (end_idx[b][exL - e0] - beg[b][exL - e0]);
            }
            for (int e2 = 0; e2 <= exR; e2++) {
                nR += 1LL * (end_idx[c][e2] - beg[c][e2]) *
                      (end_idx[d][exR - e2] - beg[d][exR - e2]);
            }
            if (nL == 0 || nR == 0) continue;
            work += min(nL, nR) * 4 + max(nL, nR);
        }
        if (work < best_work) {
            best_work = work;
            best_p[0] = a;
            best_p[1] = b;
            best_p[2] = c;
            best_p[3] = d;
        }
    }

    const int p0 = best_p[0], p1 = best_p[1], p2 = best_p[2], p3 = best_p[3];
    vector<LeftEntry> T;

    // Exact streaming 2+2 MITM per exL bucket (hashing the smaller side each bucket!)
    for (int exL = 0; exL <= slack; exL++) {
        int exR = slack - exL;
        long long nL = 0, nR = 0;
        for (int e0 = 0; e0 <= exL; e0++) {
            nL += 1LL * (end_idx[p0][e0] - beg[p0][e0]) *
                  (end_idx[p1][exL - e0] - beg[p1][exL - e0]);
        }
        for (int e2 = 0; e2 <= exR; e2++) {
            nR += 1LL * (end_idx[p2][e2] - beg[p2][e2]) *
                  (end_idx[p3][exR - e2] - beg[p3][exR - e2]);
        }
        if (nL == 0 || nR == 0) continue;

        int b0, b1, q0, q1, exB, exQ;
        if (nL <= nR) {
            b0 = p0; b1 = p1; exB = exL;
            q0 = p2; q1 = p3; exQ = exR;
        } else {
            b0 = p2; b1 = p3; exB = exR;
            q0 = p0; q1 = p1; exQ = exL;
        }

        T.clear();
        for (int e0 = 0; e0 <= exB; e0++) {
            int e1 = exB - e0;
            int i_beg = beg[b0][e0], i_end = end_idx[b0][e0];
            int k_beg = beg[b1][e1], k_end = end_idx[b1][e1];
            if (i_beg == i_end || k_beg == k_end) continue;
            for (int i = i_beg; i < i_end; i++) {
                const auto &A = blk[b0][i];
                for (int k = k_beg; k < k_end; k++) {
                    const auto &B = blk[b1][k];
                    int16_t s1[6], s2[6], s3[6];
                    bool ok = true;
                    for (int j = 0; j < 6; j++) {
                        int e1v = A.E1[j] + B.E1[j];
                        if (e1v > 599 ||
                            A.lo1[j] + B.lo1[j] > 5990000 ||
                            A.lo2[j] + B.lo2[j] > 5990000 ||
                            A.lo3[j] + B.lo3[j] > 5990000) {
                            ok = false;
                            break;
                        }
                        s1[j] = static_cast<int16_t>(e1v);
                        s2[j] = static_cast<int16_t>(A.E2[j] + B.E2[j]);
                        s3[j] = static_cast<int16_t>(A.E3[j] + B.E3[j]);
                    }
                    if (!ok) continue;
                    T.push_back({hash_sig_noextra(s1, s2, s3), i, k});
                    if (T.size() > 150000000ULL) return -3;
                }
            }
        }
        if (T.empty()) continue;
        sort(T.begin(), T.end());

        for (int e2 = 0; e2 <= exQ; e2++) {
            int e3 = exQ - e2;
            int i_beg = beg[q0][e2], i_end = end_idx[q0][e2];
            int k_beg = beg[q1][e3], k_end = end_idx[q1][e3];
            if (i_beg == i_end || k_beg == k_end) continue;
            for (int i = i_beg; i < i_end; i++) {
                const auto &C = blk[q0][i];
                for (int k = k_beg; k < k_end; k++) {
                    const auto &D = blk[q1][k];
                    int16_t n1[6], n2[6], n3[6];
                    bool ok = true;
                    for (int j = 0; j < 6; j++) {
                        int e1v = C.E1[j] + D.E1[j];
                        if (e1v > 599 ||
                            C.lo1[j] + D.lo1[j] > 5990000 ||
                            C.lo2[j] + D.lo2[j] > 5990000 ||
                            C.lo3[j] + D.lo3[j] > 5990000) {
                            ok = false;
                            break;
                        }
                        n1[j] = static_cast<int16_t>(599 - e1v);
                        n2[j] = static_cast<int16_t>(-(C.E2[j] + D.E2[j]));
                        n3[j] = static_cast<int16_t>(-(C.E3[j] + D.E3[j]));
                    }
                    if (!ok) continue;
                    uint64_t nh = hash_sig_noextra(n1, n2, n3);
                    auto it = lower_bound(T.begin(), T.end(), LeftEntry{nh, 0, 0});
                    while (it != T.end() && it->h == nh) {
                        const auto &A = blk[b0][it->i0];
                        const auto &B = blk[b1][it->i1];
                        bool exact = true;
                        for (int j = 0; j < 6; j++) {
                            if (A.E1[j] + B.E1[j] != n1[j] ||
                                A.E2[j] + B.E2[j] != n2[j] ||
                                A.E3[j] + B.E3[j] != n3[j]) {
                                exact = false;
                                break;
                            }
                        }
                        if (exact) {
                            memcpy(witnessA[b0], A.A, 28);
                            memcpy(witnessA[b1], B.A, 28);
                            memcpy(witnessA[q0], C.A, 28);
                            memcpy(witnessA[q1], D.A, 28);
                            return 1;
                        }
                        ++it;
                    }
                }
            }
        }
    }
    return 0;
}

// Exact zero-float spatial PAF_A verification on Q_54
static long long verify_stage1_exact(const int8_t A[4][28]) {
    long long eA = 0;
    for (int da = 0; da < 6; da++) {
        for (int dy = 0; dy < 9; dy++) {
            long long s = 0;
            for (int f = 0; f < 4; f++) {
                for (int a = 0; a < 6; a++) {
                    for (int y = 0; y < 9; y++) {
                        s += 1LL * A[f][orb54_id[a][y]] * A[f][orb54_id[(a + da) % 6][(y + dy) % 9]];
                    }
                }
            }
            long long tgt = (da == 0 && dy == 0) ? 2176LL : (da == 0 ? -220LL : 44LL);
            long long d = s - tgt;
            eA += d * d;
        }
    }
    return eA;
}

// Automatic Stage-2 binary solver on the ~100 free bits b_f(o) in {-1,+1} (for |A_f(o)| == 1).
// Exact Stage-2 equation for dz != 0:
//   PAF_b(da, dy) == 9 * PAF_c(da, dy) + 2 * Cross_{c,eps}(da, dy) - target_M(da, dy)
// where target_M(0, dy!=0) = -20 and target_M(da!=0, dy) = +4.
// Returns best exact int64 eZ0 (0 closes H(2396)!).
static long long run_stage2_auto(const int8_t A[4][28], int8_t best_b[4][28], int restarts = 40,
                                 int steps_per_restart = 200000) {
    int8_t c_arr[4][28], eps_arr[4][28];
    vector<pair<int, int>> free_bits;
    for (int f = 0; f < 4; f++) {
        for (int i = 0; i < 28; i++) {
            int v = A[f][i];
            if (v == 11) { c_arr[f][i] = 1; eps_arr[f][i] = 1; }
            else if (v == 9) { c_arr[f][i] = 1; eps_arr[f][i] = -1; }
            else if (v == -9) { c_arr[f][i] = -1; eps_arr[f][i] = 1; }
            else if (v == -11) { c_arr[f][i] = -1; eps_arr[f][i] = -1; }
            else { c_arr[f][i] = 0; eps_arr[f][i] = static_cast<int8_t>(v); free_bits.push_back({f, i}); }
        }
    }
    int tgt_b[54];
    for (int da = 0; da < 6; da++) {
        for (int dy = 0; dy < 9; dy++) {
            int pc = 0, pce = 0;
            for (int f = 0; f < 4; f++) {
                for (int a = 0; a < 6; a++) {
                    for (int y = 0; y < 9; y++) {
                        int u = orb54_id[a][y];
                        int v = orb54_id[(a + da) % 6][(y + dy) % 9];
                        pc += c_arr[f][u] * c_arr[f][v];
                        pce += c_arr[f][u] * eps_arr[f][v];
                    }
                }
            }
            int tgtM = (da == 0) ? -20 : 4;
            tgt_b[da * 9 + dy] = 9 * pc + 2 * pce - tgtM;
        }
    }

    auto eval_b = [&](const int8_t b[4][28]) {
        long long eZ0 = 0;
        for (int da = 0; da < 6; da++) {
            for (int dy = 0; dy < 9; dy++) {
                if (da == 0 && dy == 0) continue;
                int pb = 0;
                for (int f = 0; f < 4; f++) {
                    for (int a = 0; a < 6; a++) {
                        for (int y = 0; y < 9; y++) {
                            pb += b[f][orb54_id[a][y]] * b[f][orb54_id[(a + da) % 6][(y + dy) % 9]];
                        }
                    }
                }
                long long d = pb - tgt_b[da * 9 + dy];
                eZ0 += d * d;
            }
        }
        return eZ0;
    };

    mt19937_64 rng(23962026ULL);
    long long global_best = (1LL << 62);
    int8_t b[4][28];
    for (int r = 0; r < restarts && global_best > 0; r++) {
        memset(b, 0, sizeof(b));
        for (const auto &fb : free_bits) {
            b[fb.first][fb.second] = (rng() & 1) ? 1 : -1;
        }
        long long cur = eval_b(b);
        if (cur < global_best) {
            global_best = cur;
            memcpy(best_b, b, sizeof(b));
        }
        double T = 400.0;
        double cool = pow(0.5 / 400.0, 1.0 / steps_per_restart);
        for (int st = 0; st < steps_per_restart && cur > 0; st++) {
            const auto &fb = free_bits[rng() % free_bits.size()];
            b[fb.first][fb.second] = static_cast<int8_t>(-b[fb.first][fb.second]);
            long long nxt = eval_b(b);
            if (nxt <= cur || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp((cur - nxt) / T)) {
                cur = nxt;
                if (cur < global_best) {
                    global_best = cur;
                    memcpy(best_b, b, sizeof(b));
                }
            } else {
                b[fb.first][fb.second] = static_cast<int8_t>(-b[fb.first][fb.second]);
            }
            T *= cool;
        }
    }
    return global_best;
}

using Arr4 = array<int, 4>;

static vector<Arr4> all_signed_perms(const vector<Arr4> &base) {
    set<Arr4> S;
    for (auto t : base) {
        sort(t.begin(), t.end());
        do {
            for (int mask = 0; mask < 16; mask++) {
                Arr4 u = t;
                for (int i = 0; i < 4; i++) {
                    if (mask & (1 << i)) u[i] = -u[i];
                }
                S.insert(u);
            }
        } while (next_permutation(t.begin(), t.end()));
    }
    return vector<Arr4>(S.begin(), S.end());
}

static vector<Arr4> four_squares(int N) {
    vector<Arr4> res;
    for (int a = 0; a * a <= N; a++) {
        for (int b = a; a * a + b * b <= N; b++) {
            for (int c = b; a * a + b * b + c * c <= N; c++) {
                int rem = N - a * a - b * b - c * c;
                if (rem < c * c) continue;
                int d = isqrt_exact(rem);
                if (d >= c) res.push_back({a, b, c, d});
            }
        }
    }
    return res;
}

struct HalfSol {
    int8_t v[4][5];
    uint32_t par_key;
};

int main(int argc, char **argv) {
    int shard = 0;
    int num_shards = 20;
    int max_min_cost = 32;
    int threads = 0;
    int limit_zi = -1;
    bool only_truncated = false;
    string zi_list_str;

    for (int i = 1; i < argc; i++) {
        string arg = argv[i];
        if (arg == "--shard" && i + 1 < argc) shard = stoi(argv[++i]);
        else if (arg == "--num-shards" && i + 1 < argc) num_shards = stoi(argv[++i]);
        else if (arg == "--max-min-cost" && i + 1 < argc) max_min_cost = stoi(argv[++i]);
        else if (arg == "--threads" && i + 1 < argc) threads = stoi(argv[++i]);
        else if (arg == "--limit-zi" && i + 1 < argc) limit_zi = stoi(argv[++i]);
        else if (arg == "--only-truncated") only_truncated = true;
        else if (arg == "--zi-list" && i + 1 < argc) zi_list_str = argv[++i];
    }
    if (threads <= 0) {
        threads = static_cast<int>(thread::hardware_concurrency());
        if (threads <= 0) threads = 2;
    }

    init_geometry();
    auto sq599 = four_squares(599);
    auto v599 = all_signed_perms(sq599);
    auto v5 = all_signed_perms(four_squares(5));

    // Build all 160 valid Z_6 projections and reduce modulo a -> a+3 to exact 80 inequivalent projections
    vector<array<Arr4, 4>> z6_160;
    for (const auto &w00 : sq599) {
        for (const auto &w20 : v5) {
            bool ok = true;
            for (int f = 0; f < 4; f++) if ((w00[f] - w20[f]) % 3 != 0) ok = false;
            if (!ok) continue;
            for (const auto &w30 : v5) {
                ok = true;
                for (int f = 0; f < 4; f++) if (((w00[f] + w30[f]) & 1) == 0) ok = false;
                if (!ok) continue;
                for (const auto &w10 : v5) {
                    ok = true;
                    for (int f = 0; f < 4; f++) {
                        if ((w30[f] - w10[f]) % 3 != 0) ok = false;
                        if (((w20[f] + w10[f]) & 1) != 0) ok = false;
                        if ((w00[f] + w30[f] + 2 * w10[f] + 2 * w20[f]) % 3 != 0) ok = false;
                    }
                    if (ok) z6_160.push_back({w00, w20, w30, w10});
                }
            }
        }
    }
    assert(z6_160.size() == 160);

    set<array<Arr4, 4>> seen_z6;
    vector<array<Arr4, 4>> z6_80;
    for (const auto &z : z6_160) {
        array<Arr4, 4> neg = z;
        for (int f = 0; f < 4; f++) {
            neg[2][f] = -neg[2][f];
            neg[3][f] = -neg[3][f];
        }
        auto canon = min(z, neg);
        if (seen_z6.insert(canon).second) z6_80.push_back(canon);
    }
    assert(z6_80.size() == 80);

    map<Arr4, vector<Arr4>> by_mod3;
    for (const auto &x : v599) {
        Arr4 m3;
        for (int f = 0; f < 4; f++) m3[f] = (x[f] % 3 + 3) % 3;
        by_mod3[m3].push_back(x);
    }

    vector<int> my_zis;
    if (!zi_list_str.empty()) {
        stringstream ss(zi_list_str);
        string tok;
        while (getline(ss, tok, ',')) {
            if (!tok.empty()) my_zis.push_back(stoi(tok));
        }
    } else {
        for (int zi = shard; zi < 80; zi += num_shards) {
            my_zis.push_back(zi);
            if (limit_zi > 0 && static_cast<int>(my_zis.size()) >= limit_zi) break;
        }
    }

    cout << "=== WAVE 12/13 u10-sym84 EXACT ZERO-FLOAT 2+2 CYCLOTOMIC MITM ===\n";
    cout << "Shard " << shard << "/" << num_shards << " | threads=" << threads
         << " | max_min_cost=" << max_min_cost
         << " | only_truncated=" << (only_truncated ? "true" : "false")
         << " | z6_projections=" << my_zis.size() << " [";
    for (size_t i = 0; i < my_zis.size(); i++) {
        cout << my_zis[i] << (i + 1 < my_zis.size() ? "," : "");
    }
    cout << "]\n" << flush;

    auto t_start = chrono::steady_clock::now();
    long long grand_orbits = 0, grand_cost = 0, grand_psd = 0, grand_mitm = 0;
    long long grand_trunc = 0, grand_skip = 0, grand_w12_cap = 0;
    long long grand_s1_hits = 0, grand_s2_hits = 0;

    auto enum_half = [&](const Arr4 &d0, const Arr4 &d1, const vector<Arr4> &cands,
                         const map<Arr4, vector<int>> &by_m9, const int coeff[5][5],
                         bool ordered_ijk) {
        unordered_map<uint32_t, vector<HalfSol>> res;
        Arr4 tgt;
        for (int f = 0; f < 4; f++) tgt[f] = ((4 * (d0[f] + 2 * d1[f])) % 9 + 9) % 9;
        int N = static_cast<int>(cands.size());
        for (int i = 0; i < N; i++) {
            const auto &a = cands[i];
            int j_start = ordered_ijk ? i : 0;
            for (int j = j_start; j < N; j++) {
                const auto &b = cands[j];
                Arr4 need;
                for (int f = 0; f < 4; f++) need[f] = ((tgt[f] - a[f] - b[f]) % 9 + 9) % 9;
                auto it = by_m9.find(need);
                if (it == by_m9.end()) continue;
                for (int k : it->second) {
                    if (ordered_ijk && k < j) continue;
                    const auto &c = cands[k];
                    HalfSol hs;
                    bool ok = true;
                    for (int f = 0; f < 4 && ok; f++) {
                        int dd[5] = {d0[f], d1[f], a[f], b[f], c[f]};
                        for (int q = 0; q < 5; q++) {
                            int s = 0;
                            for (int t = 0; t < 5; t++) s += coeff[q][t] * dd[t];
                            int val = s / 9;
                            if (abs(val) > 13) {
                                ok = false;
                                break;
                            }
                            hs.v[f][q] = static_cast<int8_t>(val);
                        }
                    }
                    if (!ok) continue;
                    uint32_t pkey = 0;
                    for (int f = 0; f < 4; f++) {
                        pkey |= (static_cast<uint32_t>(a[f] & 1) << f);
                        pkey |= (static_cast<uint32_t>(b[f] & 1) << (4 + f));
                        pkey |= (static_cast<uint32_t>(c[f] & 1) << (8 + f));
                    }
                    hs.par_key = pkey;
                    res[pkey].push_back(hs);
                }
            }
        }
        return res;
    };

    for (int zi : my_zis) {
        auto t_zi = chrono::steady_clock::now();
        const auto &z = z6_80[zi];
        const Arr4 &w00 = z[0], &w20 = z[1], &w30 = z[2], &w10 = z[3];
        Arr4 m3E, m3O;
        for (int f = 0; f < 4; f++) {
            m3E[f] = (w20[f] % 3 + 3) % 3;
            m3O[f] = (w10[f] % 3 + 3) % 3;
        }
        const auto &Ec = by_mod3[m3E];
        const auto &Oc = by_mod3[m3O];
        map<Arr4, vector<int>> Ec_m9, Oc_m9;
        for (int i = 0; i < static_cast<int>(Ec.size()); i++) {
            Arr4 m9;
            for (int f = 0; f < 4; f++) m9[f] = (Ec[i][f] % 9 + 9) % 9;
            Ec_m9[m9].push_back(i);
        }
        for (int i = 0; i < static_cast<int>(Oc.size()); i++) {
            Arr4 m9;
            for (int f = 0; f < 4; f++) m9[f] = (Oc[i][f] % 9 + 9) % 9;
            Oc_m9[m9].push_back(i);
        }

        auto E_map = enum_half(w00, w20, Ec, Ec_m9, cE, true);
        auto O_map = enum_half(w30, w10, Oc, Oc_m9, cO, false);

        vector<array<array<int, 10>, 4>> tasks;
        set<array<array<int, 10>, 4>> seen_W;
        for (const auto &kv : E_map) {
            auto it = O_map.find(kv.first);
            if (it == O_map.end()) continue;
            const auto &evec = kv.second;
            const auto &ovec = it->second;
            for (const auto &E : evec) {
                for (const auto &O : ovec) {
                    bool ok = true;
                    int mc = 0;
                    array<array<int, 10>, 4> W_all;
                    for (int f = 0; f < 4 && ok; f++) {
                        for (int q = 0; q < 5; q++) {
                            int w1 = E.v[f][q] + O.v[f][q];
                            int w2 = E.v[f][q] - O.v[f][q];
                            if (abs(w1) > 13 || abs(w2) > 13 || w1 % 5 == 0 || w2 % 5 == 0) {
                                ok = false;
                                break;
                            }
                            auto &mp = (q == 0) ? min_cost_fixed : min_cost_pair;
                            mc += mp[w1] + mp[w2];
                            if (mc > max_min_cost) {
                                ok = false;
                                break;
                            }
                            W_all[f][pair_e[q][0]] = w1;
                            W_all[f][pair_e[q][1]] = w2;
                        }
                    }
                    if (!ok) continue;
                    auto key = W_all;
                    sort(key.begin(), key.end());
                    if (seen_W.insert(key).second) tasks.push_back(W_all);
                }
            }
        }

        atomic<size_t> next_idx(0);
        atomic<long long> c_cost(0), c_psd(0), c_mitm(0), c_trunc(0), c_skip(0), c_w12_cap(0);
        atomic<long long> c_s1(0), c_s2(0);
        mutex mtx;

        auto worker = [&]() {
            while (true) {
                size_t idx = next_idx.fetch_add(1);
                if (idx >= tasks.size()) break;
                int W_all[4][10];
                for (int f = 0; f < 4; f++) {
                    for (int e = 0; e < 10; e++) W_all[f][e] = tasks[idx][f][e];
                }
                int8_t wit[4][28];
                bool w12_cap = false;
                int r = solve_exact_mitm(W_all, wit, only_truncated, w12_cap);
                if (w12_cap) c_w12_cap++;
                if (r == 1) {
                    long long eA = verify_stage1_exact(wit);
                    assert(eA == 0);
                    c_s1++;
                    int8_t best_b[4][28];
                    long long eZ0 = run_stage2_auto(wit, best_b);
                    if (eZ0 == 0) c_s2++;
                    lock_guard<mutex> lk(mtx);
                    cout << "\n!!! EXACT STAGE-1 eA == 0 WITNESS FOUND (zi=" << zi
                         << ", task=" << idx << ", Stage-2 best_eZ0=" << eZ0 << ") !!!\n" << flush;
                    string fn = "witness_eA0_shard" + to_string(shard) + "_zi" + to_string(zi) + ".txt";
                    ofstream fout(fn);
                    fout << "# eA=0 verified exact | Stage-2 best_eZ0=" << eZ0 << "\n";
                    for (int f = 0; f < 4; f++) {
                        for (int k = 0; k < 28; k++) fout << static_cast<int>(wit[f][k]) << (k < 27 ? " " : "\n");
                    }
                    if (eZ0 == 0) {
                        fout << "# STAGE-2 H(2396) CLOSED b_f(o):\n";
                        for (int f = 0; f < 4; f++) {
                            for (int k = 0; k < 28; k++) fout << static_cast<int>(best_b[f][k]) << (k < 27 ? " " : "\n");
                        }
                    }
                    fout.close();
                } else if (r == 0) c_mitm++;
                else if (r == -1) c_cost++;
                else if (r == -2) c_psd++;
                else if (r == -4) c_skip++;
                else c_trunc++;
            }
        };

        vector<thread> pool;
        for (int t = 0; t < threads; t++) pool.emplace_back(worker);
        for (auto &th : pool) th.join();

        double dt = chrono::duration<double>(chrono::steady_clock::now() - t_zi).count();
        cout << "[zi=" << setw(2) << zi << "] orbits=" << setw(4) << tasks.size()
             << " | w12_cap=" << setw(2) << c_w12_cap.load()
             << " | unsat(cost=" << c_cost.load() << ", psd=" << c_psd.load()
             << ", mitm=" << c_mitm.load() << ") | skip=" << c_skip.load()
             << " | trunc=" << c_trunc.load()
             << " | s1_hits=" << c_s1.load() << " | s2_hits=" << c_s2.load()
             << " | " << fixed << setprecision(2) << dt << "s\n" << flush;

        grand_orbits += static_cast<long long>(tasks.size());
        grand_cost += c_cost.load();
        grand_psd += c_psd.load();
        grand_mitm += c_mitm.load();
        grand_trunc += c_trunc.load();
        grand_skip += c_skip.load();
        grand_w12_cap += c_w12_cap.load();
        grand_s1_hits += c_s1.load();
        grand_s2_hits += c_s2.load();
    }

    double total_sec = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
    string status = (grand_s1_hits > 0) ? "WITNESS_FOUND" : (grand_trunc == 0 ? "REFUTED" : "BLOCKED");

    cout << "\n=== SHARD " << shard << " FINAL SUMMARY ===\n";
    cout << "Status:       " << status << "\n";
    cout << "Total orbits: " << grand_orbits << " (w12_cap=" << grand_w12_cap << ", skipped=" << grand_skip << ")\n";
    cout << "Exact UNSAT:  cost=" << grand_cost << ", psd=" << grand_psd << ", mitm=" << grand_mitm << "\n";
    cout << "Truncated:    " << grand_trunc << "\n";
    cout << "Stage-1 hits: " << grand_s1_hits << "\n";
    cout << "Stage-2 hits: " << grand_s2_hits << "\n";
    cout << "Elapsed:      " << fixed << setprecision(2) << total_sec << "s\n";

    ofstream jout("shard_" + to_string(shard) + "_summary.json");
    jout << "{\n"
         << "  \"shard\": " << shard << ",\n"
         << "  \"num_shards\": " << num_shards << ",\n"
         << "  \"max_min_cost\": " << max_min_cost << ",\n"
         << "  \"only_truncated\": " << (only_truncated ? "true" : "false") << ",\n"
         << "  \"status\": \"" << status << "\",\n"
         << "  \"total_orbits\": " << grand_orbits << ",\n"
         << "  \"w12_cap_orbits\": " << grand_w12_cap << ",\n"
         << "  \"skipped_orbits\": " << grand_skip << ",\n"
         << "  \"unsat_cost\": " << grand_cost << ",\n"
         << "  \"unsat_psd\": " << grand_psd << ",\n"
         << "  \"unsat_mitm\": " << grand_mitm << ",\n"
         << "  \"truncated\": " << grand_trunc << ",\n"
         << "  \"stage1_hits\": " << grand_s1_hits << ",\n"
         << "  \"stage2_hits\": " << grand_s2_hits << ",\n"
         << "  \"elapsed_sec\": " << fixed << setprecision(2) << total_sec << "\n"
         << "}\n";
    jout.close();
    return 0;
}
