#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

/*
 * Wave 12 Unconditional 13-Smooth LCM Closure Verifier for JSP-000234 (Erdos #273).
 *
 * Proves unconditionally that NO covering system of Z with distinct shifted-prime
 * moduli m = p - 1 (p >= 5 prime) can have a 13-smooth LCM L (P^+(L) >= 17).
 *
 * Proof ingredients (100% exact __int128 integer arithmetic, zero floating-point trust):
 *  1. Exact F = {3, 5, 7} filtered 13-smooth per-g (g | 720720) Euler product minus
 *     1,331 verified compositeness witnesses (m <= 1,000,000), exported as sound integer
 *     ceilings ceil(K * S_ub(g)) with K = 10^12 (no4_ub = 0.99743275 < 1 forces m = 4).
 *  2. Exact ceiling-minus-floor updates (sub[gb] -= floor(K / m)) preserving upper bounds.
 *  3. Exact AGL_1(Z/DZ) affine symmetry canonicalization across Stage 1 (m in {4,6,12,16,18}),
 *     reducing to 109 unique surviving canonical states at depth 5 (D <= 144).
 *  4. Exact virtual coprime-prime lifting of {22, 28, 52} (primes {11, 7, 13} coprime to 720),
 *     keeping D <= 720 while computing exact weighted hit bounds on Z/(720*7*11*13)Z.
 *  5. Exact asymmetric nonnegative integer weights w : U -> Z_{>=0} verified in __int128:
 *     lhs < rhs <=> sum_g W(g) * max_{r mod g} sum_{u=r} w(u) < K * sum_{u in U} w(u).
 */

using i64 = long long;
using i128 = __int128_t;

i64 K_scale;

struct Bucket {
    int g;
    int mask; // bit 0: 7|m, bit 1: 11|m, bit 2: 13|m
    i64 wg;   // sound integer upper bound on K * g * S_rem(g, mask)
};

map<pair<int,int>, i64> base_S_ub;
vector<int> order_mod;

vector<int> divs720;
int div_to_idx[721];
uint16_t mod_tab[32][721];

vector<Bucket> W_table[16][32][8];

void build_W_table() {
    for (int idx = 0; idx <= (int)order_mod.size(); idx++) {
        auto sub = base_S_ub;
        for (int i = 0; i < idx; i++) {
            int m = order_mod[i];
            if (m > 0) {
                int g720 = std::gcd(m, 720);
                sub[{g720, 0}] -= (K_scale / m);
                assert((sub[{g720, 0}] >= 0));
            } else if (m == -22) {
                sub[{2, 2}] -= (K_scale / 22);
                assert((sub[{2, 2}] >= 0));
            } else if (m == -28) {
                sub[{4, 1}] -= (K_scale / 28);
                assert((sub[{4, 1}] >= 0));
            } else if (m == -52) {
                sub[{4, 4}] -= (K_scale / 52);
                assert((sub[{4, 4}] >= 0));
            }
        }
        for (int di = 0; di < (int)divs720.size(); di++) {
            int D = divs720[di];
            for (int vmask = 0; vmask < 8; vmask++) {
                map<pair<int,int>, i64> W;
                for (auto &[k, val] : sub) {
                    if (val == 0) continue;
                    int g = std::gcd(k.first, D);
                    int eff_mask = 0;
                    if ((vmask & 2) && (k.second & 1)) eff_mask |= 1;
                    if ((vmask & 1) && (k.second & 2)) eff_mask |= 2;
                    if ((vmask & 4) && (k.second & 4)) eff_mask |= 4;
                    W[{g, eff_mask}] += (i64)g * val;
                }
                auto& vec = W_table[idx][di][vmask];
                vec.clear();
                for (auto &[k, wg] : W) if (wg > 0) vec.push_back({k.first, k.second, wg});
            }
        }
    }
}

pair<bool, double> eval_weighted_exact(
    const vector<int>& U, int idx, int D, int vmask, int a22, int a28, int a52, const int* w_u
) {
    const auto& W = W_table[idx][div_to_idx[D]][vmask];
    int nU = (int)U.size();
    i64 cnt[721];

    if (vmask == 0) {
        i64 sw = 0;
        for (int i = 0; i < nU; i++) { assert(w_u[i] >= 0); sw += w_u[i]; }
        if (sw == 0) return {false, 2.0};
        i128 lhs = 0;
        for (const auto& b : W) {
            const uint16_t* mt = mod_tab[div_to_idx[b.g]];
            memset(cnt, 0, sizeof(i64) * b.g);
            i64 mx = 0;
            for (int i = 0; i < nU; i++) {
                i64 v = (cnt[mt[U[i]]] += w_u[i]);
                if (v > mx) mx = v;
            }
            lhs += (i128)b.wg * (i128)mx;
        }
        i128 rhs = (i128)sw * (i128)K_scale;
        return {lhs < rhs, (double)lhs / (double)rhs};
    }

    i64 eff[8][721];
    int p7  = (vmask & 2) ? 7  : 1;
    int p11 = (vmask & 1) ? 11 : 1;
    int p13 = (vmask & 4) ? 13 : 1;

    i64 denom = 0;
    for (int i = 0; i < nU; i++) {
        int u = U[i];
        i64 wi = w_u[i];
        assert(wi >= 0);
        int f7  = (vmask & 2) ? ((a28 >= 0 && (u & 3) == a28) ? 6  : 7)  : 1;
        int f11 = (vmask & 1) ? ((a22 >= 0 && (u & 1) == a22) ? 10 : 11) : 1;
        int f13 = (vmask & 4) ? ((a52 >= 0 && (u & 3) == a52) ? 12 : 13) : 1;
        denom += wi * f7 * f11 * f13;
        eff[0][i] = wi * f7  * f11 * f13;
        if (vmask & 2) eff[1][i] = wi * p7  * f11 * f13;
        if (vmask & 1) eff[2][i] = wi * f7  * p11 * f13;
        if ((vmask & 3) == 3) eff[3][i] = wi * p7 * p11 * f13;
        if (vmask & 4) {
            eff[4][i] = wi * f7  * f11 * p13;
            if (vmask & 2) eff[5][i] = wi * p7 * f11 * p13;
            if (vmask & 1) eff[6][i] = wi * f7 * p11 * p13;
            if (vmask == 7) eff[7][i] = wi * p7 * p11 * p13;
        }
    }
    if (denom == 0) return {false, 2.0};
    i128 lhs = 0;
    for (const auto& b : W) {
        const uint16_t* mt = mod_tab[div_to_idx[b.g]];
        const i64* ea = eff[b.mask];
        memset(cnt, 0, sizeof(i64) * b.g);
        i64 mx = 0;
        for (int i = 0; i < nU; i++) {
            i64 v = (cnt[mt[U[i]]] += ea[i]);
            if (v > mx) mx = v;
        }
        lhs += (i128)b.wg * (i128)mx;
    }
    i128 rhs = (i128)denom * (i128)K_scale;
    return {lhs < rhs, (double)lhs / (double)rhs};
}

pair<bool, double> eval_smart(const vector<int>& U, int idx, int D, int vmask, int a22, int a28, int a52) {
    int nU = (int)U.size();
    int w_u[721];
    // 1. Uniform weights
    for (int i = 0; i < nU; i++) w_u[i] = 1;
    auto [ok, ratio] = eval_weighted_exact(U, idx, D, vmask, a22, a28, a52, w_u);
    if (ok || ratio >= 1.12) return {ok, ratio};

    // 2. Parity-balanced exact integer weights
    int c2[2] = {0, 0};
    for (int u : U) c2[u & 1]++;
    double best_r = ratio;
    if (c2[0] > 0 && c2[1] > 0 && c2[0] != c2[1]) {
        for (int i = 0; i < nU; i++) w_u[i] = c2[1 - (U[i] & 1)];
        auto [ok2, r2] = eval_weighted_exact(U, idx, D, vmask, a22, a28, a52, w_u);
        if (r2 < best_r) best_r = r2;
        if (ok2) return {true, r2};
        for (int i = 0; i < nU; i++) w_u[i] = 2 * c2[1 - (U[i] & 1)] + c2[U[i] & 1];
        auto [ok3, r3] = eval_weighted_exact(U, idx, D, vmask, a22, a28, a52, w_u);
        if (r3 < best_r) best_r = r3;
        if (ok3) return {true, r3};
    }

    // 3. Mod-4 balanced exact integer weights
    int c4[4] = {0, 0, 0, 0};
    for (int u : U) c4[u & 3]++;
    int prod4 = 1, nz4 = 0;
    for (int r = 0; r < 4; r++) if (c4[r] > 0) { prod4 = std::lcm(prod4, c4[r]); nz4++; }
    if (nz4 >= 2 && prod4 <= 1000000) {
        for (int i = 0; i < nU; i++) w_u[i] = prod4 / c4[U[i] & 3];
        auto [ok4, r4] = eval_weighted_exact(U, idx, D, vmask, a22, a28, a52, w_u);
        if (r4 < best_r) best_r = r4;
        if (ok4) return {true, r4};
    }

    // 4. Multiplicative-weights exact-integer asymmetric dual certificate when close to 1
    if (best_r < 1.035) {
        const auto& W = W_table[idx][div_to_idx[D]][vmask];
        vector<double> wf(nU, 1.0), grad(nU);
        double cnt_d[721];
        int p7  = (vmask & 2) ? 7  : 1;
        int p11 = (vmask & 1) ? 11 : 1;
        int p13 = (vmask & 4) ? 13 : 1;
        int f7[721], f11[721], f13[721], mult_b[8][721];
        for (int i = 0; i < nU; i++) {
            int u = U[i];
            f7[i]  = (vmask & 2) ? ((a28 >= 0 && (u & 3) == a28) ? 6  : 7)  : 1;
            f11[i] = (vmask & 1) ? ((a22 >= 0 && (u & 1) == a22) ? 10 : 11) : 1;
            f13[i] = (vmask & 4) ? ((a52 >= 0 && (u & 3) == a52) ? 12 : 13) : 1;
            mult_b[0][i] = f7[i] * f11[i] * f13[i];
            if (vmask & 2) mult_b[1][i] = p7 * f11[i] * f13[i];
            if (vmask & 1) mult_b[2][i] = f7[i] * p11 * f13[i];
            if ((vmask & 3) == 3) mult_b[3][i] = p7 * p11 * f13[i];
            if (vmask & 4) {
                mult_b[4][i] = f7[i] * f11[i] * p13;
                if (vmask & 2) mult_b[5][i] = p7 * f11[i] * p13;
                if (vmask & 1) mult_b[6][i] = f7[i] * p11 * p13;
                if (vmask == 7) mult_b[7][i] = p7 * p11 * p13;
            }
        }
        for (int it = 0; it < 40; it++) {
            fill(grad.begin(), grad.end(), 0.0);
            for (const auto& b : W) {
                const uint16_t* mt = mod_tab[div_to_idx[b.g]];
                const int* mb = mult_b[b.mask];
                for (int r = 0; r < b.g; r++) cnt_d[r] = 0.0;
                for (int i = 0; i < nU; i++) cnt_d[mt[U[i]]] += wf[i] * mb[i];
                int best_r_idx = 0;
                double best_v = cnt_d[0];
                for (int r = 1; r < b.g; r++) if (cnt_d[r] > best_v) { best_v = cnt_d[r]; best_r_idx = r; }
                double sc = (double)b.wg / (double)K_scale;
                for (int i = 0; i < nU; i++) if (mt[U[i]] == best_r_idx) grad[i] += sc * mb[i];
            }
            double mx_g = 0.0;
            for (int i = 0; i < nU; i++) {
                double g_norm = grad[i] / (double)mult_b[0][i];
                grad[i] = g_norm;
                if (g_norm > mx_g) mx_g = g_norm;
            }
            if (mx_g <= 0.0) break;
            double eta = 0.8 / (1.0 + 0.1 * it);
            double sw = 0.0;
            for (int i = 0; i < nU; i++) {
                wf[i] *= exp(-eta * (grad[i] / mx_g));
                sw += wf[i];
            }
            double norm = (double)nU / sw;
            for (int i = 0; i < nU; i++) {
                wf[i] *= norm;
                w_u[i] = max(0, (int)llround(wf[i] * 1000.0));
            }
            auto [ok_m, r_m] = eval_weighted_exact(U, idx, D, vmask, a22, a28, a52, w_u);
            if (r_m < best_r) best_r = r_m;
            if (ok_m) return {true, r_m};
        }
    }
    return {false, best_r};
}

vector<int> canonicalize_affine(int D, const vector<int>& U) {
    int nU = (int)U.size();
    vector<int> units;
    for (int s = 1; s < D; s++) if (std::gcd(s, D) == 1) units.push_back(s);
    vector<int> best, cur(nU), scaled(nU);
    for (int s : units) {
        for (int i = 0; i < nU; i++) scaled[i] = (s * U[i]) % D;
        sort(scaled.begin(), scaled.end());
        for (int k = 0; k < nU; k++) {
            int shift = scaled[k];
            bool better = best.empty(), worse = false;
            for (int i = 0; i < nU; i++) {
                int j = k + i;
                int v = (j < nU) ? (scaled[j] - shift) : (scaled[j - nU] + D - shift);
                cur[i] = v;
                if (!better) {
                    if (v < best[i]) better = true;
                    else if (v > best[i]) { worse = true; break; }
                }
            }
            if (!worse && better) best = cur;
        }
    }
    return best;
}

struct Stats {
    i64 nodes = 0, closed_leaves = 0, open_leaves = 0;
    int max_depth = 0;
    double max_closed_ratio = 0.0, max_open_ratio = 0.0;
};

void dfs(int idx, int D, const vector<int>& U, int vmask, int a22, int a28, int a52, Stats& st) {
    st.nodes++;
    if (idx > st.max_depth) st.max_depth = idx;
    auto [ok, ratio] = eval_smart(U, idx, D, vmask, a22, a28, a52);
    if (ok) {
        st.closed_leaves++;
        if (ratio > st.max_closed_ratio) st.max_closed_ratio = ratio;
        return;
    }
    if (idx >= (int)order_mod.size()) {
        st.open_leaves++;
        if (ratio > st.max_open_ratio) st.max_open_ratio = ratio;
        return;
    }

    int m = order_mod[idx];
    if (m < 0) {
        if (m == -22) {
            bool has2[2] = {false, false};
            for (int u : U) has2[u & 1] = true;
            dfs(idx + 1, D, U, vmask | 1, -1, a28, a52, st);
            for (int r = 0; r < 2; r++) if (has2[r])
                dfs(idx + 1, D, U, vmask | 1, r, a28, a52, st);
        } else if (m == -28) {
            bool has4[4] = {false, false, false, false};
            for (int u : U) has4[u & 3] = true;
            dfs(idx + 1, D, U, vmask | 2, a22, -1, a52, st);
            for (int r = 0; r < 4; r++) if (has4[r])
                dfs(idx + 1, D, U, vmask | 2, a22, r, a52, st);
        } else if (m == -52) {
            bool has4[4] = {false, false, false, false};
            for (int u : U) has4[u & 3] = true;
            dfs(idx + 1, D, U, vmask | 4, a22, a28, -1, st);
            for (int r = 0; r < 4; r++) if (has4[r])
                dfs(idx + 1, D, U, vmask | 4, a22, a28, r, st);
        }
    } else {
        dfs(idx + 1, D, U, vmask, a22, a28, a52, st);
        int g = std::gcd(m, D);
        int new_D = (D / g) * m;
        int mult = new_D / D;
        vector<int> U_lifted;
        U_lifted.reserve(U.size() * mult);
        for (int u : U) for (int k = 0; k < mult; k++) U_lifted.push_back(u + k * D);
        vector<char> seen(g, 0);
        vector<int> a_list;
        for (int u : U) {
            int r = u % g;
            if (!seen[r]) { seen[r] = 1; a_list.push_back(r); }
        }
        sort(a_list.begin(), a_list.end());
        vector<int> U_next;
        for (int a : a_list) {
            U_next.clear();
            U_next.reserve(U_lifted.size());
            for (int u : U_lifted) if (u % m != a) U_next.push_back(u);
            assert(!U_next.empty());
            dfs(idx + 1, new_D, U_next, vmask, a22, a28, a52, st);
        }
    }
}

int main(int argc, char** argv) {
    string wfile = (argc >= 2) ? argv[1] : "weights_13smooth_720720.txt";
    ifstream fin(wfile);
    assert(fin.good());
    int D_all, n_ent;
    fin >> D_all >> K_scale >> n_ent;
    for (int i = 0; i < n_ent; i++) {
        int g_all; i64 val; fin >> g_all >> val;
        int g720 = std::gcd(g_all, 720);
        int mask = ((g_all % 7 == 0) ? 1 : 0) | ((g_all % 11 == 0) ? 2 : 0) | ((g_all % 13 == 0) ? 4 : 0);
        base_S_ub[{g720, mask}] += val;
    }
    for (int d = 1; d <= 720; d++) if (720 % d == 0) { div_to_idx[d] = (int)divs720.size(); divs720.push_back(d); }
    for (int i = 0; i < (int)divs720.size(); i++) for (int u = 0; u < 720; u++) mod_tab[i][u] = (uint16_t)(u % divs720[i]);

    order_mod = {4, 6, 12, 16, 18, 10, -22, -28, -52, 30, 36, 40, 60, 72};
    build_W_table();

    auto t0 = chrono::steady_clock::now();
    vector<pair<int, vector<int>>> layer = {{4, {1, 2, 3}}};
    i64 stage1_nodes = 0, stage1_closed = 0;
    double stage1_max_c = 0.0;
    for (int idx = 1; idx < 5; idx++) {
        int m = order_mod[idx];
        set<pair<int, vector<int>>> nxt_set;
        for (auto &[D, U] : layer) {
            stage1_nodes++;
            auto [ok, r] = eval_smart(U, idx, D, 0, -1, -1, -1);
            if (ok) { stage1_closed++; if (r > stage1_max_c) stage1_max_c = r; continue; }
            nxt_set.insert({D, canonicalize_affine(D, U)});
            int g = std::gcd(m, D);
            int new_D = (D / g) * m;
            int mult = new_D / D;
            vector<int> U_lifted;
            for (int u : U) for (int k = 0; k < mult; k++) U_lifted.push_back(u + k * D);
            vector<char> seen(g, 0);
            for (int u : U) {
                int a = u % g;
                if (seen[a]) continue;
                seen[a] = 1;
                vector<int> Un;
                for (int x : U_lifted) if (x % m != a) Un.push_back(x);
                nxt_set.insert({new_D, canonicalize_affine(new_D, Un)});
            }
        }
        layer.assign(nxt_set.begin(), nxt_set.end());
    }

    vector<pair<int, vector<int>>> surv;
    for (auto &[D, U] : layer) {
        stage1_nodes++;
        auto [ok, r] = eval_smart(U, 5, D, 0, -1, -1, -1);
        if (ok) { stage1_closed++; if (r > stage1_max_c) stage1_max_c = r; }
        else surv.push_back({D, U});
    }
    cout << "Stage 1 (idx<=5, AGL1-canonical): unique_surviving=" << surv.size()
         << " stage1_nodes=" << stage1_nodes << " stage1_closed=" << stage1_closed
         << " max_c=" << fixed << setprecision(6) << stage1_max_c << "\n" << flush;

    vector<Stats> st_vec(surv.size());
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < (int)surv.size(); i++) {
        dfs(5, surv[i].first, surv[i].second, 0, -1, -1, -1, st_vec[i]);
    }

    i64 tot_nodes = stage1_nodes, tot_closed = stage1_closed, tot_open = 0;
    int max_d = 5;
    double max_c = stage1_max_c, max_o = 0.0;
    for (const auto& s : st_vec) {
        tot_nodes += s.nodes;
        tot_closed += s.closed_leaves;
        tot_open += s.open_leaves;
        max_d = max(max_d, s.max_depth);
        max_c = max(max_c, s.max_closed_ratio);
        max_o = max(max_o, s.max_open_ratio);
    }
    double tot_t = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << fixed << setprecision(8);
    cout << "=== 13-SMOOTH UNCONDITIONAL CLOSURE VERDICT ===\n";
    cout << "CLOSED=" << (tot_open == 0 ? "TRUE" : "FALSE")
         << " total_nodes=" << tot_nodes
         << " closed_leaves=" << tot_closed
         << " open_leaves=" << tot_open
         << " max_depth=" << max_d
         << " max_closed_ratio=" << max_c
         << " max_open_ratio=" << max_o
         << " time=" << tot_t << "s\n";
    return (tot_open == 0) ? 0 : 1;
}
