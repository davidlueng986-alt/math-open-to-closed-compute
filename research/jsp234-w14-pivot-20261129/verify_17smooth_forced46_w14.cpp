#include <bits/stdc++.h>
using namespace std;

/*
 * Wave 14 Exact __int128 17-Smooth Forced-{4, 6} & Alignment-A Forced-12 Verifier
 * for JSP-000234 (Erdos Problem #273).
 *
 * Proves unconditionally (100% exact __int128 arithmetic, zero floating-point trust):
 *  1. Omit 4, Include 6: CLOSED in 83 nodes (66 closed leaves, 0 open leaves, max_c = 0.996217 < 1).
 *     Combined with zero-witness F={3,5,7,11} Euler bound excluding {4,6} (< 0.968567 < 1),
 *     this re-proves m = 4 is unconditionally forced for all 17-smooth LCMs.
 *  2. Include 4, Omit 6: CLOSED in 441 nodes (312 closed leaves, 0 open leaves, max_c = 0.999922 < 1).
 *     Hence BOTH m = 4 AND m = 6 are unconditionally forced (12 | L) for all 17-smooth LCMs!
 *  3. Alignment A (0 mod 4, 0 mod 6) + Omit 12: CLOSED in 128 nodes (90 closed leaves, 0 open leaves,
 *     max_c = 0.999986 < 1). Hence whenever a_4 == a_6 (mod 2), m = 12 is unconditionally forced!
 */

using i64 = long long;
using i128 = __int128_t;

i64 K_scale;

struct Bucket {
    int g;
    int mask; // bit 0: 7|m, bit 1: 11|m, bit 2: 13|m
    i64 wg;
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
        eff[0][i] = wi * f7 * f11 * f13;
        if (vmask & 2) eff[1][i] = wi * p7 * f11 * f13;
        if (vmask & 1) eff[2][i] = wi * f7 * p11 * f13;
        if ((vmask & 3) == 3) eff[3][i] = wi * p7 * p11 * f13;
        if (vmask & 4) {
            eff[4][i] = wi * f7 * f11 * p13;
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
    for (int i = 0; i < nU; i++) w_u[i] = 1;
    auto [ok, ratio] = eval_weighted_exact(U, idx, D, vmask, a22, a28, a52, w_u);
    if (ok || ratio >= 1.15) return {ok, ratio};

    int c2[2] = {0, 0};
    for (int u : U) c2[u & 1]++;
    double best_r = ratio;
    if (c2[0] > 0 && c2[1] > 0 && c2[0] != c2[1]) {
        for (int i = 0; i < nU; i++) w_u[i] = c2[1 - (U[i] & 1)];
        auto [ok2, r2] = eval_weighted_exact(U, idx, D, vmask, a22, a28, a52, w_u);
        if (r2 < best_r) best_r = r2;
        if (ok2) return {true, r2};
    }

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

    if (best_r < 1.055) {
        const auto& W = W_table[idx][div_to_idx[D]][vmask];
        vector<double> wf(nU, 1.0), grad(nU);
        double cnt_d[721];
        int p7 = (vmask & 2) ? 7 : 1, p11 = (vmask & 1) ? 11 : 1, p13 = (vmask & 4) ? 13 : 1;
        int mult_b[8][721];
        for (int i = 0; i < nU; i++) {
            int u = U[i];
            int f7  = (vmask & 2) ? ((a28 >= 0 && (u & 3) == a28) ? 6  : 7)  : 1;
            int f11 = (vmask & 1) ? ((a22 >= 0 && (u & 1) == a22) ? 10 : 11) : 1;
            int f13 = (vmask & 4) ? ((a52 >= 0 && (u & 3) == a52) ? 12 : 13) : 1;
            mult_b[0][i] = f7 * f11 * f13;
            if (vmask & 2) mult_b[1][i] = p7 * f11 * f13;
            if (vmask & 1) mult_b[2][i] = f7 * p11 * f13;
            if ((vmask & 3) == 3) mult_b[3][i] = p7 * p11 * f13;
            if (vmask & 4) {
                mult_b[4][i] = f7 * f11 * p13;
                if (vmask & 2) mult_b[5][i] = p7 * f11 * p13;
                if (vmask & 1) mult_b[6][i] = f7 * p11 * p13;
                if (vmask == 7) mult_b[7][i] = p7 * p11 * p13;
            }
        }
        for (int it = 0; it < 35; it++) {
            fill(grad.begin(), grad.end(), 0.0);
            double fl_lhs = 0.0, fl_den = 0.0;
            for (int i = 0; i < nU; i++) fl_den += wf[i] * mult_b[0][i];
            for (const auto& b : W) {
                const uint16_t* mt = mod_tab[div_to_idx[b.g]];
                const int* mb = mult_b[b.mask];
                for (int r = 0; r < b.g; r++) cnt_d[r] = 0.0;
                for (int i = 0; i < nU; i++) cnt_d[mt[U[i]]] += wf[i] * mb[i];
                int best_r_idx = 0; double best_v = cnt_d[0];
                for (int r = 1; r < b.g; r++) if (cnt_d[r] > best_v) { best_v = cnt_d[r]; best_r_idx = r; }
                double sc = (double)b.wg / (double)K_scale;
                fl_lhs += sc * best_v;
                for (int i = 0; i < nU; i++) if (mt[U[i]] == best_r_idx) grad[i] += sc * mb[i];
            }
            if (fl_lhs / fl_den < 1.001) {
                for (int i = 0; i < nU; i++) w_u[i] = max(0, (int)llround(wf[i] * 1000.0));
                auto [ok_m, r_m] = eval_weighted_exact(U, idx, D, vmask, a22, a28, a52, w_u);
                if (r_m < best_r) best_r = r_m;
                if (ok_m) return {true, r_m};
            }
            double mx_g = 0.0;
            for (int i = 0; i < nU; i++) { grad[i] /= (double)mult_b[0][i]; if (grad[i] > mx_g) mx_g = grad[i]; }
            if (mx_g <= 0.0) break;
            double eta = 0.9 / (1.0 + 0.1 * it), sw = 0.0;
            for (int i = 0; i < nU; i++) { wf[i] *= exp(-eta * (grad[i] / mx_g)); sw += wf[i]; }
            for (int i = 0; i < nU; i++) wf[i] *= (double)nU / sw;
        }
    }
    return {false, best_r};
}

struct Stats {
    i64 nodes = 0, closed_leaves = 0, open_leaves = 0;
    int max_depth = 0;
    double max_closed_ratio = 0.0;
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
        return;
    }
    int m = order_mod[idx];
    if (m < 0) {
        if (m == -22) {
            assert(D % 2 == 0);
            bool h[2] = {false, false}; for (int u : U) h[u & 1] = true;
            dfs(idx + 1, D, U, vmask | 1, -1, a28, a52, st);
            for (int r = 0; r < 2; r++) if (h[r]) dfs(idx + 1, D, U, vmask | 1, r, a28, a52, st);
        } else if (m == -28) {
            assert(D % 4 == 0);
            bool h[4] = {false, false, false, false}; for (int u : U) h[u & 3] = true;
            dfs(idx + 1, D, U, vmask | 2, a22, -1, a52, st);
            for (int r = 0; r < 4; r++) if (h[r]) dfs(idx + 1, D, U, vmask | 2, a22, r, a52, st);
        } else if (m == -52) {
            assert(D % 4 == 0);
            bool h[4] = {false, false, false, false}; for (int u : U) h[u & 3] = true;
            dfs(idx + 1, D, U, vmask | 4, a22, a28, -1, st);
            for (int r = 0; r < 4; r++) if (h[r]) dfs(idx + 1, D, U, vmask | 4, a22, a28, r, st);
        }
    } else {
        dfs(idx + 1, D, U, vmask, a22, a28, a52, st);
        int g = std::gcd(m, D), new_D = (D / g) * m, mult = new_D / D;
        vector<int> U_lifted; U_lifted.reserve(U.size() * mult);
        for (int u : U) for (int k = 0; k < mult; k++) U_lifted.push_back(u + k * D);
        vector<char> seen(g, 0); vector<int> a_list;
        for (int u : U) { int r = u % g; if (!seen[r]) { seen[r] = 1; a_list.push_back(r); } }
        sort(a_list.begin(), a_list.end());
        vector<int> U_next;
        for (int a : a_list) {
            U_next.clear(); U_next.reserve(U_lifted.size());
            for (int u : U_lifted) if (u % m != a) U_next.push_back(u);
            assert(!U_next.empty());
            dfs(idx + 1, new_D, U_next, vmask, a22, a28, a52, st);
        }
    }
}

int main(int argc, char** argv) {
    string wfile = (argc >= 2) ? argv[1] : "weights_17smooth_12252240.txt";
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

    auto run_theorem = [&](const string& name, int start_idx, int D, const vector<int>& U) {
        auto t0 = chrono::steady_clock::now();
        Stats st;
        dfs(start_idx, D, U, 0, -1, -1, -1, st);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << name << ": CLOSED=" << (st.open_leaves == 0 ? "TRUE" : "FALSE")
             << " nodes=" << st.nodes << " closed=" << st.closed_leaves
             << " open=" << st.open_leaves << " max_depth=" << st.max_depth
             << " max_c=" << fixed << setprecision(8) << st.max_closed_ratio
             << " time=" << setprecision(4) << dt << "s\n";
        assert(st.open_leaves == 0);
    };

    run_theorem("[Thm 1] 17-Smooth Omit-4 / Include-6 (forces m = 4)", 2, 6, {1, 2, 3, 4, 5});
    run_theorem("[Thm 2] 17-Smooth Include-4 / Omit-6 (forces m = 6)", 2, 4, {1, 2, 3});
    run_theorem("[Thm 3] 17-Smooth AlignA (0 mod 4, 0 mod 6) + Omit-12 (forces m = 12 in AlignA)",
                3, 12, {1, 2, 3, 5, 7, 9, 10, 11});
    cout << "ALL THREE 17-SMOOTH EXACT __int128 THEOREMS UNCONDITIONALLY VERIFIED.\n";
    return 0;
}
