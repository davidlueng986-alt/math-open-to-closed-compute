#include <cstring>
#include <iostream>
#include <vector>
#include <array>
#include <cstdint>
#include <random>
#include <algorithm>
#include <chrono>
#include <cassert>
#include <thread>
#include <atomic>
#include <mutex>
#include <numeric>
#include <map>

using namespace std;

// WAVE 16 STRIKE 1: Exact Zero-Float C++17 Hard-Locked (2,0,0,0) + chi_2=PSD_23=PSD_46=2396
// Mixed-Subgroup Solver for H(2396) = H(4*599) on Z_598 (b=4, Theorem 5).
// Supports any mixed tuple (u0, u1, u2, u3) in {44, 33, 22, 11}^4 (with u_base = gcd(u0..u3)):
//   U44 = <31>, U33 = <3>, U22 = <25>, U11 = <27> in (Z/598Z)*.
// All four subgroups share the exact same 6-orbit Z_46 quotient (e0, e1, e2, o0, o1, o2).
// ZERO FLOATS ANYWHERE! Exact full 598-shift PAF verification on every E_full == 0 hit.

static constexpr int N = 598;

static int gen_for_u(int u) {
    if (u == 44) return 31;
    if (u == 33) return 3;
    if (u == 22) return 25;
    if (u == 11) return 27;
    assert(false);
    return 1;
}

struct FlatEdge { int a, j, cnt; };

struct DecisionVar {
    int k;
    int fiber;
    int fiber_w;
    int total_sz;
    vector<int> base_orbs;
};

struct PSDKey {
    int c2, p23, p46;
    bool operator<(const PSDKey& o) const {
        if (c2 != o.c2) return c2 < o.c2;
        if (p23 != o.p23) return p23 < o.p23;
        return p46 < o.p46;
    }
};

struct MixedZ598Problem {
    int u_gen[4];
    int u_base;
    int M;
    vector<int> elem_to_orb, orb_rep, orb_size;
    vector<vector<FlatEdge>> fwd_flat, bwd_flat;
    vector<DecisionVar> vars;
    vector<int> fiber_vars[4][6];
    map<PSDKey, vector<array<int, 6>>> k_maps[4];
    vector<array<PSDKey, 4>> mod46_key_quads;

    MixedZ598Problem(int u0, int u1, int u2, int u3) {
        u_gen[0] = u0; u_gen[1] = u1; u_gen[2] = u2; u_gen[3] = u3;
        u_base = std::gcd(std::gcd(u0, u1), std::gcd(u2, u3));
        int gb = gen_for_u(u_base);
        vector<int> U_base;
        int cur = 1;
        while (true) { U_base.push_back(cur); cur = (cur * gb) % N; if (cur == 1) break; }
        assert((int)U_base.size() == u_base);

        elem_to_orb.assign(N, -1);
        for (int x = 0; x < N; ++x) {
            if (elem_to_orb[x] == -1) {
                int oid = (int)orb_rep.size();
                orb_rep.push_back(x);
                int cnt = 0;
                for (int mult : U_base) {
                    int y = (x * mult) % N;
                    if (elem_to_orb[y] == -1) { elem_to_orb[y] = oid; cnt++; }
                }
                orb_size.push_back(cnt);
            }
        }
        M = (int)orb_rep.size();

        vector<int> T(M * M * M, 0);
        for (int a = 1; a < M; ++a) {
            int va = orb_rep[a];
            for (int x = 0; x < N; ++x) {
                int i = elem_to_orb[x];
                int j = elem_to_orb[(x + va) % N];
                T[(a * M + i) * M + j]++;
            }
        }
        fwd_flat.resize(M);
        bwd_flat.resize(M);
        for (int i = 0; i < M; ++i) {
            for (int a = 1; a < M; ++a) {
                for (int j = 0; j < M; ++j) {
                    int cf = T[(a * M + i) * M + j];
                    if (cf > 0 && j != i) fwd_flat[i].push_back({a, j, cf});
                    int cb = T[(a * M + j) * M + i];
                    if (cb > 0 && j != i) bwd_flat[i].push_back({a, j, cb});
                }
            }
        }

        vector<bool> qr23(23, false);
        for (int x = 1; x < 23; ++x) qr23[(x * x) % 23] = true;
        auto fiber_of = [&](int x) -> int {
            int par = x % 2, r23 = x % 23;
            int cls = (r23 == 0) ? 0 : (qr23[r23] ? 1 : 2);
            return par * 3 + cls;
        };

        for (int k = 0; k < 4; ++k) {
            int gk = gen_for_u(u_gen[k]);
            vector<int> Uk;
            int ck = 1;
            while (true) { Uk.push_back(ck); ck = (ck * gk) % N; if (ck == 1) break; }
            assert((int)Uk.size() == u_gen[k]);

            vector<bool> vis(M, false);
            for (int oid = 0; oid < M; ++oid) {
                if (!vis[oid]) {
                    vector<int> grp;
                    int rx = orb_rep[oid], tot_sz = 0;
                    for (int mult : Uk) {
                        int y_oid = elem_to_orb[(rx * mult) % N];
                        if (!vis[y_oid]) {
                            vis[y_oid] = true;
                            grp.push_back(y_oid);
                            tot_sz += orb_size[y_oid];
                        }
                    }
                    int fib = fiber_of(rx);
                    int fib_sz = (fib == 0 || fib == 3) ? 1 : 11;
                    int fw = tot_sz / fib_sz;
                    int vid = (int)vars.size();
                    vars.push_back({k, fib, fw, tot_sz, grp});
                    fiber_vars[k][fib].push_back(vid);
                }
            }
        }

        auto get_reach = [&](int u) -> vector<int> {
            if (u == 44) return {-13, -11, -5, -3, 3, 5, 11, 13};
            if (u == 33) return {-13, -11, -7, -5, -1, 1, 5, 7, 11, 13};
            return {-13, -11, -9, -7, -5, -3, -1, 1, 3, 5, 7, 9, 11, 13};
        };
        auto build_keys = [&](int u, int target_s) -> map<PSDKey, vector<array<int, 6>>> {
            auto reach = get_reach(u);
            map<int, vector<array<int, 3>>> by_E;
            for (int a : reach) for (int b : reach) for (int c : reach)
                by_E[a + 11 * (b + c)].push_back({a, b, c});
            map<PSDKey, vector<array<int, 6>>> res;
            for (const auto& [E_val, e_list] : by_E) {
                int O_val = target_s - E_val;
                auto itO = by_E.find(O_val);
                if (itO == by_E.end()) continue;
                int c2 = (E_val - O_val) * (E_val - O_val);
                if (c2 > 2396) continue;
                for (const auto& e : e_list) for (const auto& o : itO->second) {
                    int A = (e[0]+o[0]) - (e[2]+o[2]), B = (e[1]+o[1]) - (e[2]+o[2]);
                    int p23 = A*A - A*B + 6*B*B;
                    if (p23 > 2396) continue;
                    int Ap = (e[0]-o[0]) - (e[2]-o[2]), Bp = (e[1]-o[1]) - (e[2]-o[2]);
                    int p46 = Ap*Ap - Ap*Bp + 6*Bp*Bp;
                    if (p46 > 2396) continue;
                    res[{c2, p23, p46}].push_back({e[0], e[1], e[2], o[0], o[1], o[2]});
                }
            }
            return res;
        };

        for (int k = 0; k < 4; ++k) k_maps[k] = build_keys(u_gen[k], k == 0 ? 2 : 0);

        map<PSDKey, vector<pair<PSDKey, PSDKey>>> right_map;
        for (const auto& [a, _a] : k_maps[2])
            for (const auto& [b, _b] : k_maps[3]) {
                PSDKey s = {a.c2 + b.c2, a.p23 + b.p23, a.p46 + b.p46};
                if (s.c2 <= 2396 && s.p23 <= 2396 && s.p46 <= 2396)
                    right_map[s].push_back({a, b});
            }

        for (const auto& [a, _a] : k_maps[0]) {
            for (const auto& [b, _b] : k_maps[1]) {
                PSDKey rem = {2396 - a.c2 - b.c2, 2396 - a.p23 - b.p23, 2396 - a.p46 - b.p46};
                auto it = right_map.find(rem);
                if (it != right_map.end()) {
                    for (const auto& [c, d] : it->second) {
                        mod46_key_quads.push_back({a, b, c, d});
                        if (mod46_key_quads.size() >= 65536) break;
                    }
                }
                if (mod46_key_quads.size() >= 65536) break;
            }
            if (mod46_key_quads.size() >= 65536) break;
        }
    }

    vector<int> compute_paf(const vector<int>& c) const {
        vector<int> paf(M, 0);
        for (int a = 1; a < M; ++a) {
            int va = orb_rep[a], s = 0;
            for (int k = 0; k < 4; ++k) {
                const int* ck = &c[k * M];
                for (int x = 0; x < N; ++x) s += ck[elem_to_orb[x]] * ck[elem_to_orb[(x + va) % N]];
            }
            paf[a] = s;
        }
        return paf;
    }

    int64_t compute_E_full(const vector<int>& paf) const {
        int64_t E = 0;
        for (int a = 1; a < M; ++a) {
            int64_t diff = paf[a] + 4;
            E += (int64_t)orb_size[a] * diff * diff;
        }
        return E;
    }

    inline int64_t flip_base_inplace(vector<int>& c, vector<int>& paf, int k, int i, int* dp) const {
        memset(dp, 0, sizeof(int) * M);
        int idx = k * M + i;
        int neg2v = -2 * c[idx];
        const int* ck = &c[k * M];
        for (const auto& e : fwd_flat[i]) dp[e.a] += e.cnt * ck[e.j];
        for (const auto& e : bwd_flat[i]) dp[e.a] += e.cnt * ck[e.j];
        int64_t dE = 0;
        for (int a = 1; a < M; ++a) {
            int d = dp[a] * neg2v;
            if (d != 0) {
                int64_t diff = paf[a] + 4;
                dE += (int64_t)orb_size[a] * (int64_t)d * (2 * diff + d);
                paf[a] += d;
            }
        }
        c[idx] = -c[idx];
        return dE;
    }

    inline int64_t flip_var_inplace(vector<int>& c, vector<int>& paf, int vid, int* dp) const {
        const auto& dv = vars[vid];
        int64_t dE = 0;
        for (int oid : dv.base_orbs) dE += flip_base_inplace(c, paf, dv.k, oid, dp);
        return dE;
    }

    int64_t verify_full_group(const vector<int>& c) const {
        vector<int> f(4 * N);
        for (int k = 0; k < 4; ++k)
            for (int x = 0; x < N; ++x)
                f[k * N + x] = c[k * M + elem_to_orb[x]];
        int64_t full_E = 0;
        for (int d = 1; d < N; ++d) {
            int s = 0;
            for (int k = 0; k < 4; ++k) {
                const int* fk = &f[k * N];
                for (int x = 0; x < N; ++x) s += fk[x] * fk[(x + d) % N];
            }
            int64_t diff = s + 4;
            full_E += diff * diff;
        }
        return full_E;
    }
};

static inline int64_t mod46_penalty(const int g[4][6]) {
    int64_t pen = 0, sum_c2 = 0, sum_p23 = 0, sum_p46 = 0;
    for (int k = 0; k < 4; ++k) {
        int E_val = g[k][0] + 11 * (g[k][1] + g[k][2]);
        int O_val = g[k][3] + 11 * (g[k][4] + g[k][5]);
        int64_t ds = (E_val + O_val) - ((k == 0) ? 2 : 0);
        pen += 2000LL * ds * ds;
        sum_c2 += (int64_t)(E_val - O_val) * (E_val - O_val);
        int A = (g[k][0]+g[k][3]) - (g[k][2]+g[k][5]);
        int B = (g[k][1]+g[k][4]) - (g[k][2]+g[k][5]);
        int Ap = (g[k][0]-g[k][3]) - (g[k][2]-g[k][5]);
        int Bp = (g[k][1]-g[k][4]) - (g[k][2]-g[k][5]);
        sum_p23 += (int64_t)A*A - (int64_t)A*B + 6LL*B*B;
        sum_p46 += (int64_t)Ap*Ap - (int64_t)Ap*Bp + 6LL*Bp*Bp;
    }
    int64_t d_c2 = sum_c2 - 2396, d_23 = sum_p23 - 2396, d_46 = sum_p46 - 2396;
    pen += (d_c2 * d_c2 + d_23 * d_23 + d_46 * d_46) / 4;
    return pen;
}

void solve_locked(int u0, int u1, int u2, int u3, int max_ms, int num_threads, uint64_t base_seed) {
    MixedZ598Problem P(u0, u1, u2, u3);
    int M = P.M, nV = (int)P.vars.size();
    if (P.mod46_key_quads.empty()) {
        cout << "LOCKED Z_598 us=(" << u0 << "," << u1 << "," << u2 << "," << u3 << ") | 0 mod-46 quads -> REFUTED!" << endl;
        return;
    }

    atomic<bool> solved(false);
    mutex mtx;
    int64_t global_best_E = 1e18, global_best_locked_E = 1e18;
    vector<int> global_best_c(4 * M);
    atomic<int64_t> total_steps(0);
    atomic<int> total_restarts(0);

    auto t_start = chrono::steady_clock::now();

    auto worker = [&](int tid) {
        mt19937_64 rng(base_seed + (uint64_t)tid * 0x9e3779b97f4a7c15ULL);
        vector<int> c(4 * M), v_sgn(nV), dp(M);
        vector<int> tabu(nV, 0);

        while (!solved.load(memory_order_relaxed)) {
            auto now = chrono::steady_clock::now();
            if (chrono::duration_cast<chrono::milliseconds>(now - t_start).count() >= max_ms) break;
            total_restarts.fetch_add(1, memory_order_relaxed);

            const auto& kq = P.mod46_key_quads[rng() % P.mod46_key_quads.size()];
            int g[4][6];
            for (int k = 0; k < 4; ++k) {
                const auto& tlist = P.k_maps[k].at(kq[k]);
                const auto& tup = tlist[rng() % tlist.size()];
                for (int f = 0; f < 6; ++f) {
                    int target_g = tup[f];
                    const auto& fvs = P.fiber_vars[k][f];
                    int w1_vid = -1, bulk_w = 1;
                    vector<int> bulk;
                    for (int vid : fvs) {
                        if (P.vars[vid].fiber_w == 1 && fvs.size() < 13) w1_vid = vid;
                        else { bulk.push_back(vid); bulk_w = P.vars[vid].fiber_w; }
                    }
                    int s_w1 = 0;
                    if (w1_vid != -1) {
                        for (int cand : {1, -1}) {
                            int rem = target_g - cand;
                            if (rem % bulk_w == 0) {
                                int q = rem / bulk_w;
                                if (((int)bulk.size() + q) % 2 == 0 && abs(q) <= (int)bulk.size()) { s_w1 = cand; break; }
                            }
                        }
                        v_sgn[w1_vid] = s_w1;
                    }
                    int n_plus = ((int)bulk.size() + (target_g - s_w1) / bulk_w) / 2;
                    shuffle(bulk.begin(), bulk.end(), rng);
                    for (int i = 0; i < (int)bulk.size(); ++i) v_sgn[bulk[i]] = (i < n_plus) ? 1 : -1;
                    g[k][f] = target_g;
                }
            }
            for (int vid = 0; vid < nV; ++vid)
                for (int oid : P.vars[vid].base_orbs) c[P.vars[vid].k * M + oid] = v_sgn[vid];

            vector<int> paf = P.compute_paf(c);
            int64_t E_full = P.compute_E_full(paf);
            int64_t pen = mod46_penalty(g);
            int64_t E_obj = E_full + pen;

            int64_t run_best_E = E_full, run_best_obj = E_obj;
            vector<int> run_best_c = c, run_best_vsgn = v_sgn;
            int run_best_g[4][6]; memcpy(run_best_g, g, sizeof(g));

            int step = 0;
            for (int kick = 0; kick < 16; ++kick) {
                if (E_full == 0 || solved.load(memory_order_relaxed)) break;
                auto ct = chrono::steady_clock::now();
                if (chrono::duration_cast<chrono::milliseconds>(ct - t_start).count() >= max_ms) break;

                if (kick > 0) {
                    c = run_best_c; v_sgn = run_best_vsgn; memcpy(g, run_best_g, sizeof(g));
                    paf = P.compute_paf(c); E_full = P.compute_E_full(paf);
                    pen = mod46_penalty(g); E_obj = E_full + pen;
                    int k_swaps = 2 + (rng() % 5);
                    for (int sw = 0; sw < k_swaps; ++sw) {
                        int k = rng() & 3, f = rng() % 6;
                        vector<int> pos_v, neg_v;
                        int bw = (P.u_gen[k] == 11) ? 1 : (P.u_gen[k] == 22 ? 2 : (P.u_gen[k] == 33 ? 3 : 4));
                        for (int vid : P.fiber_vars[k][f]) {
                            if (P.vars[vid].fiber_w != bw) continue;
                            if (v_sgn[vid] > 0) pos_v.push_back(vid); else neg_v.push_back(vid);
                        }
                        if (!pos_v.empty() && !neg_v.empty()) {
                            int v1 = pos_v[rng() % pos_v.size()], v2 = neg_v[rng() % neg_v.size()];
                            E_full += P.flip_var_inplace(c, paf, v1, dp.data());
                            E_full += P.flip_var_inplace(c, paf, v2, dp.data());
                            v_sgn[v1] = -v_sgn[v1]; v_sgn[v2] = -v_sgn[v2];
                            E_obj = E_full + pen;
                        }
                    }
                }

                bool swap_mode = ((kick & 1) == 0);
                fill(tabu.begin(), tabu.end(), 0);
                int no_imp = 0;

                if (swap_mode) {
                    while (no_imp < 200 && !solved.load(memory_order_relaxed)) {
                        step++;
                        if ((step & 63) == 0) {
                            auto tn = chrono::steady_clock::now();
                            if (chrono::duration_cast<chrono::milliseconds>(tn - t_start).count() >= max_ms) break;
                        }
                        total_steps.fetch_add(1, memory_order_relaxed);
                        int best_v1 = -1, best_v2 = -1, ties = 0;
                        int64_t best_dE = 1e18;
                        for (int k = 0; k < 4; ++k) {
                            int bw = (P.u_gen[k] == 11) ? 1 : (P.u_gen[k] == 22 ? 2 : (P.u_gen[k] == 33 ? 3 : 4));
                            for (int f = 0; f < 6; ++f) {
                                int pos_arr[13], neg_arr[13], np = 0, nn = 0;
                                for (int vid : P.fiber_vars[k][f]) {
                                    if (P.vars[vid].fiber_w != bw) continue;
                                    if (v_sgn[vid] > 0) pos_arr[np++] = vid; else neg_arr[nn++] = vid;
                                }
                                for (int pi = 0; pi < np; ++pi) {
                                    int v1 = pos_arr[pi];
                                    int64_t d1 = P.flip_var_inplace(c, paf, v1, dp.data());
                                    for (int ni = 0; ni < nn; ++ni) {
                                        int v2 = neg_arr[ni];
                                        int64_t d2 = P.flip_var_inplace(c, paf, v2, dp.data());
                                        P.flip_var_inplace(c, paf, v2, dp.data());
                                        int64_t dE = d1 + d2;
                                        if ((tabu[v1] > step || tabu[v2] > step) && E_full + dE >= run_best_E) continue;
                                        if (dE < best_dE) { best_dE = dE; best_v1 = v1; best_v2 = v2; ties = 1; }
                                        else if (dE == best_dE) { ties++; if (rng() % ties == 0) { best_v1 = v1; best_v2 = v2; } }
                                    }
                                    P.flip_var_inplace(c, paf, v1, dp.data());
                                }
                            }
                        }
                        if (best_v1 == -1) break;
                        E_full += P.flip_var_inplace(c, paf, best_v1, dp.data());
                        E_full += P.flip_var_inplace(c, paf, best_v2, dp.data());
                        v_sgn[best_v1] = -v_sgn[best_v1]; v_sgn[best_v2] = -v_sgn[best_v2];
                        E_obj = E_full + pen;
                        tabu[best_v1] = step + 5 + (rng() % 9); tabu[best_v2] = step + 5 + (rng() % 9);
                        if (E_obj < run_best_obj) {
                            run_best_obj = E_obj; run_best_E = E_full;
                            run_best_c = c; run_best_vsgn = v_sgn; memcpy(run_best_g, g, sizeof(g));
                            no_imp = 0;
                            if (E_full == 0) { solved.store(true); break; }
                        } else no_imp++;
                    }
                } else {
                    while (no_imp < 250 && !solved.load(memory_order_relaxed)) {
                        step++;
                        if ((step & 63) == 0) {
                            auto tn = chrono::steady_clock::now();
                            if (chrono::duration_cast<chrono::milliseconds>(tn - t_start).count() >= max_ms) break;
                        }
                        total_steps.fetch_add(1, memory_order_relaxed);
                        int best_vid = -1, ties = 0;
                        int64_t best_dObj = 1e18;
                        for (int vid = 0; vid < nV; ++vid) {
                            int64_t dFull = P.flip_var_inplace(c, paf, vid, dp.data());
                            P.flip_var_inplace(c, paf, vid, dp.data());
                            int k = P.vars[vid].k, f = P.vars[vid].fiber;
                            int dg = -2 * v_sgn[vid] * P.vars[vid].fiber_w;
                            g[k][f] += dg;
                            int64_t new_pen = mod46_penalty(g);
                            g[k][f] -= dg;
                            int64_t dObj = dFull + (new_pen - pen);
                            if (tabu[vid] > step && E_obj + dObj >= run_best_obj) continue;
                            if (dObj < best_dObj) { best_dObj = dObj; best_vid = vid; ties = 1; }
                            else if (dObj == best_dObj) { ties++; if (rng() % ties == 0) best_vid = vid; }
                        }
                        if (best_vid == -1) break;
                        E_full += P.flip_var_inplace(c, paf, best_vid, dp.data());
                        int k = P.vars[best_vid].k, f = P.vars[best_vid].fiber;
                        g[k][f] += -2 * v_sgn[best_vid] * P.vars[best_vid].fiber_w;
                        v_sgn[best_vid] = -v_sgn[best_vid];
                        pen = mod46_penalty(g);
                        E_obj = E_full + pen;
                        tabu[best_vid] = step + 6 + (rng() % 11);
                        if (E_obj < run_best_obj) {
                            run_best_obj = E_obj; run_best_E = E_full;
                            run_best_c = c; run_best_vsgn = v_sgn; memcpy(run_best_g, g, sizeof(g));
                            no_imp = 0;
                            if (E_full == 0) { solved.store(true); break; }
                        } else no_imp++;
                    }
                }
            }

            {
                lock_guard<mutex> lk(mtx);
                if (run_best_obj < global_best_locked_E) {
                    global_best_locked_E = run_best_obj;
                    global_best_E = run_best_E;
                    global_best_c = run_best_c;
                }
            }
        }
    };

    vector<thread> threads;
    for (int t = 0; t < num_threads; ++t) threads.emplace_back(worker, t);
    for (auto& th : threads) th.join();

    auto t_end = chrono::steady_clock::now();
    auto ms = chrono::duration_cast<chrono::milliseconds>(t_end - t_start).count();

    auto check_paf = P.compute_paf(global_best_c);
    int64_t check_full_E = P.compute_E_full(check_paf);
    int64_t check_orb_E = 0;
    for (int a = 1; a < M; ++a) { int64_t d = check_paf[a] + 4; check_orb_E += d * d; }
    int row_sums[4] = {0,0,0,0};
    for (int k = 0; k < 4; ++k)
        for (int i = 0; i < M; ++i)
            row_sums[k] += P.orb_size[i] * global_best_c[k * M + i];

    cout << "LOCKED Z_598 us=(" << u0 << "," << u1 << "," << u2 << "," << u3 << ") (bits=" << nV
         << ", quads=" << P.mod46_key_quads.size() << ", th=" << num_threads
         << ") | best_E_full=" << check_full_E << " (orb_E=" << check_orb_E
         << ") | row_sums=(" << row_sums[0] << "," << row_sums[1] << "," << row_sums[2] << "," << row_sums[3]
         << ") | restarts=" << total_restarts.load() << " | steps=" << total_steps.load()
         << " | time=" << ms << "ms";
    if (check_full_E == 0) {
        int64_t vE = P.verify_full_group(global_best_c);
        cout << " | FULL_598_VERIFIED_E=" << vE << " [H(2396) EXACT SOLUTION!!]";
    } else {
        cout << " [BLOCKED]";
    }
    cout << endl;
    if (check_full_E == 0) {
        for (int k = 0; k < 4; ++k) {
            cout << "    gen" << k << ": ";
            for (int i = 0; i < M; ++i) cout << (global_best_c[k * M + i] > 0 ? '+' : '-');
            cout << endl;
        }
    }
}

int main(int argc, char** argv) {
    if (argc == 8) {
        int u0 = atoi(argv[1]), u1 = atoi(argv[2]), u2 = atoi(argv[3]), u3 = atoi(argv[4]);
        int ms = atoi(argv[5]), nth = atoi(argv[6]);
        uint64_t seed = strtoull(argv[7], nullptr, 10);
        solve_locked(u0, u1, u2, u3, ms, nth, seed);
        return 0;
    }
    cerr << "Usage: wave16_h2396_locked u0 u1 u2 u3 max_ms threads seed" << endl;
    return 1;
}
