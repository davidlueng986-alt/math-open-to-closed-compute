#include <cstring>
#include <iostream>
#include <vector>
#include <cstdint>
#include <random>
#include <algorithm>
#include <chrono>
#include <cassert>
#include <thread>
#include <atomic>
#include <mutex>
#include <numeric>

using namespace std;

// WAVE 10 TRACK 3: Exact Zero-Float C++17 Mixed-Multiplier & Odd Half-Line Solver
// Supports arbitrary mixed multiplier tuples (u0, u1, u2, u3) dividing (r^2 - 1)
// with u_base = gcd(u0, u1, u2, u3), over G = F_{r^2} x Z_4 or F_{r^2} x Z_2^2.
// ZERO FLOATS ANYWHERE! Exact full-group PAF verification on every E=0 hit.

struct Fq2 {
    int r, m;
    int add(int x, int y) const {
        return (((x / r) + (y / r)) % r) * r + (((x % r) + (y % r)) % r);
    }
    int mul(int x, int y) const {
        int a1 = x / r, b1 = x % r, a2 = y / r, b2 = y % r;
        int a = (a1 * a2 - b1 * b2) % r;
        if (a < 0) a += r;
        int b = (a1 * b2 + b1 * a2) % r;
        return a * r + b;
    }
    int pow_elem(int x, int e) const {
        int res = r, base = x;
        while (e > 0) {
            if (e & 1) res = mul(res, base);
            base = mul(base, base);
            e >>= 1;
        }
        return res;
    }
    int find_primitive() const {
        int ord = m - 1, tmp = ord;
        vector<int> pf;
        for (int p = 2; p * p <= tmp; ++p) {
            if (tmp % p == 0) {
                pf.push_back(p);
                while (tmp % p == 0) tmp /= p;
            }
        }
        if (tmp > 1) pf.push_back(tmp);
        for (int x = 1; x < m; ++x) {
            bool ok = true;
            for (int p : pf) if (pow_elem(x, ord / p) == r) { ok = false; break; }
            if (ok) return x;
        }
        assert(false);
        return -1;
    }
};

struct FlatEdge { int a, j, cnt; };

struct DecisionVar {
    int k;
    int t;
    vector<int> base_orbs;
};

struct MixedOrbitProblem {
    int r;
    int u_gen[4];
    int u_base;
    bool use_z22;
    Fq2 F;
    int M, S;
    vector<int> elem_to_orb, orb_rep, orb_size;
    vector<vector<FlatEdge>> fwd_flat, bwd_flat;
    vector<int> shift_target, shift_weight;
    int add_t[4][4], sub_t[4][4];
    vector<DecisionVar> vars;

    MixedOrbitProblem(int r_, int u0, int u1, int u2, int u3, bool use_z22_)
        : r(r_), use_z22(use_z22_), F{r_, r_*r_} {
        u_gen[0] = u0; u_gen[1] = u1; u_gen[2] = u2; u_gen[3] = u3;
        u_base = std::gcd(std::gcd(u0, u1), std::gcd(u2, u3));
        for (int a = 0; a < 4; ++a)
            for (int b = 0; b < 4; ++b) {
                add_t[a][b] = use_z22 ? (a ^ b) : ((a + b) % 4);
                sub_t[a][b] = use_z22 ? (a ^ b) : ((a - b + 4) % 4);
            }
        int m = F.m;
        int g = F.find_primitive();

        assert((m - 1) % u_base == 0);
        int gen_base = F.pow_elem(g, (m - 1) / u_base);
        vector<int> U_base;
        int cur = r;
        for (int k = 0; k < u_base; ++k) { U_base.push_back(cur); cur = F.mul(cur, gen_base); }

        elem_to_orb.assign(m, -1);
        elem_to_orb[0] = 0; orb_rep.push_back(0); orb_size.push_back(1);
        for (int x = 1; x < m; ++x) {
            if (elem_to_orb[x] == -1) {
                int oid = orb_rep.size();
                orb_rep.push_back(x);
                int cnt = 0;
                for (int mult : U_base) {
                    int y = F.mul(x, mult);
                    if (elem_to_orb[y] == -1) { elem_to_orb[y] = oid; cnt++; }
                }
                assert(cnt == u_base);
                orb_size.push_back(cnt);
            }
        }
        M = orb_rep.size();
        S = M * 4;

        vector<int> N(M * M * M, 0);
        for (int a = 0; a < M; ++a) {
            int va = orb_rep[a];
            for (int x = 0; x < m; ++x) {
                int i = elem_to_orb[x];
                int j = elem_to_orb[F.add(x, va)];
                N[(a * M + i) * M + j]++;
            }
        }
        fwd_flat.resize(M); bwd_flat.resize(M);
        for (int i = 0; i < M; ++i)
            for (int a = 0; a < M; ++a)
                for (int j = 0; j < M; ++j) {
                    int cf = N[(a * M + i) * M + j];
                    if (cf > 0) fwd_flat[i].push_back({a, j, cf});
                    int cb = N[(a * M + j) * M + i];
                    if (cb > 0) bwd_flat[i].push_back({a, j, cb});
                }

        shift_target.assign(S, 0);
        shift_weight.assign(S, 0);
        for (int a = 0; a < M; ++a)
            for (int dt = 0; dt < 4; ++dt) {
                shift_target[a * 4 + dt] = (a == 0 && dt == 0) ? (16 * r * r) : ((dt == 0) ? -12 : 4);
                shift_weight[a * 4 + dt] = orb_size[a];
            }

        for (int k = 0; k < 4; ++k) {
            int uk = u_gen[k];
            assert((m - 1) % uk == 0 && uk % u_base == 0);
            int gen_k = F.pow_elem(g, (m - 1) / uk);
            vector<int> Uk;
            int ck = r;
            for (int j = 0; j < uk; ++j) { Uk.push_back(ck); ck = F.mul(ck, gen_k); }

            for (int t = 0; t < 4; ++t) vars.push_back({k, t, {0}});

            vector<bool> vis(M, false);
            vis[0] = true;
            for (int oid = 1; oid < M; ++oid) {
                if (!vis[oid]) {
                    vector<int> group;
                    int rep_x = orb_rep[oid];
                    for (int mult : Uk) {
                        int y_oid = elem_to_orb[F.mul(rep_x, mult)];
                        if (!vis[y_oid]) {
                            vis[y_oid] = true;
                            group.push_back(y_oid);
                        }
                    }
                    assert((int)group.size() == uk / u_base);
                    for (int t = 0; t < 4; ++t) vars.push_back({k, t, group});
                }
            }
        }
    }

    vector<int> compute_paf(const vector<int>& c) const {
        vector<int> paf(S, 0);
        for (int k = 0; k < 4; ++k) {
            const int* ck = &c[k * S];
            for (int i = 0; i < M; ++i) {
                for (const auto& e : fwd_flat[i]) {
                    int a4 = e.a * 4, i4 = i * 4, j4 = e.j * 4;
                    for (int dt = 0; dt < 4; ++dt) {
                        if (e.a == 0 && dt == 0) continue;
                        int s = 0;
                        for (int t = 0; t < 4; ++t) s += ck[i4 + t] * ck[j4 + add_t[t][dt]];
                        paf[a4 + dt] += e.cnt * s;
                    }
                }
            }
        }
        return paf;
    }

    int64_t compute_E_full(const vector<int>& paf) const {
        int64_t E = 0;
        for (int s = 1; s < S; ++s) {
            int64_t diff = paf[s] - shift_target[s];
            E += (int64_t)shift_weight[s] * diff * diff;
        }
        return E;
    }

    inline int64_t flip_base_inplace(vector<int>& c, vector<int>& paf, int k, int i, int t, int* dp) const {
        memset(dp, 0, sizeof(int) * S);
        int idx = k * S + i * 4 + t;
        int neg2v = -2 * c[idx];
        const int* ck = &c[k * S];
        const int tp1 = add_t[t][1], tp2 = add_t[t][2], tp3 = add_t[t][3];
        const int tm1 = sub_t[t][1], tm2 = sub_t[t][2], tm3 = sub_t[t][3];

        for (const auto& e : fwd_flat[i]) {
            int a4 = e.a * 4, j4 = e.j * 4, w = e.cnt;
            if (e.a != 0 && e.j != i) dp[a4] += w * ck[j4 + t];
            dp[a4 + 1] += w * ck[j4 + tp1];
            dp[a4 + 2] += w * ck[j4 + tp2];
            dp[a4 + 3] += w * ck[j4 + tp3];
        }
        for (const auto& e : bwd_flat[i]) {
            int a4 = e.a * 4, j4 = e.j * 4, w = e.cnt;
            if (e.a != 0 && e.j != i) dp[a4] += w * ck[j4 + t];
            dp[a4 + 1] += w * ck[j4 + tm1];
            dp[a4 + 2] += w * ck[j4 + tm2];
            dp[a4 + 3] += w * ck[j4 + tm3];
        }

        int64_t dE = 0;
        for (int s = 1; s < S; ++s) {
            int d = dp[s] * neg2v;
            if (d != 0) {
                int64_t diff = paf[s] - shift_target[s];
                dE += (int64_t)shift_weight[s] * (int64_t)d * (2 * diff + d);
                paf[s] += d;
            }
        }
        c[idx] = -c[idx];
        return dE;
    }

    inline int64_t flip_var_inplace(vector<int>& c, vector<int>& paf, int vid, int* dp) const {
        const auto& dv = vars[vid];
        int64_t total_dE = 0;
        for (int oid : dv.base_orbs) {
            total_dE += flip_base_inplace(c, paf, dv.k, oid, dv.t, dp);
        }
        return total_dE;
    }

    inline int64_t eval_var_dE(vector<int>& c, vector<int>& paf, int vid, int* dp) const {
        const auto& dv = vars[vid];
        if (dv.base_orbs.size() == 1) {
            memset(dp, 0, sizeof(int) * S);
            int k = dv.k, i = dv.base_orbs[0], t = dv.t;
            int idx = k * S + i * 4 + t;
            int neg2v = -2 * c[idx];
            const int* ck = &c[k * S];
            const int tp1 = add_t[t][1], tp2 = add_t[t][2], tp3 = add_t[t][3];
            const int tm1 = sub_t[t][1], tm2 = sub_t[t][2], tm3 = sub_t[t][3];
            for (const auto& e : fwd_flat[i]) {
                int a4 = e.a * 4, j4 = e.j * 4, w = e.cnt;
                if (e.a != 0 && e.j != i) dp[a4] += w * ck[j4 + t];
                dp[a4 + 1] += w * ck[j4 + tp1];
                dp[a4 + 2] += w * ck[j4 + tp2];
                dp[a4 + 3] += w * ck[j4 + tp3];
            }
            for (const auto& e : bwd_flat[i]) {
                int a4 = e.a * 4, j4 = e.j * 4, w = e.cnt;
                if (e.a != 0 && e.j != i) dp[a4] += w * ck[j4 + t];
                dp[a4 + 1] += w * ck[j4 + tm1];
                dp[a4 + 2] += w * ck[j4 + tm2];
                dp[a4 + 3] += w * ck[j4 + tm3];
            }
            int64_t dE = 0;
            for (int s = 1; s < S; ++s) {
                int d = dp[s] * neg2v;
                if (d != 0) {
                    int64_t diff = paf[s] - shift_target[s];
                    dE += (int64_t)shift_weight[s] * (int64_t)d * (2 * diff + d);
                }
            }
            return dE;
        }
        int64_t dE = flip_var_inplace(c, paf, vid, dp);
        flip_var_inplace(c, paf, vid, dp);
        return dE;
    }

    int64_t verify_full_group(const vector<int>& c) const {
        int m = F.m, n = 4 * m;
        vector<int> f(4 * n);
        for (int k = 0; k < 4; ++k)
            for (int x = 0; x < m; ++x)
                for (int t = 0; t < 4; ++t)
                    f[k * n + x * 4 + t] = c[k * S + elem_to_orb[x] * 4 + t];
        int64_t full_E = 0;
        for (int dx = 0; dx < m; ++dx)
            for (int dt = 0; dt < 4; ++dt) {
                if (dx == 0 && dt == 0) continue;
                int s = 0;
                for (int k = 0; k < 4; ++k) {
                    const int* fk = &f[k * n];
                    for (int x = 0; x < m; ++x) {
                        int nx = F.add(x, dx);
                        for (int t = 0; t < 4; ++t)
                            s += fk[x * 4 + t] * fk[nx * 4 + add_t[t][dt]];
                    }
                }
                int64_t diff = s - ((dt == 0) ? -12 : 4);
                full_E += diff * diff;
            }
        return full_E;
    }
};

void solve_mixed_ils(int r, int u0, int u1, int u2, int u3, bool use_z22, int max_ms, int num_threads, uint64_t base_seed) {
    MixedOrbitProblem P(r, u0, u1, u2, u3, use_z22);
    int S = P.S;
    int nV = (int)P.vars.size();

    atomic<bool> solved(false);
    mutex mtx;
    int64_t global_best_E = 1e18;
    vector<int> global_best_c(4 * S);
    atomic<int64_t> total_steps(0);
    atomic<int> total_restarts(0);

    auto t_start = chrono::steady_clock::now();

    auto worker = [&](int tid) {
        mt19937_64 rng(base_seed + (uint64_t)tid * 0x9e3779b97f4a7c15ULL);
        vector<int> c(4 * S), dp(S);
        vector<int> tabu(nV, 0);

        while (!solved.load(memory_order_relaxed)) {
            auto now = chrono::steady_clock::now();
            if (chrono::duration_cast<chrono::milliseconds>(now - t_start).count() >= max_ms) break;
            total_restarts.fetch_add(1, memory_order_relaxed);

            for (int vid = 0; vid < nV; ++vid) {
                int sgn = (rng() & 1) ? 1 : -1;
                const auto& dv = P.vars[vid];
                for (int oid : dv.base_orbs) c[dv.k * S + oid * 4 + dv.t] = sgn;
            }

            vector<int> paf = P.compute_paf(c);
            int64_t E = P.compute_E_full(paf);
            int64_t run_best_E = E;
            vector<int> run_best_c = c;

            int step = 0;
            for (int kick = 0; kick < 20; ++kick) {
                if (E == 0 || solved.load(memory_order_relaxed)) break;
                auto ct = chrono::steady_clock::now();
                if (chrono::duration_cast<chrono::milliseconds>(ct - t_start).count() >= max_ms) break;

                if (kick > 0) {
                    c = run_best_c;
                    paf = P.compute_paf(c);
                    E = run_best_E;
                    int k_flips = 3 + (rng() % 8);
                    for (int f = 0; f < k_flips; ++f) {
                        int vid = rng() % nV;
                        E += P.flip_var_inplace(c, paf, vid, dp.data());
                    }
                }

                fill(tabu.begin(), tabu.end(), 0);
                int no_imp = 0;
                while (no_imp < 400 && !solved.load(memory_order_relaxed)) {
                    step++;
                    if ((step & 63) == 0) {
                        auto tnow = chrono::steady_clock::now();
                        if (chrono::duration_cast<chrono::milliseconds>(tnow - t_start).count() >= max_ms) break;
                    }
                    total_steps.fetch_add(1, memory_order_relaxed);

                    int best_vid = -1;
                    int64_t best_dE = 1e18;
                    int ties = 0;
                    for (int vid = 0; vid < nV; ++vid) {
                        int64_t dE = P.eval_var_dE(c, paf, vid, dp.data());
                        bool is_tabu = (tabu[vid] > step);
                        if (is_tabu && E + dE >= run_best_E) continue;
                        if (dE < best_dE) {
                            best_dE = dE; best_vid = vid; ties = 1;
                        } else if (dE == best_dE) {
                            ties++;
                            if (rng() % ties == 0) best_vid = vid;
                        }
                    }
                    if (best_vid == -1) break;
                    E += P.flip_var_inplace(c, paf, best_vid, dp.data());
                    tabu[best_vid] = step + 6 + (rng() % 13);

                    if (E < run_best_E) {
                        run_best_E = E;
                        run_best_c = c;
                        no_imp = 0;
                        if (E == 0) { solved.store(true); break; }
                    } else {
                        no_imp++;
                    }
                }
            }

            {
                lock_guard<mutex> lk(mtx);
                if (run_best_E < global_best_E) {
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
    for (int s = 1; s < S; ++s) {
        int64_t diff = check_paf[s] - P.shift_target[s];
        check_orb_E += diff * diff;
    }

    cout << "MIXED-ILS r=" << r << " us=(" << u0 << "," << u1 << "," << u2 << "," << u3 << ")"
         << " (" << (use_z22 ? "Z_2^2" : "Z_4  ") << ", bits=" << nV << ", threads=" << num_threads
         << ") | best_E_full=" << check_full_E << " (orb_E=" << check_orb_E << ")"
         << " | restarts=" << total_restarts.load() << " | steps=" << total_steps.load()
         << " | time=" << ms << "ms";
    if (check_full_E == 0) {
        int64_t verified_E = P.verify_full_group(global_best_c);
        cout << " | FULL_GROUP_VERIFIED_E=" << verified_E << " [EXACT SOLUTION!]";
    } else {
        cout << " [BLOCKED]";
    }
    cout << endl;
    if (check_full_E == 0) {
        for (int k = 0; k < 4; ++k) {
            cout << "    f_" << k << " A_t = [";
            int tot = 0;
            for (int t = 0; t < 4; ++t) {
                int s = 0;
                for (int i = 0; i < P.M; ++i) s += P.orb_size[i] * global_best_c[k * S + i * 4 + t];
                tot += s;
                cout << s << (t < 3 ? "," : "");
            }
            cout << "] sum=" << tot << endl;
        }
        cout << "    WITNESS_BASE_ORBITS (4 gens x " << P.M << " base_orbits x 4 cosets):" << endl;
        for (int k = 0; k < 4; ++k) {
            cout << "      gen" << k << ": ";
            for (int i = 0; i < P.M; ++i) {
                for (int t = 0; t < 4; ++t)
                    cout << (global_best_c[k * S + i * 4 + t] > 0 ? '+' : '-');
                if (i + 1 < P.M) cout << ' ';
            }
            cout << endl;
        }
    }
}

int main(int argc, char** argv) {
    if (argc == 9) {
        int r = atoi(argv[1]);
        int u0 = atoi(argv[2]), u1 = atoi(argv[3]), u2 = atoi(argv[4]), u3 = atoi(argv[5]);
        int z22 = atoi(argv[6]);
        int ms = atoi(argv[7]);
        int nth = atoi(argv[8]);
        uint64_t seed = 20261010ULL + r * 100000ULL + u0 * 1000ULL + u1 * 100ULL + u2 * 10ULL + z22;
        solve_mixed_ils(r, u0, u1, u2, u3, z22 != 0, ms, nth, seed);
        return 0;
    }
    cerr << "Usage: wave10_singer_r7 r u0 u1 u2 u3 z22(0/1) max_ms threads" << endl;
    return 1;
}
