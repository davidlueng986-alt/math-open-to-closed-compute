#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

using namespace std;

struct CubicCayley {
    int n = 0;
    vector<array<int, 3>> adj;
};

int compute_girth_from_0(const CubicCayley& G, vector<int>& dist) {
    int n = G.n;
    dist.assign(n, -1);
    vector<int> par(n, -1), q(n);
    int head = 0, tail = 0;
    dist[0] = 0;
    q[tail++] = 0;
    int best = n + 1;
    while (head < tail) {
        int u = q[head++];
        for (int i = 0; i < 3; ++i) {
            int v = G.adj[u][i];
            if (dist[v] == -1) {
                dist[v] = dist[u] + 1;
                par[v] = u;
                q[tail++] = v;
            } else if (par[u] != v) {
                best = min(best, dist[u] + dist[v] + 1);
            }
        }
    }
    return (best > n) ? 0 : best;
}

bool verify_simple_cycle(const CubicCayley& G, const vector<int>& cyc, int L) {
    if ((int)cyc.size() != L) return false;
    vector<int> sorted_c = cyc;
    sort(sorted_c.begin(), sorted_c.end());
    for (int i = 0; i < L; ++i) {
        if (sorted_c[i] < 0 || sorted_c[i] >= G.n) return false;
        if (i > 0 && sorted_c[i] == sorted_c[i - 1]) return false;
    }
    for (int i = 0; i < L; ++i) {
        int u = cyc[i], v = cyc[(i + 1) % L];
        bool ok = false;
        for (int j = 0; j < 3; ++j)
            if (G.adj[u][j] == v) { ok = true; break; }
        if (!ok) return false;
    }
    return true;
}

bool find_cycle_from_0(const CubicCayley& G, const vector<int>& dist0, int L,
                       vector<int>& out_cyc, int64_t node_limit = 2000000) {
    if (L > G.n) return false;
    vector<uint8_t> vis(G.n, 0);
    vector<int> path;
    path.reserve(L);
    path.push_back(0);
    vis[0] = 1;
    int64_t nodes = 0;
    bool found = false;

    auto dfs = [&](auto&& self, int u, int depth) -> void {
        if (found || ++nodes > node_limit) return;
        int rem = L - depth;
        if (dist0[u] > rem) return;
        if (depth == L - 1) {
            for (int i = 0; i < 3; ++i) {
                if (G.adj[u][i] == 0) {
                    out_cyc = path;
                    found = true;
                    return;
                }
            }
            return;
        }
        int nbs[3] = {G.adj[u][0], G.adj[u][1], G.adj[u][2]};
        if (depth * 2 >= L) {
            if (dist0[nbs[0]] > dist0[nbs[1]]) swap(nbs[0], nbs[1]);
            if (dist0[nbs[1]] > dist0[nbs[2]]) swap(nbs[1], nbs[2]);
            if (dist0[nbs[0]] > dist0[nbs[1]]) swap(nbs[0], nbs[1]);
        }
        for (int i = 0; i < 3; ++i) {
            int v = nbs[i];
            if (!vis[v] && dist0[v] <= rem - 1) {
                vis[v] = 1;
                path.push_back(v);
                self(self, v, depth + 1);
                path.pop_back();
                vis[v] = 0;
                if (found) return;
            }
        }
    };

    for (int i = 0; i < 2 && !found; ++i) {
        int v = G.adj[0][i];
        vis[v] = 1;
        path.push_back(v);
        dfs(dfs, v, 1);
        path.pop_back();
        vis[v] = 0;
    }
    return found;
}

bool find_C16_mitm_from_0(const CubicCayley& G, vector<int>& out_cyc) {
    struct P8 { int v[9]; };
    unordered_map<int, vector<P8>> by_end;
    by_end.reserve(512);
    int cur[9];
    cur[0] = 0;
    auto dfs8 = [&](auto&& self, int depth) -> void {
        if (depth == 8) {
            P8 p;
            memcpy(p.v, cur, sizeof(cur));
            by_end[cur[8]].push_back(p);
            return;
        }
        int u = cur[depth];
        for (int i = 0; i < 3; ++i) {
            int nxt = G.adj[u][i];
            bool dup = false;
            for (int k = 0; k <= depth; ++k)
                if (cur[k] == nxt) { dup = true; break; }
            if (!dup) {
                cur[depth + 1] = nxt;
                self(self, depth + 1);
            }
        }
    };
    dfs8(dfs8, 0);

    for (const auto& [endv, vec] : by_end) {
        size_t sz = vec.size();
        if (sz < 2) continue;
        for (size_t i = 0; i < sz; ++i) {
            for (size_t j = i + 1; j < sz; ++j) {
                bool disj = true;
                for (int a = 1; a <= 7 && disj; ++a)
                    for (int b = 1; b <= 7; ++b)
                        if (vec[i].v[a] == vec[j].v[b]) { disj = false; break; }
                if (disj) {
                    out_cyc.clear();
                    out_cyc.reserve(16);
                    for (int a = 0; a <= 8; ++a) out_cyc.push_back(vec[i].v[a]);
                    for (int b = 7; b >= 1; --b) out_cyc.push_back(vec[j].v[b]);
                    return true;
                }
            }
        }
    }
    return false;
}

int resolve_pow2_cycle(const CubicCayley& G, const vector<int>& dist0, int girth, bool& verified) {
    vector<int> cyc;
    if (girth <= 4) {
        if (find_cycle_from_0(G, dist0, 4, cyc, 50000)) {
            verified = verify_simple_cycle(G, cyc, 4);
            return 4;
        }
    }
    if (girth <= 8) {
        if (find_cycle_from_0(G, dist0, 8, cyc, 200000)) {
            verified = verify_simple_cycle(G, cyc, 8);
            return 8;
        }
    }
    if (girth <= 16) {
        if (find_C16_mitm_from_0(G, cyc)) {
            verified = verify_simple_cycle(G, cyc, 16);
            return 16;
        }
    }
    if (find_cycle_from_0(G, dist0, 32, cyc, 3000000)) {
        verified = verify_simple_cycle(G, cyc, 32);
        return 32;
    }
    if (find_cycle_from_0(G, dist0, 64, cyc, 5000000)) {
        verified = verify_simple_cycle(G, cyc, 64);
        return 64;
    }
    verified = false;
    return 0;
}

struct Mat2 { int a, b, c, d; };

static inline int mod_inv(int x, int p) {
    x %= p; if (x < 0) x += p;
    int r = 1, e = p - 2;
    while (e > 0) {
        if (e & 1) r = (r * x) % p;
        x = (x * x) % p;
        e >>= 1;
    }
    return r;
}

static inline Mat2 canon_psl(Mat2 m, int p) {
    m.a %= p; if (m.a < 0) m.a += p;
    m.b %= p; if (m.b < 0) m.b += p;
    m.c %= p; if (m.c < 0) m.c += p;
    m.d %= p; if (m.d < 0) m.d += p;
    int first = m.a ? m.a : (m.b ? m.b : (m.c ? m.c : m.d));
    if (first > p / 2) {
        m.a = (p - m.a) % p;
        m.b = (p - m.b) % p;
        m.c = (p - m.c) % p;
        m.d = (p - m.d) % p;
    }
    return m;
}

static inline Mat2 mul_psl(const Mat2& x, const Mat2& y, int p) {
    return canon_psl({
        (x.a * y.a + x.b * y.c) % p,
        (x.a * y.b + x.b * y.d) % p,
        (x.c * y.a + x.d * y.c) % p,
        (x.c * y.b + x.d * y.d) % p
    }, p);
}

static inline Mat2 inv_psl(const Mat2& x, int p) {
    return canon_psl({x.d, (p - x.b) % p, (p - x.c) % p, x.a}, p);
}

static inline uint32_t pack_psl(const Mat2& m, int p) {
    return (((uint32_t)m.a * p + m.b) * p + m.c) * p + m.d;
}

struct PSLStats {
    int p = 0, n = 0, tested = 0, max_girth = 0;
    int resolved_c4 = 0, resolved_c8 = 0, resolved_c16 = 0, resolved_c32 = 0, resolved_c64 = 0;
    int unresolved = 0, verify_failures = 0;
};

PSLStats run_psl2_siege(int p, int num_samples, uint64_t seed) {
    PSLStats st;
    st.p = p;
    st.n = (p * (p * p - 1)) / 2;

    vector<Mat2> elems;
    elems.reserve(st.n);
    unordered_map<uint32_t, int> id_map;
    id_map.reserve(st.n * 2);

    Mat2 idm = {1, 0, 0, 1};
    elems.push_back(idm);
    id_map[pack_psl(idm, p)] = 0;

    vector<int> invs;
    for (int a = 0; a < p; ++a) {
        for (int b = 0; b < p; ++b) {
            for (int c = 0; c < p; ++c) {
                if (a != 0) {
                    int d = ((1 + b * c) % p) * mod_inv(a, p) % p;
                    Mat2 m = canon_psl({a, b, c, d}, p);
                    uint32_t key = pack_psl(m, p);
                    if (id_map.find(key) == id_map.end()) {
                        int idx = (int)elems.size();
                        id_map[key] = idx;
                        elems.push_back(m);
                        if ((m.a + m.d) % p == 0) invs.push_back(idx);
                    }
                } else {
                    if (b == 0) continue;
                    int c_req = (p - mod_inv(b, p)) % p;
                    if (c != c_req) continue;
                    for (int d = 0; d < p; ++d) {
                        Mat2 m = canon_psl({0, b, c, d}, p);
                        uint32_t key = pack_psl(m, p);
                        if (id_map.find(key) == id_map.end()) {
                            int idx = (int)elems.size();
                            id_map[key] = idx;
                            elems.push_back(m);
                            if ((m.a + m.d) % p == 0) invs.push_back(idx);
                        }
                    }
                }
            }
        }
    }

    int n = (int)elems.size();
    st.n = n;
    int s0 = invs[0];

    #pragma omp parallel for schedule(dynamic)
    for (int t = 0; t < num_samples; ++t) {
        mt19937_64 rng(seed + (uint64_t)p * 1000003ULL + (uint64_t)t * 999983ULL);
        bool type_3inv = (t % 2 == 0);
        Mat2 g1 = elems[s0], g2, g3;

        bool picked = false;
        for (int tries = 0; tries < 50 && !picked; ++tries) {
            if (type_3inv) {
                int i2 = invs[rng() % invs.size()];
                int i3 = invs[rng() % invs.size()];
                if (i2 == s0 || i3 == s0 || i2 == i3) continue;
                g2 = elems[i2]; g3 = elems[i3]; picked = true;
            } else {
                int ig = 1 + (rng() % (n - 1));
                if (ig == s0) continue;
                Mat2 m = elems[ig];
                if ((m.a + m.d) % p == 0) continue;
                g2 = m; g3 = inv_psl(m, p); picked = true;
            }
        }
        if (!picked) continue;

        CubicCayley G;
        G.n = n;
        G.adj.resize(n);
        for (int u = 0; u < n; ++u) {
            G.adj[u][0] = id_map[pack_psl(mul_psl(elems[u], g1, p), p)];
            G.adj[u][1] = id_map[pack_psl(mul_psl(elems[u], g2, p), p)];
            G.adj[u][2] = id_map[pack_psl(mul_psl(elems[u], g3, p), p)];
        }

        vector<int> dist0;
        int gir = compute_girth_from_0(G, dist0);
        int reached = 0;
        for (int u = 0; u < n; ++u) if (dist0[u] >= 0) reached++;
        if (reached != n) continue;

        bool ver = false;
        int L = resolve_pow2_cycle(G, dist0, gir, ver);

        #pragma omp critical
        {
            st.tested++;
            if (gir > st.max_girth) st.max_girth = gir;
            if (L == 4) st.resolved_c4++;
            else if (L == 8) st.resolved_c8++;
            else if (L == 16) st.resolved_c16++;
            else if (L == 32) st.resolved_c32++;
            else if (L == 64) st.resolved_c64++;
            else st.unresolved++;
            if (L > 0 && !ver) st.verify_failures++;
        }
    }
    return st;
}

struct Solv3Stats {
    int p = 0, n = 0, tested = 0, max_girth = 0;
    int resolved_c4 = 0, resolved_c8 = 0, resolved_c16 = 0, resolved_c32 = 0;
    int unresolved = 0, verify_failures = 0;
};

Solv3Stats run_zp2_s3_siege(int p, int num_samples, uint64_t seed) {
    Solv3Stats st;
    st.p = p;
    int n = 6 * p * p;
    st.n = n;

    static const int s3_mul[6][6] = {
        {0,1,2,3,4,5},{1,2,0,4,5,3},{2,0,1,5,3,4},
        {3,5,4,0,2,1},{4,3,5,1,0,2},{5,4,3,2,1,0}
    };
    static const int s3_inv[6] = {0,2,1,3,4,5};

    auto act = [p](int g, int x, int y) -> pair<int, int> {
        int rot = g % 3;
        bool flip = (g >= 3);
        if (flip) swap(x, y);
        for (int k = 0; k < rot; ++k) {
            int nx = (p - y) % p;
            int ny = (x - y + p) % p;
            x = nx; y = ny;
        }
        return {x, y};
    };
    auto enc = [p](int x, int y, int g) { return ((x * p) + y) * 6 + g; };
    auto dec = [p](int id) -> tuple<int, int, int> {
        int g = id % 6; id /= 6;
        int y = id % p; int x = id / p;
        return {x, y, g};
    };
    auto mul = [&](int id1, int id2) {
        auto [x1, y1, g1] = dec(id1);
        auto [x2, y2, g2] = dec(id2);
        auto [ax, ay] = act(g1, x2, y2);
        return enc((x1 + ax) % p, (y1 + ay) % p, s3_mul[g1][g2]);
    };
    auto inv = [&](int id) {
        auto [x, y, g] = dec(id);
        int ig = s3_inv[g];
        auto [ax, ay] = act(ig, (p - x) % p, (p - y) % p);
        return enc(ax, ay, ig);
    };

    vector<int> invs;
    for (int id = 1; id < n; ++id)
        if (mul(id, id) == 0) invs.push_back(id);

    #pragma omp parallel for schedule(dynamic)
    for (int t = 0; t < num_samples; ++t) {
        mt19937_64 rng(seed + (uint64_t)p * 99991ULL + (uint64_t)t * 7919ULL);
        bool type_3inv = (t % 2 == 0);
        int g1 = invs[rng() % invs.size()], g2 = -1, g3 = -1;
        if (type_3inv) {
            g2 = invs[rng() % invs.size()];
            g3 = invs[rng() % invs.size()];
            if (g1 == g2 || g1 == g3 || g2 == g3) continue;
        } else {
            g2 = 1 + (rng() % (n - 1));
            g3 = inv(g2);
            if (g2 == g3 || g2 == g1 || g3 == g1) continue;
        }

        CubicCayley G;
        G.n = n;
        G.adj.resize(n);
        for (int u = 0; u < n; ++u) {
            G.adj[u][0] = mul(u, g1);
            G.adj[u][1] = mul(u, g2);
            G.adj[u][2] = mul(u, g3);
        }
        vector<int> dist0;
        int gir = compute_girth_from_0(G, dist0);
        int reached = 0;
        for (int u = 0; u < n; ++u) if (dist0[u] >= 0) reached++;
        if (reached != n) continue;

        bool ver = false;
        int L = resolve_pow2_cycle(G, dist0, gir, ver);

        #pragma omp critical
        {
            st.tested++;
            if (gir > st.max_girth) st.max_girth = gir;
            if (L == 4) st.resolved_c4++;
            else if (L == 8) st.resolved_c8++;
            else if (L == 16) st.resolved_c16++;
            else if (L == 32) st.resolved_c32++;
            else st.unresolved++;
            if (L > 0 && !ver) st.verify_failures++;
        }
    }
    return st;
}

struct AffStats {
    int p = 0, q = 0, n = 0, tested = 0, max_girth = 0;
    int c4 = 0, c8 = 0, c16 = 0, c32 = 0, unresolved = 0, verify_failures = 0;
};

int mod_pow(int a, int e, int m) {
    int r = 1; a %= m;
    while (e > 0) {
        if (e & 1) r = (int)((1LL * r * a) % m);
        a = (int)((1LL * a * a) % m);
        e >>= 1;
    }
    return r;
}

AffStats run_aff_type1_census(int p, int q) {
    AffStats st;
    st.p = p; st.q = q; st.n = p * q;
    int r = -1;
    for (int cand = 2; cand < p; ++cand) {
        if (mod_pow(cand, q, p) != 1) continue;
        bool prim = true;
        for (int d = 1; d < q; ++d)
            if (q % d == 0 && mod_pow(cand, d, p) == 1) { prim = false; break; }
        if (prim) { r = cand; break; }
    }
    if (r == -1 || (q % 2 != 0)) return st;
    int half = q / 2;
    vector<int> rpow(q);
    rpow[0] = 1;
    for (int i = 1; i < q; ++i) rpow[i] = (rpow[i - 1] * r) % p;

    auto mul = [&](int id1, int id2) {
        int x1 = id1 / q, k1 = id1 % q;
        int x2 = id2 / q, k2 = id2 % q;
        return ((x1 + rpow[k1] * x2) % p) * q + ((k1 + k2) % q);
    };
    auto inv = [&](int id) {
        int x = id / q, k = id % q;
        int ik = (q - k) % q;
        return ((p - (rpow[ik] * x) % p) % p) * q + ik;
    };

    int s0 = half;
    int n = p * q;
    for (int k = 1; k < q; ++k) {
        if (k == half) continue;
        for (int b = 0; b < p; ++b) {
            int g = b * q + k;
            int gi = inv(g);
            if (g >= gi || g == s0 || gi == s0) continue;
            CubicCayley G;
            G.n = n;
            G.adj.resize(n);
            for (int u = 0; u < n; ++u) {
                G.adj[u][0] = mul(u, s0);
                G.adj[u][1] = mul(u, g);
                G.adj[u][2] = mul(u, gi);
            }
            vector<int> dist0;
            int gir = compute_girth_from_0(G, dist0);
            int reached = 0;
            for (int u = 0; u < n; ++u) if (dist0[u] >= 0) reached++;
            if (reached != n) continue;

            bool ver = false;
            int L = resolve_pow2_cycle(G, dist0, gir, ver);
            st.tested++;
            if (gir > st.max_girth) st.max_girth = gir;
            if (L == 4) st.c4++;
            else if (L == 8) st.c8++;
            else if (L == 16) st.c16++;
            else if (L == 32) st.c32++;
            else st.unresolved++;
            if (L > 0 && !ver) st.verify_failures++;
        }
    }
    return st;
}

int main(int argc, char** argv) {
    bool full_mode = (argc > 1 && string(argv[1]) == "--full");
    auto t0 = chrono::steady_clock::now();

    int nthreads = 1;
#ifdef _OPENMP
    nthreads = omp_get_max_threads();
#endif
    cout << "=== Wave 10 Agent #3: ERDOS-64 Non-Solvable PSL_2(p) (p<=59, n<=102,660) & 3-Step Solvable O_2=1 Siege ===\n";
    cout << "Mode: " << (full_mode ? "FULL" : "SMOKE") << " | OpenMP threads: " << nthreads << "\n\n";

    cout << "[Part 1: Non-Solvable PSL_2(p) Cubic Cayley Expanders (pushing past p=43 to p=59, n=102,660)]\n";
    vector<pair<int, int>> psl_jobs = full_mode
        ? vector<pair<int, int>>{{29, 200}, {31, 200}, {37, 200}, {41, 200}, {43, 200}, {47, 240}, {53, 240}, {59, 120}}
        : vector<pair<int, int>>{{13, 20}, {17, 20}};

    int tot_psl = 0, tot_psl_unres = 0, tot_psl_vfail = 0, max_psl_g = 0;
    for (auto [p, samples] : psl_jobs) {
        PSLStats st = run_psl2_siege(p, samples, 2026112803ULL);
        tot_psl += st.tested;
        tot_psl_unres += st.unresolved;
        tot_psl_vfail += st.verify_failures;
        if (st.max_girth > max_psl_g) max_psl_g = st.max_girth;
        cout << "  PSL_2(" << setw(2) << p << ") n=" << setw(6) << st.n
             << " tested=" << setw(3) << st.tested
             << " max_g=" << setw(2) << st.max_girth
             << " [C4=" << st.resolved_c4 << " C8=" << st.resolved_c8
             << " C16=" << st.resolved_c16 << " C32=" << st.resolved_c32
             << " C64=" << st.resolved_c64 << "]"
             << " unres=" << st.unresolved << " vfail=" << st.verify_failures << "\n" << flush;
    }

    cout << "\n[Part 2: Non-Metabelian 3-Step Solvable O_2(G)=1 Groups (Z_p^2 x| S_3)]\n";
    vector<pair<int, int>> solv_jobs = full_mode
        ? vector<pair<int, int>>{{5, 400}, {7, 400}, {11, 400}, {13, 400}, {17, 300}, {19, 300}}
        : vector<pair<int, int>>{{5, 40}, {7, 40}};

    int tot_solv = 0, tot_solv_unres = 0, tot_solv_vfail = 0, max_solv_g = 0;
    for (auto [p, samples] : solv_jobs) {
        Solv3Stats st = run_zp2_s3_siege(p, samples, 9861003ULL);
        tot_solv += st.tested;
        tot_solv_unres += st.unresolved;
        tot_solv_vfail += st.verify_failures;
        if (st.max_girth > max_solv_g) max_solv_g = st.max_girth;
        cout << "  Z_" << setw(2) << p << "^2 x| S_3 n=" << setw(4) << st.n
             << " tested=" << setw(3) << st.tested
             << " max_g=" << setw(2) << st.max_girth
             << " [C4=" << st.resolved_c4 << " C8=" << st.resolved_c8
             << " C16=" << st.resolved_c16 << " C32=" << st.resolved_c32 << "]"
             << " unres=" << st.unresolved << " vfail=" << st.verify_failures << "\n" << flush;
    }

    cout << "\n[Part 3: Type I Metabelian O_2(G)=1 Census (Aff(F_p, q) = Z_p x| Z_q)]\n";
    vector<pair<int, int>> aff_jobs = full_mode
        ? vector<pair<int, int>>{{13, 6}, {13, 12}, {17, 8}, {19, 6}, {19, 18}, {29, 14}, {31, 6}, {31, 10}, {37, 12}, {41, 10}, {43, 14}}
        : vector<pair<int, int>>{{13, 6}, {17, 8}};

    int tot_aff = 0, tot_aff_unres = 0, tot_aff_vfail = 0, max_aff_g = 0;
    for (auto [p, q] : aff_jobs) {
        AffStats st = run_aff_type1_census(p, q);
        tot_aff += st.tested;
        tot_aff_unres += st.unresolved;
        tot_aff_vfail += st.verify_failures;
        if (st.max_girth > max_aff_g) max_aff_g = st.max_girth;
        cout << "  Aff(F_" << setw(2) << p << ", " << setw(2) << q << ") n=" << setw(3) << st.n
             << " tested=" << setw(3) << st.tested
             << " max_g=" << setw(2) << st.max_girth
             << " [C4=" << st.c4 << " C8=" << st.c8 << " C16=" << st.c16 << " C32=" << st.c32 << "]"
             << " unres=" << st.unresolved << " vfail=" << st.verify_failures << "\n" << flush;
    }

    auto t1 = chrono::steady_clock::now();
    double elapsed = chrono::duration<double>(t1 - t0).count();
    cout << "\n=== FINAL SUMMARY ===\n";
    cout << "psl2_tested=" << tot_psl << " psl2_max_girth=" << max_psl_g
         << " psl2_unresolved=" << tot_psl_unres << " psl2_vfail=" << tot_psl_vfail << "\n";
    cout << "solv3_tested=" << tot_solv << " solv3_max_girth=" << max_solv_g
         << " solv3_unresolved=" << tot_solv_unres << " solv3_vfail=" << tot_solv_vfail << "\n";
    cout << "aff_type1_tested=" << tot_aff << " aff_max_girth=" << max_aff_g
         << " aff_unresolved=" << tot_aff_unres << " aff_vfail=" << tot_aff_vfail << "\n";
    cout << "grand_total_tested=" << (tot_psl + tot_solv + tot_aff)
         << " grand_unresolved=" << (tot_psl_unres + tot_solv_unres + tot_aff_unres)
         << " grand_vfail=" << (tot_psl_vfail + tot_solv_vfail + tot_aff_vfail) << "\n";
    cout << "elapsed_sec=" << fixed << setprecision(2) << elapsed << "\n";
    return (tot_psl_unres + tot_solv_unres + tot_aff_unres + tot_psl_vfail + tot_solv_vfail + tot_aff_vfail == 0) ? 0 : 1;
}
