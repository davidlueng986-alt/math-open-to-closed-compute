// Wave 10 Free Agent #2 (ERDOS-64): OpenMP C++20 Siege
// 1. Non-PSL_2(p) Simple Group Cubic Cayley Expander Census (O_2(G) = 1):
//    A_6 (360), A_7 (2520), A_8 (20160), PSL_3(3) (5616) — both 3-involution and 1-involution!
// 2. Metabelian 3-Involution Unconditional Verification & 1-Involution Lamplighter {4,8,16}-Free Sharpness Census

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <queue>
#include <random>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;

struct CubicGraph {
    int n;
    vector<array<int, 3>> adj;
};

static inline bool has_edge(const CubicGraph& g, int u, int v) {
    return g.adj[u][0] == v || g.adj[u][1] == v || g.adj[u][2] == v;
}

static int compute_girth(const CubicGraph& g, bool vertex_transitive = false) {
    int n = g.n;
    int best = 1e9;
    int limit = vertex_transitive ? 1 : n;
    vector<int> dist(n), par(n), q;
    q.reserve(n);
    for (int s = 0; s < limit; ++s) {
        fill(dist.begin(), dist.end(), -1);
        fill(par.begin(), par.end(), -1);
        q.clear();
        dist[s] = 0;
        q.push_back(s);
        size_t head = 0;
        while (head < q.size()) {
            int u = q[head++];
            if (2 * dist[u] + 1 >= best) continue;
            for (int v : g.adj[u]) {
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    par[v] = u;
                    q.push_back(v);
                } else if (par[u] != v) {
                    best = min(best, dist[u] + dist[v] + 1);
                }
            }
        }
    }
    return best;
}

static bool has_simple_cycle_len(const CubicGraph& g, int L, bool vertex_transitive = false, uint64_t node_cap = 4000000ULL) {
    int n = g.n;
    if (L > n || L < 3) return false;
    vector<int> dist(n), q;
    vector<uint8_t> vis(n, 0);
    q.reserve(n);
    int max_s = vertex_transitive ? 0 : (n - L);
    for (int s = 0; s <= max_s; ++s) {
        fill(dist.begin(), dist.end(), -1);
        q.clear();
        dist[s] = 0;
        q.push_back(s);
        size_t head = 0;
        int half = L / 2;
        while (head < q.size()) {
            int u = q[head++];
            if (dist[u] >= half) continue;
            for (int v : g.adj[u]) {
                if (!vertex_transitive && v < s) continue;
                if (dist[v] == -1) {
                    dist[v] = dist[u] + 1;
                    q.push_back(v);
                }
            }
        }
        struct Frame { int u; int d; int idx; };
        vector<Frame> st;
        st.reserve(L);
        vis[s] = 1;
        st.push_back({s, 0, 0});
        uint64_t nodes = 0;
        bool found = false;
        while (!st.empty()) {
            auto& f = st.back();
            if (f.idx == 3) {
                vis[f.u] = 0;
                st.pop_back();
                continue;
            }
            int v = g.adj[f.u][f.idx++];
            if (v == s) {
                if (f.d + 1 == L) { found = true; break; }
                continue;
            }
            if ((!vertex_transitive && v < s) || vis[v]) continue;
            if (f.d + 1 == L - 1) {
                if (has_edge(g, v, s)) { found = true; break; }
                continue;
            }
            int rem = L - (f.d + 1);
            if (dist[v] == -1 || dist[v] > rem) continue;
            if (++nodes > node_cap) break;
            vis[v] = 1;
            st.push_back({v, f.d + 1, 0});
        }
        for (auto& f : st) vis[f.u] = 0;
        if (found) return true;
    }
    return false;
}

static int smallest_pow2_cycle_vt(const CubicGraph& g) {
    for (int L : {4, 8, 16, 32, 64}) {
        if (L <= g.n && has_simple_cycle_len(g, L, true, 5000000ULL)) return L;
    }
    return 0;
}

template <int K>
struct Perm {
    array<uint8_t, K> p;
    bool operator==(const Perm& o) const { return p == o.p; }
    bool operator<(const Perm& o) const { return p < o.p; }
};

template <int K>
struct PermHash {
    size_t operator()(const Perm<K>& x) const {
        uint64_t h = 0;
        for (int i = 0; i < K; ++i) h = (h << 4) ^ x.p[i];
        return (size_t)h;
    }
};

template <int K>
static Perm<K> perm_id() {
    Perm<K> r;
    for (int i = 0; i < K; ++i) r.p[i] = (uint8_t)i;
    return r;
}

template <int K>
static Perm<K> perm_mul(const Perm<K>& a, const Perm<K>& b) {
    Perm<K> r;
    for (int i = 0; i < K; ++i) r.p[i] = a.p[b.p[i]];
    return r;
}

template <int K>
static Perm<K> perm_inv(const Perm<K>& a) {
    Perm<K> r;
    for (int i = 0; i < K; ++i) r.p[a.p[i]] = (uint8_t)i;
    return r;
}

template <int K>
static int perm_order(const Perm<K>& a) {
    Perm<K> id = perm_id<K>(), cur = a;
    int o = 1;
    while (!(cur == id)) { cur = perm_mul(cur, a); ++o; }
    return o;
}

template <int K>
static void run_alt_group(const string& name, int samples_3inv, int samples_1inv) {
    vector<Perm<K>> elems;
    Perm<K> p = perm_id<K>();
    do {
        int inv = 0;
        for (int i = 0; i < K; ++i)
            for (int j = i + 1; j < K; ++j)
                if (p.p[i] > p.p[j]) inv++;
        if (inv % 2 == 0) elems.push_back(p);
    } while (next_permutation(p.p.begin(), p.p.end()));

    int n = (int)elems.size();
    unordered_map<Perm<K>, int, PermHash<K>> id_map;
    id_map.reserve(n * 2);
    for (int i = 0; i < n; ++i) id_map[elems[i]] = i;

    vector<int> invols, non_invols;
    for (int i = 1; i < n; ++i) {
        int o = perm_order(elems[i]);
        if (o == 2) invols.push_back(i);
        else non_invols.push_back(i);
    }

    int tested3 = 0, pass3 = 0, no48_3 = 0, maxg3 = 0, c16_3 = 0, c32_3 = 0, c64_3 = 0, fail3 = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:tested3, pass3, no48_3, c16_3, c32_3, c64_3, fail3) reduction(max:maxg3)
    for (int s = 0; s < samples_3inv; ++s) {
        mt19937_64 rng(0xA17B0001ULL ^ ((uint64_t)K << 40) ^ (uint64_t)s);
        int ia = invols[rng() % invols.size()];
        int ib = invols[rng() % invols.size()];
        int ic = invols[rng() % invols.size()];
        if (ia == ib || ib == ic || ia == ic) continue;
        array<Perm<K>, 3> gens = {elems[ia], elems[ib], elems[ic]};
        vector<uint8_t> seen(n, 0);
        vector<int> q; q.reserve(n);
        seen[0] = 1; q.push_back(0);
        for (size_t h = 0; h < q.size(); ++h) {
            int u = q[h];
            for (const auto& g : gens) {
                int v = id_map[perm_mul(elems[u], g)];
                if (!seen[v]) { seen[v] = 1; q.push_back(v); }
            }
        }
        if ((int)q.size() != n) continue;
        CubicGraph cg; cg.n = n; cg.adj.resize(n);
        for (int u = 0; u < n; ++u)
            for (int k = 0; k < 3; ++k)
                cg.adj[u][k] = id_map[perm_mul(elems[u], gens[k])];
        int gr = compute_girth(cg, true);
        if (gr > maxg3) maxg3 = gr;
        tested3++;
        int p2 = smallest_pow2_cycle_vt(cg);
        if (p2 > 0) {
            pass3++;
            if (p2 >= 16) no48_3++;
            if (p2 == 16) c16_3++;
            else if (p2 == 32) c32_3++;
            else if (p2 == 64) c64_3++;
        } else {
            fail3++;
        }
    }

    int tested1 = 0, pass1 = 0, no48_1 = 0, maxg1 = 0, c16_1 = 0, c32_1 = 0, c64_1 = 0, fail1 = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:tested1, pass1, no48_1, c16_1, c32_1, c64_1, fail1) reduction(max:maxg1)
    for (int s = 0; s < samples_1inv; ++s) {
        mt19937_64 rng(0xA17B0002ULL ^ ((uint64_t)K << 40) ^ (uint64_t)s);
        int ia = non_invols[rng() % non_invols.size()];
        int ib = invols[rng() % invols.size()];
        Perm<K> a = elems[ia], ai = perm_inv(a), b = elems[ib];
        array<Perm<K>, 3> gens = {a, ai, b};
        vector<uint8_t> seen(n, 0);
        vector<int> q; q.reserve(n);
        seen[0] = 1; q.push_back(0);
        for (size_t h = 0; h < q.size(); ++h) {
            int u = q[h];
            for (const auto& g : gens) {
                int v = id_map[perm_mul(elems[u], g)];
                if (!seen[v]) { seen[v] = 1; q.push_back(v); }
            }
        }
        if ((int)q.size() != n) continue;
        CubicGraph cg; cg.n = n; cg.adj.resize(n);
        for (int u = 0; u < n; ++u)
            for (int k = 0; k < 3; ++k)
                cg.adj[u][k] = id_map[perm_mul(elems[u], gens[k])];
        int gr = compute_girth(cg, true);
        if (gr > maxg1) maxg1 = gr;
        tested1++;
        int p2 = smallest_pow2_cycle_vt(cg);
        if (p2 > 0) {
            pass1++;
            if (p2 >= 16) no48_1++;
            if (p2 == 16) c16_1++;
            else if (p2 == 32) c32_1++;
            else if (p2 == 64) c64_1++;
        } else {
            fail1++;
        }
    }

    cout << "  " << name << " [order=" << n << "]:\n"
         << "    3-inv: tested=" << tested3 << ", max_girth=" << maxg3 << ", {4,8}-free=" << no48_3
         << " (C16=" << c16_3 << ", C32=" << c32_3 << ", C64=" << c64_3 << "), passed=" << pass3 << "/" << tested3 << ", unresolved=" << fail3 << "\n"
         << "    1-inv: tested=" << tested1 << ", max_girth=" << maxg1 << ", {4,8}-free=" << no48_1
         << " (C16=" << c16_1 << ", C32=" << c32_1 << ", C64=" << c64_1 << "), passed=" << pass1 << "/" << tested1 << ", unresolved=" << fail1 << "\n";
}

struct Mat3 {
    array<uint8_t, 9> m;
    bool operator==(const Mat3& o) const { return m == o.m; }
};
struct Mat3Hash {
    size_t operator()(const Mat3& x) const {
        size_t h = 0;
        for (int i = 0; i < 9; ++i) h = h * 3 + x.m[i];
        return h;
    }
};
static Mat3 mat3_id() { return Mat3{{1,0,0, 0,1,0, 0,0,1}}; }
static Mat3 mat3_mul(const Mat3& a, const Mat3& b) {
    Mat3 r{};
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            int s = 0;
            for (int k = 0; k < 3; ++k) s += a.m[3*i+k] * b.m[3*k+j];
            r.m[3*i+j] = (uint8_t)(s % 3);
        }
    return r;
}
static int mat3_det(const Mat3& a) {
    int d = a.m[0]*(a.m[4]*a.m[8] - a.m[5]*a.m[7])
          - a.m[1]*(a.m[3]*a.m[8] - a.m[5]*a.m[6])
          + a.m[2]*(a.m[3]*a.m[7] - a.m[4]*a.m[6]);
    return (d % 3 + 3) % 3;
}
static Mat3 mat3_inv(const Mat3& a) {
    Mat3 r;
    auto c = [&](int r1, int r2, int c1, int c2) -> uint8_t {
        int v = a.m[3*r1+c1]*a.m[3*r2+c2] - a.m[3*r1+c2]*a.m[3*r2+c1];
        return (uint8_t)((v % 3 + 3) % 3);
    };
    r.m[0] = c(1,2,1,2); r.m[1] = (3 - c(0,2,1,2)) % 3; r.m[2] = c(0,1,1,2);
    r.m[3] = (3 - c(1,2,0,2)) % 3; r.m[4] = c(0,2,0,2); r.m[5] = (3 - c(0,1,0,2)) % 3;
    r.m[6] = c(1,2,0,1); r.m[7] = (3 - c(0,2,0,1)) % 3; r.m[8] = c(0,1,0,1);
    return r;
}
static int mat3_ord(const Mat3& a) {
    Mat3 id = mat3_id(), cur = a;
    int o = 1;
    while (!(cur == id)) { cur = mat3_mul(cur, a); ++o; }
    return o;
}

static void run_psl3_3(int samples_3inv, int samples_1inv) {
    vector<Mat3> elems;
    elems.reserve(5616);
    Mat3 cur{};
    for (int mask = 0; mask < 19683; ++mask) {
        int t = mask;
        for (int i = 0; i < 9; ++i) { cur.m[i] = (uint8_t)(t % 3); t /= 3; }
        if (mat3_det(cur) == 1) elems.push_back(cur);
    }
    int n = (int)elems.size();
    unordered_map<Mat3, int, Mat3Hash> id_map;
    id_map.reserve(n * 2);
    int id_idx = -1;
    Mat3 I = mat3_id();
    for (int i = 0; i < n; ++i) {
        id_map[elems[i]] = i;
        if (elems[i] == I) id_idx = i;
    }
    if (id_idx != 0) {
        swap(elems[0], elems[id_idx]);
        id_map[elems[0]] = 0;
        id_map[elems[id_idx]] = id_idx;
    }
    vector<int> invols, non_invols;
    for (int i = 1; i < n; ++i) {
        int o = mat3_ord(elems[i]);
        if (o == 2) invols.push_back(i);
        else non_invols.push_back(i);
    }

    int tested3 = 0, pass3 = 0, no48_3 = 0, maxg3 = 0, c16_3 = 0, c32_3 = 0, c64_3 = 0, fail3 = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:tested3, pass3, no48_3, c16_3, c32_3, c64_3, fail3) reduction(max:maxg3)
    for (int s = 0; s < samples_3inv; ++s) {
        mt19937_64 rng(0x51330001ULL ^ (uint64_t)s);
        int ia = invols[rng() % invols.size()];
        int ib = invols[rng() % invols.size()];
        int ic = invols[rng() % invols.size()];
        if (ia == ib || ib == ic || ia == ic) continue;
        array<Mat3, 3> gens = {elems[ia], elems[ib], elems[ic]};
        vector<uint8_t> seen(n, 0);
        vector<int> q; q.reserve(n);
        seen[0] = 1; q.push_back(0);
        for (size_t h = 0; h < q.size(); ++h) {
            int u = q[h];
            for (const auto& g : gens) {
                int v = id_map[mat3_mul(elems[u], g)];
                if (!seen[v]) { seen[v] = 1; q.push_back(v); }
            }
        }
        if ((int)q.size() != n) continue;
        CubicGraph cg; cg.n = n; cg.adj.resize(n);
        for (int u = 0; u < n; ++u)
            for (int k = 0; k < 3; ++k)
                cg.adj[u][k] = id_map[mat3_mul(elems[u], gens[k])];
        int gr = compute_girth(cg, true);
        if (gr > maxg3) maxg3 = gr;
        tested3++;
        int p2 = smallest_pow2_cycle_vt(cg);
        if (p2 > 0) {
            pass3++;
            if (p2 >= 16) no48_3++;
            if (p2 == 16) c16_3++;
            else if (p2 == 32) c32_3++;
            else if (p2 == 64) c64_3++;
        } else fail3++;
    }

    int tested1 = 0, pass1 = 0, no48_1 = 0, maxg1 = 0, c16_1 = 0, c32_1 = 0, c64_1 = 0, fail1 = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:tested1, pass1, no48_1, c16_1, c32_1, c64_1, fail1) reduction(max:maxg1)
    for (int s = 0; s < samples_1inv; ++s) {
        mt19937_64 rng(0x51330002ULL ^ (uint64_t)s);
        int ia = non_invols[rng() % non_invols.size()];
        int ib = invols[rng() % invols.size()];
        Mat3 a = elems[ia], ai = mat3_inv(a), b = elems[ib];
        array<Mat3, 3> gens = {a, ai, b};
        vector<uint8_t> seen(n, 0);
        vector<int> q; q.reserve(n);
        seen[0] = 1; q.push_back(0);
        for (size_t h = 0; h < q.size(); ++h) {
            int u = q[h];
            for (const auto& g : gens) {
                int v = id_map[mat3_mul(elems[u], g)];
                if (!seen[v]) { seen[v] = 1; q.push_back(v); }
            }
        }
        if ((int)q.size() != n) continue;
        CubicGraph cg; cg.n = n; cg.adj.resize(n);
        for (int u = 0; u < n; ++u)
            for (int k = 0; k < 3; ++k)
                cg.adj[u][k] = id_map[mat3_mul(elems[u], gens[k])];
        int gr = compute_girth(cg, true);
        if (gr > maxg1) maxg1 = gr;
        tested1++;
        int p2 = smallest_pow2_cycle_vt(cg);
        if (p2 > 0) {
            pass1++;
            if (p2 >= 16) no48_1++;
            if (p2 == 16) c16_1++;
            else if (p2 == 32) c32_1++;
            else if (p2 == 64) c64_1++;
        } else fail1++;
    }

    cout << "  PSL(3,3) [order=" << n << "]:\n"
         << "    3-inv: tested=" << tested3 << ", max_girth=" << maxg3 << ", {4,8}-free=" << no48_3
         << " (C16=" << c16_3 << ", C32=" << c32_3 << ", C64=" << c64_3 << "), passed=" << pass3 << "/" << tested3 << ", unresolved=" << fail3 << "\n"
         << "    1-inv: tested=" << tested1 << ", max_girth=" << maxg1 << ", {4,8}-free=" << no48_1
         << " (C16=" << c16_1 << ", C32=" << c32_1 << ", C64=" << c64_1 << "), passed=" << pass1 << "/" << tested1 << ", unresolved=" << fail1 << "\n";
}

static void run_metabelian_census() {
    cout << "=== EXPERIMENT 2: Metabelian 3-Involution Verification & 1-Involution Lamplighter Sharpness ===\n";
    int m3_tested = 0, m3_pass4816 = 0, m3_no48 = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:m3_tested, m3_pass4816, m3_no48)
    for (int m = 5; m <= 59; m += 2) {
        vector<pair<int,int>> invs;
        for (int r = 1; r < m; ++r) {
            if ((r * r) % m != 1) continue;
            for (int t = 0; t < m; ++t) {
                if (r == 1 && t == 0) continue;
                if (((r + 1) * t) % m == 0) invs.push_back({r, t});
            }
        }
        int sz = (int)invs.size();
        pair<int,int> a = {m - 1, 0};
        for (int i = 0; i < sz; ++i) {
            if (invs[i] == a) continue;
            for (int j = i + 1; j < sz && j < i + 6; ++j) {
                if (invs[j] == a) continue;
                array<pair<int,int>, 3> gens = {a, invs[i], invs[j]};
                auto mul = [m](pair<int,int> x, pair<int,int> y) -> pair<int,int> {
                    return {(x.first * y.first) % m, (x.first * y.second + x.second) % m};
                };
                map<pair<int,int>, int> id;
                vector<pair<int,int>> elems;
                id[{1,0}] = 0; elems.push_back({1,0});
                queue<int> q; q.push(0);
                while (!q.empty()) {
                    int u = q.front(); q.pop();
                    for (auto g : gens) {
                        auto nxt = mul(elems[u], g);
                        if (!id.count(nxt)) {
                            int idx = (int)elems.size();
                            id[nxt] = idx; elems.push_back(nxt); q.push(idx);
                        }
                    }
                }
                int n = (int)elems.size();
                CubicGraph cg; cg.n = n; cg.adj.resize(n);
                for (int u = 0; u < n; ++u)
                    for (int k = 0; k < 3; ++k) cg.adj[u][k] = id[mul(elems[u], gens[k])];
                m3_tested++;
                bool c4 = has_simple_cycle_len(cg, 4, true);
                bool c8 = c4 ? false : has_simple_cycle_len(cg, 8, true);
                bool c16 = (c4 || c8) ? false : has_simple_cycle_len(cg, 16, true);
                if (!c4 && !c8) m3_no48++;
                if (c4 || c8 || c16) m3_pass4816++;
            }
        }
    }
    cout << "  3-inv metabelian AGL(1,Z_m) (m=5..59): tested=" << m3_tested
         << ", {4,8}-free=" << m3_no48 << ", satisfied {4,8,16}=" << m3_pass4816 << "/" << m3_tested << "\n";

    const string W32 = "baaaaabAAAAbaabaabAAAAAbaaabAAbA";
    cout << "  1-inv metabelian lamplighter sharpness family Z_p^m rtimes (Z_m x Z_2):\n";
    for (int m : {5, 7, 9, 11, 13, 15}) {
        for (int p : {3, 5}) {
            struct State {
                array<uint8_t, 15> v;
                uint8_t i, e;
                bool operator==(const State& o) const { return i == o.i && e == o.e && v == o.v; }
                bool operator<(const State& o) const { return tie(i, e, v) < tie(o.i, o.e, o.v); }
            };
            State start{};
            auto step = [m, p](const State& s, char ch) {
                State r = s;
                if (ch == 'a') r.i = (uint8_t)((s.i + 1) % m);
                else if (ch == 'A') r.i = (uint8_t)((s.i + m - 1) % m);
                else {
                    int delta = (s.e == 0) ? 1 : (p - 1);
                    r.v[s.i] = (uint8_t)((s.v[s.i] + delta) % p);
                    r.e ^= 1;
                }
                return r;
            };
            auto has_c = [&](int L) {
                set<State> vis; vis.insert(start);
                auto dfs = [&](auto& self, const State& u, int d, char last) -> bool {
                    if (d == L - 1) {
                        for (char g : string("aAb")) {
                            if ((last=='a'&&g=='A')||(last=='A'&&g=='a')||(last=='b'&&g=='b')) continue;
                            if (step(u, g) == start) return true;
                        }
                        return false;
                    }
                    for (char g : string("aAb")) {
                        if ((last=='a'&&g=='A')||(last=='A'&&g=='a')||(last=='b'&&g=='b')) continue;
                        State v = step(u, g);
                        if (!vis.count(v)) {
                            vis.insert(v);
                            if (self(self, v, d + 1, g)) return true;
                            vis.erase(v);
                        }
                    }
                    return false;
                };
                return dfs(dfs, start, 0, 0);
            };
            bool c4 = has_c(4);
            bool c8 = has_c(8);
            bool c16 = has_c(16);
            State cur = start;
            set<State> seen; seen.insert(cur);
            bool w32_simple = true;
            for (int idx = 0; idx < 32; ++idx) {
                cur = step(cur, W32[idx]);
                if (idx < 31) {
                    if (seen.count(cur)) w32_simple = false;
                    seen.insert(cur);
                }
            }
            bool w32_closed = (cur == start);
            cout << "    (m=" << m << ", p=" << p << "): C4=" << c4 << " C8=" << c8
                 << " C16=" << c16 << " W32_simple_C32=" << (w32_closed && w32_simple) << "\n";
        }
    }
    cout << "\n";
}

int main(int argc, char** argv) {
    int scale = (argc >= 2) ? stoi(argv[1]) : 1;
    auto t0 = chrono::steady_clock::now();
    cout << "Wave 10 Agent 2 — ERDOS-64 OpenMP C++20 Siege (threads=" << omp_get_max_threads()
         << ", scale=" << scale << ")\n\n";

    cout << "=== EXPERIMENT 1: Non-PSL_2(p) Simple Group Expander Census (O_2(G)=1) ===\n";
    run_alt_group<6>("A_6", 800 * scale, 800 * scale);
    run_alt_group<7>("A_7", 400 * scale, 400 * scale);
    if (scale >= 2) {
        run_alt_group<8>("A_8", 80 * scale, 80 * scale);
    }
    run_psl3_3(300 * scale, 300 * scale);
    cout << "\n";

    run_metabelian_census();

    auto t1 = chrono::steady_clock::now();
    cout << "Total wall time: " << chrono::duration<double>(t1 - t0).count() << " s\n";
    return 0;
}
