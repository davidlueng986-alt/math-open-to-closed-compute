#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iomanip>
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
#include <vector>

using namespace std;

struct BitSet1024 {
    uint64_t w[16] = {0};
    inline void set(int i) { w[i >> 6] |= (1ULL << (i & 63)); }
    inline void clear(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
    inline bool test(int i) const { return (w[i >> 6] >> (i & 63)) & 1ULL; }
    inline bool disjoint(const BitSet1024& o) const {
        uint64_t acc = 0;
        for (int k = 0; k < 16; ++k) acc |= (w[k] & o.w[k]);
        return acc == 0;
    }
};

struct Graph {
    int n = 0;
    vector<array<int, 3>> adj;
    vector<int> deg;
    Graph() = default;
    explicit Graph(int n_) : n(n_), adj(n_, {-1, -1, -1}), deg(n_, 0) {}
    void add_edge(int u, int v) {
        adj[u][deg[u]++] = v;
        adj[v][deg[v]++] = u;
    }
    bool has_edge(int u, int v) const {
        for (int i = 0; i < deg[u]; ++i) if (adj[u][i] == v) return true;
        return false;
    }
};

int girth_from(const Graph& G, int s, int cap = 100) {
    vector<int> dist(G.n, -1), par(G.n, -1);
    queue<int> q;
    dist[s] = 0;
    q.push(s);
    int best = cap;
    while (!q.empty()) {
        int u = q.front(); q.pop();
        if (2 * dist[u] + 1 >= best) break;
        for (int i = 0; i < G.deg[u]; ++i) {
            int v = G.adj[u][i];
            if (dist[v] == -1) {
                dist[v] = dist[u] + 1;
                par[v] = u;
                q.push(v);
            } else if (par[u] != v) {
                best = min(best, dist[u] + dist[v] + 1);
            }
        }
    }
    return best;
}

int graph_girth(const Graph& G, bool vertex_transitive = false) {
    int best = 100;
    int limit = vertex_transitive ? 1 : G.n;
    for (int s = 0; s < limit; ++s) {
        best = min(best, girth_from(G, s, best));
        if (best <= 3) return best;
    }
    return best;
}

long long count_cycles_even(const Graph& G, int L, bool vertex_transitive = false, bool stop_at_first = true) {
    if (L > G.n) return 0;
    int half = L / 2;
    long long total = 0;
    int u_limit = vertex_transitive ? 1 : G.n;
    for (int u = 0; u < u_limit; ++u) {
        unordered_map<int, vector<BitSet1024>> by_end;
        by_end.reserve(256);
        struct Frame { int v; int depth; BitSet1024 mask; };
        vector<Frame> st;
        st.reserve(256);
        BitSet1024 init; init.set(u);
        st.push_back({u, 0, init});
        while (!st.empty()) {
            Frame cur = st.back(); st.pop_back();
            if (cur.depth == half) {
                BitSet1024 inner = cur.mask;
                inner.clear(u);
                inner.clear(cur.v);
                auto& vec = by_end[cur.v];
                for (const auto& om : vec) {
                    if (inner.disjoint(om)) {
                        ++total;
                        if (stop_at_first) return 1;
                    }
                }
                vec.push_back(inner);
                continue;
            }
            for (int i = 0; i < G.deg[cur.v]; ++i) {
                int nxt = G.adj[cur.v][i];
                if (!vertex_transitive && nxt <= u) continue;
                if (vertex_transitive && nxt == u) continue;
                if (!cur.mask.test(nxt)) {
                    BitSet1024 nm = cur.mask;
                    nm.set(nxt);
                    st.push_back({nxt, cur.depth + 1, nm});
                }
            }
        }
    }
    return total;
}

bool has_simple_cycle_from_0(const Graph& G, int L, int node_budget = 2000000) {
    if (L > G.n) return false;
    vector<uint8_t> vis(G.n, 0);
    vis[0] = 1;
    int nodes = 0;
    auto dfs = [&](auto&& self, int u, int depth) -> bool {
        if (++nodes > node_budget) return false;
        if (depth == L - 1) {
            for (int i = 0; i < G.deg[u]; ++i)
                if (G.adj[u][i] == 0) return true;
            return false;
        }
        for (int i = 0; i < G.deg[u]; ++i) {
            int v = G.adj[u][i];
            if (!vis[v]) {
                vis[v] = 1;
                if (self(self, v, depth + 1)) return true;
                vis[v] = 0;
            }
        }
        return false;
    };
    return dfs(dfs, 0, 0);
}

int min_pow2_cycle_vt(const Graph& G) {
    for (int L : {4, 8, 16}) {
        if (L <= G.n && count_cycles_even(G, L, true, true) > 0) return L;
    }
    if (32 <= G.n && has_simple_cycle_from_0(G, 32)) return 32;
    return 0;
}

struct FiniteGroup {
    string name;
    int order = 0;
    vector<vector<int>> mul;
    vector<int> inv;
};

FiniteGroup make_metacyclic(const string& name, int m, int n, int r) {
    FiniteGroup G;
    G.name = name;
    G.order = m * n;
    G.mul.assign(G.order, vector<int>(G.order));
    G.inv.assign(G.order, 0);
    vector<int> rp(n, 1);
    for (int i = 1; i < n; ++i) rp[i] = (rp[i - 1] * r) % m;
    for (int a1 = 0; a1 < m; ++a1)
        for (int b1 = 0; b1 < n; ++b1) {
            int x = a1 * n + b1;
            for (int a2 = 0; a2 < m; ++a2)
                for (int b2 = 0; b2 < n; ++b2) {
                    int y = a2 * n + b2;
                    int na = (a1 + rp[b1] * a2) % m;
                    int nb = (b1 + b2) % n;
                    int z = na * n + nb;
                    G.mul[x][y] = z;
                    if (z == 0) G.inv[x] = y;
                }
        }
    return G;
}

FiniteGroup make_wreath_Zp_Z2(int p) {
    FiniteGroup G;
    G.name = "Z_" + to_string(p) + " wr Z_2";
    G.order = 2 * p * p;
    G.mul.assign(G.order, vector<int>(G.order));
    G.inv.assign(G.order, 0);
    auto id = [p](int a, int b, int e) { return ((a * p + b) * 2 + e); };
    for (int a1 = 0; a1 < p; ++a1)
      for (int b1 = 0; b1 < p; ++b1)
        for (int e1 = 0; e1 < 2; ++e1) {
          int x = id(a1, b1, e1);
          for (int a2 = 0; a2 < p; ++a2)
            for (int b2 = 0; b2 < p; ++b2)
              for (int e2 = 0; e2 < 2; ++e2) {
                int y = id(a2, b2, e2);
                int na = (a1 + (e1 ? b2 : a2)) % p;
                int nb = (b1 + (e1 ? a2 : b2)) % p;
                int ne = e1 ^ e2;
                int z = id(na, nb, ne);
                G.mul[x][y] = z;
                if (z == 0) G.inv[x] = y;
              }
        }
    return G;
}

FiniteGroup make_perm_group(int k, bool alt_only) {
    FiniteGroup G;
    G.name = (alt_only ? "A_" : "S_") + to_string(k);
    vector<vector<int>> perms;
    vector<int> p(k);
    iota(p.begin(), p.end(), 0);
    do {
        if (alt_only) {
            int invs = 0;
            for (int i = 0; i < k; ++i)
                for (int j = i + 1; j < k; ++j)
                    if (p[i] > p[j]) ++invs;
            if (invs & 1) continue;
        }
        perms.push_back(p);
    } while (next_permutation(p.begin(), p.end()));
    G.order = (int)perms.size();
    G.mul.assign(G.order, vector<int>(G.order));
    G.inv.assign(G.order, 0);
    map<vector<int>, int> idx;
    for (int i = 0; i < G.order; ++i) idx[perms[i]] = i;
    for (int i = 0; i < G.order; ++i)
        for (int j = 0; j < G.order; ++j) {
            vector<int> c(k);
            for (int t = 0; t < k; ++t) c[t] = perms[i][perms[j][t]];
            int z = idx[c];
            G.mul[i][j] = z;
            if (z == 0) G.inv[i] = j;
        }
    return G;
}

struct Mat2 {
    int a, b, c, d;
    bool operator<(const Mat2& o) const { return tie(a, b, c, d) < tie(o.a, o.b, o.c, o.d); }
};

FiniteGroup make_PGL2(int p, bool psl_only) {
    auto mod = [p](int x) { x %= p; return x < 0 ? x + p : x; };
    vector<int> invp(p, 0);
    for (int i = 1; i < p; ++i)
        for (int j = 1; j < p; ++j)
            if ((i * j) % p == 1) invp[i] = j;
    vector<bool> is_sq(p, false);
    for (int i = 1; i < p; ++i) is_sq[(i * i) % p] = true;
    auto canon = [&](Mat2 m) {
        int lead = m.a ? m.a : (m.b ? m.b : (m.c ? m.c : m.d));
        int il = invp[lead];
        return Mat2{mod(m.a * il), mod(m.b * il), mod(m.c * il), mod(m.d * il)};
    };
    set<Mat2> eset;
    for (int a = 0; a < p; ++a)
        for (int b = 0; b < p; ++b)
            for (int c = 0; c < p; ++c)
                for (int d = 0; d < p; ++d) {
                    int det = mod(a * d - b * c);
                    if (det == 0) continue;
                    if (psl_only && !is_sq[det]) continue;
                    eset.insert(canon({a, b, c, d}));
                }
    vector<Mat2> elems(eset.begin(), eset.end());
    for (size_t i = 0; i < elems.size(); ++i) {
        if (elems[i].a == 1 && elems[i].b == 0 && elems[i].c == 0 && elems[i].d == 1) {
            swap(elems[0], elems[i]);
            break;
        }
    }
    map<Mat2, int> idx;
    for (size_t i = 0; i < elems.size(); ++i) idx[elems[i]] = (int)i;
    FiniteGroup G;
    G.name = (psl_only ? "PSL(2," : "PGL(2,") + to_string(p) + ")";
    G.order = (int)elems.size();
    G.mul.assign(G.order, vector<int>(G.order));
    G.inv.assign(G.order, 0);
    for (int i = 0; i < G.order; ++i)
        for (int j = 0; j < G.order; ++j) {
            const auto& X = elems[i];
            const auto& Y = elems[j];
            Mat2 Z = canon({mod(X.a * Y.a + X.b * Y.c), mod(X.a * Y.b + X.b * Y.d),
                            mod(X.c * Y.a + X.d * Y.c), mod(X.c * Y.b + X.d * Y.d)});
            int k = idx[Z];
            G.mul[i][j] = k;
            if (k == 0) G.inv[i] = j;
        }
    return G;
}

void audit_cayley_group(const FiniteGroup& grp, int max_invol_cap, int max_pair_cap,
                        long long& tot_checked, long long& tot_no32) {
    vector<int> invols, pairs;
    for (int x = 1; x < grp.order; ++x) {
        if (grp.mul[x][x] == 0) invols.push_back(x);
        else if (x < grp.inv[x]) pairs.push_back(x);
    }
    int ni = min((int)invols.size(), max_invol_cap);
    int np = min((int)pairs.size(), max_pair_cap);

    long long c2_chk = 0, c2_no32 = 0, c1_chk = 0, c1_no32 = 0;
    int max_min_L = 0, best_g = 0;

    #pragma omp parallel for schedule(dynamic) reduction(+:c2_chk,c2_no32) reduction(max:max_min_L,best_g)
    for (int ia = 0; ia < ni; ++ia) {
        int a = invols[ia];
        for (int ib = 0; ib < np; ++ib) {
            int b = pairs[ib], bi = grp.inv[b];
            Graph H(grp.order);
            for (int x = 0; x < grp.order; ++x) {
                int y1 = grp.mul[x][a], y2 = grp.mul[x][b], y3 = grp.mul[x][bi];
                if (x < y1) H.add_edge(x, y1);
                if (x < y2) H.add_edge(x, y2);
                if (x < y3) H.add_edge(x, y3);
            }
            ++c2_chk;
            int g = graph_girth(H, true);
            if (g > best_g) best_g = g;
            int ml = min_pow2_cycle_vt(H);
            if (ml == 0) ++c2_no32;
            else if (ml > max_min_L) max_min_L = ml;
        }
    }

    int ni1 = min(ni, 18);
    #pragma omp parallel for schedule(dynamic) reduction(+:c1_chk,c1_no32) reduction(max:max_min_L,best_g)
    for (int i = 0; i < ni1; ++i) {
        for (int j = i + 1; j < ni1; ++j) {
            for (int k = j + 1; k < ni1; ++k) {
                int a = invols[i], b = invols[j], c = invols[k];
                Graph H(grp.order);
                for (int x = 0; x < grp.order; ++x) {
                    int y1 = grp.mul[x][a], y2 = grp.mul[x][b], y3 = grp.mul[x][c];
                    if (x < y1) H.add_edge(x, y1);
                    if (x < y2) H.add_edge(x, y2);
                    if (x < y3) H.add_edge(x, y3);
                }
                ++c1_chk;
                int g = graph_girth(H, true);
                if (g > best_g) best_g = g;
                int ml = min_pow2_cycle_vt(H);
                if (ml == 0) ++c1_no32;
                else if (ml > max_min_L) max_min_L = ml;
            }
        }
    }

    tot_checked += c2_chk + c1_chk;
    tot_no32 += c2_no32 + c1_no32;
    cout << left << setw(15) << grp.name
         << " |G|=" << setw(4) << grp.order
         << " Case2=" << setw(5) << c2_chk
         << " Case1=" << setw(5) << c1_chk
         << " best_g=" << setw(2) << best_g
         << " max_minPow2=" << setw(2) << max_min_L
         << " no_{4,8,16,32}=" << (c2_no32 + c1_no32) << "\n";
}

struct SACubic {
    int n;
    vector<array<int, 3>> adj;
    vector<pair<int, int>> edges;

    bool has_edge(int u, int v) const {
        return adj[u][0] == v || adj[u][1] == v || adj[u][2] == v;
    }

    void init_random(int n_, mt19937_64& rng) {
        n = n_;
        while (true) {
            vector<int> stubs(3 * n);
            for (int i = 0; i < n; ++i) stubs[3*i] = stubs[3*i+1] = stubs[3*i+2] = i;
            shuffle(stubs.begin(), stubs.end(), rng);
            adj.assign(n, {-1, -1, -1});
            vector<int> d(n, 0);
            edges.clear();
            bool ok = true;
            for (int i = 0; i < 3 * n; i += 2) {
                int u = stubs[i], v = stubs[i + 1];
                if (u == v || has_edge(u, v)) { ok = false; break; }
                adj[u][d[u]++] = v;
                adj[v][d[v]++] = u;
                edges.push_back({u, v});
            }
            if (ok) return;
        }
    }

    long long count_even(int L, long long cap = 1000000) const {
        int half = L / 2;
        long long total = 0;
        for (int u = 0; u < n; ++u) {
            unordered_map<int, vector<pair<uint64_t, uint64_t>>> by_end;
            by_end.reserve(64);
            struct Frame { int v; int depth; uint64_t m0, m1; };
            vector<Frame> st;
            st.reserve(64);
            uint64_t i0 = (u < 64) ? (1ULL << u) : 0ULL;
            uint64_t i1 = (u >= 64) ? (1ULL << (u - 64)) : 0ULL;
            st.push_back({u, 0, i0, i1});
            while (!st.empty()) {
                Frame cur = st.back(); st.pop_back();
                if (cur.depth == half) {
                    uint64_t e0 = cur.m0 & ~i0 & ~((cur.v < 64) ? (1ULL << cur.v) : 0ULL);
                    uint64_t e1 = cur.m1 & ~i1 & ~((cur.v >= 64) ? (1ULL << (cur.v - 64)) : 0ULL);
                    auto& vec = by_end[cur.v];
                    for (const auto& om : vec) {
                        if (((e0 & om.first) | (e1 & om.second)) == 0) {
                            ++total;
                            if (total >= cap) return total;
                        }
                    }
                    vec.push_back({e0, e1});
                    continue;
                }
                for (int k = 0; k < 3; ++k) {
                    int nxt = adj[cur.v][k];
                    if (nxt <= u) continue;
                    bool used = (nxt < 64) ? ((cur.m0 >> nxt) & 1ULL) : ((cur.m1 >> (nxt - 64)) & 1ULL);
                    if (!used) {
                        uint64_t n0 = cur.m0 | ((nxt < 64) ? (1ULL << nxt) : 0ULL);
                        uint64_t n1 = cur.m1 | ((nxt >= 64) ? (1ULL << (nxt - 64)) : 0ULL);
                        st.push_back({nxt, cur.depth + 1, n0, n1});
                    }
                }
            }
        }
        return total;
    }

    void repl(int x, int old_y, int new_y) {
        for (int k = 0; k < 3; ++k) if (adj[x][k] == old_y) { adj[x][k] = new_y; return; }
    }
};

int main(int argc, char** argv) {
    int sa_steps = (argc > 1) ? stoi(argv[1]) : 4000;
    auto t0 = chrono::steady_clock::now();
    cout << "=== WAVE 9 AGENT #3: METABELIAN, NON-SOLVABLE CAYLEY & LOW-GIRTH CUBIC SIEGE ===\n";
    cout << "OpenMP max threads: " << omp_get_max_threads() << ", sa_steps=" << sa_steps << "\n\n";

    long long tot_checked = 0, tot_no32 = 0;

    cout << "--- ENGINE 1: METABELIAN & SOLVABLE CUBIC CAYLEY AUDIT (Case 1 & Case 2) ---\n";
    vector<FiniteGroup> meta_groups = {
        make_metacyclic("D_25", 25, 2, 24),
        make_metacyclic("Aff(13,6)", 13, 6, 4),
        make_metacyclic("Aff(19,6)", 19, 6, 7),
        make_metacyclic("Aff(29,4)", 29, 4, 12),
        make_metacyclic("Z_35 x| Z_4", 35, 4, 6),
        make_wreath_Zp_Z2(5),
        make_wreath_Zp_Z2(7),
        make_perm_group(4, false)
    };
    for (const auto& g : meta_groups) {
        audit_cayley_group(g, 20, 40, tot_checked, tot_no32);
    }

    cout << "\n--- ENGINE 2: NON-SOLVABLE CUBIC CAYLEY FRONTIER (A_5, S_5, PSL(2,7), PGL(2,7), A_6, PSL(2,11)) ---\n";
    vector<FiniteGroup> nonsolv_groups = {
        make_perm_group(5, true),
        make_perm_group(5, false),
        make_PGL2(7, true),
        make_PGL2(7, false),
        make_perm_group(6, true),
        make_PGL2(11, true)
    };
    for (const auto& g : nonsolv_groups) {
        audit_cayley_group(g, 16, 24, tot_checked, tot_no32);
    }

    cout << "\n--- ENGINE 3: LOW-GIRTH {4,8,16}-FREE CUBIC SA HUNTER (n in {50, 56, 62, 68, 74}) ---\n";
    vector<int> ns = {50, 56, 62, 68, 74};
    int restarts = 8;
    long long sa_total_moves = 0, sa_c16_free = 0;
    for (int n : ns) {
        long long best_c4 = 1e18, best_c8 = 1e18, best_c16 = 1e18;
        long long found_c48_free = 0, found_c16_free = 0;
        #pragma omp parallel for schedule(dynamic) reduction(min:best_c4,best_c8,best_c16) reduction(+:found_c48_free,found_c16_free,sa_total_moves)
        for (int r = 0; r < restarts; ++r) {
            mt19937_64 rng(0x517cc1b727220a95ULL ^ (uint64_t)(n * 10007 + r * 65537));
            SACubic G;
            G.init_random(n, rng);
            long long c4 = G.count_even(4);
            long long c8 = (c4 <= 3) ? G.count_even(8) : 999;
            long long score = c4 * 1000 + c8 * 10;
            for (int step = 0; step < sa_steps; ++step) {
                ++sa_total_moves;
                int e1 = (int)(rng() % G.edges.size());
                int e2 = (int)(rng() % G.edges.size());
                if (e1 == e2) continue;
                int u1 = G.edges[e1].first, v1 = G.edges[e1].second;
                int u2 = G.edges[e2].first, v2 = G.edges[e2].second;
                if (u1 == u2 || u1 == v2 || v1 == u2 || v1 == v2) continue;
                if (rng() & 1) swap(u2, v2);
                if (G.has_edge(u1, u2) || G.has_edge(v1, v2)) continue;

                G.repl(u1, v1, u2); G.repl(u2, v2, u1);
                G.repl(v1, u1, v2); G.repl(v2, u2, v1);

                long long nc4 = G.count_even(4);
                long long nc8 = (nc4 == 0) ? G.count_even(8) : (nc4 <= 3 ? G.count_even(8, 200) : 999);
                long long nscore = nc4 * 1000 + nc8 * 10;
                double temp = 2.0 * (1.0 - (double)step / sa_steps) + 0.05;
                if (nscore <= score || (double)(rng() % 10000) / 10000.0 < exp((score - nscore) / temp)) {
                    G.edges[e1] = {u1, u2};
                    G.edges[e2] = {v1, v2};
                    c4 = nc4; c8 = nc8; score = nscore;
                    if (c4 < best_c4) best_c4 = c4;
                    if (c4 == 0 && c8 < best_c8) best_c8 = c8;
                    if (c4 == 0 && c8 == 0) {
                        ++found_c48_free;
                        long long c16 = G.count_even(16, 200);
                        if (c16 < best_c16) best_c16 = c16;
                        if (c16 == 0) {
                            ++found_c16_free;
                            #pragma omp critical
                            cout << "  [ALERT] {4,8,16}-FREE CUBIC GRAPH FOUND AT n=" << n << "!\n";
                        }
                    }
                } else {
                    G.repl(u1, u2, v1); G.repl(u2, u1, v2);
                    G.repl(v1, v2, u1); G.repl(v2, v1, u2);
                }
            }
        }
        sa_c16_free += found_c16_free;
        cout << "SA Cubic n=" << setw(2) << n << ": restarts=" << restarts
             << " best_C4=" << best_c4
             << " best_C8(C4=0)=" << (best_c8 < 1e17 ? to_string(best_c8) : "N/A")
             << " {4,8}-free_hits=" << found_c48_free
             << " min_C16=" << (best_c16 < 1e17 ? to_string(best_c16) : "N/A")
             << " {4,8,16}-free=" << found_c16_free << "\n";
    }

    auto t1 = chrono::steady_clock::now();
    double sec = chrono::duration<double>(t1 - t0).count();
    cout << "\nSUMMARY: cayley_checked=" << tot_checked
         << " cayley_no_{4,8,16,32}=" << tot_no32
         << " sa_moves=" << sa_total_moves
         << " sa_no_{4,8,16}=" << sa_c16_free
         << " elapsed=" << fixed << setprecision(2) << sec << "s\n";
    return 0;
}
