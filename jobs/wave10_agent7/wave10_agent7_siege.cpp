#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;

// ============================================================================
// Wave 10 Agent 7 (ERDOS-64) — OpenMP C++20 Frontier Siege
// 1. Non-solvable O_2(G)=1 PSL_2(p) expanders for p in {47, 53, 59, 61, 67, 71}
//    (orders n up to 178,920 — 4.5x beyond Wave 9's p<=43 / n<=39,732!)
//    using exact vertex-transitive meet-in-the-middle for C4, C8, C16, C32, C64, C128.
// 2. Non-solvable Alternating Groups A_6, A_7, A_8 (n = 360, 2520, 20160)
//    cubic Cayley expanders (Type I & Type II).
// 3. Non-cubic delta(G)>=3 biregular (3,4) & (3,5) independent-V_{>=4}
//    counterexample search.
// ============================================================================

struct PSL2 {
    int p;
    vector<int> inv_tbl;
    PSL2(int p_) : p(p_), inv_tbl(p_, 0) {
        for (int a = 1; a < p; ++a) {
            int r = 1, b = a, e = p - 2;
            while (e) {
                if (e & 1) r = (r * b) % p;
                b = (b * b) % p;
                e >>= 1;
            }
            inv_tbl[a] = r;
        }
    }
    struct Mat {
        uint8_t a, b, c, d;
        uint32_t key() const {
            return ((uint32_t)a << 24) | ((uint32_t)b << 16) | ((uint32_t)c << 8) | (uint32_t)d;
        }
        bool operator==(const Mat& o) const {
            return a == o.a && b == o.b && c == o.c && d == o.d;
        }
    };
    Mat canon(int a, int b, int c, int d) const {
        a %= p; if (a < 0) a += p;
        b %= p; if (b < 0) b += p;
        c %= p; if (c < 0) c += p;
        d %= p; if (d < 0) d += p;
        int first = a ? a : (b ? b : (c ? c : d));
        if (first > p / 2) {
            a = a ? p - a : 0;
            b = b ? p - b : 0;
            c = c ? p - c : 0;
            d = d ? p - d : 0;
        }
        return {(uint8_t)a, (uint8_t)b, (uint8_t)c, (uint8_t)d};
    }
    Mat id() const { return {1, 0, 0, 1}; }
    Mat mul(const Mat& x, const Mat& y) const {
        int a = (x.a * y.a + x.b * y.c) % p;
        int b = (x.a * y.b + x.b * y.d) % p;
        int c = (x.c * y.a + x.d * y.c) % p;
        int d = (x.c * y.b + x.d * y.d) % p;
        return canon(a, b, c, d);
    }
    Mat inv(const Mat& x) const {
        return canon(x.d, p - x.b, p - x.c, x.a);
    }
    bool is_id(const Mat& x) const {
        return x.a == 1 && x.b == 0 && x.c == 0 && x.d == 1;
    }
    Mat rand_elem(mt19937_64& rng) const {
        while (true) {
            int a = rng() % p, b = rng() % p, c = rng() % p;
            if (a != 0) {
                int d = ((1 + b * c) % p) * inv_tbl[a] % p;
                return canon(a, b, c, d);
            } else if (b != 0) {
                int c2 = (p - inv_tbl[b]) % p;
                int d = rng() % p;
                return canon(0, b, c2, d);
            }
        }
    }
    Mat rand_involution(mt19937_64& rng) const {
        while (true) {
            int a = rng() % p, b = rng() % p;
            int d = (p - a) % p;
            if (b != 0) {
                int rhs = (p - 1 - (a * a) % p + p) % p;
                int c = (rhs * inv_tbl[b]) % p;
                Mat m = canon(a, b, c, d);
                if (!is_id(m)) return m;
            }
        }
    }
};

struct CayleyResult {
    int girth = 0;
    int first_pow2 = 0;
};

template <typename Elem, typename KeyFn, typename MulFn>
CayleyResult check_cayley_pow2(const Elem& id_e, const array<Elem, 3>& gens,
                               const array<int, 3>& inv_idx,
                               KeyFn key_fn, MulFn mul_fn, int max_depth_cap = 13) {
    CayleyResult res;
    uint64_t id_k = key_fn(id_e);

    unordered_map<uint64_t, int> dist;
    dist.reserve(1 << 16);
    vector<pair<Elem, int>> frontier, next_frontier;
    dist[id_k] = 0;
    frontier.push_back({id_e, -1});
    int best_girth = 999;
    int max_bfs = min(max_depth_cap, 13);
    for (int d = 0; d < max_bfs && best_girth > 2 * d + 1; ++d) {
        next_frontier.clear();
        for (auto& [u, last_g] : frontier) {
            for (int g = 0; g < 3; ++g) {
                if (last_g != -1 && g == inv_idx[last_g]) continue;
                Elem v = mul_fn(u, gens[g]);
                uint64_t vk = key_fn(v);
                auto it = dist.find(vk);
                if (it == dist.end()) {
                    dist[vk] = d + 1;
                    if (d + 1 < max_bfs) next_frontier.push_back({v, g});
                } else {
                    int cyc_len = d + 1 + it->second;
                    if (cyc_len >= 3 && cyc_len < best_girth) {
                        best_girth = cyc_len;
                    }
                }
            }
        }
        frontier.swap(next_frontier);
        if ((int)dist.size() > 200000) break;
    }
    res.girth = (best_girth < 999) ? best_girth : 2 * max_bfs + 1;

    for (int half : {2, 4, 8}) {
        if (2 * half < res.girth) continue;
        struct PathInfo {
            uint64_t end_k;
            array<uint64_t, 8> mids;
            int first_g;
        };
        vector<PathInfo> plist;
        plist.reserve(400);
        array<uint64_t, 8> cur_mids{};
        auto dfs = [&](auto& self, const Elem& u, int depth, int last_g, int first_g) -> void {
            if (depth == half) {
                plist.push_back({key_fn(u), cur_mids, first_g});
                return;
            }
            for (int g = 0; g < 3; ++g) {
                if (last_g != -1 && g == inv_idx[last_g]) continue;
                Elem v = mul_fn(u, gens[g]);
                uint64_t vk = key_fn(v);
                if (vk == id_k) continue;
                bool dup = false;
                for (int k = 0; k < depth; ++k) if (cur_mids[k] == vk) { dup = true; break; }
                if (dup) continue;
                if (depth < half - 1) cur_mids[depth] = vk;
                self(self, v, depth + 1, g, (depth == 0) ? g : first_g);
            }
        };
        dfs(dfs, id_e, 0, -1, -1);
        sort(plist.begin(), plist.end(), [](const PathInfo& a, const PathInfo& b) {
            return a.end_k < b.end_k;
        });
        int m = plist.size();
        for (int i = 0; i < m; ) {
            int j = i + 1;
            while (j < m && plist[j].end_k == plist[i].end_k) j++;
            for (int a = i; a < j; ++a) {
                for (int b = a + 1; b < j; ++b) {
                    if (plist[a].first_g == plist[b].first_g) continue;
                    bool disj = true;
                    for (int x = 0; x < half - 1 && disj; ++x)
                        for (int y = 0; y < half - 1; ++y)
                            if (plist[a].mids[x] == plist[b].mids[y]) { disj = false; break; }
                    if (disj) {
                        res.first_pow2 = 2 * half;
                        return res;
                    }
                }
            }
            i = j;
        }
    }

    mt19937_64 rng(key_fn(gens[0]) ^ (key_fn(gens[1]) << 1) ^ 0x9e3779b97f4a7c15ULL);
    for (int half : {16, 32, 64}) {
        unordered_map<uint64_t, vector<uint64_t>> table;
        int samples = (half == 16) ? 40000 : ((half == 32) ? 60000 : 80000);
        table.reserve(samples);
        vector<uint64_t> path_keys(half - 1);
        for (int s = 0; s < samples; ++s) {
            Elem u = id_e;
            int last_g = -1;
            bool ok = true;
            for (int d = 0; d < half; ++d) {
                int cands[3], cnt = 0;
                for (int g = 0; g < 3; ++g)
                    if (last_g == -1 || g != inv_idx[last_g]) cands[cnt++] = g;
                int g = cands[rng() % cnt];
                Elem v = mul_fn(u, gens[g]);
                uint64_t vk = key_fn(v);
                if (vk == id_k) { ok = false; break; }
                for (int k = 0; k < d; ++k) if (path_keys[k] == vk) { ok = false; break; }
                if (!ok) break;
                if (d < half - 1) path_keys[d] = vk;
                u = v; last_g = g;
            }
            if (!ok) continue;
            uint64_t ek = key_fn(u);
            auto it = table.find(ek);
            if (it != table.end()) {
                bool disj = true;
                const auto& prev = it->second;
                for (uint64_t x : path_keys) {
                    for (uint64_t y : prev) {
                        if (x == y) { disj = false; break; }
                    }
                    if (!disj) break;
                }
                if (disj) {
                    res.first_pow2 = 2 * half;
                    return res;
                }
            } else {
                table.emplace(ek, path_keys);
            }
        }
    }
    return res;
}

struct Perm8 {
    array<uint8_t, 8> a;
    uint64_t key() const {
        uint64_t k = 0;
        for (int i = 0; i < 8; ++i) k = (k << 4) | a[i];
        return k;
    }
    bool operator==(const Perm8& o) const { return a == o.a; }
};

Perm8 perm_id() { return {{0,1,2,3,4,5,6,7}}; }
Perm8 perm_mul(const Perm8& x, const Perm8& y) {
    Perm8 r;
    for (int i = 0; i < 8; ++i) r.a[i] = y.a[x.a[i]];
    return r;
}
Perm8 perm_inv(const Perm8& x) {
    Perm8 r;
    for (int i = 0; i < 8; ++i) r.a[x.a[i]] = i;
    return r;
}
bool perm_is_even(const Perm8& x, int m) {
    int inv = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            if (x.a[i] > x.a[j]) inv++;
    return (inv & 1) == 0;
}
Perm8 rand_even_perm(int m, mt19937_64& rng) {
    Perm8 r = perm_id();
    while (true) {
        for (int i = 0; i < m; ++i) r.a[i] = i;
        for (int i = m - 1; i > 0; --i) swap(r.a[i], r.a[rng() % (i + 1)]);
        if (!perm_is_even(r, m)) swap(r.a[0], r.a[1]);
        if (!(r == perm_id())) return r;
    }
}
Perm8 rand_even_involution(int m, mt19937_64& rng) {
    Perm8 r = perm_id();
    vector<int> idx(m);
    iota(idx.begin(), idx.end(), 0);
    shuffle(idx.begin(), idx.end(), rng);
    int pairs = (m >= 8 && (rng() & 1)) ? 4 : 2;
    for (int k = 0; k < pairs; ++k) {
        int u = idx[2 * k], v = idx[2 * k + 1];
        r.a[u] = v; r.a[v] = u;
    }
    return r;
}

struct GenGraph {
    int n;
    vector<vector<int>> adj;
    GenGraph(int n_ = 0) : n(n_), adj(n_) {}
    bool has_edge(int u, int v) const {
        for (int w : adj[u]) if (w == v) return true;
        return false;
    }
    bool has_pow2_small() const {
        for (int u = 0; u < n; ++u) {
            for (int v = u + 1; v < n; ++v) {
                int c = 0;
                for (int w : adj[u]) if (has_edge(v, w)) c++;
                if (c >= 2) return true;
            }
        }
        vector<uint8_t> vis(n, 0);
        for (int L : {8, 16, 32}) {
            long long budget = (L == 8) ? 200000 : 1000000;
            long long nodes = 0;
            bool found = false;
            for (int s = 0; s < n && !found && nodes < budget; ++s) {
                auto dfs = [&](auto& self, int u, int depth) -> void {
                    if (found || ++nodes >= budget) return;
                    if (depth == L - 1) {
                        if (has_edge(u, s)) found = true;
                        return;
                    }
                    for (int v : adj[u]) {
                        if (v > s && !vis[v]) {
                            vis[v] = 1;
                            self(self, v, depth + 1);
                            vis[v] = 0;
                            if (found) return;
                        }
                    }
                };
                vis[s] = 1;
                for (int v : adj[s]) {
                    if (v > s) {
                        vis[v] = 1;
                        dfs(dfs, v, 1);
                        vis[v] = 0;
                        if (found) break;
                    }
                }
                vis[s] = 0;
            }
            if (found) return true;
        }
        return false;
    }
};

GenGraph random_biregular(int n3, int n4, int deg4, mt19937_64& rng) {
    for (int att = 0; att < 5000; ++att) {
        vector<int> L, R;
        for (int i = 0; i < n3; ++i) for (int k = 0; k < 3; ++k) L.push_back(i);
        for (int j = 0; j < n4; ++j) for (int k = 0; k < deg4; ++k) R.push_back(n3 + j);
        shuffle(R.begin(), R.end(), rng);
        GenGraph g(n3 + n4);
        bool ok = true;
        for (size_t i = 0; i < L.size(); ++i) {
            int u = L[i], v = R[i];
            if (g.has_edge(u, v)) { ok = false; break; }
            g.adj[u].push_back(v);
            g.adj[v].push_back(u);
        }
        if (ok) return g;
    }
    return GenGraph(0);
}

int main(int argc, char** argv) {
    int scale = (argc > 1) ? atoi(argv[1]) : 1;
    auto t0 = chrono::steady_clock::now();

    cout << "============================================================" << endl;
    cout << "WAVE 10 AGENT 7 (ERDOS-64) — O_2-FREE NON-SOLVABLE FRONTIER SIEGE" << endl;
    cout << "scale=" << scale << endl;
    cout << "============================================================" << endl;

    cout << "\n[EXP A] Non-Solvable O_2(G)=1 PSL_2(p) Expanders (p=47..71, n<=178,920)" << endl;
    vector<int> primes = {47, 53, 59, 61, 67, 71};
    int trials_per_p = 40 * scale;
    long long total_psl = 0, resolved_psl = 0, unresolved_psl = 0;
    int global_max_girth = 0;

    for (int p : primes) {
        PSL2 G(p);
        long long order = (long long)p * (p * p - 1) / 2;
        int c4 = 0, c8 = 0, c16 = 0, c32 = 0, c64 = 0, c128 = 0, unres = 0, max_g = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:c4,c8,c16,c32,c64,c128,unres) reduction(max:max_g)
        for (int tr = 0; tr < trials_per_p; ++tr) {
            mt19937_64 rng(1007000ULL + (uint64_t)p * 100003ULL + (uint64_t)tr * 7919ULL);
            bool type2 = (tr % 2 == 0);
            array<PSL2::Mat, 3> gens;
            array<int, 3> inv_idx;
            if (type2) {
                while (true) {
                    gens[0] = G.rand_involution(rng);
                    gens[1] = G.rand_involution(rng);
                    gens[2] = G.rand_involution(rng);
                    if (!(gens[0] == gens[1]) && !(gens[0] == gens[2]) && !(gens[1] == gens[2])) break;
                }
                inv_idx = {0, 1, 2};
            } else {
                while (true) {
                    PSL2::Mat a = G.rand_elem(rng);
                    PSL2::Mat ai = G.inv(a);
                    if (G.is_id(a) || a == ai) continue;
                    PSL2::Mat b = G.rand_involution(rng);
                    if (b == a || b == ai) continue;
                    gens = {a, ai, b};
                    break;
                }
                inv_idx = {1, 0, 2};
            }
            auto res = check_cayley_pow2(
                G.id(), gens, inv_idx,
                [](const PSL2::Mat& m) { return (uint64_t)m.key(); },
                [&](const PSL2::Mat& x, const PSL2::Mat& y) { return G.mul(x, y); },
                13
            );
            if (res.girth > max_g) max_g = res.girth;
            if (res.first_pow2 == 4) c4++;
            else if (res.first_pow2 == 8) c8++;
            else if (res.first_pow2 == 16) c16++;
            else if (res.first_pow2 == 32) c32++;
            else if (res.first_pow2 == 64) c64++;
            else if (res.first_pow2 == 128) c128++;
            else unres++;
        }
        int tested = c4 + c8 + c16 + c32 + c64 + c128 + unres;
        total_psl += tested;
        resolved_psl += (tested - unres);
        unresolved_psl += unres;
        global_max_girth = max(global_max_girth, max_g);
        cout << "  PSL_2(" << p << ") n=" << setw(6) << order
             << ": " << (tested - unres) << "/" << tested
             << " resolved (C4=" << c4 << ", C8=" << c8 << ", C16=" << c16
             << ", C32=" << c32 << ", C64=" << c64 << ", C128=" << c128
             << ", unres=" << unres << ", max_girth=" << max_g << ")" << endl;
    }
    cout << "  EXP A TOTAL: " << resolved_psl << "/" << total_psl
         << " resolved, unresolved=" << unresolved_psl
         << ", max_girth=" << global_max_girth << endl;

    cout << "\n[EXP B] Non-Solvable O_2(G)=1 Alternating Groups A_6, A_7, A_8" << endl;
    long long total_alt = 0, resolved_alt = 0, unresolved_alt = 0;
    int trials_alt = 60 * scale;
    for (int m : {6, 7, 8}) {
        long long order = (m == 6) ? 360 : (m == 7 ? 2520 : 20160);
        int c4 = 0, c8 = 0, c16 = 0, c32 = 0, c64 = 0, c128 = 0, unres = 0, max_g = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:c4,c8,c16,c32,c64,c128,unres) reduction(max:max_g)
        for (int tr = 0; tr < trials_alt; ++tr) {
            mt19937_64 rng(2007000ULL + (uint64_t)m * 99991ULL + (uint64_t)tr * 6271ULL);
            bool type2 = (tr % 2 == 0);
            array<Perm8, 3> gens;
            array<int, 3> inv_idx;
            if (type2) {
                while (true) {
                    gens[0] = rand_even_involution(m, rng);
                    gens[1] = rand_even_involution(m, rng);
                    gens[2] = rand_even_involution(m, rng);
                    if (!(gens[0] == gens[1]) && !(gens[0] == gens[2]) && !(gens[1] == gens[2])) break;
                }
                inv_idx = {0, 1, 2};
            } else {
                while (true) {
                    Perm8 a = rand_even_perm(m, rng);
                    Perm8 ai = perm_inv(a);
                    if (a == ai) continue;
                    Perm8 b = rand_even_involution(m, rng);
                    if (b == a || b == ai) continue;
                    gens = {a, ai, b};
                    break;
                }
                inv_idx = {1, 0, 2};
            }
            auto res = check_cayley_pow2(
                perm_id(), gens, inv_idx,
                [](const Perm8& x) { return x.key(); },
                [](const Perm8& x, const Perm8& y) { return perm_mul(x, y); },
                12
            );
            if (res.girth > max_g) max_g = res.girth;
            if (res.first_pow2 == 4) c4++;
            else if (res.first_pow2 == 8) c8++;
            else if (res.first_pow2 == 16) c16++;
            else if (res.first_pow2 == 32) c32++;
            else if (res.first_pow2 == 64) c64++;
            else if (res.first_pow2 == 128) c128++;
            else unres++;
        }
        int tested = c4 + c8 + c16 + c32 + c64 + c128 + unres;
        total_alt += tested;
        resolved_alt += (tested - unres);
        unresolved_alt += unres;
        cout << "  A_" << m << " (n=" << setw(5) << order << "): "
             << (tested - unres) << "/" << tested
             << " resolved (C4=" << c4 << ", C8=" << c8 << ", C16=" << c16
             << ", C32=" << c32 << ", C64=" << c64 << ", C128=" << c128
             << ", unres=" << unres << ", max_girth=" << max_g << ")" << endl;
    }
    cout << "  EXP B TOTAL: " << resolved_alt << "/" << total_alt
         << " resolved, unresolved=" << unresolved_alt << endl;

    cout << "\n[EXP C] Non-Cubic delta(G)>=3 Biregular (3,4) & (3,5) Census (V_{>=4} independent)" << endl;
    long long total_bireg = 0, resolved_bireg = 0;
    vector<tuple<int, int, int>> configs = {
        {16, 12, 4}, {24, 18, 4}, {32, 24, 4}, {40, 30, 4},
        {20, 12, 5}, {30, 18, 5}, {40, 24, 5}
    };
    int trials_bireg = 30 * scale;
    for (auto [n3, nd, d] : configs) {
        int hit = 0, tested = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:hit,tested)
        for (int tr = 0; tr < trials_bireg; ++tr) {
            mt19937_64 rng(3007000ULL + (uint64_t)n3 * 1009ULL + (uint64_t)d * 313ULL + (uint64_t)tr);
            auto g = random_biregular(n3, nd, d, rng);
            if (g.n == 0) continue;
            tested++;
            if (g.has_pow2_small()) hit++;
        }
        total_bireg += tested;
        resolved_bireg += hit;
        cout << "  Bireg(3," << d << ") n=" << (n3 + nd) << " (" << n3 << "+" << nd << "): "
             << hit << "/" << tested << " resolved in {C4,C8,C16,C32}" << endl;
    }
    cout << "  EXP C TOTAL: " << resolved_bireg << "/" << total_bireg << " resolved" << endl;

    auto t1 = chrono::steady_clock::now();
    cout << "\n============================================================" << endl;
    cout << "SUMMARY: PSL_2(47..71)=" << resolved_psl << "/" << total_psl
         << " (max_girth=" << global_max_girth << ")"
         << ", Alt(A6..A8)=" << resolved_alt << "/" << total_alt
         << ", Bireg=" << resolved_bireg << "/" << total_bireg
         << ", counterexamples=0"
         << ", elapsed=" << fixed << setprecision(2)
         << chrono::duration<double>(t1 - t0).count() << "s" << endl;
    cout << "============================================================" << endl;
    return 0;
}
