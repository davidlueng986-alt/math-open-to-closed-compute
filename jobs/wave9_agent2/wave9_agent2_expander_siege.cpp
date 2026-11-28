#include <array>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <mutex>
#include <omp.h>
#include <queue>
#include <random>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

using namespace std;

struct Mat2 {
    int a, b, c, d;
    bool operator==(const Mat2& o) const {
        return a == o.a && b == o.b && c == o.c && d == o.d;
    }
};

struct Mat2Hash {
    size_t operator()(const Mat2& m) const {
        uint64_t h = (uint64_t)m.a;
        h = h * 1000003ULL + (uint64_t)m.b;
        h = h * 1000003ULL + (uint64_t)m.c;
        h = h * 1000003ULL + (uint64_t)m.d;
        return (size_t)(h ^ (h >> 33));
    }
};

inline Mat2 norm_psl(int a, int b, int c, int d, int p) {
    a %= p; if (a < 0) a += p;
    b %= p; if (b < 0) b += p;
    c %= p; if (c < 0) c += p;
    d %= p; if (d < 0) d += p;
    int first = a ? a : (b ? b : (c ? c : d));
    if (first > (p - 1) / 2) {
        a = (p - a) % p;
        b = (p - b) % p;
        c = (p - c) % p;
        d = (p - d) % p;
    }
    return {a, b, c, d};
}

inline Mat2 mul_psl(const Mat2& x, const Mat2& y, int p) {
    return norm_psl(
        x.a * y.a + x.b * y.c,
        x.a * y.b + x.b * y.d,
        x.c * y.a + x.d * y.c,
        x.c * y.b + x.d * y.d,
        p
    );
}

inline Mat2 inv_psl(const Mat2& x, int p) {
    return norm_psl(x.d, -x.b, -x.c, x.a, p);
}

inline bool is_id(const Mat2& x) {
    return x.a == 1 && x.b == 0 && x.c == 0 && x.d == 1;
}

int compute_girth(const vector<array<int, 3>>& adj) {
    int n = (int)adj.size();
    vector<int> dist(n, -1), parent(n, -1);
    queue<int> q;
    dist[0] = 0;
    q.push(0);
    int best = 1e9;
    while (!q.empty()) {
        int u = q.front();
        q.pop();
        if (dist[u] * 2 + 1 >= best) break;
        for (int v : adj[u]) {
            if (dist[v] == -1) {
                dist[v] = dist[u] + 1;
                parent[v] = u;
                q.push(v);
            } else if (v != parent[u]) {
                best = min(best, dist[u] + dist[v] + 1);
            }
        }
    }
    return best;
}

int find_shortest_pow2_cycle(const vector<array<int, 3>>& adj, int max_L, uint64_t node_budget) {
    int n = (int)adj.size();
    vector<int> dist(n, -1);
    queue<int> q;
    dist[0] = 0;
    q.push(0);
    while (!q.empty()) {
        int u = q.front(); q.pop();
        for (int v : adj[u]) {
            if (dist[v] == -1) {
                dist[v] = dist[u] + 1;
                q.push(v);
            }
        }
    }

    vector<uint8_t> vis(n, 0);
    for (int L = 4; L <= min(n, max_L); L <<= 1) {
        fill(vis.begin(), vis.end(), 0);
        vis[0] = 1;
        uint64_t nodes = 0;
        bool found = false;

        auto dfs = [&](auto& self, int u, int depth) -> bool {
            if (++nodes > node_budget) return false;
            int rem = L - depth;
            if (dist[u] > rem) return false;
            if (depth == L - 1) {
                for (int v : adj[u]) if (v == 0) return true;
                return false;
            }
            for (int v : adj[u]) {
                if (!vis[v]) {
                    vis[v] = 1;
                    if (self(self, v, depth + 1)) return true;
                    vis[v] = 0;
                    if (nodes > node_budget) return false;
                }
            }
            return false;
        };

        for (int v : adj[0]) {
            vis[v] = 1;
            if (dfs(dfs, v, 1)) {
                found = true;
                break;
            }
            vis[v] = 0;
        }
        if (found) return L;
    }
    return 0;
}

bool build_psl_cayley(int p, const vector<Mat2>& gens, vector<array<int, 3>>& adj, int max_n) {
    if (gens.size() != 3) return false;
    Mat2 id = {1, 0, 0, 1};
    unordered_map<Mat2, int, Mat2Hash> idx;
    idx.reserve(min(max_n, 4096));
    vector<Mat2> elems;
    elems.reserve(min(max_n, 4096));
    idx[id] = 0;
    elems.push_back(id);
    for (size_t head = 0; head < elems.size(); ++head) {
        Mat2 u = elems[head];
        for (int i = 0; i < 3; ++i) {
            Mat2 v = mul_psl(u, gens[i], p);
            if (idx.find(v) == idx.end()) {
                if ((int)elems.size() >= max_n) return false;
                int nid = (int)elems.size();
                idx[v] = nid;
                elems.push_back(v);
            }
        }
    }
    int n = (int)elems.size();
    adj.resize(n);
    for (int u = 0; u < n; ++u) {
        for (int i = 0; i < 3; ++i) {
            adj[u][i] = idx[mul_psl(elems[u], gens[i], p)];
        }
        if (adj[u][0] == u || adj[u][1] == u || adj[u][2] == u) return false;
        if (adj[u][0] == adj[u][1] || adj[u][0] == adj[u][2] || adj[u][1] == adj[u][2]) return false;
    }
    return true;
}

vector<Mat2> get_psl_involutions(int p) {
    vector<Mat2> invs;
    set<tuple<int,int,int,int>> seen;
    for (int a = 0; a < p; ++a) {
        int d = (p - a) % p;
        int rhs = (p - ((1 + a * a) % p)) % p;
        for (int b = 0; b < p; ++b) {
            if (b == 0) {
                if (rhs == 0) {
                    for (int c = 0; c < p; ++c) {
                        Mat2 m = norm_psl(a, b, c, d, p);
                        auto key = make_tuple(m.a, m.b, m.c, m.d);
                        if (!is_id(m) && seen.insert(key).second) invs.push_back(m);
                    }
                }
            } else {
                int inv_b = 1, base = b, exp = p - 2;
                while (exp) {
                    if (exp & 1) inv_b = (inv_b * base) % p;
                    base = (base * base) % p;
                    exp >>= 1;
                }
                int c = (rhs * inv_b) % p;
                Mat2 m = norm_psl(a, b, c, d, p);
                auto key = make_tuple(m.a, m.b, m.c, m.d);
                if (!is_id(m) && seen.insert(key).second) invs.push_back(m);
            }
        }
    }
    return invs;
}

int main(int argc, char** argv) {
    int max_p = (argc > 1) ? stoi(argv[1]) : 37;
    int samples_per_p = (argc > 2) ? stoi(argv[2]) : 500;
    int max_L = (argc > 3) ? stoi(argv[3]) : 64;

    vector<int> primes = {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43};
    cout << "=== Wave 9 Agent 2: Non-Solvable Cubic Cayley Expander Siege (PSL(2,p)) ===" << endl;
    cout << "Threads: " << omp_get_max_threads() << ", max_p=" << max_p
         << ", samples_per_p=" << samples_per_p << ", max_L=" << max_L << endl;

    map<pair<int, int>, int> girth_pow2_hist;
    map<int, int> girth_counts;
    int total_tested = 0;
    int total_unresolved = 0;
    int max_girth_seen = 0;
    int max_min_pow2 = 0;
    mutex mtx;

    for (int p : primes) {
        if (p > max_p) break;
        int psl_order = (p * (p * p - 1)) / 2;
        auto invs = get_psl_involutions(p);
        int n_invs = (int)invs.size();

        vector<Mat2> non_invs;
        mt19937 rng_init(12345 + p);
        while ((int)non_invs.size() < min(n_invs * 2, 1000)) {
            int a = rng_init() % p, b = rng_init() % p, c = rng_init() % p;
            if (a == 0) continue;
            int inv_a = 1, base = a, exp = p - 2;
            while (exp) { if (exp & 1) inv_a = (inv_a * base) % p; base = (base * base) % p; exp >>= 1; }
            int d = ((1 + b * c) % p * inv_a) % p;
            Mat2 m = norm_psl(a, b, c, d, p);
            if (!is_id(m) && !(mul_psl(m, m, p) == Mat2{1,0,0,1})) {
                non_invs.push_back(m);
            }
        }

        int local_tested = 0, local_max_g = 0, local_max_L = 0, local_unres = 0;

        #pragma omp parallel for schedule(dynamic)
        for (int s = 0; s < samples_per_p; ++s) {
            mt19937 rng(987654321U ^ (uint32_t)(p * 100003 + s * 7919));
            vector<Mat2> gens(3);
            if (s % 2 == 0) {
                int i0 = 0;
                int i1 = rng() % n_invs;
                int i2 = rng() % n_invs;
                if (i1 == i0 || i2 == i0 || i1 == i2) continue;
                gens = {invs[i0], invs[i1], invs[i2]};
            } else {
                Mat2 b = invs[0];
                Mat2 a = non_invs[rng() % non_invs.size()];
                Mat2 ai = inv_psl(a, p);
                if (a == b || ai == b || a == ai) continue;
                gens = {a, ai, b};
            }

            vector<array<int, 3>> adj;
            if (!build_psl_cayley(p, gens, adj, psl_order + 1)) continue;
            int n = (int)adj.size();
            if (n < 12) continue;

            int g = compute_girth(adj);
            int L = find_shortest_pow2_cycle(adj, max_L, 2000000ULL);

            lock_guard<mutex> lk(mtx);
            total_tested++;
            local_tested++;
            girth_counts[g]++;
            girth_pow2_hist[{g, L}]++;
            if (g > max_girth_seen) max_girth_seen = g;
            if (g > local_max_g) local_max_g = g;
            if (L == 0) {
                total_unresolved++;
                local_unres++;
                cout << "[ALERT!] Unresolved/potential counterexample in PSL(2," << p
                     << "), |G|=" << n << ", girth=" << g << endl;
            } else {
                if (L > max_min_pow2) max_min_pow2 = L;
                if (L > local_max_L) local_max_L = L;
            }
        }
        cout << "PSL(2," << p << ") [order=" << psl_order << ", #invs=" << n_invs
             << "]: tested=" << local_tested << ", max_girth=" << local_max_g
             << ", max_min_pow2=" << local_max_L << ", unresolved=" << local_unres << endl;
    }

    cout << "\n=== SUMMARY ===" << endl;
    cout << "Total cubic Cayley expanders tested: " << total_tested << endl;
    cout << "Max girth observed: " << max_girth_seen << endl;
    cout << "Max shortest 2^k-cycle observed: " << max_min_pow2 << endl;
    cout << "Unresolved (no 2^k <= " << max_L << "): " << total_unresolved << endl;
    cout << "Distribution (girth -> {min_pow2: count}):" << endl;
    for (auto& [g, cnt] : girth_counts) {
        cout << "  girth " << g << " (n=" << cnt << "):";
        for (auto& [k, v] : girth_pow2_hist) {
            if (k.first == g) cout << " L=" << k.second << ":" << v;
        }
        cout << endl;
    }
    return 0;
}
