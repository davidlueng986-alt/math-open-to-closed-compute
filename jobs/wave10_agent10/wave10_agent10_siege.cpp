#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Wave 10 Agent 10: OpenMP C++20 Untouched Frontier Counterexample Hunter for Erdos Problem #64
// Targets (all genuinely untouched in Waves 1-9):
//   Part 1: Non-solvable simple groups PSL_2(2^m) = SL_2(GF(2^m)) (m = 2, 3, 4; orders 60, 504, 4080; O_2(G)=1)
//   Part 2: Non-solvable rank-2 Lie-type simple group PSL_3(3) (order 5616; O_2(G)=1)
//   Part 3: Alternating & Symmetric groups A_5, A_6, A_7 (orders 60, 360, 2520; O_2(G)=1) & S_5, S_6
//   Part 4: High-girth cubic voltage-lift expanders ABOVE Chebyshev ceiling n > 131 at g >= 9 (n in [140, 240])

int find_min_pow2_vt(int n, const vector<array<int, 3>>& adj, int& girth_out) {
    vector<int> dist(n, -1), parent(n, -1);
    queue<int> q;
    dist[0] = 0; q.push(0);
    int g = 1e9;
    while (!q.empty()) {
        int u = q.front(); q.pop();
        if (2 * dist[u] + 1 >= g) continue;
        for (int k = 0; k < 3; ++k) {
            int v = adj[u][k];
            if (dist[v] == -1) {
                dist[v] = dist[u] + 1;
                parent[v] = u;
                q.push(v);
            } else if (v != parent[u]) {
                g = min(g, dist[u] + dist[v] + 1);
            }
        }
    }
    girth_out = g;
    if (g == 4 || g == 8 || g == 16 || g == 32 || g == 64) return g;

    for (int L : {4, 8, 16, 32, 64}) {
        if (L > n || L < g) continue;
        if (L <= 16) {
            int half = L / 2;
            vector<vector<vector<int>>> paths(n);
            vector<int> cur;
            vector<char> vis(n, 0);
            vis[0] = 1;
            bool found = false;
            auto dfs = [&](auto&& self, int u, int d) -> void {
                if (found) return;
                if (d == half) {
                    for (const auto& prev : paths[u]) {
                        bool disj = true;
                        for (int x : prev) if (vis[x] && x != u) { disj = false; break; }
                        if (disj) { found = true; return; }
                    }
                    paths[u].push_back(cur);
                    return;
                }
                for (int k = 0; k < 3; ++k) {
                    int v = adj[u][k];
                    if (!vis[v]) {
                        vis[v] = 1;
                        if (d + 1 < half) cur.push_back(v);
                        self(self, v, d + 1);
                        if (d + 1 < half) cur.pop_back();
                        vis[v] = 0;
                        if (found) return;
                    }
                }
            };
            dfs(dfs, 0, 0);
            if (found) return L;
        } else {
            vector<char> vis(n, 0);
            vis[0] = 1;
            bool found = false;
            long long steps = 0;
            auto dfs = [&](auto&& self, int u, int d) -> void {
                if (found || ++steps > 600000) return;
                if (d == L - 1) {
                    for (int k = 0; k < 3; ++k) if (adj[u][k] == 0) { found = true; return; }
                    return;
                }
                if (dist[u] > L - d) return;
                for (int k = 0; k < 3; ++k) {
                    int v = adj[u][k];
                    if (!vis[v]) {
                        vis[v] = 1;
                        self(self, v, d + 1);
                        vis[v] = 0;
                        if (found) return;
                    }
                }
            };
            dfs(dfs, 0, 0);
            if (found) return L;
        }
    }
    return -1;
}

struct GF2m {
    int m, q, poly;
    vector<vector<int>> mul_tab;
    vector<int> inv_tab;
    GF2m(int m_) : m(m_), q(1 << m_) {
        poly = (m == 2) ? 7 : (m == 3) ? 11 : 19;
        mul_tab.assign(q, vector<int>(q, 0));
        inv_tab.assign(q, 0);
        for (int a = 0; a < q; ++a) {
            for (int b = 0; b < q; ++b) {
                int r = 0, x = a, y = b;
                while (y) {
                    if (y & 1) r ^= x;
                    x <<= 1;
                    if (x & q) x ^= poly;
                    y >>= 1;
                }
                mul_tab[a][b] = r;
                if (r == 1) inv_tab[a] = b;
            }
        }
    }
    inline int add(int a, int b) const { return a ^ b; }
    inline int mul(int a, int b) const { return mul_tab[a][b]; }
};

struct Mat2F {
    int a, b, c, d;
    bool operator==(const Mat2F& o) const { return a==o.a && b==o.b && c==o.c && d==o.d; }
    bool operator<(const Mat2F& o) const { return tie(a,b,c,d) < tie(o.a,o.b,o.c,o.d); }
};

void sweep_psl2_2m(int m, int max_3inv, int max_type1) {
    GF2m F(m);
    vector<Mat2F> elems;
    map<Mat2F, int> id_map;
    for (int a = 0; a < F.q; ++a)
      for (int b = 0; b < F.q; ++b)
        for (int c = 0; c < F.q; ++c)
          for (int d = 0; d < F.q; ++d) {
              if ((F.mul(a, d) ^ F.mul(b, c)) == 1) {
                  Mat2F M{a, b, c, d};
                  id_map[M] = (int)elems.size();
                  elems.push_back(M);
              }
          }
    int n = (int)elems.size();
    auto mul = [&](int i, int j) -> int {
        const auto& x = elems[i]; const auto& y = elems[j];
        Mat2F z{
            F.mul(x.a, y.a) ^ F.mul(x.b, y.c),
            F.mul(x.a, y.b) ^ F.mul(x.b, y.d),
            F.mul(x.c, y.a) ^ F.mul(x.d, y.c),
            F.mul(x.c, y.b) ^ F.mul(x.d, y.d)
        };
        return id_map[z];
    };
    auto inv = [&](int i) -> int {
        const auto& x = elems[i];
        return id_map[Mat2F{x.d, x.b, x.c, x.a}];
    };
    int id0 = id_map[Mat2F{1, 0, 0, 1}];
    vector<int> invs, non_invs;
    for (int i = 0; i < n; ++i) {
        if (i == id0) continue;
        if (mul(i, i) == id0) invs.push_back(i);
        else non_invs.push_back(i);
    }

    vector<array<int, 3>> jobs;
    int b0 = invs[0];
    mt19937_64 rng(100003ULL * m + 17ULL);
    vector<int> ni_perm = non_invs;
    shuffle(ni_perm.begin(), ni_perm.end(), rng);
    int c1 = 0;
    for (int a : ni_perm) {
        if (c1 >= max_type1) break;
        int A = inv(a);
        if (a < A) {
            jobs.push_back({a, A, b0});
            c1++;
        }
    }
    int c2 = 0;
    for (int t = 0; t < max_3inv * 4 && c2 < max_3inv; ++t) {
        int b = invs[rng() % invs.size()];
        int c = invs[rng() % invs.size()];
        if (b == b0 || c == b0 || b == c) continue;
        jobs.push_back({b0, b, c});
        c2++;
    }

    int tested = 0, alerts = 0, max_g = 0, max_mp = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:tested,alerts) reduction(max:max_g,max_mp)
    for (int ji = 0; ji < (int)jobs.size(); ++ji) {
        auto S = jobs[ji];
        vector<int> comp_id(n, -1);
        vector<int> comp;
        queue<int> q;
        comp_id[id0] = 0; comp.push_back(id0); q.push(id0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int g : S) {
                int v = mul(u, g);
                if (comp_id[v] == -1) {
                    comp_id[v] = (int)comp.size();
                    comp.push_back(v);
                    q.push(v);
                }
            }
        }
        int cn = (int)comp.size();
        if (cn < 16) continue;
        vector<array<int, 3>> adj(cn);
        for (int i = 0; i < cn; ++i) {
            int u = comp[i];
            for (int k = 0; k < 3; ++k) adj[i][k] = comp_id[mul(u, S[k])];
        }
        int g = 0;
        int mp = find_min_pow2_vt(cn, adj, g);
        tested++;
        if (g > max_g) max_g = g;
        if (mp == -1) {
            alerts++;
            #pragma omp critical
            cout << "ALERT PSL_2(2^" << m << ") cn=" << cn << " g=" << g << " NO POW2<=64!\n";
        } else {
            if (mp > max_mp) max_mp = mp;
        }
    }
    cout << "PSL_2(2^" << m << ") |G|=" << n << " |invs|=" << invs.size()
         << " tested=" << tested << " max_girth=" << max_g
         << " max_min_pow2=" << max_mp << " alerts=" << alerts << "\n" << flush;
}

struct Mat3 {
    array<int, 9> v;
    bool operator==(const Mat3& o) const { return v == o.v; }
    bool operator<(const Mat3& o) const { return v < o.v; }
};

Mat3 mul3(const Mat3& A, const Mat3& B) {
    Mat3 C;
    for (int i = 0; i < 3; ++i)
      for (int j = 0; j < 3; ++j)
        C.v[3*i+j] = (A.v[3*i]*B.v[j] + A.v[3*i+1]*B.v[3+j] + A.v[3*i+2]*B.v[6+j]) % 3;
    return C;
}

int det3(const Mat3& A) {
    int d = A.v[0]*(A.v[4]*A.v[8] - A.v[5]*A.v[7])
          - A.v[1]*(A.v[3]*A.v[8] - A.v[5]*A.v[6])
          + A.v[2]*(A.v[3]*A.v[7] - A.v[4]*A.v[6]);
    return (d % 3 + 3) % 3;
}

void sweep_psl3_3(int n_samples) {
    vector<Mat3> elems;
    map<Mat3, int> id_map;
    array<int, 9> cur;
    for (int mask = 0; mask < 19683; ++mask) {
        int x = mask;
        for (int i = 0; i < 9; ++i) { cur[i] = x % 3; x /= 3; }
        Mat3 M{cur};
        if (det3(M) == 1) {
            id_map[M] = (int)elems.size();
            elems.push_back(M);
        }
    }
    int n = (int)elems.size();
    Mat3 ID{{1,0,0, 0,1,0, 0,0,1}};
    int id0 = id_map[ID];
    auto mul = [&](int i, int j) { return id_map[mul3(elems[i], elems[j])]; };
    vector<int> inv_of(n), invs, non_invs;
    for (int i = 0; i < n; ++i) {
        const auto& A = elems[i].v;
        Mat3 adj{{
            (A[4]*A[8]-A[5]*A[7])%3, (A[2]*A[7]-A[1]*A[8])%3, (A[1]*A[5]-A[2]*A[4])%3,
            (A[5]*A[6]-A[3]*A[8])%3, (A[0]*A[8]-A[2]*A[6])%3, (A[2]*A[3]-A[0]*A[5])%3,
            (A[3]*A[7]-A[4]*A[6])%3, (A[1]*A[6]-A[0]*A[7])%3, (A[0]*A[4]-A[1]*A[3])%3
        }};
        for (int& z : adj.v) z = (z % 3 + 3) % 3;
        inv_of[i] = id_map[adj];
        if (i == id0) continue;
        if (inv_of[i] == i) invs.push_back(i);
        else non_invs.push_back(i);
    }

    mt19937_64 rng(20261128ULL);
    vector<array<int, 3>> jobs;
    int b0 = invs[0];
    for (int t = 0; t < n_samples / 2; ++t) {
        int a = non_invs[rng() % non_invs.size()];
        jobs.push_back({a, inv_of[a], b0});
    }
    for (int t = 0; t < n_samples / 2; ++t) {
        int b = invs[rng() % invs.size()];
        int c = invs[rng() % invs.size()];
        if (b != b0 && c != b0 && b != c) jobs.push_back({b0, b, c});
    }

    int tested = 0, alerts = 0, max_g = 0, max_mp = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:tested,alerts) reduction(max:max_g,max_mp)
    for (int ji = 0; ji < (int)jobs.size(); ++ji) {
        auto S = jobs[ji];
        vector<int> comp_id(n, -1), comp;
        queue<int> q;
        comp_id[id0] = 0; comp.push_back(id0); q.push(id0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int g : S) {
                int v = mul(u, g);
                if (comp_id[v] == -1) {
                    comp_id[v] = (int)comp.size();
                    comp.push_back(v);
                    q.push(v);
                }
            }
        }
        int cn = (int)comp.size();
        if (cn < 32) continue;
        vector<array<int, 3>> adj(cn);
        for (int i = 0; i < cn; ++i) {
            int u = comp[i];
            for (int k = 0; k < 3; ++k) adj[i][k] = comp_id[mul(u, S[k])];
        }
        int g = 0;
        int mp = find_min_pow2_vt(cn, adj, g);
        tested++;
        if (g > max_g) max_g = g;
        if (mp == -1) {
            alerts++;
            #pragma omp critical
            cout << "ALERT PSL_3(3) cn=" << cn << " g=" << g << " NO POW2<=64!\n";
        } else {
            if (mp > max_mp) max_mp = mp;
        }
    }
    cout << "PSL_3(3) |G|=" << n << " |invs|=" << invs.size()
         << " tested=" << tested << " max_girth=" << max_g
         << " max_min_pow2=" << max_mp << " alerts=" << alerts << "\n" << flush;
}

void sweep_perm_group(int k, bool alt_only, int n_samples) {
    vector<vector<int>> elems;
    map<vector<int>, int> id_map;
    vector<int> p(k);
    iota(p.begin(), p.end(), 0);
    do {
        int inv_cnt = 0;
        for (int i = 0; i < k; ++i)
          for (int j = i + 1; j < k; ++j)
            if (p[i] > p[j]) inv_cnt++;
        if (!alt_only || (inv_cnt % 2 == 0)) {
            id_map[p] = (int)elems.size();
            elems.push_back(p);
        }
    } while (next_permutation(p.begin(), p.end()));
    int n = (int)elems.size();
    vector<int> idp(k); iota(idp.begin(), idp.end(), 0);
    int id0 = id_map[idp];
    auto mul = [&](int i, int j) {
        vector<int> r(k);
        for (int t = 0; t < k; ++t) r[t] = elems[i][elems[j][t]];
        return id_map[r];
    };
    vector<int> inv_of(n), invs, non_invs;
    for (int i = 0; i < n; ++i) {
        vector<int> r(k);
        for (int t = 0; t < k; ++t) r[elems[i][t]] = t;
        inv_of[i] = id_map[r];
        if (i == id0) continue;
        if (inv_of[i] == i) invs.push_back(i);
        else non_invs.push_back(i);
    }

    mt19937_64 rng(99991ULL * k + (alt_only ? 1 : 2));
    vector<array<int, 3>> jobs;
    for (int t = 0; t < n_samples / 2; ++t) {
        int a = non_invs[rng() % non_invs.size()];
        int b = invs[rng() % invs.size()];
        jobs.push_back({a, inv_of[a], b});
    }
    for (int t = 0; t < n_samples / 2; ++t) {
        int a = invs[rng() % invs.size()];
        int b = invs[rng() % invs.size()];
        int c = invs[rng() % invs.size()];
        if (a != b && b != c && a != c) jobs.push_back({a, b, c});
    }

    int tested = 0, alerts = 0, max_g = 0, max_mp = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:tested,alerts) reduction(max:max_g,max_mp)
    for (int ji = 0; ji < (int)jobs.size(); ++ji) {
        auto S = jobs[ji];
        vector<int> comp_id(n, -1), comp;
        queue<int> q;
        comp_id[id0] = 0; comp.push_back(id0); q.push(id0);
        while (!q.empty()) {
            int u = q.front(); q.pop();
            for (int g : S) {
                int v = mul(u, g);
                if (comp_id[v] == -1) {
                    comp_id[v] = (int)comp.size();
                    comp.push_back(v);
                    q.push(v);
                }
            }
        }
        int cn = (int)comp.size();
        if (cn < 16) continue;
        vector<array<int, 3>> adj(cn);
        for (int i = 0; i < cn; ++i) {
            int u = comp[i];
            for (int m = 0; m < 3; ++m) adj[i][m] = comp_id[mul(u, S[m])];
        }
        int g = 0;
        int mp = find_min_pow2_vt(cn, adj, g);
        tested++;
        if (g > max_g) max_g = g;
        if (mp == -1) {
            alerts++;
            #pragma omp critical
            cout << "ALERT " << (alt_only ? "A_" : "S_") << k << " cn=" << cn << " g=" << g << "!\n";
        } else {
            if (mp > max_mp) max_mp = mp;
        }
    }
    cout << (alt_only ? "A_" : "S_") << k << " |G|=" << n << " tested=" << tested
         << " max_girth=" << max_g << " max_min_pow2=" << max_mp << " alerts=" << alerts << "\n" << flush;
}

void sweep_high_girth_lifts(int n_trials) {
    vector<pair<int,int>> pet_edges = {
        {0,1},{1,2},{2,3},{3,4},{4,0},
        {5,7},{7,9},{9,6},{6,8},{8,5},
        {0,5},{1,6},{2,7},{3,8},{4,9}
    };
    vector<int> cotree = {4, 5, 6, 7, 8, 9};

    for (int m : {7, 8, 9, 10, 11, 12}) {
        int G_ord = 2 * m;
        int N = 10 * G_ord;
        auto dmul = [&](int x, int y) -> int {
            int rx = x % m, sx = x / m;
            int ry = y % m, sy = y / m;
            int r = (sx == 0) ? (rx + ry) % m : (rx - ry + m) % m;
            return (sx ^ sy) * m + r;
        };
        auto dinv = [&](int x) -> int {
            int rx = x % m, sx = x / m;
            return (sx == 0) ? (m - rx) % m : x;
        };

        int g9_cnt = 0, g10_cnt = 0, alerts = 0, max_g = 0, max_mp = 0;
        #pragma omp parallel for schedule(dynamic) reduction(+:g9_cnt,g10_cnt,alerts) reduction(max:max_g,max_mp)
        for (int t = 0; t < n_trials; ++t) {
            mt19937_64 rng(777777ULL * m + 131ULL * t + 3ULL);
            vector<int> volt(15, 0);
            for (int idx : cotree) volt[idx] = rng() % G_ord;

            vector<array<int, 3>> adj(N);
            vector<int> deg(N, 0);
            for (int ei = 0; ei < 15; ++ei) {
                int u = pet_edges[ei].first, v = pet_edges[ei].second;
                int w = volt[ei], wi = dinv(w);
                for (int g = 0; g < G_ord; ++g) {
                    int ug = u * G_ord + g;
                    int vg = v * G_ord + dmul(g, w);
                    adj[ug][deg[ug]++] = vg;
                    adj[vg][deg[vg]++] = ug;
                    (void)wi;
                }
            }
            int g = 1e9;
            for (int base = 0; base < 10; ++base) {
                int src = base * G_ord;
                vector<int> dist(N, -1), par(N, -1);
                queue<int> q;
                dist[src] = 0; q.push(src);
                while (!q.empty()) {
                    int u = q.front(); q.pop();
                    if (2 * dist[u] + 1 >= g) continue;
                    for (int k = 0; k < 3; ++k) {
                        int v = adj[u][k];
                        if (dist[v] == -1) { dist[v] = dist[u] + 1; par[v] = u; q.push(v); }
                        else if (v != par[u]) g = min(g, dist[u] + dist[v] + 1);
                    }
                }
            }
            if (g < 9) continue;
            g9_cnt++;
            if (g >= 10) g10_cnt++;
            if (g > max_g) max_g = g;
            int dummy_g = 0;
            int mp = find_min_pow2_vt(N, adj, dummy_g);
            if (mp == -1) {
                alerts++;
                #pragma omp critical
                cout << "ALERT D_" << G_ord << " Petersen lift N=" << N << " g=" << g << " NO POW2<=64!\n";
            } else {
                if (mp > max_mp) max_mp = mp;
            }
        }
        cout << "Petersen x D_" << G_ord << " (N=" << N << " > 131): trials=" << n_trials
             << " g>=9:" << g9_cnt << " g>=10:" << g10_cnt << " max_girth=" << max_g
             << " max_min_pow2=" << max_mp << " alerts=" << alerts << "\n" << flush;
    }
}

int main(int argc, char** argv) {
    bool quick = (argc > 1 && string(argv[1]) == "--quick");
    cout << "=== Wave 10 Agent 10 OpenMP Untouched Frontier Siege (threads="
         << omp_get_max_threads() << ", mode=" << (quick ? "QUICK" : "FULL") << ") ===\n";

    cout << "\n--- Part 1: Non-Solvable Simple Groups PSL_2(2^m) (O_2(G)=1) ---\n";
    sweep_psl2_2m(2, quick ? 20 : 100, quick ? 20 : 100);
    sweep_psl2_2m(3, quick ? 40 : 400, quick ? 40 : 400);
    if (!quick) sweep_psl2_2m(4, 500, 500);

    cout << "\n--- Part 2: Non-Solvable Rank-2 Simple Group PSL_3(3) (|G|=5616, O_2(G)=1) ---\n";
    sweep_psl3_3(quick ? 40 : 600);

    cout << "\n--- Part 3: Alternating & Symmetric Groups A_5, A_6, A_7, S_5, S_6 ---\n";
    sweep_perm_group(5, true,  quick ? 40 : 300);
    sweep_perm_group(6, true,  quick ? 40 : 400);
    sweep_perm_group(7, true,  quick ? 30 : 400);
    sweep_perm_group(5, false, quick ? 40 : 300);
    sweep_perm_group(6, false, quick ? 40 : 400);

    cout << "\n--- Part 4: High-Girth Non-Abelian Petersen x D_{2m} Lifts (N=140..240 > 131) ---\n";
    sweep_high_girth_lifts(quick ? 200 : 4000);

    cout << "\nDONE.\n";
    return 0;
}
