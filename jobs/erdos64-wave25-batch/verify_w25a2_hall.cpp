// Standalone Zero-Float Verifier for ERDOS-64 Wave 25 Agent 2 (W25A2)
// Compile & run: g++ -O3 -std=c++17 verify_w25a2_hall.cpp -o verify_w25a2_hall && ./verify_w25a2_hall

#include <bits/stdc++.h>
using namespace std;

struct Mat {
    int a, b, c, d;
    bool operator==(const Mat& o) const { return a==o.a && b==o.b && c==o.c && d==o.d; }
    bool operator<(const Mat& o) const { return tie(a,b,c,d) < tie(o.a,o.b,o.c,o.d); }
};

int P;
inline int mod(int x) { x %= P; return x < 0 ? x + P : x; }

Mat canon(Mat m) {
    m.a = mod(m.a); m.b = mod(m.b); m.c = mod(m.c); m.d = mod(m.d);
    Mat neg = {mod(-m.a), mod(-m.b), mod(-m.c), mod(-m.d)};
    return (neg < m) ? neg : m;
}

Mat mul(const Mat& x, const Mat& y) {
    return canon({
        x.a*y.a + x.b*y.c,
        x.a*y.b + x.b*y.d,
        x.c*y.a + x.d*y.c,
        x.c*y.b + x.d*y.d
    });
}

Mat inv(const Mat& x) { return canon({x.d, -x.b, -x.c, x.a}); }

bool has_cycle_of_len(const vector<vector<int>>& adj, int start_v, int target_len) {
    if (target_len <= 6) {
        vector<char> vis(adj.size(), 0);
        vis[start_v] = 1;
        bool found = false;
        function<void(int, int)> dfs = [&](int u, int d) {
            if (found) return;
            if (d == target_len) {
                for (int w : adj[u]) if (w == start_v) { found = true; return; }
                return;
            }
            for (int w : adj[u]) if (!vis[w]) {
                vis[w] = 1; dfs(w, d + 1); vis[w] = 0;
                if (found) return;
            }
        };
        dfs(start_v, 1);
        return found;
    }
    int half = target_len / 2;
    unordered_map<int, vector<array<int, 7>>> paths;
    vector<char> vis(adj.size(), 0);
    vis[start_v] = 1;
    array<int, 7> cur;
    function<void(int, int)> gen = [&](int u, int d) {
        for (int w : adj[u]) {
            if (!vis[w]) {
                if (d + 1 == half) paths[w].push_back(cur);
                else { vis[w] = 1; cur[d] = w; gen(w, d + 1); vis[w] = 0; }
            }
        }
    };
    gen(start_v, 0);
    int m = half - 1;
    for (auto& [mid, vec] : paths) {
        int sz = vec.size();
        if (sz < 2) continue;
        for (int i = 0; i < sz; i++)
            for (int j = i + 1; j < sz; j++) {
                bool disj = true;
                for (int a = 0; a < m && disj; a++)
                    for (int b = 0; b < m; b++)
                        if (vec[i][a] == vec[j][b]) { disj = false; break; }
                if (disj) return true;
            }
    }
    return false;
}

void audit_quotient(int p, Mat r_in, Mat s_in, long long exp_G, long long exp_N,
                    long long exp_N7, long long exp_N9, long long exp_Nt) {
    P = p;
    Mat r = canon(r_in), s = canon(s_in);
    Mat id = canon({1, 0, 0, 1});
    assert(mod(r.a * r.d - r.b * r.c) == 1);
    assert(mod(s.a * s.d - s.b * s.c) == 1);
    Mat t = mul(mul(s, s), r);
    Mat t2 = mul(t, t);
    assert(!(r == id) && mul(mul(r, r), r) == id);
    assert(!(t == id) && mul(t2, t) == id);

    map<Mat, int> idx;
    vector<Mat> elems;
    queue<Mat> q;
    idx[id] = 0; elems.push_back(id); q.push(id);
    Mat ri = inv(r), si = inv(s);
    while (!q.empty()) {
        Mat u = q.front(); q.pop();
        for (const Mat& gen : {r, ri, s, si}) {
            Mat v = mul(u, gen);
            if (idx.find(v) == idx.end()) {
                idx[v] = elems.size();
                elems.push_back(v);
                q.push(v);
            }
        }
    }
    int nG = elems.size();
    assert(nG == exp_G);

    vector<int> coset(nG, -1);
    int nc = 0;
    for (int i = 0; i < nG; i++) {
        if (coset[i] == -1) {
            int i1 = idx[mul(elems[i], t)];
            int i2 = idx[mul(elems[i], t2)];
            coset[i] = coset[i1] = coset[i2] = nc++;
        }
    }
    int N = 3 * nG + nc;
    assert(N == exp_N);

    vector<vector<int>> adj(N);
    auto add_e = [&](int u, int v) {
        if (find(adj[u].begin(), adj[u].end(), v) == adj[u].end()) {
            adj[u].push_back(v); adj[v].push_back(u);
        }
    };
    for (int i = 0; i < nG; i++) {
        int ir = idx[mul(elems[i], r)];
        int is = idx[mul(elems[i], s)];
        add_e(3*i, 3*i+1); add_e(3*i+1, 3*i+2); add_e(3*i+2, 3*ir);
        add_e(3*i, 3*nG + coset[i]); add_e(3*i+1, 3*is + 2);
    }
    for (int u = 0; u < N; u++) assert(adj[u].size() == 3);
    for (int L : {3, 4, 5, 6, 8, 16})
        for (int sv : {0, 1, 2, 3*nG})
            assert(!has_cycle_of_len(adj, sv, L));

    auto enum_cycles = [&](int L) {
        vector<vector<int>> cycles;
        vector<char> vis(N, 0);
        vector<int> path(L);
        for (int s0 = 0; s0 < N; s0++) {
            path[0] = s0; vis[s0] = 1;
            function<void(int, int)> dfs = [&](int u, int d) {
                if (d == L) {
                    for (int w : adj[u]) if (w == s0 && path[1] < path[L - 1]) cycles.push_back(path);
                    return;
                }
                for (int w : adj[u]) if (w > s0 && !vis[w]) {
                    vis[w] = 1; path[d] = w; dfs(w, d + 1); vis[w] = 0;
                }
            };
            dfs(s0, 1); vis[s0] = 0;
        }
        return cycles;
    };

    auto c7s = enum_cycles(7);
    auto c9s = enum_cycles(9);
    map<pair<int,int>, int> eid;
    int E = 0;
    for (int u = 0; u < N; u++)
        for (int v : adj[u])
            if (u < v) eid[{u, v}] = E++;
    vector<vector<int>> e_c7(E), c9_edges(c9s.size());
    for (int i = 0; i < (int)c7s.size(); i++)
        for (int j = 0; j < 7; j++) {
            int u = c7s[i][j], v = c7s[i][(j+1)%7];
            e_c7[eid[{min(u,v), max(u,v)}]].push_back(i);
        }
    for (int i = 0; i < (int)c9s.size(); i++)
        for (int j = 0; j < 9; j++) {
            int u = c9s[i][j], v = c9s[i][(j+1)%9];
            c9_edges[i].push_back(eid[{min(u,v), max(u,v)}]);
        }
    long long Nt_all = 0;
    for (int i9 = 0; i9 < (int)c9s.size(); i9++) {
        unordered_map<int, int> shared;
        for (int e : c9_edges[i9]) for (int i7 : e_c7[e]) shared[i7]++;
        for (auto& [i7, k] : shared) if (k >= 1 && k <= 3) Nt_all++;
    }
    assert((long long)c7s.size() == exp_N7 && (long long)c9s.size() == exp_N9 && Nt_all == exp_Nt);
    cout << "[PASS] PSL(2," << p << ") G_" << N << ": N7=" << exp_N7 << ", N9=" << exp_N9 << ", Nt=" << Nt_all << "\n";
}

int main() {
    audit_quotient(17, {0, 1, 16, 1}, {0, 3, 11, 14}, 2448, 8160, 2448, 816, 7344);
    audit_quotient(19, {0, 1, 18, 1}, {0, 2, 9, 6},   3420, 11400, 3420, 1140, 10260);
    return 0;
}
