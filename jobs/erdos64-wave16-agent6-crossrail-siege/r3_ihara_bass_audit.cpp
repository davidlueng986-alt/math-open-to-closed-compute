#include <cstdint>
#include <iostream>
#include <vector>
#include <string>
#include <cassert>

// Exact zero-float C++20 audit of:
// 1. W15A3 R3 Ihara-Bass / Hashimoto window: 2*log2(2n-2) < 2^k < 2g  <=>  (2n-2) < 2^(2^{k-1}) with 2^k < 2g
// 2. Exact closed non-backtracking walk count Tr(B^L) vs simple cycle count on concrete cubic cages:
//    Petersen (n=10, g=5), Heawood (n=14, g=6), McGee (n=24, g=7), Tutte-Coxeter (n=30, g=8)
//    verifying that for L < 2g, EVERY closed non-backtracking walk of length L is a simple cycle
//    (2*L*C_L == Tr(B^L)), whereas at L = 2g, non-simple walks (C^2 and figure-8s) appear!

using u64 = uint64_t;
using u128 = __uint128_t;

struct Graph {
    std::string name;
    int n;
    int girth;
    std::vector<std::vector<int>> adj;
};

static Graph make_petersen() {
    Graph g{"Petersen", 10, 5, std::vector<std::vector<int>>(10)};
    auto add = [&](int u, int v){ g.adj[u].push_back(v); g.adj[v].push_back(u); };
    for (int i = 0; i < 5; ++i) {
        add(i, (i + 1) % 5);
        add(i, i + 5);
        add(i + 5, 5 + (i + 2) % 5);
    }
    return g;
}

static Graph make_heawood() {
    Graph g{"Heawood", 14, 6, std::vector<std::vector<int>>(14)};
    auto add = [&](int u, int v){ g.adj[u].push_back(v); g.adj[v].push_back(u); };
    for (int i = 0; i < 14; ++i) {
        add(i, (i + 1) % 14);
        if (i % 2 == 0) add(i, (i + 5) % 14);
    }
    return g;
}

static Graph make_mcgee() {
    Graph g{"McGee", 24, 7, std::vector<std::vector<int>>(24)};
    auto add = [&](int u, int v){ g.adj[u].push_back(v); g.adj[v].push_back(u); };
    for (int i = 0; i < 24; ++i) {
        add(i, (i + 1) % 24);
    }
    for (int i = 0; i < 24; i += 3) {
        if (i < 12) add(i, i + 12);
        add(i + 1, (i + 1 + 7) % 24);
    }
    return g;
}

static Graph make_tutte_coxeter() {
    Graph g{"Tutte-Coxeter", 30, 8, std::vector<std::vector<int>>(30)};
    auto add = [&](int u, int v){ g.adj[u].push_back(v); g.adj[v].push_back(u); };
    int lcf[6] = {-13, -9, 7, -7, 9, 13};
    for (int i = 0; i < 30; ++i) {
        add(i, (i + 1) % 30);
    }
    for (int i = 0; i < 30; ++i) {
        int j = (i + lcf[i % 6] + 30) % 30;
        if (i < j) add(i, j);
    }
    return g;
}

static u64 compute_tr_B_pow(const Graph& g, int L) {
    struct DE { int u, v; };
    std::vector<DE> des;
    for (int u = 0; u < g.n; ++u)
        for (int v : g.adj[u])
            des.push_back({u, v});
    int m = (int)des.size();
    std::vector<std::vector<int>> nxt(m);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < m; ++j) {
            if (des[i].v == des[j].u && des[j].v != des[i].u) {
                nxt[i].push_back(j);
            }
        }
    }
    u64 tr = 0;
    for (int s = 0; s < m; ++s) {
        std::vector<u64> dp(m, 0), ndp(m, 0);
        dp[s] = 1;
        for (int step = 0; step < L; ++step) {
            std::fill(ndp.begin(), ndp.end(), 0);
            for (int i = 0; i < m; ++i) {
                if (!dp[i]) continue;
                for (int j : nxt[i]) ndp[j] += dp[i];
            }
            dp.swap(ndp);
        }
        tr += dp[s];
    }
    return tr;
}

static u64 count_directed_simple_cycles(const Graph& g, int L) {
    u64 total = 0;
    std::vector<uint8_t> vis(g.n, 0);
    auto dfs = [&](auto&& self, int start, int cur, int depth) -> void {
        if (depth == L) {
            for (int nb : g.adj[cur]) {
                if (nb == start) total++;
            }
            return;
        }
        for (int nb : g.adj[cur]) {
            if (!vis[nb]) {
                vis[nb] = 1;
                self(self, start, nb, depth + 1);
                vis[nb] = 0;
            }
        }
    };
    for (int s = 0; s < g.n; ++s) {
        vis[s] = 1;
        dfs(dfs, s, s, 1);
        vis[s] = 0;
    }
    return total;
}

static u128 moore_cubic(int g) {
    if (g % 2 == 1) {
        return (u128)3 * ((u128)1 << ((g - 1) / 2)) - 2;
    } else {
        return ((u128)1 << (g / 2 + 1)) - 2;
    }
}

int main() {
    std::cout << "=== EXACT ZERO-FLOAT R3 IHARA-BASS / HASHIMOTO AUDIT ===\n";
    std::vector<Graph> cages = {make_petersen(), make_heawood(), make_mcgee(), make_tutte_coxeter()};
    for (const auto& g : cages) {
        for (int u = 0; u < g.n; ++u) assert((int)g.adj[u].size() == 3);
        int L1 = g.girth;
        int L3 = 2 * g.girth;
        int Lp2 = 4;
        while (Lp2 * 2 < 2 * g.girth) Lp2 *= 2;

        u64 tr_g = compute_tr_B_pow(g, L1);
        u64 sc_g = count_directed_simple_cycles(g, L1);
        assert(tr_g == sc_g && tr_g > 0);

        u64 tr_p2 = compute_tr_B_pow(g, Lp2);
        u64 sc_p2 = count_directed_simple_cycles(g, Lp2);
        assert(tr_p2 == sc_p2);

        u64 tr_2g = compute_tr_B_pow(g, L3);
        u64 sc_2g = count_directed_simple_cycles(g, L3);
        assert(tr_2g > sc_2g);

        std::cout << "CAGE " << g.name << " n=" << g.n << " g=" << g.girth
                  << " L_pow2=" << Lp2 << " Tr(B^L)=" << tr_p2 << " DirSimple=" << sc_p2
                  << " [EXACT_EQ_BELOW_2G=PASS]"
                  << " | At L=2g=" << L3 << ": Tr(B^2g)=" << tr_2g << " DirSimple=" << sc_2g
                  << " NonSimple=" << (tr_2g - sc_2g) << " [STRICT_SEP_AT_2G=PASS]\n";
    }

    std::cout << "\n=== DYADIC WINDOW 2*log2(2n-2) < 2^k < 2g AUDIT (g=5..64, EXACT u128) ===\n";
    int moore_pass = 0, moore_fail = 0;
    for (int g = 5; g <= 64; ++g) {
        int L = 4;
        while (L * 2 < 2 * g) L *= 2;
        u128 M = moore_cubic(g);
        u128 rhs = 2 * M - 2;
        bool ok = (L / 2 >= 127) ? true : (((u128)1 << (L / 2)) > rhs);
        if (ok) moore_pass++; else moore_fail++;
        if (!ok || g == 12 || g == 14 || g == 16 || g == 18 || g == 24 || g == 32 || g == 34 || g == 64) {
            std::cout << "g=" << g << " 2g=" << 2*g << " max_pow2_lt_2g=" << L
                      << " moore_window_holds=" << (ok ? "TRUE" : "FALSE") << "\n";
        }
    }
    std::cout << "SUMMARY g=5..64: moore_window_holds=" << moore_pass
              << " moore_window_FAILS=" << moore_fail << " (dyadic gap failures at g=2^k-r)\n";
    return 0;
}
