// Wave 14 Agent 6 — Mission 3 (Branch 1 Gap B1): Exhaustive C++20 Backtracking
// with EXACT Per-Layer Canonical Symmetry Breaking (w_R! reduction at EVERY layer!)
// on {C_4, C_8}-free and {C_4, C_8, C_16}-free Bipartite Cubic Layered Tubes of avg width <= 4.0,
// PLUS exhaustive sweep over ALL 2^8 = 256 arbitrary width profiles w_i in {3, 4} at L = 8!

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

using u64 = uint64_t;

struct Trans {
    uint16_t mask;
    std::array<uint8_t, 4> rdeg;
};

static std::vector<Trans> enumerate_canonical_c4free_transitions(
    int wL, int wR, const std::array<uint8_t, 4>& ldeg_req) {
    std::vector<Trans> out;
    std::array<uint8_t, 4> col_mask = {0, 0, 0, 0};
    std::array<uint8_t, 4> rdeg = {0, 0, 0, 0};
    std::array<uint8_t, 4> ldeg = {0, 0, 0, 0};

    std::vector<uint8_t> cands;
    for (int m = (1 << wL) - 1; m >= 0; --m) {
        if (__builtin_popcount(m) <= 3) cands.push_back((uint8_t)m);
    }

    auto dfs = [&](auto& self, int v, int min_idx) -> void {
        if (v == wR) {
            for (int u = 0; u < wL; ++u)
                if (ldeg[u] != ldeg_req[u]) return;
            uint16_t mask = 0;
            for (int u = 0; u < wL; ++u)
                for (int b = 0; b < wR; ++b)
                    if ((col_mask[b] >> u) & 1) mask |= (uint16_t)(1u << (4 * u + b));
            out.push_back({mask, rdeg});
            return;
        }
        int rem_cols = wR - v;
        for (int u = 0; u < wL; ++u) {
            if (ldeg[u] > ldeg_req[u] || ldeg[u] + rem_cols < ldeg_req[u]) return;
        }
        for (int ci = min_idx; ci < (int)cands.size(); ++ci) {
            uint8_t cm = cands[ci];
            bool ok = true;
            for (int vp = 0; vp < v; ++vp) {
                if (__builtin_popcount(col_mask[vp] & cm) >= 2) { ok = false; break; }
            }
            if (!ok) continue;
            for (int u = 0; u < wL; ++u) {
                if (((cm >> u) & 1) && ldeg[u] + 1 > ldeg_req[u]) { ok = false; break; }
            }
            if (!ok) continue;

            col_mask[v] = cm;
            rdeg[v] = (uint8_t)__builtin_popcount(cm);
            for (int u = 0; u < wL; ++u) if ((cm >> u) & 1) ldeg[u]++;
            self(self, v + 1, ci);
            for (int u = 0; u < wL; ++u) if ((cm >> u) & 1) ldeg[u]--;
        }
    };
    dfs(dfs, 0, 0);
    return out;
}

struct TubeResult {
    std::string profile_name;
    std::vector<int> widths;
    int L = 0;
    int forbid_mask = 0;
    bool sat = false;
    u64 nodes = 0;
    double wall_sec = 0.0;
    int n_verts = 0;
    std::vector<std::pair<int, int>> witness_edges;
};

static bool creates_forbidden_cycle(
    int total_v,
    const std::vector<std::vector<int>>& adj,
    const std::vector<std::pair<int, int>>& new_edges,
    int forbid_mask) {
    int max_len = (forbid_mask & (1 << 16)) ? 16 : ((forbid_mask & (1 << 8)) ? 8 : 4);
    std::vector<uint8_t> vis(total_v, 0);

    for (size_t idx = 0; idx < new_edges.size(); ++idx) {
        auto [u, v] = new_edges[idx];
        vis[u] = 1;
        vis[v] = 1;
        bool hit = false;
        auto dfs = [&](auto& self, int cur, int depth) -> void {
            if (hit) return;
            if (depth >= 3 && ((forbid_mask >> (depth + 1)) & 1)) {
                for (int nb : adj[cur]) {
                    if (nb == u) { hit = true; return; }
                }
            }
            if (depth + 1 >= max_len) return;
            for (int nb : adj[cur]) {
                if (!vis[nb]) {
                    vis[nb] = 1;
                    self(self, nb, depth + 1);
                    vis[nb] = 0;
                    if (hit) return;
                }
            }
        };
        dfs(dfs, v, 1);
        vis[u] = 0;
        vis[v] = 0;
        if (hit) return true;
    }
    return false;
}

static TubeResult solve_layered_tube_explicit(const std::string& profile_name,
                                              const std::vector<int>& widths,
                                              int forbid_mask) {
    auto t0 = std::chrono::steady_clock::now();
    TubeResult res;
    res.profile_name = profile_name;
    res.widths = widths;
    int L = (int)widths.size();
    res.L = L;
    res.forbid_mask = forbid_mask;
    std::vector<int> off(L + 1, 0);
    for (int i = 0; i < L; ++i) off[i + 1] = off[i] + widths[i];
    int total_v = off[L];
    res.n_verts = total_v;

    std::map<uint32_t, std::vector<Trans>> trans_cache;
    auto get_trans = [&](int wL, int wR, const std::array<uint8_t, 4>& ldeg) -> const std::vector<Trans>& {
        uint32_t key = (uint32_t)wL | ((uint32_t)wR << 4)
            | ((uint32_t)ldeg[0] << 8) | ((uint32_t)ldeg[1] << 12)
            | ((uint32_t)ldeg[2] << 16) | ((uint32_t)ldeg[3] << 20);
        auto it = trans_cache.find(key);
        if (it != trans_cache.end()) return it->second;
        auto vec = enumerate_canonical_c4free_transitions(wL, wR, ldeg);
        return trans_cache.emplace(key, std::move(vec)).first->second;
    };

    std::vector<std::vector<int>> adj(total_v);
    std::vector<uint16_t> chosen_masks(L - 1, 0);
    u64 nodes = 0;
    bool found = false;

    auto bt = [&](auto& self, int lay, const std::array<uint8_t, 4>& in_deg) -> void {
        if (found) return;
        nodes++;
        if (lay == L - 1) { found = true; return; }

        int wL = widths[lay];
        int wR = widths[lay + 1];
        if (wL > 4 || wR > 4) return;

        if (lay == 0) {
            std::array<uint8_t, 4> d0 = {0, 0, 0, 0};
            auto enum_d0 = [&](auto& s2, int u, int max_d) -> void {
                if (found) return;
                if (u == wL) {
                    const auto& trs = get_trans(wL, wR, d0);
                    for (const auto& tr : trs) {
                        std::vector<std::pair<int, int>> added;
                        for (int a = 0; a < wL; ++a)
                            for (int b = 0; b < wR; ++b)
                                if ((tr.mask >> (4 * a + b)) & 1) {
                                    int gu = off[0] + a, gv = off[1] + b;
                                    adj[gu].push_back(gv);
                                    adj[gv].push_back(gu);
                                    added.push_back({gu, gv});
                                }
                        chosen_masks[0] = tr.mask;
                        self(self, 1, tr.rdeg);
                        if (found) return;
                        for (auto [gu, gv] : added) {
                            adj[gu].pop_back();
                            adj[gv].pop_back();
                        }
                    }
                    return;
                }
                for (int d = max_d; d >= 0; --d) {
                    d0[u] = (uint8_t)d;
                    s2(s2, u + 1, d);
                    if (found) return;
                }
            };
            enum_d0(enum_d0, 0, 3);
            return;
        }

        std::array<uint8_t, 4> out_deg = {0, 0, 0, 0};
        for (int u = 0; u < wL && u < 4; ++u) out_deg[u] = (uint8_t)(3 - in_deg[u]);

        const auto& trs = get_trans(wL, wR, out_deg);
        for (const auto& tr : trs) {
            std::vector<std::pair<int, int>> added;
            for (int a = 0; a < wL; ++a)
                for (int b = 0; b < wR; ++b)
                    if ((tr.mask >> (4 * a + b)) & 1) {
                        int gu = off[lay] + a, gv = off[lay + 1] + b;
                        adj[gu].push_back(gv);
                        adj[gv].push_back(gu);
                        added.push_back({gu, gv});
                    }
            bool bad = creates_forbidden_cycle(total_v, adj, added, forbid_mask);
            if (!bad) {
                chosen_masks[lay] = tr.mask;
                self(self, lay + 1, tr.rdeg);
                if (found) return;
            }
            for (auto [gu, gv] : added) {
                adj[gu].pop_back();
                adj[gv].pop_back();
            }
        }
    };

    std::array<uint8_t, 4> zero_deg = {0, 0, 0, 0};
    bt(bt, 0, zero_deg);

    res.sat = found;
    res.nodes = nodes;
    if (found) {
        for (int lay = 0; lay < L - 1; ++lay) {
            uint16_t m = chosen_masks[lay];
            for (int a = 0; a < widths[lay]; ++a)
                for (int b = 0; b < widths[lay + 1]; ++b)
                    if ((m >> (4 * a + b)) & 1) {
                        res.witness_edges.push_back({off[lay] + a, off[lay + 1] + b});
                    }
        }
    }
    auto t1 = std::chrono::steady_clock::now();
    res.wall_sec = std::chrono::duration<double>(t1 - t0).count();
    return res;
}

int main(int argc, char** argv) {
    std::string out_json = "mission3_branch1_results.json";
    for (int i = 1; i < argc; ++i) {
        if (std::string(argv[i]) == "--out" && i + 1 < argc) out_json = argv[++i];
    }

    auto t0 = std::chrono::steady_clock::now();
    struct CaseSpec {
        std::string name;
        std::vector<int> widths;
        int forbid_mask;
        std::string mode;
    };

    auto repeat_pat = [](const std::vector<int>& pat, int L) {
        std::vector<int> w(L);
        for (int i = 0; i < L; ++i) w[i] = pat[i % pat.size()];
        return w;
    };

    std::vector<CaseSpec> cases;
    cases.push_back({"[3,3]_RELAX_C4only", repeat_pat({3, 3}, 8), (1 << 4), "C4_only_RELAX"});
    cases.push_back({"[4,4]_RELAX_C4only", repeat_pat({4, 4}, 8), (1 << 4), "C4_only_RELAX"});

    std::vector<std::pair<std::string, std::vector<int>>> profiles = {
        {"[3,3]",       {3, 3}},
        {"[3,4]",       {3, 4}},
        {"[3,3,4,4]",   {3, 3, 4, 4}},
        {"[3,4,4,4]",   {3, 4, 4, 4}},
        {"[4,4]",       {4, 4}}
    };

    for (auto& [pname, pat] : profiles) {
        for (int L : {6, 8, 10, 12}) {
            cases.push_back({pname + "_L" + std::to_string(L) + "_C4C8free",
                             repeat_pat(pat, L), (1 << 4) | (1 << 8), "C4_C8_free"});
        }
        for (int L : {8, 10, 12}) {
            cases.push_back({pname + "_L" + std::to_string(L) + "_C4C8C16free",
                             repeat_pat(pat, L), (1 << 4) | (1 << 8) | (1 << 16), "C4_C8_C16_free"});
        }
    }

    int sweep_sat = 0;
    u64 sweep_nodes = 0;
    for (int mask = 0; mask < 256; ++mask) {
        std::vector<int> w(8);
        for (int i = 0; i < 8; ++i) w[i] = ((mask >> i) & 1) ? 4 : 3;
        auto r = solve_layered_tube_explicit("sweep", w, (1 << 4) | (1 << 8));
        sweep_nodes += r.nodes;
        if (r.sat) sweep_sat++;
    }
    std::cout << "[MISSION3_SWEEP_ALL_256_PROFILES_W34_L8] C4_C8_free sat_profiles="
              << sweep_sat << "/256 total_nodes=" << sweep_nodes << std::endl;

    std::ofstream jf(out_json);
    jf << "{\n  \"mission\": \"Mission 3 — Branch 1 Gap B1 (Bipartite Cubic Layered Tubes width <= 4.0)\",\n";
    jf << "  \"all_256_w34_L8_C4C8free_sat_count\": " << sweep_sat << ",\n";
    jf << "  \"all_256_w34_L8_C4C8free_total_nodes\": " << sweep_nodes << ",\n";
    jf << "  \"entries\": [\n";

    for (size_t idx = 0; idx < cases.size(); ++idx) {
        const auto& c = cases[idx];
        auto r = solve_layered_tube_explicit(c.name, c.widths, c.forbid_mask);
        int sum_w = std::accumulate(r.widths.begin(), r.widths.end(), 0);
        int g = std::gcd(sum_w, r.L);
        std::string avg_w = std::to_string(sum_w / g) + "/" + std::to_string(r.L / g);

        std::cout << "[MISSION3_B1] " << r.profile_name
                  << " L=" << r.L << " avgW=" << avg_w << " mode=" << c.mode
                  << " status=" << (r.sat ? "SAT" : "UNSAT")
                  << " nodes=" << r.nodes << " n=" << r.n_verts
                  << " m=" << r.witness_edges.size()
                  << " wall_sec=" << r.wall_sec << std::endl;

        jf << "    {\n";
        jf << "      \"name\": \"" << r.profile_name << "\",\n";
        jf << "      \"mode\": \"" << c.mode << "\",\n";
        jf << "      \"L\": " << r.L << ",\n";
        jf << "      \"avg_width_exact\": \"" << avg_w << "\",\n";
        jf << "      \"widths\": [";
        for (size_t i = 0; i < r.widths.size(); ++i) { if (i) jf << ","; jf << r.widths[i]; }
        jf << "],\n";
        jf << "      \"status\": \"" << (r.sat ? "SAT" : "UNSAT") << "\",\n";
        jf << "      \"exhaustive_completed\": true,\n";
        jf << "      \"nodes\": " << r.nodes << ",\n";
        jf << "      \"n_verts\": " << r.n_verts << ",\n";
        jf << "      \"wall_sec\": " << r.wall_sec << ",\n";
        jf << "      \"witness_edges\": [";
        for (size_t e = 0; e < r.witness_edges.size(); ++e) {
            if (e) jf << ",";
            jf << "[" << r.witness_edges[e].first << "," << r.witness_edges[e].second << "]";
        }
        jf << "]\n    }" << (idx + 1 < cases.size() ? "," : "") << "\n";
    }

    auto t1 = std::chrono::steady_clock::now();
    double sec = std::chrono::duration<double>(t1 - t0).count();
    jf << "  ],\n  \"wall_sec\": " << sec << "\n}\n";
    std::cout << "MISSION3_DONE wall_sec=" << sec << std::endl;
    return 0;
}
