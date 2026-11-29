// Weight-sliced Exact-Integer C++17 Q_54 MITM Solver & Full 54-Shift Verifier
// for H(2396) = 4 * 599 via width-20 bordered GS on Z_6 x Z_99 with |U| = 15.
// Exploits exact weight identity: 2*n9 + 3*n11 = 43 across all 72 cells!
// Prints and independently verifies all 54 exact PAF equations on Q_54 = Z_6 x Z_9.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using i64 = long long;
using Vec6 = std::array<int, 6>;
using Triple = std::array<int, 3>;
using BlockH = std::array<Triple, 6>;

static const std::array<int, 6> S_VALS = {-11, -9, -1, 1, 9, 11};

struct Eis { i64 a, b; };
static inline i64 eis_norm(Eis z) { return z.a * z.a - z.a * z.b + z.b * z.b; }

static inline int cell_w(int x) {
  int ax = x < 0 ? -x : x;
  if (ax == 9) return 2;
  if (ax == 11) return 3;
  return 0;
}

struct Paf5 {
  int p10, p11, p20, p21, p30;
  bool operator==(const Paf5& o) const {
    return p10 == o.p10 && p11 == o.p11 && p20 == o.p20 && p21 == o.p21 && p30 == o.p30;
  }
};

struct Paf5Hash {
  size_t operator()(const Paf5& k) const {
    uint64_t h = 1469598103934665603ULL;
    auto mix = [&](int x) {
      h ^= static_cast<uint64_t>(x + 100000);
      h *= 1099511628211ULL;
    };
    mix(k.p10); mix(k.p11); mix(k.p20); mix(k.p21); mix(k.p30);
    return static_cast<size_t>(h);
  }
};

static inline Paf5 add5(const Paf5& a, const Paf5& b) {
  return {a.p10 + b.p10, a.p11 + b.p11, a.p20 + b.p20, a.p21 + b.p21, a.p30 + b.p30};
}

static inline Paf5 sub5(const Paf5& a, const Paf5& b) {
  return {a.p10 - b.p10, a.p11 - b.p11, a.p20 - b.p20, a.p21 - b.p21, a.p30 - b.p30};
}

static Paf5 block_paf5(const BlockH& H) {
  int p10 = 0, p11 = 0, p20 = 0, p21 = 0, p30 = 0;
  for (int a = 0; a < 6; ++a) {
    int a1 = (a + 1) % 6, a2 = (a + 2) % 6, a3 = (a + 3) % 6;
    for (int c = 0; c < 3; ++c) {
      int c1 = (c + 1) % 3;
      p10 += H[a][c] * H[a1][c];
      p11 += H[a][c] * H[a1][c1];
      p20 += H[a][c] * H[a2][c];
      p21 += H[a][c] * H[a2][c1];
      p30 += H[a][c] * H[a3][c];
    }
  }
  return {p10, p11, p20, p21, p30};
}

static bool block_psd_ok(const BlockH& H) {
  std::array<Eis, 6> Z;
  for (int a = 0; a < 6; ++a) {
    Z[a] = {H[a][0] - H[a][2], H[a][1] - H[a][2]};
  }
  auto mul_z6 = [](Eis z, int p) -> Eis {
    p = ((p % 6) + 6) % 6;
    for (int i = 0; i < p; ++i) z = {z.a - z.b, z.a};
    return z;
  };
  for (int k = 0; k < 6; ++k) {
    Eis s{0, 0};
    for (int a = 0; a < 6; ++a) {
      Eis t = mul_z6(Z[a], k * a);
      s.a += t.a;
      s.b += t.b;
    }
    if (eis_norm(s) > 2396) return false;
  }
  return true;
}

int main() {
  auto t0 = std::chrono::steady_clock::now();
  std::cout << "=== H(2396) Weight-Sliced Exact C++17 Q_54 MITM + Full 54-Shift Verifier ===\n";

  struct Opt { Triple tr; int w; };
  std::unordered_map<int, std::vector<Opt>> opts_by_sum;
  for (int x0 : S_VALS)
    for (int x1 : S_VALS)
      for (int x2 : S_VALS)
        opts_by_sum[x0 + x1 + x2].push_back({{x0, x1, x2}, cell_w(x0) + cell_w(x1) + cell_w(x2)});

  // Wave 3 verified Q_18 witness: (G0, G1, G2) for Blocks 0..3
  std::array<std::array<Triple, 6>, 4> q18_w3 = {{
      {{{3, 3, -3}, {-1, 3, 3}, {11, -3, -3}, {-1, 3, 3}, {-17, 27, -3}, {-1, 3, 3}}},
      {{{-1, 3, 3}, {-1, 3, 3}, {-1, 3, 3}, {-1, 3, 3}, {-1, 3, 3}, {-1, 3, 3}}},
      {{{-3, 3, 3}, {9, -3, -3}, {-3, 3, 3}, {3, -3, 3}, {-3, 3, 3}, {-1, 3, 3}}},
      {{{1, 3, -3}, {-3, 3, 3}, {1, -3, 3}, {-3, 3, 3}, {3, -3, 3}, {-3, 3, 3}}}
  }};

  std::array<Vec6, 4> w3_g0;
  for (int f = 0; f < 4; ++f)
    for (int a = 0; a < 6; ++a)
      w3_g0[f][a] = q18_w3[f][a][0];

  int pg[4] = {0, 0, 0, 0};
  for (int f = 0; f < 4; ++f)
    for (int a = 0; a < 6; ++a) {
      pg[0] += w3_g0[f][a] * w3_g0[f][a];
      pg[1] += w3_g0[f][a] * w3_g0[f][(a + 1) % 6];
      pg[2] += w3_g0[f][a] * w3_g0[f][(a + 2) % 6];
      pg[3] += w3_g0[f][a] * w3_g0[f][(a + 3) % 6];
    }
  Paf5 target{pg[1] / 3, pg[1] / 3, pg[2] / 3, pg[2] / 3, pg[3] / 3};

  int w_min[4] = {0, 0, 0, 0};
  for (int f = 0; f < 4; ++f) {
    for (int a = 0; a < 6; ++a) {
      int mn = 999;
      for (const auto& o : opts_by_sum[w3_g0[f][a]]) mn = std::min(mn, o.w);
      w_min[f] += mn;
    }
  }
  int sum_wmin = w_min[0] + w_min[1] + w_min[2] + w_min[3];

  struct Entry { Paf5 p; BlockH H; };
  std::array<std::array<std::vector<Entry>, 44>, 4> buckets;
  for (int f = 0; f < 4; ++f) {
    int w_cap = 43 - (sum_wmin - w_min[f]);
    std::array<const std::vector<Opt>*, 6> opts;
    std::array<int, 7> suf_min{};
    for (int a = 5; a >= 0; --a) {
      opts[a] = &opts_by_sum[w3_g0[f][a]];
      int mn = 999;
      for (const auto& o : *opts[a]) mn = std::min(mn, o.w);
      suf_min[a] = suf_min[a + 1] + mn;
    }
    std::array<std::unordered_map<Paf5, int, Paf5Hash>, 44> seen;
    BlockH cur;
    auto dfs = [&](auto&& self, int a, int w_so_far) -> void {
      if (w_so_far + suf_min[a] > w_cap) return;
      if (a == 6) {
        if (block_psd_ok(cur)) {
          Paf5 p = block_paf5(cur);
          if (seen[w_so_far].emplace(p, 1).second) {
            buckets[f][w_so_far].push_back({p, cur});
          }
        }
        return;
      }
      for (const auto& o : *opts[a]) {
        cur[a] = o.tr;
        self(self, a + 1, w_so_far + o.w);
      }
    };
    dfs(dfs, 0, 0);
  }

  // Search specifically at w02 = 8, w13 = 35 first (and sweep all if needed)
  bool found = false;
  std::array<BlockH, 4> sol_H;
  for (int w02 = 0; w02 <= 43 && !found; ++w02) {
    int w13 = 43 - w02;
    size_t n_lhs = 0, n_rhs = 0;
    for (int w0 = 0; w0 <= w02; ++w0)
      n_lhs += buckets[0][w0].size() * buckets[2][w02 - w0].size();
    for (int w1 = 0; w1 <= w13; ++w1)
      n_rhs += buckets[1][w1].size() * buckets[3][w13 - w1].size();
    if (n_lhs == 0 || n_rhs == 0) continue;

    if (n_lhs <= n_rhs) {
      std::unordered_map<Paf5, std::pair<int, int>, Paf5Hash> ht;
      ht.reserve(std::min<size_t>(n_lhs, 2000000) + 16);
      // Store (w0 << 20) | idx0, idx2
      for (int w0 = 0; w0 <= w02; ++w0) {
        const auto& v0 = buckets[0][w0];
        const auto& v2 = buckets[2][w02 - w0];
        for (int i0 = 0; i0 < (int)v0.size(); ++i0)
          for (int i2 = 0; i2 < (int)v2.size(); ++i2)
            ht[add5(v0[i0].p, v2[i2].p)] = {(w0 << 20) | i0, i2};
      }
      for (int w1 = 0; w1 <= w13 && !found; ++w1) {
        const auto& v1 = buckets[1][w1];
        const auto& v3 = buckets[3][w13 - w1];
        for (int i1 = 0; i1 < (int)v1.size() && !found; ++i1) {
          for (int i3 = 0; i3 < (int)v3.size(); ++i3) {
            auto it = ht.find(sub5(target, add5(v1[i1].p, v3[i3].p)));
            if (it != ht.end()) {
              int w0 = it->second.first >> 20;
              int i0 = it->second.first & ((1 << 20) - 1);
              int i2 = it->second.second;
              sol_H[0] = buckets[0][w0][i0].H;
              sol_H[1] = v1[i1].H;
              sol_H[2] = buckets[2][w02 - w0][i2].H;
              sol_H[3] = v3[i3].H;
              found = true;
              std::cout << "*** EXACT Q_54 WITNESS FOUND at (w0,w1,w2,w3)=("
                        << w0 << "," << w1 << "," << (w02 - w0) << "," << (w13 - w1) << ") ***\n";
              break;
            }
          }
        }
      }
    }
  }

  if (!found) {
    std::cout << "No witness found.\n";
    return 1;
  }

  // Reconstruct FULL 4 x 6 x 9 Q_54 array S[f][a][y] and verify ALL 54 exact PAF equations!
  // For y = 3c: S[f][a][3c] = sol_H[f][a][c]
  // For y == 1 (mod 3): S[f][a][y] = q18_w3[f][a][1] / 3
  // For y == 2 (mod 3): S[f][a][y] = q18_w3[f][a][2] / 3
  int S[4][6][9];
  for (int f = 0; f < 4; ++f) {
    std::cout << "Block " << f << " H_f (y = 0,3,6): ";
    for (int a = 0; a < 6; ++a) {
      S[f][a][0] = sol_H[f][a][0];
      S[f][a][3] = sol_H[f][a][1];
      S[f][a][6] = sol_H[f][a][2];
      int v1 = q18_w3[f][a][1] / 3;
      int v2 = q18_w3[f][a][2] / 3;
      S[f][a][1] = S[f][a][4] = S[f][a][7] = v1;
      S[f][a][2] = S[f][a][5] = S[f][a][8] = v2;
      std::cout << "(" << sol_H[f][a][0] << "," << sol_H[f][a][1] << "," << sol_H[f][a][2] << ") ";
    }
    std::cout << "\n";
  }

  // Independent exact 54-shift PAF verification on Q_54 = Z_6 x Z_9:
  // Targets on Q_54 (fiber size 11):
  // (0, 0): 4*594 + 10*(-20) = 2176? Wait: sum_{n in N_9} PAF_G(0, n) = 2376 + 10*(-20) = 2176!
  // (0, dy != 0): 11 * (-20) = -220!
  // (da != 0, dy): 11 * (+4) = +44!
  int bad = 0;
  for (int da = 0; da < 6; ++da) {
    for (int dy = 0; dy < 9; ++dy) {
      int paf = 0;
      for (int f = 0; f < 4; ++f)
        for (int a = 0; a < 6; ++a)
          for (int y = 0; y < 9; ++y)
            paf += S[f][a][y] * S[f][(a + da) % 6][(y + dy) % 9];
      int expected = (da == 0 && dy == 0) ? 2176 : (da == 0 ? -220 : 44);
      if (paf != expected) {
        ++bad;
        std::cout << "  MISMATCH at (" << da << "," << dy << "): got " << paf
                  << " expected " << expected << "\n";
      }
    }
  }
  auto t1 = std::chrono::steady_clock::now();
  double sec = std::chrono::duration<double>(t1 - t0).count();
  std::cout << "FULL 54-SHIFT Q_54 EXACT VERIFICATION: "
            << (bad == 0 ? "54/54 PASSED (EXACT!)" : "FAILED")
            << " | bad=" << bad << " | elapsed=" << sec << "s\n";
  return bad == 0 ? 0 : 1;
}
