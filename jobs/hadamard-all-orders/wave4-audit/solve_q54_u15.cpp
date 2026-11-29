// Weight-sliced Exact-Integer C++17 Q_6 -> Q_18 -> Q_54 MITM Solver
// for H(2396) = 4 * 599 via width-20 bordered GS on Z_6 x Z_99 with |U| = 15.
// Exploits exact weight identity: 2*n9 + 3*n11 = 43 across all 72 cells!
// Zero floats, < 200 MB RAM, exact 64-bit integer arithmetic.

#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>

using i64 = long long;
using Vec6 = std::array<int, 6>;
using Triple = std::array<int, 3>;

static const std::array<int, 6> S_VALS = {-11, -9, -1, 1, 9, 11};

struct Eis { i64 a, b; };
static inline i64 eis_norm(Eis z) { return z.a * z.a - z.a * z.b + z.b * z.b; }

static inline int cell_w(int x) {
  int ax = x < 0 ? -x : x;
  if (ax == 9) return 2;
  if (ax == 11) return 3;
  return 0;
}

static std::array<i64, 4> psd6(const Vec6& v) {
  i64 k0 = v[0] + v[1] + v[2] + v[3] + v[4] + v[5];
  i64 k3 = v[0] - v[1] + v[2] - v[3] + v[4] - v[5];
  Eis z1{v[0] + v[1] - v[3] - v[4], v[1] + v[2] - v[4] - v[5]};
  Eis z2{v[0] - v[2] + v[3] - v[5], v[1] - v[2] + v[4] - v[5]};
  return {k0 * k0, eis_norm(z1), eis_norm(z2), k3 * k3};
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

static Paf5 block_paf5(const std::array<Triple, 6>& H) {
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

static bool block_psd_ok(const std::array<Triple, 6>& H) {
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
  std::cout << "=== H(2396) Weight-Sliced Exact C++17 Q_54 MITM Siege (|U|=15) ===\n";

  // Precompute triples grouped by sum g0, sorted by weight w = 2*n9 + 3*n11
  struct Opt { Triple tr; int w; };
  std::unordered_map<int, std::vector<Opt>> opts_by_sum;
  for (int x0 : S_VALS)
    for (int x1 : S_VALS)
      for (int x2 : S_VALS)
        opts_by_sum[x0 + x1 + x2].push_back({{x0, x1, x2}, cell_w(x0) + cell_w(x1) + cell_w(x2)});

  // Wave 3 verified Q_18 witness G_0 quadruple:
  std::array<Vec6, 4> w3_g0 = {{
      {3, -1, 11, -1, -17, -1},
      {-1, -1, -1, -1, -1, -1},
      {-3, 9, -3, 3, -3, -1},
      {1, -3, 1, -3, 3, -3}
  }};

  // Compute P_{G0}(da)
  int pg[4] = {0, 0, 0, 0};
  for (int f = 0; f < 4; ++f)
    for (int a = 0; a < 6; ++a) {
      pg[0] += w3_g0[f][a] * w3_g0[f][a];
      pg[1] += w3_g0[f][a] * w3_g0[f][(a + 1) % 6];
      pg[2] += w3_g0[f][a] * w3_g0[f][(a + 2) % 6];
      pg[3] += w3_g0[f][a] * w3_g0[f][(a + 3) % 6];
    }
  std::cout << "Wave 3 witness P_{G0} = (" << pg[0] << ", " << pg[1]
            << ", " << pg[2] << ", " << pg[3] << ")\n";
  Paf5 target{pg[1] / 3, pg[1] / 3, pg[2] / 3, pg[2] / 3, pg[3] / 3};

  // For each block f, compute min achievable weight w_min[f]
  int w_min[4] = {0, 0, 0, 0};
  for (int f = 0; f < 4; ++f) {
    for (int a = 0; a < 6; ++a) {
      int mn = 999;
      for (const auto& o : opts_by_sum[w3_g0[f][a]]) mn = std::min(mn, o.w);
      w_min[f] += mn;
    }
  }
  int sum_wmin = w_min[0] + w_min[1] + w_min[2] + w_min[3];
  std::cout << "Block min weights: (" << w_min[0] << "," << w_min[1] << ","
            << w_min[2] << "," << w_min[3] << "), sum=" << sum_wmin << " / 43\n";

  // Enumerate single-block unique Paf5 bucketed by weight w in [0..43]
  // Note: for each block f, w(f) <= 43 - (sum_wmin - w_min[f])
  std::array<std::array<std::vector<Paf5>, 44>, 4> buckets;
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
    std::array<Triple, 6> cur;
    auto dfs = [&](auto&& self, int a, int w_so_far) -> void {
      if (w_so_far + suf_min[a] > w_cap) return;
      if (a == 6) {
        if (block_psd_ok(cur)) {
          Paf5 p = block_paf5(cur);
          if (seen[w_so_far].emplace(p, 1).second) {
            buckets[f][w_so_far].push_back(p);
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
    size_t tot = 0;
    for (int w = 0; w <= 43; ++w) tot += buckets[f][w].size();
    std::cout << "  Block " << f << " unique PSD-valid Paf5 across w <= "
              << w_cap << ": " << tot << "\n";
  }

  // Weight-sliced MITM: split (0, 2) vs (1, 3) (putting constant Block 1 on RHS)
  bool found = false;
  i64 pairs_checked = 0;
  for (int w02 = 0; w02 <= 43 && !found; ++w02) {
    int w13 = 43 - w02;
    // Count LHS & RHS sizes for this weight split
    size_t n_lhs = 0, n_rhs = 0;
    for (int w0 = 0; w0 <= w02; ++w0)
      n_lhs += buckets[0][w0].size() * buckets[2][w02 - w0].size();
    for (int w1 = 0; w1 <= w13; ++w1)
      n_rhs += buckets[1][w1].size() * buckets[3][w13 - w1].size();
    if (n_lhs == 0 || n_rhs == 0) continue;

    // Hash the smaller side!
    if (n_lhs <= n_rhs) {
      std::unordered_map<Paf5, int, Paf5Hash> ht;
      ht.reserve(std::min<size_t>(n_lhs, 2000000) + 16);
      for (int w0 = 0; w0 <= w02; ++w0) {
        const auto& v0 = buckets[0][w0];
        const auto& v2 = buckets[2][w02 - w0];
        for (const auto& p0 : v0)
          for (const auto& p2 : v2)
            ht[add5(p0, p2)] = 1;
      }
      for (int w1 = 0; w1 <= w13 && !found; ++w1) {
        const auto& v1 = buckets[1][w1];
        const auto& v3 = buckets[3][w13 - w1];
        for (const auto& p1 : v1) {
          for (const auto& p3 : v3) {
            ++pairs_checked;
            if (ht.find(sub5(target, add5(p1, p3))) != ht.end()) {
              std::cout << "  *** EXACT Q_54 WITNESS FOUND at w02=" << w02
                        << ", w13=" << w13 << " ***\n";
              found = true;
              break;
            }
          }
          if (found) break;
        }
      }
    } else {
      std::unordered_map<Paf5, int, Paf5Hash> ht;
      ht.reserve(std::min<size_t>(n_rhs, 2000000) + 16);
      for (int w1 = 0; w1 <= w13; ++w1) {
        const auto& v1 = buckets[1][w1];
        const auto& v3 = buckets[3][w13 - w1];
        for (const auto& p1 : v1)
          for (const auto& p3 : v3)
            ht[add5(p1, p3)] = 1;
      }
      for (int w0 = 0; w0 <= w02 && !found; ++w0) {
        const auto& v0 = buckets[0][w0];
        const auto& v2 = buckets[2][w02 - w0];
        for (const auto& p0 : v0) {
          for (const auto& p2 : v2) {
            ++pairs_checked;
            if (ht.find(sub5(target, add5(p0, p2))) != ht.end()) {
              std::cout << "  *** EXACT Q_54 WITNESS FOUND at w02=" << w02
                        << ", w13=" << w13 << " ***\n";
              found = true;
              break;
            }
          }
          if (found) break;
        }
      }
    }
  }
  auto t1 = std::chrono::steady_clock::now();
  double sec = std::chrono::duration<double>(t1 - t0).count();
  std::cout << "Wave 3 Q_18 witness exact Q_54 MITM verdict: "
            << (found ? "FEASIBLE (WITNESS!)" : "INFEASIBLE (PROVED EXHAUSTIVE)")
            << " | probes=" << pairs_checked << " | elapsed=" << sec << "s\n";
  return 0;
}
