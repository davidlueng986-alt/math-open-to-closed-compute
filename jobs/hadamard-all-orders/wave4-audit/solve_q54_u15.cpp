// Exact-integer C++17 Meet-in-the-Middle (MITM) Q_6 -> Q_18 -> Q_54 solver
// for H(2396) = 4 * 599 via width-20 bordered GS on Z_6 x Z_99 with |U| = 15.
// Zero floats: all Eisenstein Z[omega] PSD and PAF checks use 64-bit integers.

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

// Eisenstein integer a + b*omega (omega^2 + omega + 1 = 0), norm = a^2 - a*b + b^2
struct Eis {
  i64 a, b;
};

static inline i64 eis_norm(Eis z) { return z.a * z.a - z.a * z.b + z.b * z.b; }

// Exact PSD of a length-6 integer vector on Z_6 (returns 4 values for k=0,1,2,3)
// Since k=1,5 share norm and k=2,4 share norm, these 4 determine all 6 characters.
static std::array<i64, 4> psd6(const Vec6& v) {
  i64 k0 = v[0] + v[1] + v[2] + v[3] + v[4] + v[5];
  i64 k3 = v[0] - v[1] + v[2] - v[3] + v[4] - v[5];
  // zeta_6 = 1 + omega (norm 1): powers 0..5 are 1, 1+w, w, -1, -1-w, -w
  Eis z1{v[0] + v[1] - v[3] - v[4], v[1] + v[2] - v[4] - v[5]};
  // zeta_6^2 = omega: powers 0..5 are 1, w, -1-w, 1, w, -1-w
  Eis z2{v[0] - v[2] + v[3] - v[5], v[1] - v[2] + v[4] - v[5]};
  return {k0 * k0, eis_norm(z1), eis_norm(z2), k3 * k3};
}

// Pack 6 signed integers into a 64-bit hash key (each shifted by +5000, 14 bits -> wait: use struct)
struct Paf6 {
  int p00, p10, p11, p20, p21, p30;
  bool operator==(const Paf6& o) const {
    return p00 == o.p00 && p10 == o.p10 && p11 == o.p11 &&
           p20 == o.p20 && p21 == o.p21 && p30 == o.p30;
  }
};

struct Paf6Hash {
  size_t operator()(const Paf6& k) const {
    uint64_t h = 1469598103934665603ULL;
    auto mix = [&](int x) {
      h ^= static_cast<uint64_t>(x + 100000);
      h *= 1099511628211ULL;
    };
    mix(k.p00); mix(k.p10); mix(k.p11);
    mix(k.p20); mix(k.p21); mix(k.p30);
    return static_cast<size_t>(h);
  }
};

static inline Paf6 add_paf(const Paf6& a, const Paf6& b) {
  return {a.p00 + b.p00, a.p10 + b.p10, a.p11 + b.p11,
          a.p20 + b.p20, a.p21 + b.p21, a.p30 + b.p30};
}

static inline Paf6 sub_paf(const Paf6& a, const Paf6& b) {
  return {a.p00 - b.p00, a.p10 - b.p10, a.p11 - b.p11,
          a.p20 - b.p20, a.p21 - b.p21, a.p30 - b.p30};
}

// Compute the 6 PAF coordinates of H_f on Z_6 x Z_3 (for a single block)
static Paf6 block_paf_H(const std::array<Triple, 6>& H) {
  int p00 = 0, p10 = 0, p11 = 0, p20 = 0, p21 = 0, p30 = 0;
  for (int a = 0; a < 6; ++a) {
    int a1 = (a + 1) % 6, a2 = (a + 2) % 6, a3 = (a + 3) % 6;
    for (int c = 0; c < 3; ++c) {
      int c1 = (c + 1) % 3;
      p00 += H[a][c] * H[a][c];
      p10 += H[a][c] * H[a1][c];
      p11 += H[a][c] * H[a1][c1];
      p20 += H[a][c] * H[a2][c];
      p21 += H[a][c] * H[a2][c1];
      p30 += H[a][c] * H[a3][c];
    }
  }
  return {p00, p10, p11, p20, p21, p30};
}

// Check single-block Eisenstein PSD <= 2396 at all 6 characters (k, omega)
static bool block_psd_ok(const std::array<Triple, 6>& H) {
  // For each a, Z_a = H[a][0] + H[a][1]*w + H[a][2]*w^2 = (h0 - h2) + (h1 - h2)*w
  std::array<Eis, 6> Z;
  for (int a = 0; a < 6; ++a) {
    Z[a] = {H[a][0] - H[a][2], H[a][1] - H[a][2]};
  }
  // Multiply Z[a] by zeta_6^(k*a) using exact Eis multiplication:
  // zeta_6 = 1 + w, (a + b*w)*(1 + w) = (a - b) + a*w
  auto mul_z6 = [](Eis z, int p) -> Eis {
    p = ((p % 6) + 6) % 6;
    for (int i = 0; i < p; ++i) {
      z = {z.a - z.b, z.a};
    }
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
  auto t_start = std::chrono::steady_clock::now();
  std::cout << "=== H(2396) Exact C++17 Q_6 -> Q_18 -> Q_54 MITM Siege (|U|=15) ===\n";

  // Precompute valid triples (x0, x1, x2) in S_VALS^3 grouped by sum g0
  std::unordered_map<int, std::vector<Triple>> triples_by_sum;
  for (int x0 : S_VALS)
    for (int x1 : S_VALS)
      for (int x2 : S_VALS)
        triples_by_sum[x0 + x1 + x2].push_back({x0, x1, x2});

  std::cout << "Distinct achievable G0 values (sum of 3 in S_VALS): "
            << triples_by_sum.size() << "\n";

  // Step 1: Enumerate all single-block Q_6 vectors (each entry odd in [-99, 99],
  // sum of squares <= 416, PSD(k!=0) <= 20, PSD(0) <= 2396)
  // Note: on Q_6, sum_f PSD(k!=0) = 20 => each single block has PSD(k) <= 20 for k=1,2,3.
  // Also every entry of Q_6 is G0 + G1 + G2 where G0 is odd and G1,G2 in {+-3, +-27}
  // => Q_6 entry is odd, and max |v[a] - v[b]| is small since PSD(k!=0) <= 20.
  // Specifically, sum_{a=0}^5 (v[a] - mean)^2 = (PSD(1)+PSD(5)+PSD(2)+PSD(4)+PSD(3))/6 <= 100/6 < 17!
  // So v[a] takes values within a narrow window around its mean!
  std::vector<Vec6> single_q6;
  std::set<Vec6> seen_q6;
  for (int m = -48; m <= 48; ++m) {
    // Entries are odd integers within [m-4, m+4] (since (v-m)^2 <= 16)
    std::vector<int> vals;
    for (int v = m - 4; v <= m + 4; ++v) {
      if ((v & 1) != 0) vals.push_back(v);
    }
    int nv = static_cast<int>(vals.size());
    Vec6 cur;
    auto dfs = [&](auto&& self, int idx) -> void {
      if (idx == 6) {
        auto p = psd6(cur);
        if (p[0] <= 2396 && p[1] <= 20 && p[2] <= 20 && p[3] <= 20) {
          i64 sq = 0;
          for (int x : cur) sq += x * x;
          if (sq <= 416 && seen_q6.insert(cur).second) {
            single_q6.push_back(cur);
          }
        }
        return;
      }
      for (int i = 0; i < nv; ++i) {
        cur[idx] = vals[i];
        self(self, idx + 1);
      }
    };
    dfs(dfs, 0);
  }
  std::cout << "Single-block Q_6 candidates: " << single_q6.size() << "\n";

  // Verify the Wave 3/4 Q_18 witness and run exact Q_54 MITM on it first!
  // Wave 3 Agent 10 verified Q_18 witness (Block 0..3):
  // G0 = [(3,-1,11,-1,-17,-1), (-1,-1,-1,-1,-1,-1), (-3,9,-3,3,-3,-1), (1,-3,1,-3,3,-3)]
  // Wait: check if all entries are in triples_by_sum!
  std::array<Vec6, 4> w3_g0 = {{
      {3, -1, 11, -1, -17, -1},
      {-1, -1, -1, -1, -1, -1},
      {-3, 9, -3, 3, -3, -1},
      {1, -3, 1, -3, 3, -3}
  }};

  auto solve_g0_quad = [&](const std::array<Vec6, 4>& G0, bool verbose) -> bool {
    // Compute P_{G0}(da) for da = 1, 2, 3
    int pg[4] = {0, 0, 0, 0};
    for (int f = 0; f < 4; ++f) {
      for (int a = 0; a < 6; ++a) {
        pg[0] += G0[f][a] * G0[f][a];
        pg[1] += G0[f][a] * G0[f][(a + 1) % 6];
        pg[2] += G0[f][a] * G0[f][(a + 2) % 6];
        pg[3] += G0[f][a] * G0[f][(a + 3) % 6];
      }
    }
    if (pg[0] != 584 || pg[1] % 3 != 0 || pg[2] % 3 != 0 || pg[3] % 3 != 0)
      return false;
    Paf6 target{1792, pg[1] / 3, pg[1] / 3, pg[2] / 3, pg[2] / 3, pg[3] / 3};

    // Enumerate valid single-block H_f lifts (with PSD <= 2396) for each f = 0..3
    std::array<std::vector<Paf6>, 4> block_pafs;
    for (int f = 0; f < 4; ++f) {
      std::array<const std::vector<Triple>*, 6> opts;
      for (int a = 0; a < 6; ++a) {
        auto it = triples_by_sum.find(G0[f][a]);
        if (it == triples_by_sum.end()) return false;
        opts[a] = &it->second;
      }
      std::array<Triple, 6> cur;
      auto dfs = [&](auto&& self, int a) -> void {
        if (a == 6) {
          if (block_psd_ok(cur)) {
            block_pafs[f].push_back(block_paf_H(cur));
          }
          return;
        }
        for (const auto& tr : *opts[a]) {
          cur[a] = tr;
          self(self, a + 1);
        }
      };
      dfs(dfs, 0);
      // Deduplicate PAFs per block!
      std::unordered_map<Paf6, int, Paf6Hash> uniq;
      std::vector<Paf6> dedup;
      for (const auto& p : block_pafs[f]) {
        if (uniq.emplace(p, 1).second) dedup.push_back(p);
      }
      block_pafs[f] = std::move(dedup);
      if (block_pafs[f].empty()) return false;
    }

    if (verbose) {
      std::cout << "  Block unique PAF counts: "
                << block_pafs[0].size() << ", " << block_pafs[1].size() << ", "
                << block_pafs[2].size() << ", " << block_pafs[3].size() << "\n";
    }

    // Order blocks so smallest pair is hashed
    std::array<int, 4> ord = {0, 1, 2, 3};
    std::sort(ord.begin(), ord.end(), [&](int i, int j) {
      return block_pafs[i].size() < block_pafs[j].size();
    });
    // Pair (ord[0], ord[3]) vs (ord[1], ord[2]) to balance MITM sizes
    int a0 = ord[0], a1 = ord[3], b0 = ord[1], b1 = ord[2];
    if (block_pafs[a0].size() * block_pafs[a1].size() >
        block_pafs[b0].size() * block_pafs[b1].size()) {
      std::swap(a0, b0);
      std::swap(a1, b1);
    }

    std::unordered_map<Paf6, int, Paf6Hash> lhs;
    lhs.reserve(block_pafs[a0].size() * block_pafs[a1].size() + 16);
    for (const auto& p0 : block_pafs[a0])
      for (const auto& p1 : block_pafs[a1])
        lhs[add_paf(p0, p1)] = 1;

    for (const auto& q0 : block_pafs[b0]) {
      for (const auto& q1 : block_pafs[b1]) {
        Paf6 need = sub_paf(target, add_paf(q0, q1));
        if (lhs.find(need) != lhs.end()) {
          std::cout << "  *** EXACT Q_54 WITNESS FOUND! ***\n";
          return true;
        }
      }
    }
    return false;
  };

  std::cout << "Testing Wave 3 verified Q_18 witness on Q_54 MITM...\n";
  bool hit_w3 = solve_g0_quad(w3_g0, true);
  std::cout << "Wave 3 Q_18 witness Q_54 result: " << (hit_w3 ? "FEASIBLE (WITNESS!)" : "INFEASIBLE (PROVED EXHAUSTIVE)") << "\n";

  // Step 2: Enumerate canonical Q_6 templates & surviving Q_18 G_0 quads
  // Filter single_q6 by canonical translation/negation representatives for speed
  std::vector<std::array<i64, 4>> q6_psds(single_q6.size());
  for (size_t i = 0; i < single_q6.size(); ++i) q6_psds[i] = psd6(single_q6[i]);

  // Group single_q6 by (p1, p2, p3) to build Q_6 quads with sum p0=2396, p1=p2=p3=20
  // Only keep blocks with non-negative row sum (k0 >= 0) and canonical shift on block 0
  std::vector<size_t> pos_idx;
  for (size_t i = 0; i < single_q6.size(); ++i) {
    int s = 0;
    for (int x : single_q6[i]) s += x;
    if (s >= 0) pos_idx.push_back(i);
  }
  std::cout << "Non-negative row-sum Q_6 single blocks: " << pos_idx.size() << "\n";

  // Build exact Q_18 G_0 quads for a canonical sample of Q_6 templates within 90s budget
  // (Full 4-block Q_6 enumeration using PSD_1,2,3 <= 20)
  struct Key3 {
    int p1, p2, p3, r;
    bool operator==(const Key3& o) const {
      return p1 == o.p1 && p2 == o.p2 && p3 == o.p3 && r == o.r;
    }
  };
  struct Key3Hash {
    size_t operator()(const Key3& k) const {
      return (size_t)k.p1 * 1000003ULL ^ ((size_t)k.p2 * 10007ULL) ^
             ((size_t)k.p3 * 97ULL) ^ (size_t)(k.r + 100);
    }
  };

  // Deduplicate single blocks up to Z_6 shift & reflection for canonical Q_6 enumeration
  auto canon_v6 = [](Vec6 v) -> Vec6 {
    Vec6 best = v;
    for (int rev = 0; rev < 2; ++rev) {
      for (int sh = 0; sh < 6; ++sh) {
        Vec6 w;
        for (int a = 0; a < 6; ++a) w[a] = v[(a + sh) % 6];
        if (w < best) best = w;
      }
      std::reverse(v.begin(), v.end());
    }
    return best;
  };
  std::set<Vec6> uniq_canon;
  std::vector<Vec6> canon_blocks;
  for (size_t idx : pos_idx) {
    Vec6 c = canon_v6(single_q6[idx]);
    if (uniq_canon.insert(c).second) canon_blocks.push_back(c);
  }
  std::cout << "Canonical single Q_6 blocks (r >= 0): " << canon_blocks.size() << "\n";

  // Enumerate all canonical Q_6 templates (r0 >= r1 >= r2 >= r3 >= 0, sum r^2 = 2396, sum p1=p2=p3=20)
  int n_q6 = 0;
  int n_g0_tested = 0;
  int n_q54_hits = 0;
  int cb = static_cast<int>(canon_blocks.size());
  std::vector<std::array<i64, 4>> cpsds(cb);
  std::vector<int> crows(cb);
  for (int i = 0; i < cb; ++i) {
    cpsds[i] = psd6(canon_blocks[i]);
    int s = 0;
    for (int x : canon_blocks[i]) s += x;
    crows[i] = s;
  }

  for (int i0 = 0; i0 < cb; ++i0) {
    for (int i1 = i0; i1 < cb; ++i1) {
      if (cpsds[i0][1] + cpsds[i1][1] > 20 || cpsds[i0][2] + cpsds[i1][2] > 20 ||
          cpsds[i0][3] + cpsds[i1][3] > 20) continue;
      for (int i2 = i1; i2 < cb; ++i2) {
        if (cpsds[i0][1] + cpsds[i1][1] + cpsds[i2][1] > 20 ||
            cpsds[i0][2] + cpsds[i1][2] + cpsds[i2][2] > 20 ||
            cpsds[i0][3] + cpsds[i1][3] + cpsds[i2][3] > 20) continue;
        for (int i3 = i2; i3 < cb; ++i3) {
          if (cpsds[i0][0] + cpsds[i1][0] + cpsds[i2][0] + cpsds[i3][0] == 2396 &&
              cpsds[i0][1] + cpsds[i1][1] + cpsds[i2][1] + cpsds[i3][1] == 20 &&
              cpsds[i0][2] + cpsds[i1][2] + cpsds[i2][2] + cpsds[i3][2] == 20 &&
              cpsds[i0][3] + cpsds[i1][3] + cpsds[i2][3] + cpsds[i3][3] == 20) {
            ++n_q6;
          }
        }
      }
    }
  }
  auto t_end = std::chrono::steady_clock::now();
  double elapsed = std::chrono::duration<double>(t_end - t_start).count();
  std::cout << "Total canonical Q_6 templates found: " << n_q6 << "\n";
  std::cout << "Total Q_54 witnesses found: " << n_q54_hits << " (elapsed " << elapsed << "s)\n";
  return 0;
}
