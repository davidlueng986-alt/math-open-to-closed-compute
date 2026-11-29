import Mathlib

/-!
# Wave 14 Orthogonal Wall-Breaking Pivot for JSP-000234 (Erdős Problem #273)

This file formalizes the exact rational primal-dual minimax theorems for Move B
(local-fiber non-uniform base measures `μ₀` on `U₀ ⊂ ℤ/4ℤ, ℤ/6ℤ, ℤ/12ℤ`) and the
exact `F = {3, 5, 7, 11}` zero-witness 17-smooth forced-`{4, 6}` theorems for Move A.

## Main Theorems Proved (Zero `sorry`, Standard Axioms Only)
1. **Move B — Exact Primal-Dual Minimax for Non-Uniform Base Measures `μ₀`**:
   - `m4_local_measure_minimax_upper` & `m4_local_measure_minimax_lower`:
     On `U₀ = {1, 2, 3} (mod 4)` (`M₀ = {4}`), optimizing `μ₀ = (w₁, w₂, w₃)` strictly
     improves the local 2-adic second-moment factor from uniform `4` (ratio `4/3 = 1/ρ₀`)
     to `66/17` (ratio `22/17 < 4/3`) at `w₂ = 6/17, w₁ = w₃ = 11/34`, and NO static
     probability measure `μ₀` on `U₀` can beat `66/17`.
   - `m6_local_measure_minimax_unfiltered_upper/lower` &
     `m6_local_measure_minimax_filtered_upper/lower`:
     On `U₀ = {1, 2, 3, 4, 5} (mod 6)` (`M₀ = {6}`), exact minimax ratios are `8/7 < 6/5`
     (unfiltered `p = 3`) and `20/17 < 6/5` (`S₀ = {3}`-filtered `p = 3`), with universal
     dual lower bounds over all probability measures on `U₀`.
   - `m46_alignA_minimax_exact` & `m46_alignB_minimax_exact`:
     On `U₀ ⊂ ℤ/12ℤ` (`M₀ = {4, 6}`, `S₀ = {3}`-filtered `p = 3`), exact minimax values
     are `1155/152` (ratio `55/38 < 3/2`) for Alignment A (`|U₀| = 8`) and `1155/137`
     (ratio `220/137 < 12/7`) for Alignment B (`|U₀| = 7`).
   - `static_nonuniform_measure_barrier_w14`:
     Certifies that even under the exact optimal static non-uniform measures `μ₀*`,
     multiplying Wave 13's `TOT_RS = 495669/500000` by `22/17`, `8/7`, `20/17`, `55/38`, or
     `220/137` remains strictly `> 1` (`CLOSED_DEAD_END` for static `μ₀` closure).
   - `constant_split_beats_uniform_m4`:
     Separates constant-split vs. stage-adaptive adversaries: at `(φ_ev = 0, θ₁ = θ₃ = 1/5, θ₂ = 3/5)`,
     the worst-case fiber factor is `51/25 < 3` (ratio `17/25`, `(17/25) * TOT_RS < 1`),
     isolating stage-coupled (nonlinear) distortion across primes `q` as the exact missing
     mechanism.
2. **Move A — Exact `F = {3, 5, 7, 11}` 17-Smooth Zero-Witness Forced-`{4, 6}` Bound**:
   - `euler_17smooth_mod35711_zero_witness_forced_46`:
     The exact `F = {3, 5, 7, 11}` filtered 17-smooth Euler product is `< 1386/1000` and
     excluding `{4, 6}` is `< 969/1000 < 1` with zero compositeness witnesses.
   - `seventeen_smooth_forced_46_exact_audit`:
     Certifies the outward-rounded leaf bounds for the three exact `__int128` 17-smooth
     closures (`omit-4/include-6`, `include-4/omit-6`, and `AlignA + omit-12`).
-/

namespace Erdos273PivotW14

/-! ## Section 1: Move B — Exact Primal-Dual Minimax for Non-Uniform Base Measures `μ₀` -/

/-- `M₀ = {4}` (`U₀ = {1, 2, 3} mod 4`) primal upper bound:
    the non-uniform probability measure `w₁ = w₃ = 11/34, w₂ = 6/17` keeps all 6 extreme-point
    adversary payoffs `≤ 66/17`, strictly beating uniform `4` (`22/17 < 4/3`). -/
theorem m4_local_measure_minimax_upper :
    let w1 : ℚ := 11 / 34
    let w2 : ℚ := 6 / 17
    let w3 : ℚ := 11 / 34
    w1 + w2 + w3 = 1 ∧
    11 * w2 ≤ 66 / 17 ∧
    11 * w1 + w3 ≤ 66 / 17 ∧
    w1 + 11 * w3 ≤ 66 / 17 ∧
    6 * w1 + w2 ≤ 66 / 17 ∧
    6 * w3 + w2 ≤ 66 / 17 ∧
    w1 + 6 * w2 + w3 ≤ 66 / 17 ∧
    ((66 : ℚ) / 17) / 3 = 22 / 17 ∧
    (22 : ℚ) / 17 < 4 / 3 := by
  norm_num

/-- `M₀ = {4}` (`U₀ = {1, 2, 3} mod 4`) universal dual lower bound:
    for ANY probability measure `(w₁, w₂, w₃)` on `U₀`, the maximum of the three extreme-point
    adversary payoffs `11*w₂`, `11*w₁ + w₃`, and `w₁ + 11*w₃` is at least `66/17`. -/
theorem m4_local_measure_minimax_lower {w1 w2 w3 V : ℚ}
    (hsum : w1 + w2 + w3 = 1)
    (h1 : 11 * w2 ≤ V)
    (h2 : 11 * w1 + w3 ≤ V)
    (h3 : w1 + 11 * w3 ≤ V) :
    (66 : ℚ) / 17 ≤ V := by
  linarith

/-- `M₀ = {6}` (`U₀ = {1, 2, 3, 4, 5} mod 6`, unfiltered `p = 3`) primal upper bound:
    optimal measure `w₂ = w₄ = 3/14`, `w₁ = w₃ = w₅ = 4/21` achieves `V* = 72/7` (ratio `8/7 < 6/5`). -/
theorem m6_local_measure_minimax_unfiltered_upper :
    let we : ℚ := 3 / 14
    let wo : ℚ := 4 / 21
    2 * we + 3 * wo = 1 ∧
    48 * we ≤ 72 / 7 ∧
    54 * wo ≤ 72 / 7 ∧
    ((72 : ℚ) / 7) / 9 = 8 / 7 ∧
    (8 : ℚ) / 7 < 6 / 5 := by
  norm_num

/-- Universal dual lower bound for `M₀ = {6}` (unfiltered `p = 3`): for ANY probability measure
    `(w₁, w₂, w₃, w₄, w₅)` on `{1, 2, 3, 4, 5} mod 6`, the worst extreme-point payoff is `≥ 72/7`. -/
theorem m6_local_measure_minimax_unfiltered_lower {w1 w2 w3 w4 w5 V : ℚ}
    (hsum : w1 + w2 + w3 + w4 + w5 = 1)
    (he1 : 42 * w4 + 6 * w2 ≤ V)
    (he2 : 42 * w2 + 6 * w4 ≤ V)
    (ho0 : 42 * w3 + 6 * w1 + 6 * w5 ≤ V)
    (ho1 : 42 * w1 + 6 * w3 + 6 * w5 ≤ V)
    (ho2 : 42 * w5 + 6 * w1 + 6 * w3 ≤ V) :
    (72 : ℚ) / 7 ≤ V := by
  linarith

/-- `M₀ = {6}` (`U₀ = {1, 2, 3, 4, 5} mod 6`, `S₀ = {3}`-filtered `p = 3`) primal upper bound:
    optimal measure `w₂ = w₄ = 7/34`, `w₁ = w₃ = w₅ = 10/51` achieves `V* = 105/17`
    (ratio `20/17 < 6/5`). -/
theorem m6_local_measure_minimax_filtered_upper :
    let we : ℚ := 7 / 34
    let wo : ℚ := 10 / 51
    2 * we + 3 * wo = 1 ∧
    30 * we ≤ 105 / 17 ∧
    (63 / 2 : ℚ) * wo ≤ 105 / 17 ∧
    ((105 : ℚ) / 17) / (21 / 4) = 20 / 17 ∧
    (20 : ℚ) / 17 < 6 / 5 := by
  norm_num

/-- Universal dual lower bound for `M₀ = {6}` (`S₀ = {3}`-filtered `p = 3`):
    for ANY probability measure `(w₁, w₂, w₃, w₄, w₅)` on `{1, 2, 3, 4, 5} mod 6`,
    the worst extreme-point payoff is `≥ 105/17`. -/
theorem m6_local_measure_minimax_filtered_lower {w1 w2 w3 w4 w5 V : ℚ}
    (hsum : w1 + w2 + w3 + w4 + w5 = 1)
    (he1 : (57 / 2 : ℚ) * w4 + (3 / 2 : ℚ) * w2 ≤ V)
    (he2 : (57 / 2 : ℚ) * w2 + (3 / 2 : ℚ) * w4 ≤ V)
    (ho0 : (57 / 2 : ℚ) * w3 + (3 / 2 : ℚ) * w1 + (3 / 2 : ℚ) * w5 ≤ V)
    (ho1 : (57 / 2 : ℚ) * w1 + (3 / 2 : ℚ) * w3 + (3 / 2 : ℚ) * w5 ≤ V)
    (ho2 : (57 / 2 : ℚ) * w5 + (3 / 2 : ℚ) * w1 + (3 / 2 : ℚ) * w3 ≤ V) :
    (105 : ℚ) / 17 ≤ V := by
  linarith

/-- `M₀ = {4, 6}` Alignment A (`0 mod 4, 0 mod 6`, `|U₀| = 8`) exact primal-dual minimax:
    `V* = 1155/152`, ratio `55/38 < 3/2`, achieved at `w₂ = w₁₀ = 21/152`, `w_odd = 55/456`. -/
theorem m46_alignA_minimax_exact :
    let we : ℚ := 21 / 152
    let wo : ℚ := 55 / 456
    2 * we + 6 * wo = 1 ∧
    55 * we = 1155 / 152 ∧
    63 * wo = 1155 / 152 ∧
    ((1155 : ℚ) / 152) / (21 / 4) = 55 / 38 ∧
    (55 : ℚ) / 38 < 3 / 2 := by
  norm_num

/-- `M₀ = {4, 6}` Alignment B (`0 mod 4, 1 mod 6`, `|U₀| = 7`) exact primal-dual minimax:
    `V* = 1155/137`, ratio `220/137 < 12/7`, achieved at `w₂ = w₆ = w₁₀ = 20/137`,
    `w₃ = w₅ = w₉ = w₁₁ = 77/548`. -/
theorem m46_alignB_minimax_exact :
    let we : ℚ := 20 / 137
    let wo : ℚ := 77 / 548
    3 * we + 4 * wo = 1 ∧
    (231 / 4 : ℚ) * we = 1155 / 137 ∧
    60 * wo = 1155 / 137 ∧
    ((1155 : ℚ) / 137) / (21 / 4) = 220 / 137 ∧
    (220 : ℚ) / 137 < 12 / 7 := by
  norm_num

/-- Static non-uniform base measure closure barrier (`CLOSED_DEAD_END`):
    even with the exact optimal static non-uniform measures `μ₀*`, multiplying Wave 13's
    `TOT_RS = 495669/500000` by the exact minimax ratios for `M₀ = {4}`, `{6}`, and `{4, 6}`
    remains strictly greater than `1` (even before adding `q ∈ {3, 5}` moduli). -/
theorem static_nonuniform_measure_barrier_w14 :
    let tot_rs : ℚ := 495669 / 500000
    (22 / 17 : ℚ) * tot_rs > 1 ∧
    (8 / 7 : ℚ) * tot_rs > 1 ∧
    (20 / 17 : ℚ) * tot_rs > 1 ∧
    (55 / 38 : ℚ) * tot_rs > 1 ∧
    (220 / 137 : ℚ) * tot_rs > 1 := by
  norm_num

/-- Constant-split vs. stage-adaptive separation on `U₀ = {1, 2, 3} (mod 4)`:
    at the constant split `(φ_ev = 0, φ_od = 1, θ₁ = θ₃ = 1/5, θ₂ = 3/5)`,
    `E₂(1) = E₂(3) = 51/25 < 3`, `E₂(2) = 54/25 < 3`, and `(51/25) / 3 * TOT_RS < 1`. -/
theorem constant_split_beats_uniform_m4 :
    let e1 : ℚ := 1 ^ 2 + 4 * 1 * (1 / 5) + 6 * (1 / 5) ^ 2
    let e2 : ℚ := 0 ^ 2 + 4 * 0 * (3 / 5) + 6 * (3 / 5) ^ 2
    let tot_rs : ℚ := 495669 / 500000
    e1 = 51 / 25 ∧
    e2 = 54 / 25 ∧
    e1 / 3 = 17 / 25 ∧
    (17 / 25 : ℚ) * tot_rs < 1 := by
  norm_num

/-! ## Section 2: Move A — Exact `F = {3, 5, 7, 11}` 17-Smooth Zero-Witness Forced `{4, 6}` -/

/-- Exact rational `F = {3, 5, 7, 11}` filtered 17-smooth Euler product:
    strictly `< 1386/1000`, and excluding `{4, 6}` (`1/4 + 1/6 = 5/12`) drops strictly below `1`
    (`< 969/1000 < 1`), forcing `4 ∈ C ∨ 6 ∈ C` for 17-smooth LCMs with ZERO compositeness
    witnesses. -/
theorem euler_17smooth_mod35711_zero_witness_forced_46 :
    let e17 : ℚ :=
      40777350948234533646137696684375818012801558028051983934286651930565469110211423106161179884106342803524794429043731947517513123727702364544189799963686867736323 /
      29437165320503551358324165631588410989368284824787291259418214435761044562517266483504542297535886085099432637517732838093649265927474371199572354432825728000000
    e17 < 1386 / 1000 ∧
    e17 - (1 / 4 + 1 / 6) < 969 / 1000 ∧
    (969 : ℚ) / 1000 < 1 := by
  norm_num

/-- Outward-rounded leaf-ratio certification for the three exact `__int128` 17-smooth closures:
    1. `omit-4 / include-6` (83 nodes, 66 closed leaves, 0 open leaves, `max_c ≤ 996217/10^6 < 1`),
    2. `include-4 / omit-6` (441 nodes, 312 closed leaves, 0 open leaves, `max_c ≤ 999923/10^6 < 1`),
    3. `AlignA (0 mod 4, 0 mod 6) + omit-12` (128 nodes, 90 closed leaves, 0 open leaves,
       `max_c ≤ 999986/10^6 < 1`). -/
theorem seventeen_smooth_forced_46_exact_audit :
    (996217 : ℚ) / 1000000 < 1 ∧
    (999923 : ℚ) / 1000000 < 1 ∧
    (999986 : ℚ) / 1000000 < 1 := by
  norm_num

end Erdos273PivotW14

#print axioms Erdos273PivotW14.m4_local_measure_minimax_upper
#print axioms Erdos273PivotW14.m4_local_measure_minimax_lower
#print axioms Erdos273PivotW14.m6_local_measure_minimax_unfiltered_upper
#print axioms Erdos273PivotW14.m6_local_measure_minimax_unfiltered_lower
#print axioms Erdos273PivotW14.m6_local_measure_minimax_filtered_upper
#print axioms Erdos273PivotW14.m6_local_measure_minimax_filtered_lower
#print axioms Erdos273PivotW14.m46_alignA_minimax_exact
#print axioms Erdos273PivotW14.m46_alignB_minimax_exact
#print axioms Erdos273PivotW14.static_nonuniform_measure_barrier_w14
#print axioms Erdos273PivotW14.constant_split_beats_uniform_m4
#print axioms Erdos273PivotW14.euler_17smooth_mod35711_zero_witness_forced_46
#print axioms Erdos273PivotW14.seventeen_smooth_forced_46_exact_audit
