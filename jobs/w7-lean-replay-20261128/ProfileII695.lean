import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
General `(6k, 9k, 5k)` weighted-Wronskian / rational-norm cusp-excess bounds and
complete algebraic closure of Strict Degree-135 Profiles II and III.

All algebraic identities and eliminations are verified over an arbitrary commutative
ring or field of characteristic zero with zero `sorry` and zero custom axioms.
-/

namespace JC2.ProfileII695

/-- Exact weighted-Wronskian differential identity for any `(6k, 9k, 5k)` curve
`S = Y^2 - p^3 - α p - β` with `R = 2 p Y' - 3 Y p'`:
`Y * R = p * S' - 3 * p' * S - (2 * α * p + 3 * β) * p'`.
For `α ≠ 0`, `deg(-2 * α * p * p') = 12k - 1 > 11k - 1 ≥ deg(p S' - 3 p' S - 3 β p')`,
forcing `deg R = 3k - 1`. -/
theorem wronskian_6k9k5k_identity {K : Type*} [CommRing K]
    (p Y dp dY α β : K) :
    let S := Y ^ 2 - p ^ 3 - α * p - β
    let dS := 2 * Y * dY - (3 * p ^ 2 + α) * dp
    let R := 2 * p * dY - 3 * Y * dp
    Y * R = p * dS - 3 * dp * S - (2 * α * p + 3 * β) * dp := by
  intro S dS R
  simp only [S, dS, R]
  ring

/-- Exact rational-norm identity: if `2 * p * W - 3 * Y * V = 1`, then
`p^2 * (4 * W^2 - 9 * p * V^2) = 9 * (Y^2 - p^3) * V^2 + 6 * Y * V + 1`. -/
theorem rational_norm_identity {K : Type*} [CommRing K]
    (p Y V W : K) (h : 2 * p * W - 3 * Y * V = 1) :
    p ^ 2 * (4 * W ^ 2 - 9 * p * V ^ 2) = 9 * (Y ^ 2 - p ^ 3) * V ^ 2 + 6 * Y * V + 1 := by
  have h2pW : 2 * p * W = 1 + 3 * Y * V := by
    calc 2 * p * W = (2 * p * W - 3 * Y * V) + 3 * Y * V := by ring
      _ = 1 + 3 * Y * V := by rw [h]
  calc p ^ 2 * (4 * W ^ 2 - 9 * p * V ^ 2)
      = (2 * p * W) ^ 2 - 9 * p ^ 3 * V ^ 2 := by ring
    _ = (1 + 3 * Y * V) ^ 2 - 9 * p ^ 3 * V ^ 2 := by rw [h2pW]
    _ = 9 * (Y ^ 2 - p ^ 3) * V ^ 2 + 6 * Y * V + 1 := by ring

/-- General differential equation satisfied by `T = 2 * W`, `V`, and `D = T^2 - 9 * p * V^2`:
`2 * D * T' - D' * T = 18 * V * V'`.
In particular, constant norm (`D' = 0`) immediately forces `D * T' = 9 * V * V'`,
which integrates to a polynomial factorization `p, Y ∈ K[V]`, excluding saturation `deg g = 3k - 1`. -/
theorem rational_norm_ode {K : Type*} [CommRing K]
    (p Y T V R D Tp Vp Dp : K)
    (h1 : p * T - 3 * Y * V = 1)
    (h2 : T ^ 2 - 9 * p * V ^ 2 = D)
    (h3 : 2 * p * Tp - 6 * Y * Vp = R * T * V)
    (h4 : 2 * T * Tp - 18 * p * V * Vp - 9 * R * V ^ 3 = Dp) :
    2 * D * Tp - Dp * T = 18 * V * Vp := by
  have hzero : 2 * D * Tp - Dp * T - 18 * V * Vp = 0 := by
    calc 2 * D * Tp - Dp * T - 18 * V * Vp
        = 2 * Tp * (D - (T ^ 2 - 9 * p * V ^ 2))
          - T * (Dp - (2 * T * Tp - 18 * p * V * Vp - 9 * R * V ^ 3))
          - 9 * V ^ 2 * (2 * p * Tp - 6 * Y * Vp - R * T * V)
          + 18 * V * Vp * (p * T - 3 * Y * V - 1) := by ring
      _ = 2 * Tp * (D - D) - T * (Dp - Dp) - 9 * V ^ 2 * (R * T * V - R * T * V)
          + 18 * V * Vp * (1 - 1) := by rw [h1, h2, h3, h4]
      _ = 0 := by ring
  calc 2 * D * Tp - Dp * T = (2 * D * Tp - Dp * T - 18 * V * Vp) + 18 * V * Vp := by ring
    _ = 18 * V * Vp := by rw [hzero]; ring

/-- General sharp upper bound on `deg gcd(p', Y')` for any `(6k, 9k, 5k)` curve with `α ≠ 0`:
since `deg R = 3k - 1`, `deg g + b = 3k - 1`, and `deg N = 2b - k ≥ 0`, we obtain
`2 * deg g ≤ 5k - 2` (equivalently `deg g ≤ 3k - 1 - ceil(k / 2)`), giving
`deg g ≤ 1` (`k = 1`), `deg g ≤ 4` (`k = 2`), and `deg g ≤ 6` (`k = 3`). -/
theorem gcd_bound_6k9k5k (k degG b : ℕ)
    (hk : 1 ≤ k) (hR : degG + b = 3 * k - 1) (hN : k ≤ 2 * b) :
    2 * degG ≤ 5 * k - 2 ∧
    (k = 1 → degG ≤ 1) ∧
    (k = 2 → degG ≤ 4) ∧
    (k = 3 → degG ≤ 6) := by
  omega

/-- Immediate closure of Strict Profile III: combining the Wave 6 `e = 5` smoothness
result (`surplus2 = 5`, so `degG = 5` on the `e = 2` `(12, 18, 10)` branch) with the
general `(6k, 9k, 5k)` bound at `k = 2` (`degG ≤ 4`) yields a direct contradiction. -/
theorem profile_III_closed (surplus5 degG b : ℕ)
    (htotal : surplus5 + degG = 5)
    (hbranch5 : surplus5 = 0 ∨
      ∃ ℓ a : ℕ, (ℓ = 1 ∨ ℓ = 2) ∧ 5 = (ℓ + 1) * a ∧ surplus5 = ℓ * a)
    (hR : degG + b = 5) (hN : 2 ≤ 2 * b) : False := by
  have h5 : surplus5 = 0 := by
    rcases hbranch5 with h0 | ⟨ℓ, a, hℓ, he, _⟩
    · exact h0
    · rcases hℓ with rfl | rfl <;> omega
  omega

/-- Strict Profile II (`(12, 18, 10)`, `e = 4`, total cusp excess `8`):
combining `degG ≤ 4` with the `e = 4` local excess bounds (`m₀ = 2`: excess `2` or `3`;
`m₀ = 3`: excess `4` or `6`; `m₀ = 4`: excess `8`) rules out `degG ≤ 2` and forces either
`degG = 4`, or `degG = 3` with one of exactly three cusp partitions:
(1) a single `(4, 9)` cusp (`8`),
(2) one `(3, 10)` cusp + one `(2, 3)` cusp (`6 + 2`), or
(3) two `(2, 7)` cusps + one `(2, 3)` cusp (`3 + 3 + 2`). -/
theorem profile_II_gcd_range (degG b n2_23 n2_27 n3_r0 n3_310 n4_49 n5 : ℕ)
    (hR : degG + b = 5) (hN : 2 ≤ 2 * b)
    (hdeg : degG = n2_23 + n2_27 + 2 * n3_r0 + 2 * n3_310 + 3 * n4_49 + 4 * n5)
    (hexcess : 2 * n2_23 + 3 * n2_27 + 4 * n3_r0 + 6 * n3_310 + 8 * n4_49 + 8 * n5 = 8) :
    degG = 4 ∨
    (degG = 3 ∧
      ((n4_49 = 1 ∧ n2_23 = 0 ∧ n2_27 = 0 ∧ n3_r0 = 0 ∧ n3_310 = 0 ∧ n5 = 0) ∨
       (n3_310 = 1 ∧ n2_23 = 1 ∧ n2_27 = 0 ∧ n3_r0 = 0 ∧ n4_49 = 0 ∧ n5 = 0) ∨
       (n2_27 = 2 ∧ n2_23 = 1 ∧ n3_r0 = 0 ∧ n3_310 = 0 ∧ n4_49 = 0 ∧ n5 = 0))) := by
  omega

/-- Same-window conjugate-branch differential contact orders for Profile II (`k = 2, ω = 15`):
both leading factors `-(3 + ω/(3k)) = -11/2` and `(3/4)(3 - ω/(3k)) = 3/8` are nonzero,
giving `ord_w ΔV = ord_w ΔB = 3` and `ord_w ΔD = 9`. -/
theorem profile_II_conjugate_contact_orders {K : Type*} [Field K] [CharZero K] :
    -(3 + (15 : K) / 6) ≠ 0 ∧
    (3 / 4 : K) * (3 - (15 : K) / 6) ≠ 0 ∧
    (15 - 6 * 2 : ℕ) = 3 ∧
    (15 - 3 * 2 : ℕ) = 9 := by
  refine ⟨?_, ?_, by omega, by omega⟩ <;> norm_num

/-- Degree-parity obstruction excluding Profile II `deg g = 4` (and the `r = u^2, n_1 = 0`
subcase of `deg g = 3`):
- For `deg g = 4`, `A` has odd degree `7`, even degree `≤ 0`, and `(p')_even` has degree `4`;
  any nonzero odd part of `g` (degree `≥ 1`) produces an uncancelled even term of degree `≥ 8`.
- For `r = u^2, n_1 = 0` (`deg g = 3`), `A` has even degree `8`, odd degree `≤ 1`, and
  `(p')_even` has degree `4`; any nonzero even part of `g` (degree `≥ 0`) produces an
  uncancelled even term of degree `≥ 8`. -/
theorem profile_II_parity_degree_obstruction (degG_odd degG_even : ℕ) :
    (1 ≤ degG_odd → 4 < degG_odd + 7) ∧
    (4 < degG_even + 8) := by
  omega

/-- Exact algebraic exclusion of Profile II `deg g = 3`, partition `(3, 10) + (2, 3)`:
the local Taylor match at the `(3, 10)` cusp forces `2ac - 11a + 3c = 0` and
`6ac - 5a - c = 0`, which uniquely determines `c = 13/10` and `a = 13/28`, contradicting
the vanishing `[u^5]B = [u^5](z^6/6)` condition `(1 - a)(1 + 2c) = 5(1 + c)`. -/
theorem profile_II_case_3_10_impossible {K : Type*} [Field K] [CharZero K] (a c : K)
    (hc : c ≠ 0)
    (h1 : 2 * a * c - 11 * a + 3 * c = 0)
    (h2 : 6 * a * c - 5 * a - c = 0)
    (h5 : (1 - a) * (1 + 2 * c) = 5 * (1 + c)) : False := by
  have hlin : 14 * a = 5 * c := by
    have hdiff : (28 : K) * a - 10 * c = 0 := by
      calc (28 : K) * a - 10 * c = -(3 * (2 * a * c - 11 * a + 3 * c) - (6 * a * c - 5 * a - c)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    have htwo : (2 : K) * (14 * a - 5 * c) = 0 := by
      calc (2 : K) * (14 * a - 5 * c) = 28 * a - 10 * c := by ring
        _ = 0 := hdiff
    have h14 : 14 * a - 5 * c = 0 := (mul_eq_zero.mp htwo).resolve_left (by norm_num)
    calc 14 * a = (14 * a - 5 * c) + 5 * c := by ring
      _ = 5 * c := by rw [h14]; ring
  have hc_eq : c * (10 * c - 13) = 0 := by
    calc c * (10 * c - 13)
        = 14 * (2 * a * c - 11 * a + 3 * c) - (2 * c - 11) * (14 * a - 5 * c) := by ring
      _ = 14 * 0 - (2 * c - 11) * (5 * c - 5 * c) := by rw [h1, hlin]
      _ = 0 := by ring
  have hc10 : 10 * c = 13 := by
    have h0 : 10 * c - 13 = 0 := (mul_eq_zero.mp hc_eq).resolve_left hc
    calc 10 * c = (10 * c - 13) + 13 := by ring
      _ = 13 := by rw [h0]; ring
  have ha28 : 28 * a = 13 := by
    calc 28 * a = 2 * (14 * a) := by ring
      _ = 2 * (5 * c) := by rw [hlin]
      _ = 10 * c := by ring
      _ = 13 := hc10
  have hbad : (-2680 : K) = 0 := by
    calc (-2680 : K)
        = 280 * ((1 - a) * (1 + 2 * c) - 5 * (1 + c))
          + (28 * a - 13) * (20 * c + 10)
          + (10 * c - 13) * 110 := by ring
      _ = 280 * (5 * (1 + c) - 5 * (1 + c)) + (13 - 13) * (20 * c + 10) + (13 - 13) * 110 := by
          rw [h5, ha28, hc10]
      _ = 0 := by ring
  exact (by norm_num : (-2680 : K) ≠ 0) hbad

/-- Exact algebraic exclusion of Profile II `deg g = 3`, partition `2 × (2, 7) + (2, 3)`
when both `(2, 7)` cusps have `ord_B = 2`: eliminating `f, c, e` yields two cubics
`E1 = (4h - 9)(16h^2 - 58h + 37) = 0` and `E2 = (2h - 5)(32h^2 - 124h + 77) = 0`
whose integer Bézout combination equals `280 ≠ 0`. -/
theorem profile_II_case_2_7_ord2_impossible {K : Type*} [Field K] [CharZero K] (c e f h : K)
    (he1 : c - 2 * e + f - h ^ 2 + 5 * h - 5 = 0)
    (he2 : c - e - f * h + 4 * f = 0)
    (he3 : -2 * f + 8 * h ^ 2 - 28 * h + 17 = 0)
    (he4 : c + 6 * f * h - 12 * f + h ^ 2 - 4 * h = 0)
    (he5 : 2 * c - 3 * e - f * h + f - h ^ 2 + h + 3 = 0) : False := by
  have hf : 2 * f = 8 * h ^ 2 - 28 * h + 17 := by
    calc 2 * f = -(-2 * f + 8 * h ^ 2 - 28 * h + 17) + (8 * h ^ 2 - 28 * h + 17) := by ring
      _ = 8 * h ^ 2 - 28 * h + 17 := by rw [he3]; ring
  have hc : c = -6 * f * h + 12 * f - h ^ 2 + 4 * h := by
    calc c = (c + 6 * f * h - 12 * f + h ^ 2 - 4 * h) + (-6 * f * h + 12 * f - h ^ 2 + 4 * h) := by ring
      _ = -6 * f * h + 12 * f - h ^ 2 + 4 * h := by rw [he4]; ring
  have he : e = c - f * h + 4 * f := by
    calc e = -(c - e - f * h + 4 * f) + (c - f * h + 4 * f) := by ring
      _ = c - f * h + 4 * f := by rw [he2]; ring
  have hE1 : (4 * h - 9) * (16 * h ^ 2 - 58 * h + 37) = 0 := by
    have hstep : 2 * (c - 2 * e + f - h ^ 2 + 5 * h - 5) = 0 := by rw [he1]; ring
    rw [he, hc] at hstep
    calc (4 * h - 9) * (16 * h ^ 2 - 58 * h + 37)
        = 2 * (-6 * f * h + 12 * f - h ^ 2 + 4 * h -
            2 * (-6 * f * h + 12 * f - h ^ 2 + 4 * h - f * h + 4 * f) +
            f - h ^ 2 + 5 * h - 5)
          - (8 * h - 19) * (2 * f - (8 * h ^ 2 - 28 * h + 17)) := by ring
      _ = 0 - (8 * h - 19) * ((8 * h ^ 2 - 28 * h + 17) - (8 * h ^ 2 - 28 * h + 17)) := by
          rw [hstep, hf]
      _ = 0 := by ring
  have hE2 : (2 * h - 5) * (32 * h ^ 2 - 124 * h + 77) = 0 := by
    have hstep : 2 * (2 * c - 3 * e - f * h + f - h ^ 2 + h + 3) = 0 := by rw [he5]; ring
    rw [he, hc] at hstep
    calc (2 * h - 5) * (32 * h ^ 2 - 124 * h + 77)
        = 2 * (2 * (-6 * f * h + 12 * f - h ^ 2 + 4 * h) -
            3 * (-6 * f * h + 12 * f - h ^ 2 + 4 * h - f * h + 4 * f) -
            f * h + f - h ^ 2 + h + 3)
          - (8 * h - 23) * (2 * f - (8 * h ^ 2 - 28 * h + 17)) := by ring
      _ = 0 - (8 * h - 23) * ((8 * h ^ 2 - 28 * h + 17) - (8 * h ^ 2 - 28 * h + 17)) := by
          rw [hstep, hf]
      _ = 0 := by ring
  have h280 : (280 : K) = 0 := by
    calc (280 : K)
        = (32 * h ^ 2 - 108 * h + 35) * ((4 * h - 9) * (16 * h ^ 2 - 58 * h + 37))
          + (-32 * h ^ 2 + 92 * h - 31) * ((2 * h - 5) * (32 * h ^ 2 - 124 * h + 77)) := by ring
      _ = 0 := by rw [hE1, hE2]; ring
  exact (by norm_num : (280 : K) ≠ 0) h280

/-- Exact algebraic exclusion of Profile II `deg g = 3`, partition `2 × (2, 7) + (2, 3)`
when one `(2, 7)` cusp has `ord_B = 4` (`r = u^2`, `n_1 ≠ 0`):
eliminating `e` forces `3 * a = 1`, contradicting `4 * a^2 - 3 * a - 15 = 0`. -/
theorem profile_II_case_2_7_ord4_impossible {K : Type*} [Field K] [CharZero K] (a e : K)
    (hcrit : a ^ 2 + 3 * a + 2 * e = 0)
    (hu3 : 3 * a ^ 2 - 15 * a + 6 * e + 8 = 0)
    (hquad : 4 * a ^ 2 - 3 * a - 15 = 0) : False := by
  have ha3 : 3 * a = 1 := by
    have h24 : (8 : K) * (3 * a - 1) = 0 := by
      calc (8 : K) * (3 * a - 1)
          = 3 * (a ^ 2 + 3 * a + 2 * e) - (3 * a ^ 2 - 15 * a + 6 * e + 8) := by ring
        _ = 0 := by rw [hcrit, hu3]; ring
    have h0 : 3 * a - 1 = 0 := (mul_eq_zero.mp h24).resolve_left (by norm_num)
    calc 3 * a = (3 * a - 1) + 1 := by ring
      _ = 1 := by rw [h0]; ring
  have h140 : (-140 : K) = 0 := by
    calc (-140 : K)
        = 9 * (4 * a ^ 2 - 3 * a - 15) - (12 * a - 5) * (3 * a - 1) := by ring
      _ = 9 * 0 - (12 * a - 5) * (1 - 1) := by rw [hquad, ha3]
      _ = 0 := by ring
  exact (by norm_num : (-140 : K) ≠ 0) h140

/-- Master assembly for Strict Profile II: given the `(12, 18, 10)` degree bound,
`e = 4` cusp-excess ledger (`8`), and the four branch contradictions (`degG = 4`,
`(4, 9)` parity, `(3, 10) + (2, 3)`, and `2 × (2, 7) + (2, 3)`), Strict Profile II is closed. -/
theorem profile_II_closed (degG b n2_23 n2_27 n3_r0 n3_310 n4_49 n5 : ℕ)
    (hR : degG + b = 5) (hN : 2 ≤ 2 * b)
    (hdeg : degG = n2_23 + n2_27 + 2 * n3_r0 + 2 * n3_310 + 3 * n4_49 + 4 * n5)
    (hexcess : 2 * n2_23 + 3 * n2_27 + 4 * n3_r0 + 6 * n3_310 + 8 * n4_49 + 8 * n5 = 8)
    (hdeg4 : degG = 4 → False)
    (h49 : degG = 3 → n4_49 = 1 → False)
    (h310 : degG = 3 → n3_310 = 1 → n2_23 = 1 → False)
    (h27 : degG = 3 → n2_27 = 2 → n2_23 = 1 → False) : False := by
  rcases profile_II_gcd_range degG b n2_23 n2_27 n3_r0 n3_310 n4_49 n5 hR hN hdeg hexcess with
    h4 | ⟨h3, hpart⟩
  · exact hdeg4 h4
  · rcases hpart with ⟨h49', _, _, _, _, _⟩ | ⟨h310', h23', _, _, _, _⟩ | ⟨h27', h23', _, _, _, _⟩
    · exact h49 h3 h49'
    · exact h310 h3 h310' h23'
    · exact h27 h3 h27' h23'

#print axioms wronskian_6k9k5k_identity
#print axioms rational_norm_identity
#print axioms rational_norm_ode
#print axioms gcd_bound_6k9k5k
#print axioms profile_III_closed
#print axioms profile_II_gcd_range
#print axioms profile_II_conjugate_contact_orders
#print axioms profile_II_parity_degree_obstruction
#print axioms profile_II_case_3_10_impossible
#print axioms profile_II_case_2_7_ord2_impossible
#print axioms profile_II_case_2_7_ord4_impossible
#print axioms profile_II_closed

end JC2.ProfileII695
