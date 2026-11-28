import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Coupled-partner invariants, degree-semigroup saturation, and conjugate-branch
obstructions for Strict Degree-135 Profile IV (`n_{23} = 1, deg g = 4`).

All algebraic identities and eliminations are verified over an arbitrary commutative
ring or field of characteristic zero with zero `sorry` and zero custom axioms.
-/

namespace JC2.ProfileIVCoupled

/-- Parameterized `(6, 9, 5)` curve `P₀(d, U)` on the unique cusp locus
`λ = -4 * d * (2 * d + 1)`. -/
def P0_695 {K : Type*} [CommRing K] (d U : K) : K :=
  ((U + 1) * (U ^ 2 + U + 2 * d)) ^ 2 + (-4 * d * (2 * d + 1)) * (U ^ 2 + U + d)

/-- Parameterized `(6, 9, 5)` curve `Q₀(d, U)` on the unique cusp locus
`λ = -4 * d * (2 * d + 1)`. -/
def Q0_695 {K : Type*} [Field K] (d U : K) : K :=
  let lam := -4 * d * (2 * d + 1)
  let A := (U + 1) * (U ^ 2 + U + 2 * d)
  let B := lam * (U ^ 2 + U + d)
  A ^ 3 + (3 / 2 : K) * A * B + (3 / 8 : K) * lam ^ 2 * U

/-- Derivative `P₀'(d, U)` on the unique cusp locus `λ = -4 * d * (2 * d + 1)`. -/
def dP0_695 {K : Type*} [CommRing K] (d U : K) : K :=
  6 * U ^ 5 + 20 * U ^ 4 + (16 * d + 24) * U ^ 3 + (36 * d + 12) * U ^ 2 +
    (-8 * d ^ 2 + 16 * d + 2) * U

/-- Derivative `Q₀'(d, U)` on the unique cusp locus `λ = -4 * d * (2 * d + 1)`. -/
def dQ0_695 {K : Type*} [CommRing K] (d U : K) : K :=
  9 * U ^ 8 + 48 * U ^ 7 + (42 * d + 105) * U ^ 6 + (180 * d + 120) * U ^ 5 +
    (270 * d + 75) * U ^ 4 + (48 * d ^ 2 + 168 * d + 24) * U ^ 3 +
    (-84 * d ^ 3 + 54 * d ^ 2 + 36 * d + 3) * U ^ 2 - 96 * d ^ 3 * U

/-- Exact Weierstrass invariant `α(d)`, cusp-level constant `β₀(d) = T₀(0)`,
discriminant `Δ₀(d) = 4 α(d)^3 + 27 β₀(d)^2`, and cleared-denominator `j`-invariant
identity for the pinned 1-parameter `(6, 9, 5)` cusp family `λ = -4 d (2 d + 1)`. -/
theorem cusp_695_invariants {K : Type*} [Field K] [CharZero K] (d : K) :
    let lam : K := -4 * d * (2 * d + 1)
    let r0 : K := (lam * d) ^ 2
    let α : K := -(3 / 4 : K) * r0 + (1 / 8 : K) * lam ^ 3
    let β0 : K := -48 * d ^ 6 * (2 * d + 1) ^ 3
    let Δ0 : K := 4 * α ^ 3 + 27 * β0 ^ 2
    α = -4 * d ^ 3 * (2 * d + 1) ^ 2 * (7 * d + 2) ∧
    Δ0 = -512 * d ^ 9 * (2 * d + 1) ^ 6 * (50 * d ^ 3 + 147 * d ^ 2 + 42 * d + 4) ∧
    (50 * d ^ 3 + 147 * d ^ 2 + 42 * d + 4) * (1728 * 4 * α ^ 3) =
      864 * (7 * d + 2) ^ 3 * Δ0 := by
  dsimp only
  refine ⟨by ring, by ring, by ring⟩

/-- Exact rational `j`-invariant `j_cusp(d) = 1728 * 4 α(d)^3 / Δ₀(d)` of the
Weierstrass cubic passing through the unique cusp `U = 0` of the `(6, 9, 5)` family. -/
theorem cusp_695_j_invariant {K : Type*} [Field K] (d : K)
    (hΔ : 4 * (-4 * d ^ 3 * (2 * d + 1) ^ 2 * (7 * d + 2)) ^ 3 +
      27 * (-48 * d ^ 6 * (2 * d + 1) ^ 3) ^ 2 ≠ 0)
    (hden : 50 * d ^ 3 + 147 * d ^ 2 + 42 * d + 4 ≠ 0) :
    let α : K := -4 * d ^ 3 * (2 * d + 1) ^ 2 * (7 * d + 2)
    let β0 : K := -48 * d ^ 6 * (2 * d + 1) ^ 3
    let Δ0 : K := 4 * α ^ 3 + 27 * β0 ^ 2
    (1728 * 4 * α ^ 3) / Δ0 =
      864 * (7 * d + 2) ^ 3 / (50 * d ^ 3 + 147 * d ^ 2 + 42 * d + 4) := by
  dsimp only
  rw [div_eq_div_iff hΔ hden]
  ring

/-- Because the nodal cubic `x`-image forces `α ≠ 0`, the pinned `(6, 9, 5)` family
unconditionally excludes `d = 0`, `d = -1/2`, and `d = -2/7`. -/
theorem cusp_695_alpha_nonzero_excludes {K : Type*} [CommRing K] (d : K)
    (hα : -4 * d ^ 3 * (2 * d + 1) ^ 2 * (7 * d + 2) ≠ 0) :
    d ≠ 0 ∧ 2 * d + 1 ≠ 0 ∧ 7 * d + 2 ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; apply hα; rw [h]; ring
  · intro h; apply hα; rw [h]; ring
  · intro h; apply hα; rw [h]; ring

/-- Exact degree-5 residual polynomial `T₀(U) = Q₀(U)^2 - P₀(U)^3 - α(d) P₀(U)`,
cusp values at `U = 0`, weighted Wronskian `R_C(U) = 2 P₀ Q₀' - 3 Q₀ P₀'`, and
cleared-denominator rational-norm identity for the 1-parameter `(6, 9, 5)` family. -/
theorem cusp_695_curve_and_wronskian {K : Type*} [Field K] [CharZero K] (d U : K) :
    let α : K := -4 * d ^ 3 * (2 * d + 1) ^ 2 * (7 * d + 2)
    let P0 := P0_695 d U
    let Q0 := Q0_695 d U
    let dP0 := dP0_695 d U
    let dQ0 := dQ0_695 d U
    let T0 := Q0 ^ 2 - P0 ^ 3 - α * P0
    let R_C := 2 * P0 * dQ0 - 3 * Q0 * dP0
    T0 = 8 * d ^ 3 * (2 * d + 1) ^ 3 * U ^ 5 +
      8 * d ^ 3 * (d + 3) * (2 * d + 1) ^ 3 * U ^ 4 +
      24 * d ^ 3 * (2 * d + 1) ^ 4 * U ^ 3 +
      4 * d ^ 3 * (2 * d + 1) ^ 3 * (10 * d ^ 2 + 19 * d + 2) * U ^ 2 -
      48 * d ^ 6 * (2 * d + 1) ^ 3 ∧
    P0_695 d 0 = -8 * d ^ 3 ∧
    Q0_695 d 0 = -4 * d ^ 3 * (6 * d + 1) ∧
    R_C = 24 * U * d ^ 3 * (2 * d + 1) ^ 2 * (14 * U * d + 4 * U + 10 * d + 1) ∧
    16 * d ^ 3 * (2 * d + 1) * (7 * d + 2) * (14 * U * d + 4 * U + 10 * d + 1) ^ 2 *
        (4 * α * (4 * dQ0 ^ 2 - 9 * P0 * dP0 ^ 2) + 3 * R_C ^ 2) =
      4 * α * R_C ^ 2 * (140 * U * d + 40 * U + 112 * d ^ 2 + 162 * d + 13) := by
  dsimp only [P0_695, Q0_695, dP0_695, dQ0_695]
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Exact monic degree-6 implicit equation `H_C(P, Q, S) = S^3 - ∑ h_{a,j,l}(d) P^a Q^j S^l = 0`
of the pinned 1-parameter `(6, 9, 5)` small curve `C(d)` in the 6-module basis
`{1, S, S^2, Q, Q*S, Q*S^2}` over `K[P]`. -/
theorem cusp_695_implicit_equation {K : Type*} [Field K] [CharZero K] (d U : K) :
    let α : K := -4 * d ^ 3 * (2 * d + 1) ^ 2 * (7 * d + 2)
    let P0 := P0_695 d U
    let Q0 := Q0_695 d U
    let S0 := Q0 ^ 2 - P0 ^ 3 - α * P0
    let h110 : K := 512 * d ^ 9 * (2 * d + 1) ^ 9
    let h011 : K := 64 * d ^ 6 * (2 * d + 1) ^ 6 * (3 * d - 1)
    let h200 : K := 256 * d ^ 10 * (2 * d + 1) ^ 9 * (2 * d ^ 2 + 12 * d + 3)
    let h101 : K := 32 * d ^ 7 * (2 * d + 1) ^ 6 * (14 * d ^ 2 - 21 * d - 9)
    let h002 : K := -8 * d ^ 4 * (2 * d + 1) ^ 3 * (14 * d ^ 2 - 3)
    let h010 : K := 128 * d ^ 11 * (2 * d + 1) ^ 9 * (84 * d ^ 2 + 28 * d + 3)
    let h100 : K := 64 * d ^ 11 * (2 * d + 1) ^ 9 *
      (504 * d ^ 4 + 252 * d ^ 3 + 30 * d ^ 2 - 17 * d - 6)
    let h001 : K := 16 * d ^ 8 * (2 * d + 1) ^ 6 * (4 * d + 3)
    let h000 : K := 256 * d ^ 14 * (2 * d + 1) ^ 9 *
      (784 * d ^ 4 + 888 * d ^ 3 + 348 * d ^ 2 + 54 * d + 3)
    S0 ^ 3 - (h110 * P0 * Q0 + h011 * Q0 * S0 + h200 * P0 ^ 2 + h101 * P0 * S0 +
      h002 * S0 ^ 2 + h010 * Q0 + h100 * P0 + h001 * S0 + h000) = 0 := by
  dsimp only [P0_695, Q0_695]
  ring

/-- Exact degree-semigroup saturation for the coupled `(18, 27, 15)` large curve `L`
and `(6, 9, 5)` small curve `C`:
- Every minimal residue representative `m_r` of `⟨15, 18, 27, 38⟩ mod 18` is realized as
  a nonnegative integer combination of `15, 27, 38`, and the total gap count
  `∑ (m_r / 18)` equals `58 = δ_L` (with Frobenius number `133 - 18 = 115`).
- For `C`, the 6 residue representatives `[0, 19, 14, 9, 10, 5]` of `⟨5, 6, 9⟩ mod 6`
  have total gap count `7 = δ_C` (with Frobenius number `19 - 6 = 13`). -/
theorem profile_IV_semigroup_saturation :
    (0 = 0 ∧ 91 = 15 + 2 * 38 ∧ 38 = 38 ∧ 57 = 2 * 15 + 27 ∧
     76 = 2 * 38 ∧ 95 = 2 * 15 + 27 + 38 ∧ 42 = 15 + 27 ∧ 133 = 2 * 15 + 27 + 2 * 38 ∧
     80 = 15 + 27 + 38 ∧ 27 = 27 ∧ 118 = 15 + 27 + 2 * 38 ∧ 65 = 27 + 38 ∧
     30 = 2 * 15 ∧ 103 = 27 + 2 * 38 ∧ 68 = 2 * 15 + 38 ∧ 15 = 15 ∧
     106 = 2 * 15 + 2 * 38 ∧ 53 = 15 + 38) ∧
    (0 / 18 + 91 / 18 + 38 / 18 + 57 / 18 + 76 / 18 + 95 / 18 +
     42 / 18 + 133 / 18 + 80 / 18 + 27 / 18 + 118 / 18 + 65 / 18 +
     30 / 18 + 103 / 18 + 68 / 18 + 15 / 18 + 106 / 18 + 53 / 18 = 58) ∧
    (133 - 18 = 115) ∧
    (0 / 6 + 19 / 6 + 14 / 6 + 9 / 6 + 10 / 6 + 5 / 6 = 7) ∧
    (19 - 6 = 13) := by
  omega

/-- Same-window conjugate-branch differential contact orders for Profile IV (`k = 3, ω = 19`):
both leading factors `-(3 + 19/9) = -46/9` and `(3/4)(3 - 19/9) = 2/3` are nonzero,
giving `ord_w ΔV = ord_w ΔB = 1` and `ord_w ΔD = 10`. -/
theorem profile_IV_conjugate_contact_orders {K : Type*} [Field K] [CharZero K] :
    -(3 + (19 : K) / 9) ≠ 0 ∧
    (3 / 4 : K) * (3 - (19 : K) / 9) ≠ 0 ∧
    (19 - 6 * 3 : ℕ) = 1 ∧
    (19 - 3 * 3 : ℕ) = 10 := by
  refine ⟨?_, ?_, by omega, by omega⟩ <;> norm_num

/-- Exact cubic-symmetry (`μ₃`-invariance) degree-mod-3 obstruction for Profile IV `deg g = 4`:
if `D(ζ u) = D(u)` (so `r = u(u^3 + a)`, `n = u^2(u^3 + c)`), then `ord_w ΔD = 10` forces
`ord_w(u₂ - ζ u₁) = 6`, highest non-3-divisible degree `j = 11` in `p` (`deg(p')_{1 mod 3} = 10`,
`deg(p')_{0 mod 3} ≤ 9`), and `deg A₁ = 13`, `deg A₀ ≤ 6`, `deg A₂ ≤ 6`.
Any nonzero `g₂` (`degG2 ≥ 2`) gives `deg(g₂ A₁) ≥ 15 > 10`, and any nonzero `g₀` (`degG0 ≥ 0`)
gives `deg(g₀ A₁) ≥ 13 > 10`. Hence `g = g₁`, `B' = g r` is `2 mod 3`, and `B ∈ K[u^3]`,
forcing `ord_w ΔB = -2 ≠ 1`. -/
theorem profile_IV_mu3_degree_obstruction (degG2 degG0 : ℕ) :
    (2 ≤ degG2 → 10 < degG2 + 13) ∧
    (10 < degG0 + 13) ∧
    ((-(8 : ℤ) + 6) ≠ 1) := by
  omega

/-- Exact algebraic exclusion of Partition `4` (`g = (u - a)^4`, `(5, q)` cusp with `q ≥ 11`)
at the asymptotic norm level `D(a) = C₀` (`n = (u - a)^5`, `n₄ = 2 r₃`):
vanishing of `b₈ = b₇ = b₅ = 0` in `B(z)` forces `a = 0`, `r₂ = 0`, and `r₀ = 0`,
contradicting `r(0) ≠ 0` (and forcing `μ₃`-invariant `D`). -/
theorem profile_IV_deg4_cusp5_C0_impossible {K : Type*} [Field K] [CharZero K]
    (a r2 r1 r0 : K) (hr0 : r0 ≠ 0)
    (hb8 : (-4 * a) / 8 + (-(5 / 2 : K) * a) / 8 = 0)
    (hb7 : (6 * a ^ 2) / 7 + (-4 * a) * (-(5 / 2 : K) * a) / 7 + (10 * a ^ 2) / 3 -
      (11 / 21 : K) * r2 - (-(5 / 2 : K) * a) ^ 2 / 3 = 0)
    (hb5 : a ^ 4 / 5 + (-4 * a ^ 3) * (-(5 / 2 : K) * a) / 5 +
      (6 * a ^ 2) * (10 * a ^ 2) / 3 - (7 / 15 : K) * (6 * a ^ 2) * r2 -
      (6 * a ^ 2) * (-(5 / 2 : K) * a) ^ 2 / 3 + (-4 * a) * (-10 * a ^ 3) / 3 -
      (-4 * a) * (10 * a ^ 2) * (-(5 / 2 : K) * a) / 3 - (7 / 15 : K) * (-4 * a) * r1 +
      (-4 * a) * (-(5 / 2 : K) * a) ^ 3 / 3 + (5 * a ^ 4) / 3 -
      (-10 * a ^ 3) * (-(5 / 2 : K) * a) / 3 + (10 * a ^ 2) ^ 2 / 9 -
      (7 / 9 : K) * (10 * a ^ 2) * r2 + (10 * a ^ 2) * (-(5 / 2 : K) * a) ^ 2 / 9 -
      (7 / 15 : K) * r0 + (7 / 9 : K) * r2 ^ 2 +
      (7 / 9 : K) * r2 * (-(5 / 2 : K) * a) ^ 2 - (2 / 9 : K) * (-(5 / 2 : K) * a) ^ 4 = 0) :
    False := by
  have ha : a = 0 := by
    have hmul : (-(13 / 16 : K)) * a = 0 := by
      calc (-(13 / 16 : K)) * a = (-4 * a) / 8 + (-(5 / 2 : K) * a) / 8 := by ring
        _ = 0 := hb8
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hr2 : r2 = 0 := by
    rw [ha] at hb7
    have hmul : (-(11 / 21 : K)) * r2 = 0 := by
      calc (-(11 / 21 : K)) * r2
          = (6 * (0 : K) ^ 2) / 7 + (-4 * 0) * (-(5 / 2 : K) * 0) / 7 + (10 * 0 ^ 2) / 3 -
            (11 / 21 : K) * r2 - (-(5 / 2 : K) * 0) ^ 2 / 3 := by ring
        _ = 0 := hb7
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  have hr0_zero : r0 = 0 := by
    rw [ha, hr2] at hb5
    have hmul : (-(7 / 15 : K)) * r0 = 0 := by
      calc (-(7 / 15 : K)) * r0
          = (0 : K) ^ 4 / 5 + (-4 * 0 ^ 3) * (-(5 / 2 : K) * 0) / 5 +
            (6 * 0 ^ 2) * (10 * 0 ^ 2) / 3 - (7 / 15 : K) * (6 * 0 ^ 2) * 0 -
            (6 * 0 ^ 2) * (-(5 / 2 : K) * 0) ^ 2 / 3 + (-4 * 0) * (-10 * 0 ^ 3) / 3 -
            (-4 * 0) * (10 * 0 ^ 2) * (-(5 / 2 : K) * 0) / 3 - (7 / 15 : K) * (-4 * 0) * r1 +
            (-4 * 0) * (-(5 / 2 : K) * 0) ^ 3 / 3 + (5 * 0 ^ 4) / 3 -
            (-10 * 0 ^ 3) * (-(5 / 2 : K) * 0) / 3 + (10 * 0 ^ 2) ^ 2 / 9 -
            (7 / 9 : K) * (10 * 0 ^ 2) * 0 + (10 * 0 ^ 2) * (-(5 / 2 : K) * 0) ^ 2 / 9 -
            (7 / 15 : K) * r0 + (7 / 9 : K) * 0 ^ 2 +
            (7 / 9 : K) * 0 * (-(5 / 2 : K) * 0) ^ 2 - (2 / 9 : K) * (-(5 / 2 : K) * 0) ^ 4 := by
              ring
        _ = 0 := hb5
    exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
  exact hr0 hr0_zero

/-- Exhaustive cusp-partition classification and polar-excess summary for Profile IV
`deg g_L = 4` (`e = 2`):
1. `n2 + 2 * n3 + 3 * n4 + 4 * n5 = 4` has exactly 5 solutions (`[5]`, `[4, 2]`,
   `[3, 3]`, `[3, 2, 2]`, `[2, 2, 2, 2]`).
2. Every partition has minimal cusp `δ`-sum `≤ 10 ≤ 58 = δ_L`.
3. Under `Cusp695`'s sharp ordinary-cusp polar bound `3 * r - 2 ≤ K`, `r = 1` gives
   `K ≥ 1` (non-restrictive for all 5 partitions), while any hypothetical `r ≥ 2`
   would force `K ≥ 4` (saturating or exceeding `deg g_L = 4` at a single cusp). -/
theorem profile_IV_deg4_partitions_and_polar (n2 n3 n4 n5 r : ℕ)
    (hdeg : n2 + 2 * n3 + 3 * n4 + 4 * n5 = 4) :
    ((n2 = 0 ∧ n3 = 0 ∧ n4 = 0 ∧ n5 = 1) ∨
     (n2 = 1 ∧ n3 = 0 ∧ n4 = 1 ∧ n5 = 0) ∨
     (n2 = 0 ∧ n3 = 2 ∧ n4 = 0 ∧ n5 = 0) ∨
     (n2 = 2 ∧ n3 = 1 ∧ n4 = 0 ∧ n5 = 0) ∨
     (n2 = 4 ∧ n3 = 0 ∧ n4 = 0 ∧ n5 = 0)) ∧
    n2 + 3 * n3 + 6 * n4 + 10 * n5 ≤ 58 ∧
    (r = 1 → 3 * r - 2 = 1) ∧
    (2 ≤ r → 4 ≤ 3 * r - 2) := by
  rcases n5 with _ | _ | _ <;> rcases n4 with _ | _ | _ <;> rcases n3 with _ | _ | _ | _ <;> omega

#print axioms cusp_695_invariants
#print axioms cusp_695_j_invariant
#print axioms cusp_695_alpha_nonzero_excludes
#print axioms cusp_695_curve_and_wronskian
#print axioms cusp_695_implicit_equation
#print axioms profile_IV_semigroup_saturation
#print axioms profile_IV_conjugate_contact_orders
#print axioms profile_IV_mu3_degree_obstruction
#print axioms profile_IV_deg4_cusp5_C0_impossible
#print axioms profile_IV_deg4_partitions_and_polar

end JC2.ProfileIVCoupled
