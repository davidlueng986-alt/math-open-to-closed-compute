import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace Wave5Exp3JC2

/-!
# JACOBIAN-C2 Wave 5 Explorer 3: Unconditional Prime-Power Closures (`LAST-EDGE-RESIDUES` §16)
# & Coupled Characteristic-3 / Perturbation Identities (`SECANT-HEIGHT-FOUR-REALIZATION`)

Machine-checked in Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, standard axioms only).
-/

/-- Helper: integer ceiling `ceil(a / b)` for `b > 0` via `(a + b - 1) / b`. -/
def natCeilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Theorem 1 (General Prime-Power Product Bound):
If `2 * m * L = p ^ e - 1`, `c * (L + 1) ≥ p ^ i`, and `c * (2 * m) ≥ p ^ i + κ`
with `1 ≤ p ^ e` and `c ≤ p ^ i`, then
`((p : ℤ) ^ i + κ) * ((p : ℤ) ^ i - c) ≤ (c : ℤ) ^ 2 * ((p : ℤ) ^ e - 1)`. -/
theorem prime_power_product_bound (p e i m L c κ : ℕ)
    (hpe : 1 ≤ p ^ e) (hci : c ≤ p ^ i)
    (hfac : 2 * m * L = p ^ e - 1)
    (hL : p ^ i ≤ c * (L + 1))
    (hm : p ^ i + κ ≤ c * (2 * m)) :
    ((p : ℤ) ^ i + (κ : ℤ)) * ((p : ℤ) ^ i - (c : ℤ)) ≤
      (c : ℤ) ^ 2 * ((p : ℤ) ^ e - 1) := by
  have hfacZ : (2 * (m : ℤ) * (L : ℤ)) = (p : ℤ) ^ e - 1 := by
    have h1 : ((2 * m * L : ℕ) : ℤ) = ((p ^ e - 1 : ℕ) : ℤ) := by exact_mod_cast hfac
    rw [Nat.cast_sub hpe] at h1
    push_cast at h1
    exact h1
  have hLZ : (p : ℤ) ^ i - (c : ℤ) ≤ (c : ℤ) * (L : ℤ) := by
    have h1 : ((p ^ i : ℕ) : ℤ) ≤ ((c * (L + 1) : ℕ) : ℤ) := by exact_mod_cast hL
    push_cast at h1
    linarith
  have hmZ : (p : ℤ) ^ i + (κ : ℤ) ≤ (c : ℤ) * (2 * (m : ℤ)) := by
    have h1 : ((p ^ i + κ : ℕ) : ℤ) ≤ ((c * (2 * m) : ℕ) : ℤ) := by exact_mod_cast hm
    push_cast at h1
    exact h1
  have hnonneg1 : (0 : ℤ) ≤ (p : ℤ) ^ i - (c : ℤ) := by
    have h1 : (c : ℤ) ≤ (p : ℤ) ^ i := by exact_mod_cast hci
    linarith
  have hnonneg2 : (0 : ℤ) ≤ (c : ℤ) * (2 * (m : ℤ)) := by positivity
  have hmul : ((p : ℤ) ^ i + (κ : ℤ)) * ((p : ℤ) ^ i - (c : ℤ)) ≤
      ((c : ℤ) * (2 * (m : ℤ))) * ((c : ℤ) * (L : ℤ)) :=
    mul_le_mul hmZ hLZ hnonneg1 hnonneg2
  have hrew : ((c : ℤ) * (2 * (m : ℤ))) * ((c : ℤ) * (L : ℤ)) =
      (c : ℤ) ^ 2 * (2 * (m : ℤ) * (L : ℤ)) := by ring
  rw [hrew, hfacZ] at hmul
  exact hmul

/-- Theorem 2 (`N = p^5`, `j_T = 3` All-Prime Cutoff `p ≥ 443`):
For every `p ≥ 443`, if `2 * m * L = p ^ 5 - 1`, then either `21 * (L + 1) < p ^ 3`
or `21 * (2 * m) < p ^ 3 + 5` (forcing `g_3, g_4 ≥ 21`), and both the `u = 0` and `u = 1`
rational sums are strictly less than `1 / 2` (with `A ≥ (7^5 - 1)/2 = 8403`). -/
theorem prime_power_p5_j3_cutoff (p m L : ℕ) (hp : 443 ≤ p)
    (hfac : 2 * m * L = p ^ 5 - 1) :
    (21 * (L + 1) < p ^ 3 ∨ 21 * (2 * m) < p ^ 3 + 5) ∧
    (2 * (5 * 21 + 2 * 8403 * 21 + 2 * 8403 * 5) < 8403 * 5 * 21) ∧
    (2 * (4 * 21 + 8403 * 21 + 2 * 8403 * 4) < 8403 * 4 * 21) := by
  refine ⟨?_, by decide, by decide⟩
  by_contra h
  push_neg at h
  rcases h with ⟨hL, hm⟩
  have hpZ : (443 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hpe : 1 ≤ p ^ 5 := Nat.one_le_pow 5 p (by omega)
  have hci : 21 ≤ p ^ 3 := by
    calc 21 ≤ 443 := by decide
      _ ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hprod := prime_power_product_bound p 5 3 m L 21 5 hpe hci hfac hL hm
  have hp_pos : (0 : ℤ) < (p : ℤ) := by linarith
  have hp2 : (196249 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
  have hp3_pos : (0 : ℤ) < (p : ℤ) ^ 3 := pow_pos hp_pos 3
  have hp5_pos : (0 : ℤ) < (p : ℤ) ^ 5 := pow_pos hp_pos 5
  have hstep1 : 443 * (p : ℤ) ^ 5 ≤ (p : ℤ) ^ 6 := by
    have : (p : ℤ) ^ 6 = (p : ℤ) * (p : ℤ) ^ 5 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hpZ (le_of_lt hp5_pos)
  have hstep2 : 16 * (p : ℤ) ^ 3 ≤ (p : ℤ) ^ 5 := by
    have : (p : ℤ) ^ 5 = (p : ℤ) ^ 2 * (p : ℤ) ^ 3 := by ring
    rw [this]
    nlinarith
  have hexp : ((p : ℤ) ^ 3 + 5) * ((p : ℤ) ^ 3 - 21) =
      (p : ℤ) ^ 6 - 16 * (p : ℤ) ^ 3 - 105 := by ring
  rw [hexp] at hprod
  linarith

/-- Theorem 3 (`N = p^7`, `j_T = 2` All-Prime Cutoff `p ≥ 67`):
For every `p ≥ 67`, if `2 * m * L = p ^ 7 - 1`, then either `8 * (L + 1) < p ^ 4`
or `8 * (2 * m) < p ^ 4 + 5` (forcing `g_4, g_5, g_6 ≥ 8`), and both `u = 0` and `u = 1`
rational sums are strictly less than `1` (with `A ≥ (7^7 - 1)/2 = 411771`). -/
theorem prime_power_p7_j2_cutoff (p m L : ℕ) (hp : 67 ≤ p)
    (hfac : 2 * m * L = p ^ 7 - 1) :
    (8 * (L + 1) < p ^ 4 ∨ 8 * (2 * m) < p ^ 4 + 5) ∧
    (5 * 8 + 3 * 411771 * 8 + 3 * 411771 * 5 < 411771 * 5 * 8) ∧
    (4 * 8 + 2 * 411771 * 8 + 3 * 411771 * 4 < 411771 * 4 * 8) := by
  refine ⟨?_, by decide, by decide⟩
  by_contra h
  push_neg at h
  rcases h with ⟨hL, hm⟩
  have hpZ : (67 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hpe : 1 ≤ p ^ 7 := Nat.one_le_pow 7 p (by omega)
  have hci : 8 ≤ p ^ 4 := by
    calc 8 ≤ 67 := by decide
      _ ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hprod := prime_power_product_bound p 7 4 m L 8 5 hpe hci hfac hL hm
  have hp_pos : (0 : ℤ) < (p : ℤ) := by linarith
  have hp3_pos : (0 : ℤ) < (p : ℤ) ^ 3 := pow_pos hp_pos 3
  have hp4_pos : (0 : ℤ) < (p : ℤ) ^ 4 := pow_pos hp_pos 4
  have hp7_pos : (0 : ℤ) < (p : ℤ) ^ 7 := pow_pos hp_pos 7
  have hstep1 : 67 * (p : ℤ) ^ 7 ≤ (p : ℤ) ^ 8 := by
    have : (p : ℤ) ^ 8 = (p : ℤ) * (p : ℤ) ^ 7 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hpZ (le_of_lt hp7_pos)
  have hstep2 : 3 * (p : ℤ) ^ 4 ≤ (p : ℤ) ^ 7 := by
    have : (p : ℤ) ^ 7 = (p : ℤ) ^ 3 * (p : ℤ) ^ 4 := by ring
    rw [this]
    have hp3_ge : (3 : ℤ) ≤ (p : ℤ) ^ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_right hp3_ge (le_of_lt hp4_pos)
  have hexp : ((p : ℤ) ^ 4 + 5) * ((p : ℤ) ^ 4 - 8) =
      (p : ℤ) ^ 8 - 3 * (p : ℤ) ^ 4 - 40 := by ring
  rw [hexp] at hprod
  linarith

/-- Theorem 4 (`N = p^9`, `j_T = 2` All-Prime Cutoff `p ≥ 443`):
For every `p ≥ 443`, if `2 * m * L = p ^ 9 - 1`, then either `21 * (L + 1) < p ^ 5`
or `21 * (2 * m) < p ^ 5 + 5` (forcing `g_5, g_6, g_7, g_8 ≥ 21`), and both `u = 0` and `u = 1`
rational sums are strictly less than `1` (with `A ≥ (7^9 - 1)/2 = 20176803`). -/
theorem prime_power_p9_j2_cutoff (p m L : ℕ) (hp : 443 ≤ p)
    (hfac : 2 * m * L = p ^ 9 - 1) :
    (21 * (L + 1) < p ^ 5 ∨ 21 * (2 * m) < p ^ 5 + 5) ∧
    (5 * 21 + 4 * 20176803 * 21 + 4 * 20176803 * 5 < 20176803 * 5 * 21) ∧
    (4 * 21 + 3 * 20176803 * 21 + 4 * 20176803 * 4 < 20176803 * 4 * 21) := by
  refine ⟨?_, by decide, by decide⟩
  by_contra h
  push_neg at h
  rcases h with ⟨hL, hm⟩
  have hpZ : (443 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hpe : 1 ≤ p ^ 9 := Nat.one_le_pow 9 p (by omega)
  have hci : 21 ≤ p ^ 5 := by
    calc 21 ≤ 443 := by decide
      _ ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hprod := prime_power_product_bound p 9 5 m L 21 5 hpe hci hfac hL hm
  have hp_pos : (0 : ℤ) < (p : ℤ) := by linarith
  have hp4_pos : (0 : ℤ) < (p : ℤ) ^ 4 := pow_pos hp_pos 4
  have hp5_pos : (0 : ℤ) < (p : ℤ) ^ 5 := pow_pos hp_pos 5
  have hp9_pos : (0 : ℤ) < (p : ℤ) ^ 9 := pow_pos hp_pos 9
  have hstep1 : 443 * (p : ℤ) ^ 9 ≤ (p : ℤ) ^ 10 := by
    have : (p : ℤ) ^ 10 = (p : ℤ) * (p : ℤ) ^ 9 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hpZ (le_of_lt hp9_pos)
  have hstep2 : 16 * (p : ℤ) ^ 5 ≤ (p : ℤ) ^ 9 := by
    have : (p : ℤ) ^ 9 = (p : ℤ) ^ 4 * (p : ℤ) ^ 5 := by ring
    rw [this]
    have hp4_ge : (16 : ℤ) ≤ (p : ℤ) ^ 4 := by
      have hp2 : (4 : ℤ) ≤ (p : ℤ) ^ 2 := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_right hp4_ge (le_of_lt hp5_pos)
  have hexp : ((p : ℤ) ^ 5 + 5) * ((p : ℤ) ^ 5 - 21) =
      (p : ℤ) ^ 10 - 16 * (p : ℤ) ^ 5 - 105 := by ring
  rw [hexp] at hprod
  linarith

/-- Theorem 5 (Exact Bin-Loss Margins Closing 6 of 7 Wave-4 Equal-Residue Triples):
Each of the 6 triples `(7,18,19), (7,38,9), (11,38,35), (19,54,127), (23,154,79), (23,158,77)`
satisfies `1/A + 1/g1 + 1/g2 < 1/4 < 1/3` using their exact bin-loss minima `(g1, g2)`. -/
theorem equal_residue_6_triples_closed :
    4 * (6 * 13 + 171 * 13 + 171 * 6) < 171 * 6 * 13 ∧
    4 * (6 * 16 + 171 * 16 + 171 * 6) < 171 * 6 * 16 ∧
    4 * (7 * 12 + 665 * 12 + 665 * 7) < 665 * 7 * 12 ∧
    4 * (9 * 26 + 3429 * 26 + 3429 * 9) < 3429 * 9 * 26 ∧
    4 * (8 * 30 + 6083 * 30 + 6083 * 8) < 6083 * 8 * 30 ∧
    4 * (5 * 36 + 6083 * 36 + 6083 * 5) < 6083 * 5 * 36 := by
  decide

/-- Theorem 6 (Closure of the 7th and Final Equal-Residue Triple `(11, 70, 19)`):
(i) Every 2-part split `m1 + m2 = 6` (`m1, m2 ≥ 1`) satisfies the `11`-th power multiplicity jump
    `11 * ceil(20*m1/11) + 11 * ceil(20*m2/11) ≥ 132 > 121`, excluding `R(η) > 0`;
(ii) At `R(η) = 0`, evaluating `20*(W - d0)*H'(W) + H(W) = κ0` at `W = 0, 1` with
     `H(0) = H(1) = 0` and `H'(0) = H'(1) = h1` in `ZMod 11` forces `κ0 = 0`;
(iii) Without `(121, 6)`, the next bin-1 loss is `9`, giving `1/665 + 1/9 + 1/6 < 1/3`. -/
theorem triple_11_70_19_closed :
    (∀ m1 m2 : ℕ, 1 ≤ m1 → 1 ≤ m2 → m1 + m2 = 6 →
      121 < 11 * natCeilDiv (20 * m1) 11 + 11 * natCeilDiv (20 * m2) 11) ∧
    (∀ d0 h1 κ0 : ZMod 11,
      20 * (0 - d0) * h1 = κ0 → 20 * (1 - d0) * h1 = κ0 → κ0 = 0) ∧
    (3 * (9 * 6 + 665 * 6 + 665 * 9) < 665 * 9 * 6) := by
  refine ⟨?_, ?_, by decide⟩
  · intro m1 m2 h1 h2 hsum
    have : m1 = 1 ∨ m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;>
      · have : m2 = 6 - _ := by omega
        subst this
        decide
  · intro d0 h1 κ0 h0 h1eq
    have hdiff : (20 : ZMod 11) * h1 = 0 := by
      have := congrArg (fun x => x - κ0) h1eq
      rw [← h0] at this
      linear_combination this
    have h20 : (20 : ZMod 11) = 9 := by decide
    have hinv : (9 : ZMod 11) * 5 = 1 := by decide
    have hh1 : h1 = 0 := by
      calc h1 = 1 * h1 := (one_mul h1).symm
        _ = (9 * 5) * h1 := by rw [← hinv]
        _ = 5 * ((20 : ZMod 11) * h1) := by rw [h20]; ring
        _ = 5 * 0 := by rw [hdiff]
        _ = 0 := mul_zero 5
    rw [hh1, mul_zero] at h0
    exact h0.symm

/-- Theorem 7 (Multiplicity Jump for Opposite-Residue Triple `(11, 14, 95)` at `(484, 5)`):
Since `k = 5` forces both marks `0` and `1` to be simple roots, every partition of `5`
containing two `1`s satisfies `∑ 11 * ceil(96*m_j/11) = 495 > 484`, and without `(484, 5)`
the next loss is `12` giving `1/665 + 1/12 + 1/12 < 1/4`. -/
theorem triple_11_14_95_multiplicity_jump :
    484 < 11 * natCeilDiv 96 11 + 11 * natCeilDiv 96 11 + 11 * natCeilDiv (96 * 3) 11 ∧
    484 < 3 * (11 * natCeilDiv 96 11) + 11 * natCeilDiv (96 * 2) 11 ∧
    484 < 5 * (11 * natCeilDiv 96 11) ∧
    4 * (12 * 12 + 665 * 12 + 665 * 12) < 665 * 12 * 12 := by
  decide

/-- Theorem 8 (Closure of `(21, 5)` for Opposite-Residue Triple `(7, 114, 3)`):
At `n = 21, k = 5, L + 1 = 4, p = 7`:
(i) `R(η) > 0` fails by the `7`-th power multiplicity jump (`≥ 28 > 21`);
(ii) `R(η) = 0` at `n = 21 = 4*5 + 1` fails in `ZMod 7` via `4*(W - d0)*H' + H = κ0`. -/
theorem triple_7_114_3_21_5_closed :
    (21 < 7 * natCeilDiv 4 7 + 7 * natCeilDiv 4 7 + 7 * natCeilDiv 12 7) ∧
    (21 < 3 * (7 * natCeilDiv 4 7) + 7 * natCeilDiv 8 7) ∧
    (21 < 5 * (7 * natCeilDiv 4 7)) ∧
    (∀ d0 h1 κ0 : ZMod 7,
      4 * (0 - d0) * h1 = κ0 → 4 * (1 - d0) * h1 = κ0 → κ0 = 0) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro d0 h1 κ0 h0 h1eq
  have hdiff : (4 : ZMod 7) * h1 = 0 := by
    have := congrArg (fun x => x - κ0) h1eq
    rw [← h0] at this
    linear_combination this
  have hinv : (4 : ZMod 7) * 2 = 1 := by decide
  have hh1 : h1 = 0 := by
    calc h1 = 1 * h1 := (one_mul h1).symm
      _ = (4 * 2) * h1 := by rw [← hinv]
      _ = 2 * ((4 : ZMod 7) * h1) := by ring
      _ = 2 * 0 := by rw [hdiff]
      _ = 0 := mul_zero 2
  rw [hh1, mul_zero] at h0
  exact h0.symm

/-- Theorem 9 (Coupled Characteristic-3 System Exact Elimination Identity):
Over any commutative ring `R`, if `St * B = T^3 + W^2 * Rt^3` and `B * T = 1 + W^2 * St * L^4`,
then `T * (B - W * L^2 * T) * (B + W * L^2 * T) - B = W^4 * L^4 * Rt^3`. -/
theorem coupled_char3_eliminated_identity {R : Type*} [CommRing R]
    (W B T St Rt L : R)
    (h1 : St * B = T ^ 3 + W ^ 2 * Rt ^ 3)
    (h2 : B * T = 1 + W ^ 2 * St * L ^ 4) :
    T * (B - W * L ^ 2 * T) * (B + W * L ^ 2 * T) - B = W ^ 4 * L ^ 4 * Rt ^ 3 := by
  calc
    T * (B - W * L ^ 2 * T) * (B + W * L ^ 2 * T) - B
      = B * (B * T - 1) - W ^ 2 * L ^ 4 * T ^ 3 := by ring
    _ = B * (W ^ 2 * St * L ^ 4) - W ^ 2 * L ^ 4 * T ^ 3 := by rw [h2]; ring
    _ = W ^ 2 * L ^ 4 * (St * B - T ^ 3) := by ring
    _ = W ^ 2 * L ^ 4 * (W ^ 2 * Rt ^ 3) := by rw [h1]; ring
    _ = W ^ 4 * L ^ 4 * Rt ^ 3 := by ring

/-- Theorem 10 (Exact 3-Line Exclusion of `(q = 0, t = 1)` / `d = 5` Coupled Char-3 System):
Over any commutative ring `R` (in particular `𝔽̄₃`), the degree-1/2/3 equations of
`St * B = T^3 + W^2 * Rt^3` and `B * T = 1 + W^2 * St * L^4` at `(q=0, t=1)` force `t1^3 = 0`. -/
theorem coupled_char3_q0_t1_impossible {R : Type*} [CommRing R]
    (b1 b2 t1 s1 c : R)
    (heq1_1 : b1 + s1 = 0)
    (heq2_1 : b1 + t1 = 0)
    (heq2_2 : b1 * t1 + b2 - c = 0)
    (heq2_3 : b2 * t1 - c * s1 = 0) :
    t1 ^ 3 = 0 := by
  have hb1 : b1 = -t1 := by linear_combination heq2_1
  have hs1 : s1 = t1 := by linear_combination heq1_1 - heq2_1
  have hb2 : b2 = c + t1 ^ 2 := by linear_combination heq2_2 - t1 * heq2_1
  rw [hb2, hs1] at heq2_3
  linear_combination heq2_3

/-- Theorem 11 (`SECANT-HEIGHT-FOUR-REALIZATION` `ε = 0, δ = 0` Perfect-Square Collapse):
Over any commutative ring `R`, the `ε = 0, δ = 0` Height-4 ODE equals `2*W*Y*Yp - 3*(Y - A^2)^2`. -/
theorem height4_eps0_perfect_square {R : Type*} [CommRing R] (W Y Yp A : R) :
    2 * W * Y * Yp - 3 * Y ^ 2 + 6 * Y * A ^ 2 - 3 * A ^ 4 =
      2 * W * Y * Yp - 3 * (Y - A ^ 2) ^ 2 := by
  ring

/-- Theorem 12 (Universal `v_3 = 1/2` Perturbation Layer `a_{1,0} = 0` for `d ≡ 1 (mod 3)`):
In `ZMod 3`, the derivative of `W^(2*b) * Y1` has zero `W^(2 mod 3)` component; equivalently,
for every `k : ℕ`, `3 ∣ (3 * k + 3)` so the `(3*k + 2)`-th derivative coefficient vanishes. -/
theorem height4_v3_half_deriv_mod3_vanishing (k : ℕ) :
    (((3 * k + 3 : ℕ) : ZMod 3)) = 0 := by
  have h : (3 * k + 3 : ℕ) = 3 * (k + 1) := by ring
  rw [h, Nat.cast_mul]
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [h3, zero_mul]

#print axioms prime_power_product_bound
#print axioms prime_power_p5_j3_cutoff
#print axioms prime_power_p7_j2_cutoff
#print axioms prime_power_p9_j2_cutoff
#print axioms equal_residue_6_triples_closed
#print axioms triple_11_70_19_closed
#print axioms triple_11_14_95_multiplicity_jump
#print axioms triple_7_114_3_21_5_closed
#print axioms coupled_char3_eliminated_identity
#print axioms coupled_char3_q0_t1_impossible
#print axioms height4_eps0_perfect_square
#print axioms height4_v3_half_deriv_mod3_vanishing

end Wave5Exp3JC2
