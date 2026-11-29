import Mathlib

/-!
# Wave 5: All-Degree Obstructions for Height-4 Eq. (83) Condition 1 (`p_1 = 0` Branch)

This file formalizes two infinite-family obstructions for the `p_1 = 0` (`λ = 0`) branch
of Height-4 Eq. (83) Condition 1:
  `4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2`
over a field `K` of characteristic `0`, together with the sharp characteristic-`p`
control-system witness `P = 1 + X ^ M`, `H = 1 + 2 * X ^ M` when `2 * M - 1 = 0` in `R`.

Main theorems (zero `sorry`, standard axioms only):
1. `eq83_p1_zero_degA_lt_k_impossible`: For all `M ≥ 1` and `k ≥ 1`, if `P = A * B`,
   `H - 1 = X ^ k * A * Ut`, `H + 1 = B * V`, `X ^ k ∣ P - 1`, and `A.natDegree < k`,
   `V.natDegree < k`, then no solution exists in `CharZero K`.
   In particular, this unconditionally closes `deg A ∈ {0, 1}` for all `M ≥ 2` and
   closes `M = 2, 3` unconditionally.
2. `eq83_p1_zero_even_AV_odd_M_impossible`: For all odd `M ≥ 3`, if `P = A * B`,
   `H - 1 = X ^ 2 * A * U`, `H + 1 = B * V` with `A.natDegree ≥ 1` and `A, V` even
   (`A.comp (-X) = A`, `V.comp (-X) = V`), then no solution exists in `CharZero K`.
   (Proved by pure polynomial infinite descent `A ^ r ∣ B - B.comp (-X)` for all `r`.)
3. `control_system_char_p_binomial`: In any commutative ring `R` where
   `((2 * M - 1 : ℕ) : R) = 0` (for `M ≥ 1`), the binomial pair
   `P = 1 + X ^ M`, `H = 1 + 2 * X ^ M` satisfies Eq. (83) identically.
-/

namespace JC2.Wave5P1Zero

open Polynomial

/-- Helper: `derivative (P ^ 2) = 2 * P * derivative P`. -/
lemma derivative_sq {R : Type*} [CommRing R] (P : R[X]) :
    derivative (P ^ 2) = 2 * P * derivative P := by
  rw [sq, derivative_mul]
  ring

/-- Helper: `4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * (2 * P - 1) ^ 2`
reduces to `4 * P * (2 * X * derivative P - P + 1) = 0`. -/
lemma eq83_linear_factor_when_H_eq_2P_sub_1 {R : Type*} [CommRing R] (P : R[X])
    (h : 4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * (2 * P - 1) ^ 2) :
    4 * P * (2 * X * derivative P - P + 1) = 0 := by
  rw [derivative_sq] at h
  have hsub :
      (4 * X * (2 * P * derivative P) + 8 * P ^ 2 - 8 * P + 3) - 3 * (2 * P - 1) ^ 2 = 0 :=
    sub_eq_zero.mpr h
  calc
    4 * P * (2 * X * derivative P - P + 1)
        = (4 * X * (2 * P * derivative P) + 8 * P ^ 2 - 8 * P + 3) - 3 * (2 * P - 1) ^ 2 := by
          ring
    _ = 0 := hsub

/-- Helper: If `2 * X * derivative P = P - 1` in `CharZero K`, then `P.coeff n = 0`
for all `n ≥ 1`. -/
lemma coeff_eq_zero_of_two_X_deriv_eq_sub_one {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (h : 2 * X * derivative P = P - 1) :
    ∀ n : ℕ, 1 ≤ n → P.coeff n = 0 := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    have hc := congrArg (fun f : K[X] => f.coeff (m + 1)) h
    have h2 : (2 : K[X]) = C (2 : K) := (map_ofNat C 2).symm
    have h1coeff : (1 : K[X]).coeff (m + 1) = 0 := by
      rw [coeff_one]
      simp
    rw [mul_assoc, h2, coeff_C_mul, coeff_X_mul, coeff_derivative,
      coeff_sub, h1coeff, sub_zero] at hc
    have hfactor : (((2 * m + 1 : ℕ) : K)) * P.coeff (m + 1) = 0 := by
      push_cast
      linear_combination hc
    have hne : (((2 * m + 1 : ℕ) : K)) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (2 * m)
    exact (mul_eq_zero.mp hfactor).resolve_left hne

/-- **Theorem 1 (All-`M`, `deg A < k` Obstruction)**:
Over any field `K` of characteristic `0`, there is no non-constant solution `(P, H)` to
`4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2` with
`P = A * B`, `H - 1 = X ^ k * A * Ut`, `H + 1 = B * V`, `X ^ k ∣ P - 1`,
`P.eval 0 = 1`, `P.natDegree ≥ 1`, `A.natDegree < k`, and `V.natDegree < k`.

In particular, since `p_1 = 0` forces `k ≥ 2`, this unconditionally closes
`deg A = 0` and `deg A = 1` for all `M ≥ 2`, and closes `M = 2, 3` unconditionally. -/
theorem eq83_p1_zero_degA_lt_k_impossible {K : Type*} [Field K] [CharZero K]
    (P H A B Ut V : K[X]) (k : ℕ)
    (heq : 4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2)
    (hP0 : P.eval 0 = 1)
    (hPdeg : 1 ≤ P.natDegree)
    (hP : P = A * B)
    (hHm1 : H - 1 = X ^ k * A * Ut)
    (hHp1 : H + 1 = B * V)
    (hPk : X ^ k ∣ P - 1)
    (hAdeg : A.natDegree < k)
    (hVdeg : V.natDegree < k) :
    False := by
  -- Step 1: X ^ k ∣ (B * V - 2) since B * V - 2 = H - 1 = X ^ k * A * Ut
  have hBVk : X ^ k ∣ B * V - 2 := by
    refine ⟨A * Ut, ?_⟩
    calc
      B * V - 2 = (H + 1) - 2 := by rw [← hHp1]
      _ = H - 1 := by ring
      _ = X ^ k * (A * Ut) := by rw [hHm1]; ring
  -- Step 2: X ^ k ∣ (V - 2 * A) via the identity V - 2 * A = A * (B * V - 2) - (A * B - 1) * V
  have hV2A_dvd : X ^ k ∣ V - 2 * A := by
    have hid : V - 2 * A = A * (B * V - 2) - (P - 1) * V := by
      rw [hP]
      ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hBVk A) (dvd_mul_of_dvd_left hPk V)
  -- Step 3: Since natDegree (V - 2 * A) < k, divisibility by X ^ k forces V = 2 * A
  have hV2A : V = 2 * A := by
    by_contra hne
    have hsub_ne : V - 2 * A ≠ 0 := sub_ne_zero.mpr hne
    have hle : (X ^ k : K[X]).natDegree ≤ (V - 2 * A).natDegree :=
      Polynomial.natDegree_le_of_dvd hV2A_dvd hsub_ne
    rw [Polynomial.natDegree_X_pow] at hle
    have h2A_deg : (2 * A).natDegree ≤ A.natDegree := by
      have h2 : (2 : K[X]) = C (2 : K) := (map_ofNat C 2).symm
      rw [h2]
      exact Polynomial.natDegree_C_mul_le (2 : K) A
    have hlt : (V - 2 * A).natDegree < k := by
      calc
        (V - 2 * A).natDegree ≤ max V.natDegree (2 * A).natDegree :=
          Polynomial.natDegree_sub_le V (2 * A)
        _ < k := max_lt hVdeg (lt_of_le_of_lt h2A_deg hAdeg)
    omega
  -- Step 4: H = 2 * P - 1
  have hH : H = 2 * P - 1 := by
    calc
      H = (H + 1) - 1 := by ring
      _ = B * V - 1 := by rw [hHp1]
      _ = B * (2 * A) - 1 := by rw [hV2A]
      _ = 2 * (A * B) - 1 := by ring
      _ = 2 * P - 1 := by rw [← hP]
  -- Step 5: 4 * P * (2 * X * derivative P - P + 1) = 0 ⇒ 2 * X * derivative P = P - 1
  rw [hH] at heq
  have hfac := eq83_linear_factor_when_H_eq_2P_sub_1 P heq
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, eval_zero] at hP0
    exact zero_ne_one hP0
  have h4_ne : (4 : K[X]) ≠ 0 := by
    exact_mod_cast (show (4 : K) ≠ 0 by norm_num)
  have h4P_ne : 4 * P ≠ 0 := mul_ne_zero h4_ne hP_ne
  have hode_zero : 2 * X * derivative P - P + 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left h4P_ne
  have hode : 2 * X * derivative P = P - 1 := by
    linear_combination hode_zero
  -- Step 6: Leading coefficient of P must vanish, contradicting P ≠ 0 and deg P ≥ 1
  have hcoeff := coeff_eq_zero_of_two_X_deriv_eq_sub_one P hode P.natDegree hPdeg
  exact (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) hcoeff

/-- **Corollary (M = 2 and M = 3 Unconditional Closure)**:
If `k ≥ 2` and `M ≤ 3` with `k + A.natDegree ≤ M` and `V.natDegree = A.natDegree`,
then `A.natDegree < k` and `V.natDegree < k`, so Theorem 1 closes `M = 2, 3` immediately. -/
theorem eq83_p1_zero_M_le_3_impossible {K : Type*} [Field K] [CharZero K]
    (P H A B Ut V : K[X]) (k : ℕ)
    (heq : 4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2)
    (hP0 : P.eval 0 = 1)
    (hPdeg : 1 ≤ P.natDegree)
    (hMle3 : P.natDegree ≤ 3)
    (hk2 : 2 ≤ k)
    (hP : P = A * B)
    (hHm1 : H - 1 = X ^ k * A * Ut)
    (hHp1 : H + 1 = B * V)
    (hPk : X ^ k ∣ P - 1)
    (hAbound : k + A.natDegree ≤ P.natDegree)
    (hVAdeg : V.natDegree = A.natDegree) :
    False := by
  have hAdeg : A.natDegree < k := by omega
  have hVdeg : V.natDegree < k := by omega
  exact eq83_p1_zero_degA_lt_k_impossible P H A B Ut V k heq hP0 hPdeg hP hHm1 hHp1 hPk hAdeg hVdeg

/-- **Control-System Sanity Check (Char-`p` Binomial Solutions)**:
Over any commutative ring `R` where `((2 * M - 1 : ℕ) : R) = 0` (for `M ≥ 1`),
`P = 1 + X ^ M` and `H = 1 + 2 * X ^ M` satisfy Eq. (83) identically. -/
theorem control_system_char_p_binomial {R : Type*} [CommRing R] (M : ℕ) (hM : 1 ≤ M)
    (hchar : ((2 * M - 1 : ℕ) : R) = 0) :
    let P : R[X] := 1 + X ^ M
    let H : R[X] := 1 + 2 * X ^ M
    4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2 := by
  intro P H
  have hXderiv : X * derivative (X ^ M : R[X]) = (M : R[X]) * X ^ M := by
    cases M with
    | zero => omega
    | succ m =>
      rw [derivative_X_pow, Nat.add_sub_cancel, map_natCast]
      calc
        X * ((↑(m + 1) : R[X]) * X ^ m) = (↑(m + 1) : R[X]) * (X * X ^ m) := by ring
        _ = (↑(m + 1) : R[X]) * X ^ (m + 1) := by rw [← pow_succ']
  have hderivP : X * derivative P = (M : R[X]) * X ^ M := by
    dsimp only [P]
    rw [derivative_add, derivative_one, zero_add]
    exact hXderiv
  have h2M1 : ((2 * (M : R[X]) - 1) : R[X]) = 0 := by
    have hcast : ((2 * M - 1 : ℕ) : R) = 2 * (M : R) - 1 := by
      have h1 : 1 ≤ 2 * M := by omega
      rw [Nat.cast_sub h1]
      push_cast
      rfl
    have hR : (2 * (M : R) - 1) = 0 := by rw [← hcast]; exact hchar
    have hC := congrArg (C : R →+* R[X]) hR
    rw [map_sub, map_mul, map_ofNat, map_natCast, map_one, map_zero] at hC
    exact hC
  rw [derivative_sq]
  have hcalc :
      4 * X * (2 * P * derivative P) + 8 * P ^ 2 - 8 * P + 3 - 3 * H ^ 2
        = 4 * P * (2 * (X * derivative P) - P + 1) := by
    dsimp only [P, H]
    ring
  have hrhs : 2 * (X * derivative P) - P + 1 = 0 := by
    rw [hderivP]
    dsimp only [P]
    calc
      2 * ((M : R[X]) * X ^ M) - (1 + X ^ M) + 1
          = (2 * (M : R[X]) - 1) * X ^ M := by ring
      _ = 0 * X ^ M := by rw [h2M1]
      _ = 0 := zero_mul _
  exact sub_eq_zero.mp (by rw [hcalc, hrhs, mul_zero])

/-!
## Theorem 2: All-Odd-`M` Obstruction for Even `(A, V)` Factors via Infinite Descent
-/

/-- Helper: `derivative (f.comp (-X)) = - (derivative f).comp (-X)`. -/
lemma derivative_comp_neg_X {R : Type*} [CommRing R] (f : R[X]) :
    derivative (f.comp (-X)) = - (derivative f).comp (-X) := by
  rw [derivative_comp, derivative_neg, derivative_X]
  ring

/-- Helper: `X * derivative (f.comp (-X)) = (X * derivative f).comp (-X)`. -/
lemma X_mul_derivative_comp_neg_X {R : Type*} [CommRing R] (f : R[X]) :
    X * derivative (f.comp (-X)) = (X * derivative f).comp (-X) := by
  rw [derivative_comp_neg_X, mul_comp, X_comp]
  ring

/-- Helper: `(f.comp (-X)).coeff n = (-1) ^ n * f.coeff n`. -/
lemma coeff_comp_neg_X {R : Type*} [CommRing R] (f : R[X]) :
    ∀ n : ℕ, (f.comp (-X)).coeff n = (-1) ^ n * f.coeff n := by
  refine Polynomial.induction_on' f ?_ ?_
  · intro p q hp hq n
    rw [add_comp, coeff_add, hp n, hq n, coeff_add, mul_add]
  · intro m a n
    rw [monomial_comp, neg_eq_neg_one_mul, mul_pow]
    have h1 : (-1 : R[X]) ^ m = C ((-1 : R) ^ m) := by
      rw [map_pow, map_neg, map_one]
    have hmon : C a * ((-1 : R[X]) ^ m * X ^ m) = Polynomial.monomial m (a * (-1) ^ m) := by
      rw [← C_mul_X_pow_eq_monomial, h1, ← mul_assoc, ← map_mul]
    rw [hmon, coeff_monomial, coeff_monomial]
    by_cases hmn : m = n
    · subst hmn
      simp [mul_comm]
    · simp [hmn]

/-- Helper: `A * derivative (A ^ r) = (r : R[X]) * A ^ r * derivative A` for all `r : ℕ`. -/
lemma mul_derivative_pow {R : Type*} [CommRing R] (A : R[X]) (r : ℕ) :
    A * derivative (A ^ r) = (r : R[X]) * A ^ r * derivative A := by
  induction r with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, derivative_mul]
    calc
      A * (derivative (A ^ k) * A + A ^ k * derivative A)
          = (A * derivative (A ^ k)) * A + A ^ k * A * derivative A := by ring
      _ = ((k : R[X]) * A ^ k * derivative A) * A + A ^ k * A * derivative A := by rw [ih]
      _ = ((k + 1 : ℕ) : R[X]) * (A ^ k * A) * derivative A := by
        push_cast
        ring

/-- Helper: `A * derivative (A ^ r * C) = A ^ r * (r * derivative A * C + A * derivative C)`
for all `r : ℕ` (avoiding `r - 1` case splits). -/
lemma mul_derivative_pow_mul {R : Type*} [CommRing R] (A C : R[X]) (r : ℕ) :
    A * derivative (A ^ r * C) = A ^ r * ((r : R[X]) * derivative A * C + A * derivative C) := by
  rw [derivative_mul]
  have h1 := mul_derivative_pow A r
  calc
    A * (derivative (A ^ r) * C + A ^ r * derivative C)
        = (A * derivative (A ^ r)) * C + A ^ r * (A * derivative C) := by ring
    _ = ((r : R[X]) * A ^ r * derivative A) * C + A ^ r * (A * derivative C) := by rw [h1]
    _ = A ^ r * ((r : R[X]) * derivative A * C + A * derivative C) := by ring

/-- **Theorem 2 (All-Odd-`M`, Even-`(A, V)` Infinite-Descent Obstruction)**:
Over any field `K` of characteristic `0`, there is no odd-degree solution `(P, H)` to
`4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2` with
`P = A * B`, `H - 1 = X ^ 2 * A * U`, `H + 1 = B * V`, `A.natDegree ≥ 1`,
`A.comp (-X) = A`, `V.comp (-X) = V`, and `Odd P.natDegree`.

Proof: Eliminating `U` yields a 1st-order linear ODE for `B` whose coefficients are even.
Hence `B_odd := B - B.comp (-X)` satisfies the homogeneous ODE
`3 * V ^ 2 * B_odd = 8 * A * (X * A * derivative B_odd + (X * derivative A + A) * B_odd)`.
Since `B * V - X ^ 2 * A * U = 2`, `A` and `3 * V ^ 2` are coprime, so induction gives
`A ^ r ∣ B_odd` for all `r : ℕ`. Since `A.natDegree ≥ 1`, `B_odd = 0`, so `P = A * B`
is even, contradicting `Odd P.natDegree`. -/
theorem eq83_p1_zero_even_AV_odd_M_impossible {K : Type*} [Field K] [CharZero K]
    (P H A B U V : K[X])
    (heq : 4 * X * derivative (P ^ 2) + 8 * P ^ 2 - 8 * P + 3 = 3 * H ^ 2)
    (hP : P = A * B)
    (hHm1 : H - 1 = X ^ 2 * A * U)
    (hHp1 : H + 1 = B * V)
    (hAdeg : 1 ≤ A.natDegree)
    (hAeven : A.comp (-X) = A)
    (hVeven : V.comp (-X) = V)
    (hPodd : Odd P.natDegree) :
    False := by
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hPodd
    exact Nat.not_odd_zero hPodd
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hP
    exact hP_ne hP
  have hB_ne : B ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hP
    exact hP_ne hP
  -- Step 1: Derive the 1st-order linear ODE for B
  have hH : H = B * V - 1 := by linear_combination hHp1
  have hode_B :
      8 * X * A ^ 2 * derivative B + (8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2) * B
        = 8 * A - 6 * V := by
    rw [derivative_sq, hP, hH, derivative_mul] at heq
    have hfac :
        B * (8 * X * A ^ 2 * derivative B
          + (8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2) * B
          - (8 * A - 6 * V)) = 0 := by
      linear_combination heq
    have hzero := (mul_eq_zero.mp hfac).resolve_left hB_ne
    linear_combination hzero
  -- Step 2: Apply the involution σ(f) = f.comp (-X) to hode_B
  let Bneg : K[X] := B.comp (-X)
  have hode_Bneg :
      8 * X * A ^ 2 * derivative Bneg + (8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2) * Bneg
        = 8 * A - 6 * V := by
    have hcomp := congrArg (fun f : K[X] => f.comp (-X)) hode_B
    have hA_xd : (X * derivative A).comp (-X) = X * derivative A := by
      rw [← X_mul_derivative_comp_neg_X, hAeven]
    have hB_xd : (X * derivative B).comp (-X) = X * derivative Bneg := by
      exact (X_mul_derivative_comp_neg_X B).symm
    have hrew1 :
        (8 * X * A ^ 2 * derivative B
          + (8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2) * B).comp (-X)
        = 8 * A ^ 2 * (X * derivative B).comp (-X)
          + (8 * A * (X * derivative A).comp (-X) + 8 * A ^ 2 - 3 * V ^ 2) * Bneg := by
      have haux :
          8 * X * A ^ 2 * derivative B
            + (8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2) * B
          = 8 * A ^ 2 * (X * derivative B)
            + (8 * A * (X * derivative A) + 8 * A ^ 2 - 3 * V ^ 2) * B := by ring
      rw [haux]
      simp only [add_comp, sub_comp, mul_comp, pow_comp, ofNat_comp, Nat.cast_ofNat,
        hAeven, hVeven, Bneg]
    have hrew2 : (8 * A - 6 * V).comp (-X) = 8 * A - 6 * V := by
      simp only [sub_comp, mul_comp, ofNat_comp, Nat.cast_ofNat, hAeven, hVeven]
    rw [hrew1, hrew2, hA_xd, hB_xd] at hcomp
    linear_combination hcomp
  -- Step 3: Subtract to get the homogeneous ODE for B_odd := B - Bneg
  let Bodd : K[X] := B - Bneg
  have hhom :
      3 * V ^ 2 * Bodd = 8 * A * (X * A * derivative Bodd + (X * derivative A + A) * Bodd) := by
    have hsub :
        (8 * X * A ^ 2 * derivative B + (8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2) * B)
        - (8 * X * A ^ 2 * derivative Bneg
          + (8 * X * A * derivative A + 8 * A ^ 2 - 3 * V ^ 2) * Bneg) = 0 := by
      rw [hode_B, hode_Bneg, sub_self]
    have hderiv_sub : derivative Bodd = derivative B - derivative Bneg := derivative_sub
    linear_combination -hsub - 8 * X * A ^ 2 * hderiv_sub
  -- Step 4: Coprimality of A and 3 * V ^ 2 from B * V - X ^ 2 * A * U = 2
  have hbezout : B * V - X ^ 2 * A * U = 2 := by
    calc
      B * V - X ^ 2 * A * U = (H + 1) - (H - 1) := by rw [← hHp1, ← hHm1]
      _ = 2 := by ring
  have hcop_AV : IsCoprime A V := by
    refine ⟨C (-2 : K)⁻¹ * (X ^ 2 * U), C (2 : K)⁻¹ * B, ?_⟩
    have h2 : (C (2 : K)⁻¹ : K[X]) * 2 = 1 := by
      have hc2 : (2 : K[X]) = C (2 : K) := (map_ofNat C 2).symm
      rw [hc2, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0), map_one]
    have hneg2 : (C (-2 : K)⁻¹ : K[X]) = - C (2 : K)⁻¹ := by
      rw [inv_neg, map_neg]
    rw [hneg2]
    calc
      -C (2 : K)⁻¹ * (X ^ 2 * U) * A + C (2 : K)⁻¹ * B * V
          = C (2 : K)⁻¹ * (B * V - X ^ 2 * A * U) := by ring
      _ = C (2 : K)⁻¹ * 2 := by rw [hbezout]
      _ = 1 := h2
  have hcop_A3 : IsCoprime A (3 : K[X]) := by
    refine ⟨0, C (3 : K)⁻¹, ?_⟩
    have hc3 : (3 : K[X]) = C (3 : K) := (map_ofNat C 3).symm
    rw [zero_mul, zero_add, hc3, ← map_mul, inv_mul_cancel₀ (by norm_num : (3 : K) ≠ 0), map_one]
  have hcop_A3V2 : IsCoprime A (3 * V ^ 2) :=
    hcop_A3.mul_right (hcop_AV.pow_right)
  -- Step 5: Infinite descent: A ^ r ∣ Bodd for all r : ℕ
  have hdvd_all : ∀ r : ℕ, A ^ r ∣ Bodd := by
    intro r
    induction r with
    | zero =>
      simp
    | succ m ih =>
      rcases ih with ⟨Q, hQ⟩
      have hAr_ne : A ^ m ≠ 0 := pow_ne_zero m hA_ne
      have hstep :
          A ^ m * (3 * V ^ 2 * Q)
            = A ^ m * (A * (8 * (X * ((m : K[X]) * derivative A * Q + A * derivative Q)
              + (X * derivative A + A) * Q))) := by
        have h1 := hhom
        rw [hQ] at h1
        have hmd := mul_derivative_pow_mul A Q m
        calc
          A ^ m * (3 * V ^ 2 * Q) = 3 * V ^ 2 * (A ^ m * Q) := by ring
          _ = 8 * A * (X * (A * derivative (A ^ m * Q)) + (X * derivative A + A) * (A ^ m * Q)) := by
            linear_combination h1
          _ = 8 * A * (X * (A ^ m * ((m : K[X]) * derivative A * Q + A * derivative Q))
              + (X * derivative A + A) * (A ^ m * Q)) := by rw [hmd]
          _ = A ^ m * (A * (8 * (X * ((m : K[X]) * derivative A * Q + A * derivative Q)
              + (X * derivative A + A) * Q))) := by ring
      have hcancel := mul_left_cancel₀ hAr_ne hstep
      have hA_dvd_mul : A ∣ 3 * V ^ 2 * Q := ⟨_, hcancel⟩
      have hA_dvd_Q : A ∣ Q := hcop_A3V2.dvd_of_dvd_mul_left hA_dvd_mul
      rcases hA_dvd_Q with ⟨R, rfl⟩
      refine ⟨R, ?_⟩
      rw [hQ, pow_succ]
      ring
  -- Step 6: Since A.natDegree ≥ 1, A ^ r ∣ Bodd for all r forces Bodd = 0
  have hBodd_zero : Bodd = 0 := by
    by_contra hne
    have hdvd := hdvd_all (Bodd.natDegree + 1)
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [Polynomial.natDegree_pow] at hle
    nlinarith
  have hBeven : B.comp (-X) = B := by
    have : B - B.comp (-X) = 0 := hBodd_zero
    exact (sub_eq_zero.mp this).symm
  -- Step 7: P = A * B is even, contradicting Odd P.natDegree
  have hPeven : P.comp (-X) = P := by
    rw [hP, mul_comp, hAeven, hBeven]
  have hlead := congrArg (fun f : K[X] => f.coeff P.natDegree) hPeven
  rw [coeff_comp_neg_X, hPodd.neg_one_pow] at hlead
  have h2lead : (2 : K) * P.coeff P.natDegree = 0 := by
    linear_combination -hlead
  have hlead0 : P.coeff P.natDegree = 0 :=
    (mul_eq_zero.mp h2lead).resolve_left (by norm_num : (2 : K) ≠ 0)
  exact (Polynomial.leadingCoeff_ne_zero.mpr hP_ne) hlead0

#print axioms eq83_p1_zero_degA_lt_k_impossible
#print axioms eq83_p1_zero_M_le_3_impossible
#print axioms control_system_char_p_binomial
#print axioms eq83_p1_zero_even_AV_odd_M_impossible

end JC2.Wave5P1Zero
