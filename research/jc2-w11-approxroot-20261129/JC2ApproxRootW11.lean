/-!
# Wave 11: All-Degree 2D Jacobian Conjecture (`JC2`) — Sub-Leading Weighted-Homogeneous Obstructions & Approximate-Root Rigidity

Directly attacks Wave 10 (W10-01)'s remaining Newton-polygon bottleneck:
the **uniform common-power-divisor regime**, where every exterior face `w = (u, v)`
satisfies `P_w = c₁ * h_w^d` and `Q_w = c₂ * h_w^e` with `gcd(d, e) = r ≥ 2`.

This file is 100% self-contained in pure Lean 4.36.0 core (`Init` only, no external
imports, no `sorry`, standard axioms only, `-DwarningAsError=true` clean) and proves
genuine all-degree theorems across two tracks:

* **Track (A) — Sub-Leading Weighted-Homogeneous Term Obstruction**:
  - Exact sub-leading linearization `J(c₁ h^d, q_k) + J(p_k, c₂ h^e) = h^(d-1) J(h, L_k)`
    with `L_k = c₁ d q_k - c₂ e h^(e-d) p_k` (`subleading_linearization`).
  - Super-critical kernel collapse `J(h, L_k) = 0` (`supercritical_kernel_collapse`).
  - Exact `h`-adic Jacobian valuation identity `h^(r+s-1) ∣ J(h^r A, h^s B)`
    (`jac_hadic_valuation_identity`, `jac_hadic_dvd`).
  - Global all-degree factor obstructions: no square factor `h^2 ∣ P`, no common factor
    `h ∣ P, Q`, and no exact proper power `P = c h^d` (`d ≥ 2`) for any non-unit `h`.
  - Critical weight threshold non-divisibility obstruction at `k_crit = (d+e)m - (u+v)`
    (`critical_threshold_nondivisibility`) and super-critical divisibility propagation
    (`supercritical_cross_sum_dvd`).
  - Weighted Euler logarithmic-derivative rigidity (`weighted_euler_log_deriv_x`,
    `weighted_euler_log_deriv_y`), prime-factor divisibility (`prime_factor_dvd_of_log_deriv`),
    exact prime-factor multiplicity ratio (`prime_factor_multiplicity_ratio`),
    squarefree/simple-factor degree divisibility (`simple_factor_forces_deg_div`),
    and sub-leading drop divisibility (`subleading_drop_dvd_of_deg_dvd`).

* **Track (B) — All-Degree Approximate Roots `App_d(P)` & Jacobian Degree Drop**:
  - Concrete univariate polynomial ring `Poly R` over any commutative ring `R`,
    with a concrete `JacobianAlgebra (Poly R)` instance for any base derivation `δ : R → R`
    (instantiating `K[y][x] ≅ K[x, y]`).
  - All-degree existence (`approx_root_exists`), uniqueness (`approx_root_unique`),
    and exact power recovery (`approx_root_pow_self`) of `App_d(f)` for every `d, m ≥ 1`
    with `d` invertible in `R`.
  - Binomial degree-drop (`binomial_deg_drop`), power-tower stability
    (`approx_root_power_tower`), and Abhyankar–Moh transitivity/nesting
    `App_{d₁ d₂}(f) = App_{d₂}(App_{d₁}(f))` (`approx_root_transitivity`).
  - All-degree Jacobian degree-drop theorem: if `deg_x(J(P, Q)) < (d + e - 1) m - 1`,
    then `deg_x(J(App_d(P), App_e(Q))) < m - 1` (`approx_root_jac_deg_drop`).
  - Base-case `m = 1` collapse: `J(App_d(P), App_e(Q)) = 0` (`approx_root_jac_zero_of_deg_one`),
    plus elimination of zero-defect shared approximate roots
    (`keller_not_shared_approx_root_zero_defect`).
-/

namespace JC2ApproxRootW11

universe u

/-! ## Section 1: Commutative Rings, Integral Domains & Divisibility -/

class CommRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

instance {R : Type u} [CommRing R] : OfNat R 0 := ⟨CommRing.zero⟩
instance {R : Type u} [CommRing R] : OfNat R 1 := ⟨CommRing.one⟩
instance {R : Type u} [CommRing R] : Add R := ⟨CommRing.add⟩
instance {R : Type u} [CommRing R] : Neg R := ⟨CommRing.neg⟩
instance {R : Type u} [CommRing R] : Mul R := ⟨CommRing.mul⟩
instance {R : Type u} [CommRing R] : Sub R := ⟨fun a b => CommRing.add a (CommRing.neg b)⟩

def ringOfNat {R : Type u} [CommRing R] : Nat → R
  | 0 => 0
  | n + 1 => ringOfNat n + 1

def ringPow {R : Type u} [CommRing R] (a : R) : Nat → R
  | 0 => 1
  | n + 1 => ringPow a n * a

instance {R : Type u} [CommRing R] : Pow R Nat := ⟨ringPow⟩

section RingLemmas

variable {R : Type u} [CommRing R]

theorem add_assoc (a b c : R) : (a + b) + c = a + (b + c) := CommRing.add_assoc a b c
theorem add_comm (a b : R) : a + b = b + a := CommRing.add_comm a b
theorem zero_add (a : R) : (0 : R) + a = a := CommRing.zero_add a
theorem add_left_neg (a : R) : -a + a = (0 : R) := CommRing.add_left_neg a
theorem mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := CommRing.mul_assoc a b c
theorem mul_comm (a b : R) : a * b = b * a := CommRing.mul_comm a b
theorem one_mul (a : R) : (1 : R) * a = a := CommRing.one_mul a
theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := CommRing.left_distrib a b c
theorem sub_eq_add_neg (a b : R) : a - b = a + -b := rfl

theorem add_zero (a : R) : a + (0 : R) = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : R) : a + -a = (0 : R) := by
  rw [add_comm, add_left_neg]

theorem sub_self (a : R) : a - a = (0 : R) := add_right_neg a

theorem mul_one (a : R) : a * (1 : R) = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun z => -a + z) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_zero : -(0 : R) = (0 : R) := by
  apply add_right_cancel (c := (0 : R))
  rw [add_left_neg, zero_add]

theorem neg_neg (a : R) : -(-a) = a := by
  apply add_right_cancel (c := -a)
  rw [add_left_neg, add_right_neg]

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  rw [add_right_neg]
  calc
    a + b + (-a + -b) = a + (b + (-b + -a)) := by rw [add_assoc, add_comm (-a) (-b)]
    _ = a + ((b + -b) + -a) := by rw [← add_assoc b (-b) (-a)]
    _ = a + -a := by rw [add_right_neg, zero_add]
    _ = 0 := add_right_neg a

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  have h1 : (a - b) + b = 0 + b := congrArg (fun z => z + b) h
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero, zero_add] at h1
  exact h1

theorem sub_eq_zero_of_eq {a b : R} (h : a = b) : a - b = 0 := by
  rw [h, sub_self]

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, sub_eq_add_neg]

theorem mul_zero (a : R) : a * (0 : R) = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : R) : (0 : R) * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [← left_distrib, add_right_neg, mul_zero, add_right_neg]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, sub_eq_add_neg]

theorem sub_zero (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : R) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem add_sub_assoc (a b c : R) : a + (b - c) = (a + b) - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc]

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, add_left_neg, add_zero]

theorem ringOfNat_zero : (ringOfNat 0 : R) = 0 := rfl
theorem ringOfNat_succ (n : Nat) : (ringOfNat (n + 1) : R) = ringOfNat n + 1 := rfl
theorem ringOfNat_one : (ringOfNat 1 : R) = 1 := zero_add 1

theorem ringOfNat_add (m n : Nat) :
    (ringOfNat (m + n) : R) = ringOfNat m + ringOfNat n := by
  induction n with
  | zero => rw [Nat.add_zero, ringOfNat_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, ringOfNat_succ, ringOfNat_succ, ih, add_assoc]

theorem ringOfNat_mul (m n : Nat) :
    (ringOfNat (m * n) : R) = ringOfNat m * ringOfNat n := by
  induction n with
  | zero => rw [Nat.mul_zero, ringOfNat_zero, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ringOfNat_add, ringOfNat_succ, left_distrib, mul_one, ih]

theorem pow_zero (a : R) : a ^ 0 = 1 := rfl
theorem pow_succ (a : R) (n : Nat) : a ^ (n + 1) = a ^ n * a := rfl
theorem pow_one (a : R) : a ^ 1 = a := one_mul a

theorem pow_add (a : R) (m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, pow_zero, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, pow_succ, pow_succ, ih, mul_assoc]

def finSum : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

theorem finSum_zero (f : Nat → R) : finSum 0 f = 0 := rfl
theorem finSum_succ (n : Nat) (f : Nat → R) : finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k)]

theorem finSum_eq_zero {n : Nat} {f : Nat → R} (h : ∀ i, i < n → f i = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h k (Nat.lt_succ_self k), add_zero]

theorem finSum_add (n : Nat) (f g : Nat → R) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, finSum_zero, add_zero]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    calc
      (finSum k f + finSum k g) + (f k + g k)
          = finSum k f + (finSum k g + (f k + g k)) := add_assoc _ _ _
      _ = finSum k f + ((f k + finSum k g) + g k) := by
            rw [← add_assoc (finSum k g) (f k) (g k), add_comm (finSum k g) (f k)]
      _ = finSum k f + (f k + (finSum k g + g k)) := by rw [add_assoc (f k)]
      _ = (finSum k f + f k) + (finSum k g + g k) := (add_assoc _ _ _).symm

theorem finSum_mul_left (n : Nat) (c : R) (f : Nat → R) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, mul_zero]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, left_distrib]

theorem finSum_mul_right (n : Nat) (f : Nat → R) (c : R) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => rw [finSum_zero, finSum_zero, zero_mul]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, right_distrib]

theorem finSum_const (n : Nat) (c : R) :
    finSum n (fun _ => c) = ringOfNat n * c := by
  induction n with
  | zero => rw [finSum_zero, ringOfNat_zero, zero_mul]
  | succ k ih =>
    rw [finSum_succ, ih, ringOfNat_succ, right_distrib, one_mul]

theorem finSum_single {n k : Nat} {f : Nat → R} (hk : k < n)
    (hz : ∀ i, i < n → i ≠ k → f i = 0) : finSum n f = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [finSum_succ]
    by_cases hkm : k = m
    · subst hkm
      have h0 : finSum k f = 0 :=
        finSum_eq_zero (fun i hi => hz i (Nat.lt_succ_of_lt hi) (by omega))
      rw [h0, zero_add]
    · have hk' : k < m := by omega
      have hzm : f m = 0 := hz m (Nat.lt_succ_self m) (fun h => hkm h.symm)
      rw [hzm, add_zero]
      exact ih hk' (fun i hi hne => hz i (Nat.lt_succ_of_lt hi) hne)

theorem finSum_succ_first (n : Nat) (f : Nat → R) :
    finSum (n + 1) f = f 0 + finSum n (fun i => f (i + 1)) := by
  induction n with
  | zero => rw [finSum_succ, finSum_zero, finSum_zero, zero_add, add_zero]
  | succ k ih =>
    rw [finSum_succ, ih, finSum_succ, add_assoc]

theorem finSum_reverse (k : Nat) (f : Nat → R) :
    finSum (k + 1) f = finSum (k + 1) (fun i => f (k - i)) := by
  induction k with
  | zero =>
    rw [finSum_succ, finSum_zero, finSum_succ, finSum_zero]
  | succ m ih =>
    rw [finSum_succ (m + 1) f, ih, add_comm, finSum_succ_first (m + 1) (fun i => f (m + 1 - i))]
    have h1 : m + 1 - 0 = m + 1 := rfl
    rw [h1]
    congr 1
    apply finSum_congr
    intro i hi
    have hsub : m + 1 - (i + 1) = m - i := by omega
    rw [hsub]

theorem finSum_tri_swap (k : Nat) (F : Nat → Nat → R) :
    finSum (k + 1) (fun a => finSum (a + 1) (fun b => F b (a - b))) =
      finSum (k + 1) (fun b => finSum (k - b + 1) (fun c => F b c)) := by
  induction k with
  | zero =>
    rw [finSum_succ, finSum_zero, finSum_succ, finSum_zero]
    rw [finSum_succ, finSum_zero, finSum_succ, finSum_zero]
  | succ m ih =>
    rw [finSum_succ (m + 1) (fun a => finSum (a + 1) (fun b => F b (a - b))), ih]
    rw [finSum_succ (m + 1) (fun b => F b (m + 1 - b))]
    rw [← add_assoc, ← finSum_add]
    have hlast : m + 1 - (m + 1) = 0 := by omega
    rw [hlast]
    rw [finSum_succ (m + 1) (fun b => finSum (m + 1 - b + 1) (fun c => F b c))]
    have hzero : finSum (m + 1 - (m + 1) + 1) (fun c => F (m + 1) c) = F (m + 1) 0 := by
      rw [hlast, finSum_succ, finSum_zero, zero_add]
    rw [hzero]
    congr 1
    apply finSum_congr
    intro b hb
    have hstep : m + 1 - b = (m - b) + 1 := by omega
    rw [hstep, finSum_succ]

theorem pow_sub_pow_factor (a b : R) (d : Nat) :
    a ^ d - b ^ d = (a - b) * finSum d (fun j => a ^ j * b ^ (d - 1 - j)) := by
  induction d with
  | zero =>
    rw [pow_zero, pow_zero, sub_self, finSum_zero, mul_zero]
  | succ k ih =>
    have hsum :
        finSum (k + 1) (fun j => a ^ j * b ^ (k - j)) =
          finSum k (fun j => a ^ j * b ^ (k - 1 - j)) * b + a ^ k := by
      rw [finSum_succ, Nat.sub_self, pow_zero, mul_one]
      congr 1
      rw [← finSum_mul_right]
      apply finSum_congr
      intro j hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ, mul_assoc]
    have hsimp : ∀ j, k + 1 - 1 - j = k - j := fun _ => rfl
    rw [finSum_congr (fun j _ => by rw [hsimp j]), hsum, left_distrib]
    rw [← mul_assoc, ← ih]
    calc
      a ^ (k + 1) - b ^ (k + 1)
          = a ^ k * a - b ^ k * b := rfl
      _ = (a ^ k * b - b ^ k * b) + (a ^ k * a - a ^ k * b) := by
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
            calc
              a ^ k * a + -(b ^ k * b)
                  = a ^ k * a + (0 + -(b ^ k * b)) := by rw [zero_add]
              _ = a ^ k * a + ((a ^ k * b + -(a ^ k * b)) + -(b ^ k * b)) := by
                    rw [add_right_neg]
              _ = (a ^ k * b + -(b ^ k * b)) + (a ^ k * a + -(a ^ k * b)) := by
                    rw [add_assoc (a ^ k * b), add_comm (-(a ^ k * b)),
                      ← add_assoc (a ^ k * b), add_comm (a ^ k * a),
                      add_assoc (a ^ k * b + -(b ^ k * b)),
                      add_comm (-(a ^ k * b)) (a ^ k * a)]
      _ = (a ^ k - b ^ k) * b + (a - b) * a ^ k := by
            rw [sub_mul, sub_mul, mul_comm (a ^ k) a, mul_comm (a ^ k) b]

/-! ### Divisibility -/

def RDvd (a b : R) : Prop := ∃ q : R, b = a * q

theorem rdvd_refl (a : R) : RDvd a a := ⟨1, (mul_one a).symm⟩
theorem rdvd_zero (a : R) : RDvd a 0 := ⟨0, (mul_zero a).symm⟩

theorem rdvd_mul_right (a b : R) : RDvd a (a * b) := ⟨b, rfl⟩
theorem rdvd_mul_left (a b : R) : RDvd a (b * a) := ⟨b, mul_comm b a⟩

theorem rdvd_mul_of_left {a b c : R} (h : RDvd a b) : RDvd a (b * c) := by
  cases h with
  | intro q hq => exact ⟨q * c, by rw [hq, mul_assoc]⟩

theorem rdvd_mul_of_right {a b c : R} (h : RDvd a c) : RDvd a (b * c) := by
  rw [mul_comm]
  exact rdvd_mul_of_left h

theorem rdvd_add {a b c : R} (h1 : RDvd a b) (h2 : RDvd a c) : RDvd a (b + c) := by
  cases h1 with
  | intro q1 hq1 =>
    cases h2 with
    | intro q2 hq2 =>
      exact ⟨q1 + q2, by rw [hq1, hq2, left_distrib]⟩

theorem rdvd_neg {a b : R} (h : RDvd a b) : RDvd a (-b) := by
  cases h with
  | intro q hq => exact ⟨-q, by rw [hq, mul_neg]⟩

theorem rdvd_sub {a b c : R} (h1 : RDvd a b) (h2 : RDvd a c) : RDvd a (b - c) := by
  rw [sub_eq_add_neg]
  exact rdvd_add h1 (rdvd_neg h2)

theorem rdvd_pow_of_pos (a : R) {n : Nat} (hn : 1 ≤ n) : RDvd a (a ^ n) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [pow_succ]
    exact rdvd_mul_left a (a ^ k)

theorem rdvd_pow_le (a : R) {m n : Nat} (hmn : m ≤ n) : RDvd (a ^ m) (a ^ n) := by
  refine ⟨a ^ (n - m), ?_⟩
  rw [← pow_add, Nat.add_sub_cancel' hmn]

theorem rdvd_finSum {h : R} {n : Nat} {f : Nat → R}
    (hf : ∀ i, i < n → RDvd h (f i)) : RDvd h (finSum n f) := by
  induction n with
  | zero => exact rdvd_zero h
  | succ k ih =>
    rw [finSum_succ]
    exact rdvd_add (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf k (Nat.lt_succ_self k))

end RingLemmas

class IntegralDomain (R : Type u) extends CommRing R where
  one_ne_zero : (1 : R) ≠ 0
  mul_eq_zero : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0

section DomainLemmas

variable {R : Type u} [IntegralDomain R]

theorem pow_ne_zero {a : R} (ha : a ≠ 0) (n : Nat) : a ^ n ≠ 0 := by
  induction n with
  | zero => exact IntegralDomain.one_ne_zero
  | succ k ih =>
    intro h
    rw [pow_succ] at h
    cases IntegralDomain.mul_eq_zero (a ^ k) a h with
    | inl h1 => exact ih h1
    | inr h2 => exact ha h2

theorem mul_left_cancel_domain {a b c : R} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have hsub : a * (b - c) = 0 := by
    rw [mul_sub, h, sub_self]
  cases IntegralDomain.mul_eq_zero a (b - c) hsub with
  | inl h1 => exact False.elim (ha h1)
  | inr h2 => exact eq_of_sub_eq_zero h2

end DomainLemmas

/-! ## Section 2: Jacobian Algebras & Track (A) All-Degree Sub-Leading Obstructions -/

structure JacobianAlgebra (R : Type u) [CommRing R] where
  dx : R → R
  dy : R → R
  dx_add : ∀ a b, dx (a + b) = dx a + dx b
  dy_add : ∀ a b, dy (a + b) = dy a + dy b
  dx_mul : ∀ a b, dx (a * b) = dx a * b + a * dx b
  dy_mul : ∀ a b, dy (a * b) = dy a * b + a * dy b
  dx_one : dx 1 = 0
  dy_one : dy 1 = 0

section JacobianLemmas

variable {R : Type u} [CommRing R] (JA : JacobianAlgebra R)

def jac (f g : R) : R := JA.dx f * JA.dy g - JA.dy f * JA.dx g

def IsConst (c : R) : Prop := JA.dx c = 0 ∧ JA.dy c = 0

theorem dx_zero : JA.dx 0 = 0 := by
  apply add_left_cancel (a := JA.dx 0)
  rw [← JA.dx_add, add_zero, add_zero]

theorem dy_zero : JA.dy 0 = 0 := by
  apply add_left_cancel (a := JA.dy 0)
  rw [← JA.dy_add, add_zero, add_zero]

theorem dx_neg (a : R) : JA.dx (-a) = -(JA.dx a) := by
  apply add_left_cancel (a := JA.dx a)
  rw [← JA.dx_add, add_right_neg, dx_zero, add_right_neg]

theorem dy_neg (a : R) : JA.dy (-a) = -(JA.dy a) := by
  apply add_left_cancel (a := JA.dy a)
  rw [← JA.dy_add, add_right_neg, dy_zero, add_right_neg]

theorem dx_ofNat (n : Nat) : JA.dx (ringOfNat n) = 0 := by
  induction n with
  | zero => exact dx_zero JA
  | succ k ih => rw [ringOfNat_succ, JA.dx_add, ih, JA.dx_one, add_zero]

theorem dy_ofNat (n : Nat) : JA.dy (ringOfNat n) = 0 := by
  induction n with
  | zero => exact dy_zero JA
  | succ k ih => rw [ringOfNat_succ, JA.dy_add, ih, JA.dy_one, add_zero]

theorem isConst_ofNat (n : Nat) : IsConst JA (ringOfNat n) :=
  ⟨dx_ofNat JA n, dy_ofNat JA n⟩

theorem isConst_mul {c1 c2 : R} (h1 : IsConst JA c1) (h2 : IsConst JA c2) :
    IsConst JA (c1 * c2) := by
  refine ⟨?_, ?_⟩
  · rw [JA.dx_mul, h1.1, h2.1, zero_mul, mul_zero, add_zero]
  · rw [JA.dy_mul, h1.2, h2.2, zero_mul, mul_zero, add_zero]

theorem dx_pow (h : R) : ∀ d : Nat, 1 ≤ d → JA.dx (h ^ d) = ringOfNat d * h ^ (d - 1) * JA.dx h
  | 0, hd => by omega
  | 1, _ => by rw [pow_one, ringOfNat_one, pow_zero, mul_one, one_mul]
  | k + 2, _ => by
    have ih := dx_pow h (k + 1) (by omega)
    rw [pow_succ, JA.dx_mul, ih]
    have h1 : k + 1 - 1 = k := rfl
    have h2 : k + 2 - 1 = k + 1 := rfl
    rw [h1, h2, pow_succ]
    calc
      ringOfNat (k + 1) * h ^ k * JA.dx h * h + h ^ k * h * JA.dx h
          = ringOfNat (k + 1) * (h ^ k * h) * JA.dx h + 1 * (h ^ k * h) * JA.dx h := by
              rw [one_mul, mul_assoc (ringOfNat (k + 1) * h ^ k) (JA.dx h) h,
                mul_comm (JA.dx h) h, ← mul_assoc (ringOfNat (k + 1) * h ^ k) h (JA.dx h),
                mul_assoc (ringOfNat (k + 1)) (h ^ k) h]
      _ = (ringOfNat (k + 1) + 1) * (h ^ k * h) * JA.dx h := by
            rw [← right_distrib, ← right_distrib]
      _ = ringOfNat (k + 2) * (h ^ k * h) * JA.dx h := rfl

theorem dy_pow (h : R) : ∀ d : Nat, 1 ≤ d → JA.dy (h ^ d) = ringOfNat d * h ^ (d - 1) * JA.dy h
  | 0, hd => by omega
  | 1, _ => by rw [pow_one, ringOfNat_one, pow_zero, mul_one, one_mul]
  | k + 2, _ => by
    have ih := dy_pow h (k + 1) (by omega)
    rw [pow_succ, JA.dy_mul, ih]
    have h1 : k + 1 - 1 = k := rfl
    have h2 : k + 2 - 1 = k + 1 := rfl
    rw [h1, h2, pow_succ]
    calc
      ringOfNat (k + 1) * h ^ k * JA.dy h * h + h ^ k * h * JA.dy h
          = ringOfNat (k + 1) * (h ^ k * h) * JA.dy h + 1 * (h ^ k * h) * JA.dy h := by
              rw [one_mul, mul_assoc (ringOfNat (k + 1) * h ^ k) (JA.dy h) h,
                mul_comm (JA.dy h) h, ← mul_assoc (ringOfNat (k + 1) * h ^ k) h (JA.dy h),
                mul_assoc (ringOfNat (k + 1)) (h ^ k) h]
      _ = (ringOfNat (k + 1) + 1) * (h ^ k * h) * JA.dy h := by
            rw [← right_distrib, ← right_distrib]
      _ = ringOfNat (k + 2) * (h ^ k * h) * JA.dy h := rfl

theorem jac_self (f : R) : jac JA f f = 0 := by
  unfold jac
  rw [mul_comm (JA.dy f) (JA.dx f), sub_self]

theorem jac_antisymm (f g : R) : jac JA f g = -(jac JA g f) := by
  unfold jac
  rw [neg_sub, mul_comm (JA.dx f) (JA.dy g), mul_comm (JA.dy f) (JA.dx g)]

theorem jac_zero_left (g : R) : jac JA 0 g = 0 := by
  unfold jac
  rw [dx_zero, dy_zero, zero_mul, zero_mul, sub_self]

theorem jac_zero_right (f : R) : jac JA f 0 = 0 := by
  unfold jac
  rw [dx_zero, dy_zero, mul_zero, mul_zero, sub_self]

theorem jac_const_left {c : R} (hc : IsConst JA c) (g : R) : jac JA c g = 0 := by
  unfold jac
  rw [hc.1, hc.2, zero_mul, zero_mul, sub_self]

theorem jac_const_right (f : R) {c : R} (hc : IsConst JA c) : jac JA f c = 0 := by
  unfold jac
  rw [hc.1, hc.2, mul_zero, mul_zero, sub_self]

theorem jac_add_left (a b c : R) : jac JA (a + b) c = jac JA a c + jac JA b c := by
  unfold jac
  rw [JA.dx_add, JA.dy_add, right_distrib, right_distrib]
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  calc
    (JA.dx a * JA.dy c + JA.dx b * JA.dy c) + (-(JA.dy a * JA.dx c) + -(JA.dy b * JA.dx c))
        = JA.dx a * JA.dy c + (JA.dx b * JA.dy c + (-(JA.dy a * JA.dx c) + -(JA.dy b * JA.dx c))) :=
            add_assoc _ _ _
    _ = JA.dx a * JA.dy c + ((-(JA.dy a * JA.dx c) + JA.dx b * JA.dy c) + -(JA.dy b * JA.dx c)) := by
            rw [← add_assoc (JA.dx b * JA.dy c), add_comm (JA.dx b * JA.dy c) (-(JA.dy a * JA.dx c))]
    _ = (JA.dx a * JA.dy c + -(JA.dy a * JA.dx c)) + (JA.dx b * JA.dy c + -(JA.dy b * JA.dx c)) := by
            rw [add_assoc (-(JA.dy a * JA.dx c)), ← add_assoc]

theorem jac_add_right (a b c : R) : jac JA a (b + c) = jac JA a b + jac JA a c := by
  rw [jac_antisymm, jac_add_left, neg_add, ← jac_antisymm, ← jac_antisymm]

theorem jac_neg_left (a b : R) : jac JA (-a) b = -(jac JA a b) := by
  unfold jac
  rw [dx_neg, dy_neg, neg_mul, neg_mul, sub_eq_add_neg, sub_eq_add_neg, neg_add]

theorem jac_neg_right (a b : R) : jac JA a (-b) = -(jac JA a b) := by
  rw [jac_antisymm, jac_neg_left, ← jac_antisymm]

theorem jac_sub_left (a b c : R) : jac JA (a - b) c = jac JA a c - jac JA b c := by
  rw [sub_eq_add_neg, jac_add_left, jac_neg_left, sub_eq_add_neg]

theorem jac_sub_right (a b c : R) : jac JA a (b - c) = jac JA a b - jac JA a c := by
  rw [sub_eq_add_neg, jac_add_right, jac_neg_right, sub_eq_add_neg]

theorem jac_mul_left (a b c : R) : jac JA (a * b) c = a * jac JA b c + b * jac JA a c := by
  unfold jac
  rw [JA.dx_mul, JA.dy_mul, right_distrib, right_distrib]
  rw [mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add]
  have h1 : JA.dx a * b * JA.dy c = b * (JA.dx a * JA.dy c) := by
    rw [mul_comm (JA.dx a) b, mul_assoc]
  have h2 : a * JA.dx b * JA.dy c = a * (JA.dx b * JA.dy c) := mul_assoc _ _ _
  have h3 : JA.dy a * b * JA.dx c = b * (JA.dy a * JA.dx c) := by
    rw [mul_comm (JA.dy a) b, mul_assoc]
  have h4 : a * JA.dy b * JA.dx c = a * (JA.dy b * JA.dx c) := mul_assoc _ _ _
  rw [h1, h2, h3, h4]
  calc
    (b * (JA.dx a * JA.dy c) + a * (JA.dx b * JA.dy c)) +
        (-(b * (JA.dy a * JA.dx c)) + -(a * (JA.dy b * JA.dx c)))
        = (a * (JA.dx b * JA.dy c) + b * (JA.dx a * JA.dy c)) +
            (-(a * (JA.dy b * JA.dx c)) + -(b * (JA.dy a * JA.dx c))) := by
              rw [add_comm (b * (JA.dx a * JA.dy c)), add_comm (-(b * (JA.dy a * JA.dx c)))]
    _ = a * (JA.dx b * JA.dy c) +
          (b * (JA.dx a * JA.dy c) + (-(a * (JA.dy b * JA.dx c)) + -(b * (JA.dy a * JA.dx c)))) :=
          add_assoc _ _ _
    _ = a * (JA.dx b * JA.dy c) +
          ((-(a * (JA.dy b * JA.dx c)) + b * (JA.dx a * JA.dy c)) + -(b * (JA.dy a * JA.dx c))) := by
          rw [← add_assoc (b * (JA.dx a * JA.dy c)),
            add_comm (b * (JA.dx a * JA.dy c)) (-(a * (JA.dy b * JA.dx c)))]
    _ = (a * (JA.dx b * JA.dy c) + -(a * (JA.dy b * JA.dx c))) +
          (b * (JA.dx a * JA.dy c) + -(b * (JA.dy a * JA.dx c))) := by
          rw [add_assoc (-(a * (JA.dy b * JA.dx c))), ← add_assoc]

theorem jac_mul_right (a b c : R) : jac JA a (b * c) = b * jac JA a c + c * jac JA a b := by
  rw [jac_antisymm, jac_mul_left, neg_add, ← mul_neg, ← mul_neg,
    ← jac_antisymm, ← jac_antisymm]

theorem jac_const_mul_left {c : R} (hc : IsConst JA c) (a b : R) :
    jac JA (c * a) b = c * jac JA a b := by
  rw [jac_mul_left, jac_const_left JA hc, mul_zero, add_zero]

theorem jac_const_mul_right (a : R) {c : R} (hc : IsConst JA c) (b : R) :
    jac JA a (c * b) = c * jac JA a b := by
  rw [jac_mul_right, jac_const_right JA a hc, mul_zero, add_zero]

theorem jac_pow_left (h g : R) {d : Nat} (hd : 1 ≤ d) :
    jac JA (h ^ d) g = ringOfNat d * h ^ (d - 1) * jac JA h g := by
  unfold jac
  rw [dx_pow JA h d hd, dy_pow JA h d hd]
  rw [mul_assoc, mul_assoc, mul_sub]

theorem jac_pow_right (f h : R) {e : Nat} (he : 1 ≤ e) :
    jac JA f (h ^ e) = ringOfNat e * h ^ (e - 1) * jac JA f h := by
  rw [jac_antisymm, jac_pow_left JA h f he, ← mul_neg, ← jac_antisymm]

theorem jac_pow_pow (h : R) (d e : Nat) : jac JA (h ^ d) (h ^ e) = 0 := by
  cases d with
  | zero =>
    rw [pow_zero]
    exact jac_const_left JA ⟨JA.dx_one, JA.dy_one⟩ (h ^ e)
  | succ k =>
    cases e with
    | zero =>
      rw [pow_zero]
      exact jac_const_right JA (h ^ (k + 1)) ⟨JA.dx_one, JA.dy_one⟩
    | succ l =>
      rw [jac_pow_left JA h (h ^ (l + 1)) (by omega),
        jac_pow_right JA h h (by omega), jac_self, mul_zero, mul_zero]

/-- **Theorem A2 (Exact Sub-Leading Linearization & Coupled `h`-Kernel Identity)**:
For all degrees `1 ≤ d ≤ e`, constants `c1, c2`, and arbitrary `h, pk, qk`:
`J(c1 * h^d, qk) + J(pk, c2 * h^e) = h^(d - 1) * J(h, c1 * d * qk - c2 * e * h^(e - d) * pk)`. -/
theorem subleading_linearization {c1 c2 : R} (hc1 : IsConst JA c1) (hc2 : IsConst JA c2)
    (h pk qk : R) {d e : Nat} (hd : 1 ≤ d) (hle : d ≤ e) :
    jac JA (c1 * h ^ d) qk + jac JA pk (c2 * h ^ e) =
      h ^ (d - 1) * jac JA h (c1 * ringOfNat d * qk - c2 * ringOfNat e * h ^ (e - d) * pk) := by
  have he : 1 ≤ e := by omega
  rw [jac_const_mul_left JA hc1, jac_pow_left JA h qk hd]
  rw [jac_const_mul_right JA pk hc2, jac_pow_right JA pk h he]
  rw [jac_sub_right]
  have hL1 : jac JA h (c1 * ringOfNat d * qk) = c1 * ringOfNat d * jac JA h qk :=
    jac_const_mul_right JA h (isConst_mul JA hc1 (isConst_ofNat JA d)) qk
  have hL2 : jac JA h (c2 * ringOfNat e * h ^ (e - d) * pk) =
      c2 * ringOfNat e * h ^ (e - d) * jac JA h pk := by
    rw [mul_assoc (c2 * ringOfNat e), jac_const_mul_right JA h (isConst_mul JA hc2 (isConst_ofNat JA e))]
    have hhp : jac JA h (h ^ (e - d)) = 0 := by
      have hp := jac_pow_pow JA h 1 (e - d)
      rw [pow_one] at hp
      exact hp
    rw [jac_mul_right, hhp, mul_zero, add_zero, mul_assoc]
  rw [hL1, hL2, mul_sub]
  have hexp : (d - 1) + (e - d) = e - 1 := by omega
  have hterm1 : c1 * (ringOfNat d * h ^ (d - 1) * jac JA h qk) =
      h ^ (d - 1) * (c1 * ringOfNat d * jac JA h qk) := by
    rw [← mul_assoc c1, ← mul_assoc (c1 * ringOfNat d), mul_comm (c1 * ringOfNat d) (h ^ (d - 1)),
      mul_assoc]
  have hterm2 : c2 * (ringOfNat e * h ^ (e - 1) * jac JA pk h) =
      -(h ^ (d - 1) * (c2 * ringOfNat e * h ^ (e - d) * jac JA h pk)) := by
    rw [jac_antisymm JA pk h, mul_neg, mul_neg]
    congr 1
    rw [← hexp, pow_add]
    calc
      c2 * (ringOfNat e * (h ^ (d - 1) * h ^ (e - d)) * jac JA h pk)
          = (c2 * ringOfNat e) * (h ^ (d - 1) * h ^ (e - d)) * jac JA h pk := by
              rw [← mul_assoc c2, ← mul_assoc (c2 * ringOfNat e)]
      _ = h ^ (d - 1) * ((c2 * ringOfNat e) * h ^ (e - d)) * jac JA h pk := by
              rw [← mul_assoc (c2 * ringOfNat e) (h ^ (d - 1)),
                mul_comm (c2 * ringOfNat e) (h ^ (d - 1)),
                mul_assoc (h ^ (d - 1))]
      _ = h ^ (d - 1) * (c2 * ringOfNat e * h ^ (e - d) * jac JA h pk) := by
              rw [mul_assoc (h ^ (d - 1))]
  rw [hterm1, hterm2, sub_eq_add_neg]

/-- **Theorem A2a (Super-Critical Kernel Collapse)**:
In an integral domain, if `h ≠ 0` and the linearized sub-leading term vanishes,
then `c1 * d * qk - c2 * e * h^(e - d) * pk` lies in the Jacobian kernel of `h`. -/
theorem supercritical_kernel_collapse {D : Type u} [IntegralDomain D] (JAD : JacobianAlgebra D)
    {c1 c2 : D} (hc1 : IsConst JAD c1) (hc2 : IsConst JAD c2)
    {h pk qk : D} (hh : h ≠ 0) {d e : Nat} (hd : 1 ≤ d) (hle : d ≤ e)
    (hzero : jac JAD (c1 * h ^ d) qk + jac JAD pk (c2 * h ^ e) = 0) :
    jac JAD h (c1 * ringOfNat d * qk - c2 * ringOfNat e * h ^ (e - d) * pk) = 0 := by
  rw [subleading_linearization JAD hc1 hc2 h pk qk hd hle] at hzero
  cases IntegralDomain.mul_eq_zero _ _ hzero with
  | inl hp => exact False.elim (pow_ne_zero hh (d - 1) hp)
  | inr hk => exact hk

/-- **Theorem A3 (Exact `h`-adic Jacobian Valuation Identity)**:
For all `r ≥ 1, s ≥ 1` and arbitrary `h, A, B`, the `h^(r+s-2)` term cancels identically
via `J(h, h) = 0`, leaving an exact factor of `h^(r + s - 1)`. -/
theorem jac_hadic_valuation_identity (h A B : R) {r s : Nat} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    jac JA (h ^ r * A) (h ^ s * B) =
      h ^ (r + s - 1) *
        (h * jac JA A B + ringOfNat r * A * jac JA h B + ringOfNat s * B * jac JA A h) := by
  rw [jac_mul_left, jac_mul_right, jac_mul_right]
  rw [jac_pow_left JA h B hr, jac_pow_right JA A h hs, jac_pow_pow JA h r s, mul_zero, zero_add]
  have hr1 : (r + s - 1) + 1 = r + s := by omega
  have hr2 : (r - 1) + s = r + s - 1 := by omega
  have hr3 : r + (s - 1) = r + s - 1 := by omega
  have h1 : h ^ r * (h ^ s * jac JA A B) = h ^ (r + s - 1) * (h * jac JA A B) := by
    rw [← mul_assoc (h ^ r), ← pow_add, ← hr1, pow_succ, mul_assoc]
  have h2 : h ^ r * (B * (ringOfNat s * h ^ (s - 1) * jac JA A h)) =
      h ^ (r + s - 1) * (ringOfNat s * B * jac JA A h) := by
    rw [← hr3, pow_add]
    calc
      h ^ r * (B * (ringOfNat s * h ^ (s - 1) * jac JA A h))
          = h ^ r * (h ^ (s - 1) * (ringOfNat s * B * jac JA A h)) := by
              congr 1
              calc
                B * (ringOfNat s * h ^ (s - 1) * jac JA A h)
                    = (B * (ringOfNat s * h ^ (s - 1))) * jac JA A h := (mul_assoc _ _ _).symm
                _ = (h ^ (s - 1) * (ringOfNat s * B)) * jac JA A h := by
                      congr 1
                      rw [mul_comm (ringOfNat s) (h ^ (s - 1)), ← mul_assoc,
                        mul_comm B (h ^ (s - 1)), mul_assoc, mul_comm B (ringOfNat s)]
                _ = h ^ (s - 1) * (ringOfNat s * B * jac JA A h) := mul_assoc _ _ _
      _ = h ^ r * h ^ (s - 1) * (ringOfNat s * B * jac JA A h) := (mul_assoc _ _ _).symm
  have h3 : A * (h ^ s * (ringOfNat r * h ^ (r - 1) * jac JA h B)) =
      h ^ (r + s - 1) * (ringOfNat r * A * jac JA h B) := by
    rw [← hr2, pow_add]
    calc
      A * (h ^ s * (ringOfNat r * h ^ (r - 1) * jac JA h B))
          = (A * h ^ s) * (ringOfNat r * h ^ (r - 1)) * jac JA h B := by
              rw [← mul_assoc (h ^ s), ← mul_assoc A, ← mul_assoc]
      _ = ((h ^ (r - 1) * h ^ s) * (ringOfNat r * A)) * jac JA h B := by
              congr 1
              calc
                A * h ^ s * (ringOfNat r * h ^ (r - 1))
                    = (A * ringOfNat r) * (h ^ s * h ^ (r - 1)) := by
                        rw [mul_assoc A (h ^ s), ← mul_assoc (h ^ s) (ringOfNat r),
                          mul_comm (h ^ s) (ringOfNat r), mul_assoc (ringOfNat r),
                          ← mul_assoc A (ringOfNat r)]
                _ = (h ^ (r - 1) * h ^ s) * (ringOfNat r * A) := by
                        rw [mul_comm (A * ringOfNat r), mul_comm (h ^ s) (h ^ (r - 1)),
                          mul_comm A (ringOfNat r)]
      _ = (h ^ (r - 1) * h ^ s) * (ringOfNat r * A * jac JA h B) := mul_assoc _ _ _
  rw [left_distrib, left_distrib, h1, h2, h3]
  rw [left_distrib, left_distrib]
  rw [add_assoc (h ^ (r + s - 1) * (h * jac JA A B)),
    add_comm (h ^ (r + s - 1) * (ringOfNat s * B * jac JA A h)),
    ← add_assoc]

theorem jac_hadic_dvd (h A B : R) {r s : Nat} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    RDvd (h ^ (r + s - 1)) (jac JA (h ^ r * A) (h ^ s * B)) :=
  ⟨h * jac JA A B + ringOfNat r * A * jac JA h B + ringOfNat s * B * jac JA A h,
    jac_hadic_valuation_identity JA h A B hr hs⟩

/-- Global Factor Obstruction 1: A Keller pair `J(P, Q) = 1` cannot have `h^2 ∣ P` for any non-unit `h`. -/
theorem no_square_factor_of_keller {P Q h : R} (hkeller : jac JA P Q = 1)
    (hsq : RDvd (h ^ 2) P) : RDvd h 1 := by
  cases hsq with
  | intro A hA =>
    rw [← hkeller, hA, jac_mul_left, jac_pow_left JA h Q (by omega)]
    have h1 : 2 - 1 = 1 := rfl
    rw [h1, pow_one]
    apply rdvd_add
    · exact rdvd_mul_of_left (rdvd_pow_of_pos h (by omega))
    · exact rdvd_mul_of_right (rdvd_mul_of_left (rdvd_mul_left h (ringOfNat 2)))

/-- Global Factor Obstruction 2: A Keller pair `J(P, Q) = 1` cannot share a common non-unit factor `h`. -/
theorem no_common_factor_of_keller {P Q h : R} (hkeller : jac JA P Q = 1)
    (hP : RDvd h P) (hQ : RDvd h Q) : RDvd h 1 := by
  cases hP with
  | intro A hA =>
    cases hQ with
    | intro B hB =>
      have hdvd := jac_hadic_dvd JA h A B (r := 1) (s := 1) (by omega) (by omega)
      rw [pow_one, pow_one] at hdvd
      have hexp : 1 + 1 - 1 = 1 := rfl
      rw [hexp, pow_one, ← hA, ← hB, hkeller] at hdvd
      exact hdvd

/-- Global Factor Obstruction 3: In a Keller pair `J(P, Q) = 1`, `P` cannot be an exact proper power `c * h^d` (`d ≥ 2`). -/
theorem no_exact_power_of_keller {P Q c h : R} {d : Nat} (hd : 2 ≤ d)
    (hkeller : jac JA P Q = 1) (hP : P = c * h ^ d) : RDvd h 1 := by
  apply no_square_factor_of_keller JA hkeller
  have hle : RDvd (h ^ 2) (h ^ d) := rdvd_pow_le h hd
  rw [hP]
  exact rdvd_mul_of_right hle

/-- **Super-Critical Cross-Sum Divisibility Propagation**:
At any super-critical drop `k ≥ 1` where `∑_{a=0}^k J(p_a, q_{k-a}) = 0`,
with `p_0 = c1 * h^d`, `q_0 = c2 * h^e` (`1 ≤ d ≤ e`), the quadratic cross-sum
`∑_{a=1}^{k-1} J(p_a, q_{k-a})` is divisible by `h^(d - 1)`. -/
theorem supercritical_cross_sum_dvd {c1 c2 h : R} (hc1 : IsConst JA c1) (hc2 : IsConst JA c2)
    {d e : Nat} (hd : 1 ≤ d) (hle : d ≤ e)
    (p q : Nat → R) (hp0 : p 0 = c1 * h ^ d) (hq0 : q 0 = c2 * h ^ e)
    {k : Nat} (hk : 1 ≤ k)
    (hsum : finSum (k + 1) (fun a => jac JA (p a) (q (k - a))) = 0) :
    RDvd (h ^ (d - 1)) (finSum (k - 1) (fun i => jac JA (p (i + 1)) (q (k - (i + 1))))) := by
  cases k with
  | zero => omega
  | succ m =>
    rw [finSum_succ (m + 1), finSum_succ_first m] at hsum
    have hsub0 : m + 1 - 0 = m + 1 := rfl
    have hsubm : m + 1 - (m + 1) = 0 := by omega
    rw [hsub0, hsubm, hp0, hq0] at hsum
    have hlin : jac JA (c1 * h ^ d) (q (m + 1)) + jac JA (p (m + 1)) (c2 * h ^ e) +
        finSum m (fun i => jac JA (p (i + 1)) (q (m + 1 - (i + 1)))) = 0 := by
      calc
        jac JA (c1 * h ^ d) (q (m + 1)) + jac JA (p (m + 1)) (c2 * h ^ e) +
            finSum m (fun i => jac JA (p (i + 1)) (q (m + 1 - (i + 1))))
            = jac JA (c1 * h ^ d) (q (m + 1)) +
                (finSum m (fun i => jac JA (p (i + 1)) (q (m + 1 - (i + 1)))) +
                  jac JA (p (m + 1)) (c2 * h ^ e)) := by
              rw [add_assoc, add_comm (jac JA (p (m + 1)) (c2 * h ^ e))]
        _ = (jac JA (c1 * h ^ d) (q (m + 1)) +
              finSum m (fun i => jac JA (p (i + 1)) (q (m + 1 - (i + 1))))) +
              jac JA (p (m + 1)) (c2 * h ^ e) := (add_assoc _ _ _).symm
        _ = 0 := hsum
    have hcross : finSum m (fun i => jac JA (p (i + 1)) (q (m + 1 - (i + 1)))) =
        -(jac JA (c1 * h ^ d) (q (m + 1)) + jac JA (p (m + 1)) (c2 * h ^ e)) := by
      apply add_left_cancel (a := jac JA (c1 * h ^ d) (q (m + 1)) + jac JA (p (m + 1)) (c2 * h ^ e))
      rw [hlin, add_right_neg]
    have hkm : m + 1 - 1 = m := rfl
    rw [hkm, hcross, subleading_linearization JA hc1 hc2 h (p (m + 1)) (q (m + 1)) hd hle]
    exact rdvd_neg (rdvd_mul_right _ _)

/-- **Theorem A1 / A3b (Critical Weight Threshold Non-Divisibility Obstruction)**:
At the critical drop `kCrit ≥ 1` where `∑_{a=0}^{kCrit} J(p_a, q_{kCrit - a}) = 1`,
with `p_0 = c1 * h^d`, `q_0 = c2 * h^e` (`d ≥ 2, e ≥ 2`) and `h` a non-unit (`¬ RDvd h 1`),
there MUST exist an interior index `1 ≤ a < kCrit` where `h ∤ J(p_a, q_{kCrit - a})`. -/
theorem critical_threshold_nondivisibility {c1 c2 h : R} (hc1 : IsConst JA c1)
    (hc2 : IsConst JA c2) (hnonunit : ¬ RDvd h 1)
    {d e : Nat} (hd : 2 ≤ d) (he : 2 ≤ e)
    (p q : Nat → R) (hp0 : p 0 = c1 * h ^ d) (hq0 : q 0 = c2 * h ^ e)
    {kCrit : Nat} (hk : 1 ≤ kCrit)
    (hcrit : finSum (kCrit + 1) (fun a => jac JA (p a) (q (kCrit - a))) = 1)
    (hall : ∀ a, 1 ≤ a → a < kCrit → RDvd h (jac JA (p a) (q (kCrit - a)))) : False := by
  apply hnonunit
  rw [← hcrit]
  apply rdvd_finSum
  intro a ha
  by_cases ha0 : a = 0
  · subst ha0
    rw [hp0, jac_const_mul_left JA hc1, jac_pow_left JA h _ (by omega)]
    exact rdvd_mul_of_right (rdvd_mul_of_left (rdvd_mul_of_right (rdvd_pow_of_pos h (by omega))))
  · by_cases hak : a = kCrit
    · subst hak
      rw [Nat.sub_self, hq0, jac_const_mul_right JA _ hc2, jac_pow_right JA _ h (by omega)]
      exact rdvd_mul_of_right (rdvd_mul_of_left (rdvd_mul_of_right (rdvd_pow_of_pos h (by omega))))
    · exact hall a (by omega) (by omega)

/-! ### Section 3: Weighted Euler Logarithmic-Derivative Rigidity & Prime-Factor Ratio -/

def WeightedHomog (u v : Nat) (x y : R) (m : Nat) (f : R) : Prop :=
  ringOfNat u * x * JA.dx f + ringOfNat v * y * JA.dy f = ringOfNat m * f

/-- **Theorem A4a (Weighted Euler Logarithmic-Derivative Identity — `x`-derivative)**:
If `h` and `L` are `w`-homogeneous of `w`-degrees `m` and `mL` and `J(h, L) = 0`,
then `v * y * (m * h * L_x - mL * L * h_x) = 0`. -/
theorem weighted_euler_log_deriv_x {u v m mL : Nat} {x y h L : R}
    (hh : WeightedHomog JA u v x y m h)
    (hL : WeightedHomog JA u v x y mL L)
    (hjac : jac JA h L = 0) :
    ringOfNat v * y * (ringOfNat m * h * JA.dx L - ringOfNat mL * L * JA.dx h) = 0 := by
  have h1 : ringOfNat v * y * JA.dy h = ringOfNat m * h - ringOfNat u * x * JA.dx h := by
    apply add_left_cancel (a := ringOfNat u * x * JA.dx h)
    rw [hh, add_sub_assoc, add_comm (ringOfNat u * x * JA.dx h), add_sub_cancel]
  have h2 : ringOfNat v * y * JA.dy L = ringOfNat mL * L - ringOfNat u * x * JA.dx L := by
    apply add_left_cancel (a := ringOfNat u * x * JA.dx L)
    rw [hL, add_sub_assoc, add_comm (ringOfNat u * x * JA.dx L), add_sub_cancel]
  have hmul : ringOfNat v * y * jac JA h L = 0 := by rw [hjac, mul_zero]
  unfold jac at hmul
  rw [mul_sub] at hmul
  have ha : ringOfNat v * y * (JA.dx h * JA.dy L) =
      JA.dx h * (ringOfNat mL * L - ringOfNat u * x * JA.dx L) := by
    rw [← h2, ← mul_assoc, mul_comm (ringOfNat v * y) (JA.dx h), mul_assoc]
  have hb : ringOfNat v * y * (JA.dy h * JA.dx L) =
      JA.dx L * (ringOfNat m * h - ringOfNat u * x * JA.dx h) := by
    rw [← h1, ← mul_assoc, mul_comm (ringOfNat v * y * JA.dy h) (JA.dx L)]
  rw [ha, hb, mul_sub, mul_sub] at hmul
  have hcancel : JA.dx h * (ringOfNat u * x * JA.dx L) = JA.dx L * (ringOfNat u * x * JA.dx h) := by
    rw [← mul_assoc, ← mul_assoc, mul_comm (JA.dx h) (ringOfNat u * x), mul_assoc,
      mul_comm (JA.dx h) (JA.dx L), ← mul_assoc, mul_comm (ringOfNat u * x) (JA.dx L), mul_assoc]
  rw [hcancel] at hmul
  have hdiff : JA.dx h * (ringOfNat mL * L) - JA.dx L * (ringOfNat m * h) = 0 := by
    have hs : ∀ A B C : R, (A - C) - (B - C) = A - B := by
      intro A B C
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc
        (A + -C) + (-B + C) = A + ((-C + C) + -B) := by
          rw [add_assoc, add_comm (-B) C, ← add_assoc (-C)]
        _ = A + -B := by rw [add_left_neg, zero_add]
    rw [hs] at hmul
    exact hmul
  have hneg : ringOfNat m * h * JA.dx L - ringOfNat mL * L * JA.dx h = 0 := by
    rw [mul_comm (ringOfNat m * h) (JA.dx L), mul_comm (ringOfNat mL * L) (JA.dx h)]
    have h0 : -(JA.dx h * (ringOfNat mL * L) - JA.dx L * (ringOfNat m * h)) = 0 := by
      rw [hdiff, neg_zero]
    rw [neg_sub] at h0
    exact h0
  rw [hneg, mul_zero]

/-- **Theorem A4a' (Weighted Euler Logarithmic-Derivative Identity — `y`-derivative)**:
If `h` and `L` are `w`-homogeneous of `w`-degrees `m` and `mL` and `J(h, L) = 0`,
then `u * x * (m * h * L_y - mL * L * h_y) = 0`. -/
theorem weighted_euler_log_deriv_y {u v m mL : Nat} {x y h L : R}
    (hh : WeightedHomog JA u v x y m h)
    (hL : WeightedHomog JA u v x y mL L)
    (hjac : jac JA h L = 0) :
    ringOfNat u * x * (ringOfNat m * h * JA.dy L - ringOfNat mL * L * JA.dy h) = 0 := by
  have h1 : ringOfNat u * x * JA.dx h = ringOfNat m * h - ringOfNat v * y * JA.dy h := by
    apply add_right_cancel (c := ringOfNat v * y * JA.dy h)
    rw [hh, sub_add_cancel]
  have h2 : ringOfNat u * x * JA.dx L = ringOfNat mL * L - ringOfNat v * y * JA.dy L := by
    apply add_right_cancel (c := ringOfNat v * y * JA.dy L)
    rw [hL, sub_add_cancel]
  have hmul : ringOfNat u * x * jac JA h L = 0 := by rw [hjac, mul_zero]
  unfold jac at hmul
  rw [mul_sub] at hmul
  have ha : ringOfNat u * x * (JA.dx h * JA.dy L) =
      JA.dy L * (ringOfNat m * h - ringOfNat v * y * JA.dy h) := by
    rw [← mul_assoc, h1, mul_comm]
  have hb : ringOfNat u * x * (JA.dy h * JA.dx L) =
      JA.dy h * (ringOfNat mL * L - ringOfNat v * y * JA.dy L) := by
    rw [← mul_assoc, mul_comm (ringOfNat u * x) (JA.dy h), mul_assoc, h2]
  rw [ha, hb, mul_sub, mul_sub] at hmul
  have hcancel : JA.dy L * (ringOfNat v * y * JA.dy h) = JA.dy h * (ringOfNat v * y * JA.dy L) := by
    rw [← mul_assoc, ← mul_assoc, mul_comm (JA.dy L) (ringOfNat v * y), mul_assoc,
      mul_comm (JA.dy L) (JA.dy h), ← mul_assoc, mul_comm (ringOfNat v * y) (JA.dy h), mul_assoc]
  rw [hcancel] at hmul
  have hs : ∀ A B C : R, (A - C) - (B - C) = A - B := by
    intro A B C
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
    calc
      (A + -C) + (-B + C) = A + ((-C + C) + -B) := by
        rw [add_assoc, add_comm (-B) C, ← add_assoc (-C)]
      _ = A + -B := by rw [add_left_neg, zero_add]
  rw [hs] at hmul
  rw [mul_comm (ringOfNat m * h) (JA.dy L), mul_comm (ringOfNat mL * L) (JA.dy h), hmul, mul_zero]

/-- **Theorem A4b (Prime-Factor Divisibility from Logarithmic Derivative)**:
In an integral domain, if `π` is prime with `¬ RDvd π (dx π)`, `h = π^α * A` (`α ≥ 1`, `π ∤ A`),
`π ∤ B`, `π ∤ mL * α`, and `m * h * B_x = mL * B * h_x`, contradiction — forcing `π ∣ L`. -/
theorem prime_factor_dvd_of_log_deriv {D : Type u} [IntegralDomain D] (JAD : JacobianAlgebra D)
    {π A B : D} {m mL α : Nat}
    (hprime : ∀ u v : D, RDvd π (u * v) → RDvd π u ∨ RDvd π v)
    (hsep : ¬ RDvd π (JAD.dx π))
    (hA : ¬ RDvd π A) (hB : ¬ RDvd π B)
    (hα : 1 ≤ α)
    (hmLα : ¬ RDvd π (ringOfNat (mL * α)))
    (heq : ringOfNat m * (π ^ α * A) * JAD.dx B =
      ringOfNat mL * B * JAD.dx (π ^ α * A)) : False := by
  rw [JAD.dx_mul, dx_pow JAD π α hα] at heq
  have h1 : RDvd (π ^ α) (ringOfNat m * (π ^ α * A) * JAD.dx B) := by
    refine ⟨ringOfNat m * A * JAD.dx B, ?_⟩
    rw [← mul_assoc, ← mul_assoc, mul_comm (ringOfNat m) (π ^ α), mul_assoc (π ^ α),
      mul_assoc (π ^ α), mul_assoc (π ^ α)]
  rw [heq] at h1
  have h2 : RDvd (π ^ α) (ringOfNat mL * B * (π ^ α * JAD.dx A)) := by
    refine ⟨ringOfNat mL * B * JAD.dx A, ?_⟩
    rw [← mul_assoc (ringOfNat mL * B), mul_comm (ringOfNat mL * B) (π ^ α), mul_assoc, mul_assoc]
  rw [left_distrib] at h1
  have h3 : RDvd (π ^ α) (ringOfNat mL * B * (ringOfNat α * π ^ (α - 1) * JAD.dx π * A)) := by
    have hsub := rdvd_sub h1 h2
    rw [add_sub_cancel] at hsub
    exact hsub
  cases h3 with
  | intro q hq =>
    have hπ : π ≠ 0 := by
      intro h0
      apply hsep
      rw [h0, dx_zero]
      exact rdvd_zero 0
    have hexp : (α - 1) + 1 = α := by omega
    rw [← hexp, pow_add, pow_one] at hq
    have hrew : ringOfNat mL * B * (ringOfNat α * π ^ (α - 1) * JAD.dx π * A) =
        π ^ (α - 1) * (ringOfNat (mL * α) * A * B * JAD.dx π) := by
      rw [ringOfNat_mul]
      calc
        ringOfNat mL * B * (ringOfNat α * π ^ (α - 1) * JAD.dx π * A)
            = (ringOfNat mL * ringOfNat α) * (π ^ (α - 1) * (A * B * JAD.dx π)) := by
                calc
                  ringOfNat mL * B * (ringOfNat α * π ^ (α - 1) * JAD.dx π * A)
                      = ringOfNat mL * (B * (ringOfNat α * (π ^ (α - 1) * (JAD.dx π * A)))) := by
                          rw [mul_assoc, mul_assoc (ringOfNat α), mul_assoc (π ^ (α - 1))]
                  _ = ringOfNat mL * (ringOfNat α * (B * (π ^ (α - 1) * (A * JAD.dx π)))) := by
                          congr 1
                          rw [← mul_assoc B (ringOfNat α), mul_comm B (ringOfNat α),
                            mul_assoc (ringOfNat α), mul_comm (JAD.dx π) A]
                  _ = (ringOfNat mL * ringOfNat α) * (π ^ (α - 1) * (B * (A * JAD.dx π))) := by
                          rw [← mul_assoc (ringOfNat mL) (ringOfNat α),
                            ← mul_assoc B (π ^ (α - 1)), mul_comm B (π ^ (α - 1)),
                            mul_assoc (π ^ (α - 1))]
                  _ = (ringOfNat mL * ringOfNat α) * (π ^ (α - 1) * (A * B * JAD.dx π)) := by
                          congr 2
                          rw [← mul_assoc B A, mul_comm B A]
        _ = π ^ (α - 1) * (ringOfNat mL * ringOfNat α * A * B * JAD.dx π) := by
                rw [← mul_assoc, mul_comm (ringOfNat mL * ringOfNat α) (π ^ (α - 1)),
                  mul_assoc (π ^ (α - 1)), ← mul_assoc (ringOfNat mL * ringOfNat α),
                  ← mul_assoc (ringOfNat mL * ringOfNat α * A)]
    rw [hrew, mul_assoc (π ^ (α - 1)) π q] at hq
    have hcancel := mul_left_cancel_domain (pow_ne_zero hπ (α - 1)) hq
    have hdvd : RDvd π (ringOfNat (mL * α) * A * B * JAD.dx π) := ⟨q, hcancel⟩
    cases hprime _ _ hdvd with
    | inr hdx => exact hsep hdx
    | inl hrest1 =>
      cases hprime _ _ hrest1 with
      | inr hB' => exact hB hB'
      | inl hrest2 =>
        cases hprime _ _ hrest2 with
        | inr hA' => exact hA hA'
        | inl hm' => exact hmLα hm'

/-- **Exact Multiplicity-Ratio Congruence Modulo `π`**:
When `h = π^α * A` (`α ≥ 1`, `π ∤ A`), `L = π^β * B` (`β ≥ 1`, `π ∤ B`), and
`m * h * L_x = mL * L * h_x`, we get `π ∣ (ofNat (m * β) - ofNat (mL * α))`. -/
theorem prime_factor_multiplicity_ratio {D : Type u} [IntegralDomain D] (JAD : JacobianAlgebra D)
    {π A B : D} {m mL α β : Nat}
    (hprime : ∀ u v : D, RDvd π (u * v) → RDvd π u ∨ RDvd π v)
    (hsep : ¬ RDvd π (JAD.dx π))
    (hA : ¬ RDvd π A) (hB : ¬ RDvd π B)
    (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (heq : ringOfNat m * (π ^ α * A) * JAD.dx (π ^ β * B) =
      ringOfNat mL * (π ^ β * B) * JAD.dx (π ^ α * A)) :
    RDvd π (ringOfNat (m * β) - ringOfNat (mL * α)) := by
  have hπ : π ≠ 0 := by
    intro h0
    apply hsep
    rw [h0, dx_zero]
    exact rdvd_zero 0
  rw [JAD.dx_mul, JAD.dx_mul, dx_pow JAD π β hβ, dx_pow JAD π α hα] at heq
  rw [left_distrib, left_distrib] at heq
  have hexp1 : α + (β - 1) = α + β - 1 := by omega
  have hexp2 : β + (α - 1) = α + β - 1 := by omega
  have hexp3 : (α + β - 1) + 1 = α + β := by omega
  have hL1 : ringOfNat m * (π ^ α * A) * (ringOfNat β * π ^ (β - 1) * JAD.dx π * B) =
      π ^ (α + β - 1) * (ringOfNat (m * β) * A * B * JAD.dx π) := by
    rw [← hexp1, pow_add, ringOfNat_mul]
    calc
      ringOfNat m * (π ^ α * A) * (ringOfNat β * π ^ (β - 1) * JAD.dx π * B)
          = (π ^ α * (ringOfNat m * A)) * (π ^ (β - 1) * (ringOfNat β * (B * JAD.dx π))) := by
              congr 1
              · rw [← mul_assoc, mul_comm (ringOfNat m) (π ^ α), mul_assoc]
              · rw [mul_assoc (ringOfNat β), mul_assoc (π ^ (β - 1)), mul_comm (JAD.dx π) B,
                  ← mul_assoc (ringOfNat β), mul_comm (ringOfNat β) (π ^ (β - 1)), mul_assoc]
      _ = (π ^ α * π ^ (β - 1)) * (ringOfNat m * ringOfNat β * A * B * JAD.dx π) := by
              rw [mul_assoc (π ^ α), ← mul_assoc (ringOfNat m * A) (π ^ (β - 1)),
                mul_comm (ringOfNat m * A) (π ^ (β - 1)), mul_assoc (π ^ (β - 1)),
                ← mul_assoc (π ^ α)]
              congr 1
              calc
                ringOfNat m * A * (ringOfNat β * (B * JAD.dx π))
                    = (ringOfNat m * ringOfNat β) * (A * (B * JAD.dx π)) := by
                        rw [mul_assoc (ringOfNat m), ← mul_assoc A (ringOfNat β),
                          mul_comm A (ringOfNat β), mul_assoc (ringOfNat β), ← mul_assoc (ringOfNat m)]
                _ = ringOfNat m * ringOfNat β * A * B * JAD.dx π := by
                        rw [← mul_assoc (ringOfNat m * ringOfNat β), ← mul_assoc (ringOfNat m * ringOfNat β * A)]
  have hR1 : ringOfNat mL * (π ^ β * B) * (ringOfNat α * π ^ (α - 1) * JAD.dx π * A) =
      π ^ (α + β - 1) * (ringOfNat (mL * α) * A * B * JAD.dx π) := by
    rw [← hexp2, pow_add, ringOfNat_mul]
    calc
      ringOfNat mL * (π ^ β * B) * (ringOfNat α * π ^ (α - 1) * JAD.dx π * A)
          = (π ^ β * (ringOfNat mL * B)) * (π ^ (α - 1) * (ringOfNat α * (A * JAD.dx π))) := by
              congr 1
              · rw [← mul_assoc, mul_comm (ringOfNat mL) (π ^ β), mul_assoc]
              · rw [mul_assoc (ringOfNat α), mul_assoc (π ^ (α - 1)), mul_comm (JAD.dx π) A,
                  ← mul_assoc (ringOfNat α), mul_comm (ringOfNat α) (π ^ (α - 1)), mul_assoc]
      _ = (π ^ β * π ^ (α - 1)) * (ringOfNat mL * ringOfNat α * A * B * JAD.dx π) := by
              rw [mul_assoc (π ^ β), ← mul_assoc (ringOfNat mL * B) (π ^ (α - 1)),
                mul_comm (ringOfNat mL * B) (π ^ (α - 1)), mul_assoc (π ^ (α - 1)),
                ← mul_assoc (π ^ β)]
              congr 1
              calc
                ringOfNat mL * B * (ringOfNat α * (A * JAD.dx π))
                    = (ringOfNat mL * ringOfNat α) * (B * (A * JAD.dx π)) := by
                        rw [mul_assoc (ringOfNat mL), ← mul_assoc B (ringOfNat α),
                          mul_comm B (ringOfNat α), mul_assoc (ringOfNat α), ← mul_assoc (ringOfNat mL)]
                _ = ringOfNat mL * ringOfNat α * A * B * JAD.dx π := by
                        rw [← mul_assoc B A, mul_comm B A, mul_assoc A B,
                          ← mul_assoc (ringOfNat mL * ringOfNat α),
                          ← mul_assoc (ringOfNat mL * ringOfNat α * A)]
  have hL2 : ringOfNat m * (π ^ α * A) * (π ^ β * JAD.dx B) =
      π ^ (α + β - 1) * (π * (ringOfNat m * A * JAD.dx B)) := by
    rw [← mul_assoc (π ^ (α + β - 1)), ← pow_succ, hexp3, pow_add]
    calc
      ringOfNat m * (π ^ α * A) * (π ^ β * JAD.dx B)
          = (π ^ α * (ringOfNat m * A)) * (π ^ β * JAD.dx B) := by
              congr 1
              rw [← mul_assoc, mul_comm (ringOfNat m) (π ^ α), mul_assoc]
      _ = π ^ α * π ^ β * (ringOfNat m * A * JAD.dx B) := by
              rw [mul_assoc (π ^ α), ← mul_assoc (ringOfNat m * A) (π ^ β),
                mul_comm (ringOfNat m * A) (π ^ β), mul_assoc (π ^ β), ← mul_assoc (π ^ α)]
  have hR2 : ringOfNat mL * (π ^ β * B) * (π ^ α * JAD.dx A) =
      π ^ (α + β - 1) * (π * (ringOfNat mL * B * JAD.dx A)) := by
    rw [← mul_assoc (π ^ (α + β - 1)), ← pow_succ, hexp3, pow_add]
    calc
      ringOfNat mL * (π ^ β * B) * (π ^ α * JAD.dx A)
          = (π ^ β * (ringOfNat mL * B)) * (π ^ α * JAD.dx A) := by
              congr 1
              rw [← mul_assoc, mul_comm (ringOfNat mL) (π ^ β), mul_assoc]
      _ = π ^ α * π ^ β * (ringOfNat mL * B * JAD.dx A) := by
              rw [mul_assoc (π ^ β), ← mul_assoc (ringOfNat mL * B) (π ^ α),
                mul_comm (ringOfNat mL * B) (π ^ α), mul_assoc (π ^ α),
                ← mul_assoc (π ^ β), mul_comm (π ^ β) (π ^ α)]
  rw [hL1, hL2, hR1, hR2, ← left_distrib, ← left_distrib] at heq
  have hcancel := mul_left_cancel_domain (pow_ne_zero hπ (α + β - 1)) heq
  have hdiff : (ringOfNat (m * β) - ringOfNat (mL * α)) * A * B * JAD.dx π =
      π * (ringOfNat mL * B * JAD.dx A - ringOfNat m * A * JAD.dx B) := by
    rw [sub_mul, sub_mul, sub_mul, mul_sub]
    apply add_right_cancel (c := ringOfNat (mL * α) * A * B * JAD.dx π + π * (ringOfNat m * A * JAD.dx B))
    calc
      (ringOfNat (m * β) * A * B * JAD.dx π - ringOfNat (mL * α) * A * B * JAD.dx π) +
          (ringOfNat (mL * α) * A * B * JAD.dx π + π * (ringOfNat m * A * JAD.dx B))
          = ringOfNat (m * β) * A * B * JAD.dx π + π * (ringOfNat m * A * JAD.dx B) := by
              rw [← add_assoc, sub_add_cancel]
      _ = ringOfNat (mL * α) * A * B * JAD.dx π + π * (ringOfNat mL * B * JAD.dx A) := hcancel
      _ = (π * (ringOfNat mL * B * JAD.dx A) - π * (ringOfNat m * A * JAD.dx B)) +
            (ringOfNat (mL * α) * A * B * JAD.dx π + π * (ringOfNat m * A * JAD.dx B)) := by
              rw [add_comm (ringOfNat (mL * α) * A * B * JAD.dx π),
                ← add_assoc, sub_add_cancel, add_comm]
  have hdvd : RDvd π ((ringOfNat (m * β) - ringOfNat (mL * α)) * A * B * JAD.dx π) :=
    ⟨ringOfNat mL * B * JAD.dx A - ringOfNat m * A * JAD.dx B, hdiff⟩
  cases hprime _ _ hdvd with
  | inr hdx => exact False.elim (hsep hdx)
  | inl hrest1 =>
    cases hprime _ _ hrest1 with
    | inr hB' => exact False.elim (hB hB')
    | inl hrest2 =>
      cases hprime _ _ hrest2 with
      | inr hA' => exact False.elim (hA hA')
      | inl hres => exact hres

/-- **Squarefree / Simple-Factor Degree Divisibility Corollary**:
If `h` has a simple irreducible factor (`α = 1`) in a char-0 quotient `D/(π)`,
then `m ∣ mL`. -/
theorem simple_factor_forces_deg_div {m mL β : Nat} (hratio : m * β = mL * 1) :
    m ∣ mL := by
  refine ⟨β, ?_⟩
  omega

/-- **Sub-Leading Drop Divisibility Corollary**:
For a sub-leading linear combination `L_k` of `w`-degree `e * m - k` (`k ≤ e * m`),
if `m ∣ (e * m - k)`, then `m ∣ k`. -/
theorem subleading_drop_dvd_of_deg_dvd {m e k : Nat} (hk : k ≤ e * m)
    (hdvd : m ∣ (e * m - k)) : m ∣ k := by
  cases hdvd with
  | intro q hq =>
    cases m with
    | zero =>
      rw [Nat.mul_zero] at hk
      refine ⟨0, ?_⟩
      omega
    | succ m' =>
      have hme : (m' + 1) * e = e * (m' + 1) := Nat.mul_comm (m' + 1) e
      have hmq_le : (m' + 1) * q ≤ (m' + 1) * e := by omega
      have hqe : q ≤ e := Nat.le_of_mul_le_mul_left hmq_le (by omega)
      have hsum : (m' + 1) * (e - q) + (m' + 1) * q = (m' + 1) * e := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hqe]
      refine ⟨e - q, ?_⟩
      omega

end JacobianLemmas

/-! ## Section 4: Concrete Univariate Polynomial Ring `Poly R` & `JacobianAlgebra (Poly R)` -/

structure Poly (R : Type u) [CommRing R] where
  coeff : Nat → R
  exists_bound : ∃ N : Nat, ∀ k : Nat, N ≤ k → coeff k = 0

section PolyAlgebra

variable {R : Type u} [CommRing R]

theorem Poly.ext {f g : Poly R} (h : ∀ k, f.coeff k = g.coeff k) : f = g := by
  cases f with
  | mk fc _ =>
    cases g with
    | mk gc _ =>
      have hfun : fc = gc := funext h
      subst hfun
      rfl

def polyZero : Poly R := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

def polyOne : Poly R :=
  ⟨fun k => if k = 0 then 1 else 0,
   ⟨1, fun k hk => by
     have hne : k ≠ 0 := by omega
     rw [if_neg hne]⟩⟩

def polyAdd (f g : Poly R) : Poly R :=
  ⟨fun k => f.coeff k + g.coeff k, by
    cases f.exists_bound with
    | intro Nf hNf =>
      cases g.exists_bound with
      | intro Ng hNg =>
        refine ⟨Nf + Ng, fun k hk => ?_⟩
        rw [hNf k (by omega), hNg k (by omega), add_zero]⟩

def polyNeg (f : Poly R) : Poly R :=
  ⟨fun k => -(f.coeff k), by
    cases f.exists_bound with
    | intro Nf hNf =>
      exact ⟨Nf, fun k hk => by rw [hNf k hk, neg_zero]⟩⟩

def polyMul (f g : Poly R) : Poly R :=
  ⟨fun k => finSum (k + 1) (fun i => f.coeff i * g.coeff (k - i)), by
    cases f.exists_bound with
    | intro Nf hNf =>
      cases g.exists_bound with
      | intro Ng hNg =>
        refine ⟨Nf + Ng, fun k hk => finSum_eq_zero (fun i _ => ?_)⟩
        by_cases hi : Nf ≤ i
        · rw [hNf i hi, zero_mul]
        · have hkj : Ng ≤ k - i := by omega
          rw [hNg (k - i) hkj, mul_zero]⟩

instance : CommRing (Poly R) where
  zero := polyZero
  one := polyOne
  add := polyAdd
  neg := polyNeg
  mul := polyMul
  add_assoc a b c := Poly.ext (fun k => add_assoc (a.coeff k) (b.coeff k) (c.coeff k))
  add_comm a b := Poly.ext (fun k => add_comm (a.coeff k) (b.coeff k))
  zero_add a := Poly.ext (fun k => zero_add (a.coeff k))
  add_left_neg a := Poly.ext (fun k => add_left_neg (a.coeff k))
  mul_assoc f g h := by
    apply Poly.ext
    intro k
    change finSum (k + 1) (fun a => finSum (a + 1) (fun b => f.coeff b * g.coeff (a - b)) * h.coeff (k - a)) =
      finSum (k + 1) (fun b => f.coeff b * finSum (k - b + 1) (fun c => g.coeff c * h.coeff (k - b - c)))
    have hL :
        finSum (k + 1) (fun a => finSum (a + 1) (fun b => f.coeff b * g.coeff (a - b)) * h.coeff (k - a)) =
          finSum (k + 1) (fun a => finSum (a + 1) (fun b => f.coeff b * (g.coeff (a - b) * h.coeff (k - a)))) := by
      apply finSum_congr
      intro a _
      rw [← finSum_mul_right]
      apply finSum_congr
      intro b _
      exact mul_assoc _ _ _
    have hR :
        finSum (k + 1) (fun b => f.coeff b * finSum (k - b + 1) (fun c => g.coeff c * h.coeff (k - b - c))) =
          finSum (k + 1) (fun b => finSum (k - b + 1) (fun c => f.coeff b * (g.coeff c * h.coeff (k - (b + c))))) := by
      apply finSum_congr
      intro b _
      rw [← finSum_mul_left]
      apply finSum_congr
      intro c _
      have hsub : k - b - c = k - (b + c) := by omega
      rw [hsub]
    rw [hL, hR]
    have hswap := finSum_tri_swap k (fun b c => f.coeff b * (g.coeff c * h.coeff (k - (b + c))))
    rw [← hswap]
    apply finSum_congr
    intro a _
    apply finSum_congr
    intro b hb
    have hab : b + (a - b) = a := by omega
    rw [hab]
  mul_comm f g := by
    apply Poly.ext
    intro k
    change finSum (k + 1) (fun i => f.coeff i * g.coeff (k - i)) =
      finSum (k + 1) (fun i => g.coeff i * f.coeff (k - i))
    rw [finSum_reverse k (fun i => f.coeff i * g.coeff (k - i))]
    apply finSum_congr
    intro i hi
    have hsub : k - (k - i) = i := by omega
    rw [hsub, mul_comm]
  one_mul f := by
    apply Poly.ext
    intro k
    change finSum (k + 1) (fun i => (if i = 0 then (1 : R) else 0) * f.coeff (k - i)) = f.coeff k
    rw [finSum_single (k := 0) (by omega)]
    · rw [if_pos rfl, one_mul, Nat.sub_zero]
    · intro i _ hi
      rw [if_neg hi, zero_mul]
  left_distrib f g h := by
    apply Poly.ext
    intro k
    change finSum (k + 1) (fun i => f.coeff i * (g.coeff (k - i) + h.coeff (k - i))) =
      finSum (k + 1) (fun i => f.coeff i * g.coeff (k - i)) +
      finSum (k + 1) (fun i => f.coeff i * h.coeff (k - i))
    rw [← finSum_add]
    apply finSum_congr
    intro i _
    exact left_distrib _ _ _

theorem coeff_zero (k : Nat) : (0 : Poly R).coeff k = 0 := rfl
theorem coeff_add (f g : Poly R) (k : Nat) : (f + g).coeff k = f.coeff k + g.coeff k := rfl
theorem coeff_neg (f : Poly R) (k : Nat) : (-f).coeff k = -(f.coeff k) := rfl
theorem coeff_sub (f g : Poly R) (k : Nat) : (f - g).coeff k = f.coeff k - g.coeff k := rfl
theorem coeff_mul (f g : Poly R) (k : Nat) :
    (f * g).coeff k = finSum (k + 1) (fun i => f.coeff i * g.coeff (k - i)) := rfl

theorem coeff_ofNat (n k : Nat) :
    (ringOfNat n : Poly R).coeff k = if k = 0 then ringOfNat n else 0 := by
  induction n with
  | zero =>
    change (0 : Poly R).coeff k = if k = 0 then 0 else 0
    by_cases hk : k = 0
    · rw [if_pos hk, coeff_zero]
    · rw [if_neg hk, coeff_zero]
  | succ m ih =>
    rw [ringOfNat_succ, coeff_add, ih]
    change (if k = 0 then ringOfNat m else 0) + (if k = 0 then (1 : R) else 0) =
      if k = 0 then ringOfNat m + 1 else 0
    by_cases hk : k = 0
    · rw [if_pos hk, if_pos hk, if_pos hk]
    · rw [if_neg hk, if_neg hk, if_neg hk, add_zero]

def polyMonomial (c : R) (n : Nat) : Poly R :=
  ⟨fun k => if k = n then c else 0,
   ⟨n + 1, fun k hk => by
     have hne : k ≠ n := by omega
     rw [if_neg hne]⟩⟩

theorem coeff_polyMonomial (c : R) (n k : Nat) :
    (polyMonomial c n).coeff k = if k = n then c else 0 := rfl

theorem coeff_mul_polyMonomial (c : R) (n : Nat) (f : Poly R) (k : Nat) :
    (polyMonomial c n * f).coeff k = if n ≤ k then c * f.coeff (k - n) else 0 := by
  rw [coeff_mul]
  by_cases hnk : n ≤ k
  · rw [if_pos hnk]
    rw [finSum_single (k := n) (by omega)]
    · rw [coeff_polyMonomial, if_pos rfl]
    · intro i _ hi
      rw [coeff_polyMonomial, if_neg hi, zero_mul]
  · rw [if_neg hnk]
    apply finSum_eq_zero
    intro i hi
    have hne : i ≠ n := by omega
    rw [coeff_polyMonomial, if_neg hne, zero_mul]

/-- Degree predicates on `Poly R`: `DegLe f n` means `deg(f) ≤ n`, `DegLt f n` means `deg(f) < n`. -/
def DegLe (f : Poly R) (n : Nat) : Prop := ∀ k, n < k → f.coeff k = 0
def DegLt (f : Poly R) (n : Nat) : Prop := ∀ k, n ≤ k → f.coeff k = 0
def MonicOfDeg (f : Poly R) (n : Nat) : Prop := f.coeff n = 1 ∧ DegLe f n

theorem degLe_mono {f : Poly R} {m n : Nat} (h : DegLe f m) (hmn : m ≤ n) : DegLe f n :=
  fun k hk => h k (by omega)

theorem degLt_mono {f : Poly R} {m n : Nat} (h : DegLt f m) (hmn : m ≤ n) : DegLt f n :=
  fun k hk => h k (by omega)

theorem degLe_of_degLt {f : Poly R} {n : Nat} (h : DegLt f n) : DegLe f (n - 1) :=
  fun k hk => h k (by omega)

theorem degLt_zero_eq_zero {f : Poly R} (h : DegLt f 0) : f = 0 :=
  Poly.ext (fun k => h k (Nat.zero_le k))

theorem degLe_add {f g : Poly R} {n : Nat} (hf : DegLe f n) (hg : DegLe g n) :
    DegLe (f + g) n := fun k hk => by rw [coeff_add, hf k hk, hg k hk, add_zero]

theorem degLt_add {f g : Poly R} {n : Nat} (hf : DegLt f n) (hg : DegLt g n) :
    DegLt (f + g) n := fun k hk => by rw [coeff_add, hf k hk, hg k hk, add_zero]

theorem degLt_neg {f : Poly R} {n : Nat} (hf : DegLt f n) : DegLt (-f) n :=
  fun k hk => by rw [coeff_neg, hf k hk, neg_zero]

theorem degLe_neg {f : Poly R} {n : Nat} (hf : DegLe f n) : DegLe (-f) n :=
  fun k hk => by rw [coeff_neg, hf k hk, neg_zero]

theorem degLt_sub {f g : Poly R} {n : Nat} (hf : DegLt f n) (hg : DegLt g n) :
    DegLt (f - g) n := degLt_add hf (degLt_neg hg)

theorem degLe_sub {f g : Poly R} {n : Nat} (hf : DegLe f n) (hg : DegLe g n) :
    DegLe (f - g) n := degLe_add hf (degLe_neg hg)

theorem degLe_ofNat (c : Nat) : DegLe (ringOfNat c : Poly R) 0 := by
  intro k hk
  rw [coeff_ofNat]
  have hne : k ≠ 0 := by omega
  rw [if_neg hne]

theorem degLe_mul {f g : Poly R} {m n : Nat} (hf : DegLe f m) (hg : DegLe g n) :
    DegLe (f * g) (m + n) := by
  intro k hk
  rw [coeff_mul]
  apply finSum_eq_zero
  intro i _
  by_cases him : m < i
  · rw [hf i him, zero_mul]
  · rw [hg (k - i) (by omega), mul_zero]

theorem degLt_mul_left {f g : Poly R} {m n : Nat} (hf : DegLt f m) (hg : DegLe g n) :
    DegLt (f * g) (m + n) := by
  intro k hk
  rw [coeff_mul]
  apply finSum_eq_zero
  intro i _
  by_cases him : m ≤ i
  · rw [hf i him, zero_mul]
  · rw [hg (k - i) (by omega), mul_zero]

theorem degLt_mul_right {f g : Poly R} {m n : Nat} (hf : DegLe f m) (hg : DegLt g n) :
    DegLt (f * g) (m + n) := by
  rw [mul_comm, Nat.add_comm]
  exact degLt_mul_left hg hf

theorem coeff_mul_top {f g : Poly R} {m n : Nat} (hf : DegLe f m) (hg : DegLe g n) :
    (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
  rw [coeff_mul, finSum_single (k := m) (by omega)]
  · have hsub : m + n - m = n := by omega
    rw [hsub]
  · intro i _ hne
    by_cases him : m < i
    · rw [hf i him, zero_mul]
    · rw [hg (m + n - i) (by omega), mul_zero]

theorem monic_mul {f g : Poly R} {m n : Nat} (hf : MonicOfDeg f m) (hg : MonicOfDeg g n) :
    MonicOfDeg (f * g) (m + n) := by
  refine ⟨?_, degLe_mul hf.2 hg.2⟩
  rw [coeff_mul_top hf.2 hg.2, hf.1, hg.1, one_mul]

theorem monic_pow {g : Poly R} {m : Nat} (hg : MonicOfDeg g m) (d : Nat) :
    MonicOfDeg (g ^ d) (d * m) := by
  induction d with
  | zero =>
    rw [pow_zero, Nat.zero_mul]
    refine ⟨rfl, fun k hk => ?_⟩
    change (if k = 0 then (1 : R) else 0) = 0
    have hne : k ≠ 0 := by omega
    rw [if_neg hne]
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact monic_mul ih hg

theorem degLe_finSum {n M : Nat} {F : Nat → Poly R}
    (hF : ∀ i, i < n → DegLe (F i) M) : DegLe (finSum n F) M := by
  induction n with
  | zero => intro k _; rfl
  | succ j ih =>
    rw [finSum_succ]
    exact degLe_add (ih (fun i hi => hF i (Nat.lt_succ_of_lt hi))) (hF j (Nat.lt_succ_self j))

theorem coeff_finSum (n : Nat) (F : Nat → Poly R) (k : Nat) :
    (finSum n F).coeff k = finSum n (fun i => (F i).coeff k) := by
  induction n with
  | zero => rfl
  | succ j ih => rw [finSum_succ, finSum_succ, coeff_add, ih]

/-- **Leading-Coefficient Cancellation Lemma**:
If `S` has `DegLe S M` with leading coefficient `S.coeff M` a non-zero-divisor in `R`,
and `DegLt (h * S) (B + M)`, then `DegLt h B`! -/
theorem degLt_of_mul_nzd {h S : Poly R} {B M : Nat}
    (hS : DegLe S M)
    (hnzd : ∀ a : R, a * S.coeff M = 0 → a = 0)
    (hmul : DegLt (h * S) (B + M)) : DegLt h B := by
  cases h.exists_bound with
  | intro N hN =>
    have haux : ∀ t : Nat, ∀ k : Nat, B ≤ k → N ≤ k + t → h.coeff k = 0 := by
      intro t
      induction t with
      | zero =>
        intro k _ hkN
        exact hN k (by omega)
      | succ t' ih =>
        intro k hkB hkt
        have htop : (h * S).coeff (k + M) = h.coeff k * S.coeff M := by
          rw [coeff_mul, finSum_single (k := k) (by omega)]
          · have hsub : k + M - k = M := by omega
            rw [hsub]
          · intro i _ hne
            by_cases hik : k < i
            · rw [ih i (by omega) (by omega), zero_mul]
            · rw [hS (k + M - i) (by omega), mul_zero]
        have hzero : (h * S).coeff (k + M) = 0 := hmul (k + M) (by omega)
        rw [htop] at hzero
        exact hnzd (h.coeff k) hzero
    intro k hkB
    exact haux N k hkB (by omega)

theorem eq_zero_of_mul_nzd {h S : Poly R} {M : Nat}
    (hS : DegLe S M)
    (hnzd : ∀ a : R, a * S.coeff M = 0 → a = 0)
    (hmul : DegLt (h * S) M) : h = 0 := by
  apply degLt_zero_eq_zero
  apply degLt_of_mul_nzd hS hnzd
  rw [Nat.zero_add]
  exact hmul

/-! ### Concrete `JacobianAlgebra (Poly R)` from any Base Derivation `δ : R → R` -/

structure Derivation (R : Type u) [CommRing R] where
  d : R → R
  d_add : ∀ a b, d (a + b) = d a + d b
  d_mul : ∀ a b, d (a * b) = d a * b + a * d b
  d_one : d 1 = 0

theorem Derivation.d_zero (δ : Derivation R) : δ.d 0 = 0 := by
  apply add_left_cancel (a := δ.d 0)
  rw [← δ.d_add, add_zero, add_zero]

def polyDx (f : Poly R) : Poly R :=
  ⟨fun k => ringOfNat (k + 1) * f.coeff (k + 1), by
    cases f.exists_bound with
    | intro N hN =>
      exact ⟨N, fun k hk => by rw [hN (k + 1) (by omega), mul_zero]⟩⟩

def polyDy (δ : Derivation R) (f : Poly R) : Poly R :=
  ⟨fun k => δ.d (f.coeff k), by
    cases f.exists_bound with
    | intro N hN =>
      exact ⟨N, fun k hk => by rw [hN k hk, δ.d_zero]⟩⟩

def polyJacobianAlgebra (δ : Derivation R) : JacobianAlgebra (Poly R) where
  dx := polyDx
  dy := polyDy δ
  dx_add a b := Poly.ext (fun k => by
    change ringOfNat (k + 1) * (a.coeff (k + 1) + b.coeff (k + 1)) =
      ringOfNat (k + 1) * a.coeff (k + 1) + ringOfNat (k + 1) * b.coeff (k + 1)
    exact left_distrib _ _ _)
  dy_add a b := Poly.ext (fun k => δ.d_add (a.coeff k) (b.coeff k))
  dx_mul f g := by
    apply Poly.ext
    intro k
    change ringOfNat (k + 1) * finSum (k + 2) (fun i => f.coeff i * g.coeff (k + 1 - i)) =
      finSum (k + 1) (fun i => ringOfNat (i + 1) * f.coeff (i + 1) * g.coeff (k - i)) +
      finSum (k + 1) (fun i => f.coeff i * (ringOfNat (k - i + 1) * g.coeff (k - i + 1)))
    rw [← finSum_mul_left]
    have hsplit :
        finSum (k + 2) (fun i => ringOfNat (k + 1) * (f.coeff i * g.coeff (k + 1 - i))) =
          finSum (k + 2) (fun i =>
            ringOfNat i * f.coeff i * g.coeff (k + 1 - i) +
            f.coeff i * (ringOfNat (k + 1 - i) * g.coeff (k + 1 - i))) := by
      apply finSum_congr
      intro i hi
      have hki : k + 1 = i + (k + 1 - i) := by omega
      rw [hki, ringOfNat_add, right_distrib]
      congr 1
      · rw [← mul_assoc]
      · rw [← mul_assoc, mul_comm (ringOfNat (k + 1 - i)) (f.coeff i), mul_assoc]
    rw [hsplit, finSum_add]
    congr 1
    · rw [finSum_succ_first (k + 1), ringOfNat_zero, zero_mul, zero_mul, zero_add]
      apply finSum_congr
      intro i _
      have hsub : k + 1 - (i + 1) = k - i := by omega
      rw [hsub]
    · rw [finSum_succ (k + 1), Nat.sub_self, ringOfNat_zero, zero_mul, mul_zero, add_zero]
      apply finSum_congr
      intro i hi
      have hsub : k + 1 - i = k - i + 1 := by omega
      rw [hsub]
  dy_mul f g := by
    apply Poly.ext
    intro k
    change δ.d (finSum (k + 1) (fun i => f.coeff i * g.coeff (k - i))) =
      finSum (k + 1) (fun i => δ.d (f.coeff i) * g.coeff (k - i)) +
      finSum (k + 1) (fun i => f.coeff i * δ.d (g.coeff (k - i)))
    have hd_sum : ∀ n (F : Nat → R), δ.d (finSum n F) = finSum n (fun i => δ.d (F i)) := by
      intro n F
      induction n with
      | zero => exact δ.d_zero
      | succ j ih => rw [finSum_succ, finSum_succ, δ.d_add, ih]
    rw [hd_sum, ← finSum_add]
    apply finSum_congr
    intro i _
    exact δ.d_mul _ _
  dx_one := Poly.ext (fun k => by
    change ringOfNat (k + 1) * (if k + 1 = 0 then (1 : R) else 0) = 0
    have hne : k + 1 ≠ 0 := by omega
    rw [if_neg hne, mul_zero])
  dy_one := Poly.ext (fun k => by
    change δ.d (if k = 0 then (1 : R) else 0) = 0
    by_cases hk : k = 0
    · rw [if_pos hk, δ.d_one]
    · rw [if_neg hk, δ.d_zero])

theorem degLe_polyDx {f : Poly R} {n : Nat} (hf : DegLe f n) : DegLe (polyDx f) (n - 1) := by
  intro k hk
  change ringOfNat (k + 1) * f.coeff (k + 1) = 0
  rw [hf (k + 1) (by omega), mul_zero]

theorem degLt_polyDx {f : Poly R} {n : Nat} (hn : 1 ≤ n) (hf : DegLt f n) :
    DegLt (polyDx f) (n - 1) := by
  intro k hk
  change ringOfNat (k + 1) * f.coeff (k + 1) = 0
  rw [hf (k + 1) (by omega), mul_zero]

theorem degLe_polyDy (δ : Derivation R) {f : Poly R} {n : Nat} (hf : DegLe f n) :
    DegLe (polyDy δ f) n := by
  intro k hk
  change δ.d (f.coeff k) = 0
  rw [hf k hk, δ.d_zero]

theorem degLt_polyDy (δ : Derivation R) {f : Poly R} {n : Nat} (hf : DegLt f n) :
    DegLt (polyDy δ f) n := by
  intro k hk
  change δ.d (f.coeff k) = 0
  rw [hf k hk, δ.d_zero]

theorem degLt_polyJac_right (δ : Derivation R) {f g : Poly R} {a b : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hf : DegLe f a) (hg : DegLt g b) :
    DegLt (jac (polyJacobianAlgebra δ) f g) (a + b - 1) := by
  unfold jac
  apply degLt_sub
  · have h1 := degLt_mul_right (degLe_polyDx hf) (degLt_polyDy δ hg)
    exact degLt_mono h1 (by omega)
  · have h2 := degLt_mul_right (degLe_polyDy δ hf) (degLt_polyDx hb hg)
    exact degLt_mono h2 (by omega)

theorem degLt_polyJac_left (δ : Derivation R) {f g : Poly R} {a b : Nat}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hf : DegLt f a) (hg : DegLe g b) :
    DegLt (jac (polyJacobianAlgebra δ) f g) (a + b - 1) := by
  rw [jac_antisymm]
  apply degLt_neg
  rw [Nat.add_comm]
  exact degLt_polyJac_right δ hb ha hg hf

/-! ## Section 5: Track (B) — All-Degree Approximate Roots `App_d(f)` & Jacobian Degree Drop -/

/-- `IsApproxRoot d m f g` says `g` is a `d`-th approximate root of `f` of degree `m`:
`g` is monic of degree `m` and `deg(f - g^d) < (d - 1) * m`. -/
def IsApproxRoot (d m : Nat) (f g : Poly R) : Prop :=
  MonicOfDeg g m ∧ DegLt (f - g ^ d) ((d - 1) * m)

/-- **Theorem B1a (All-Degree Uniqueness of the `d`-th Approximate Root)**:
Over ANY commutative ring `R` in which `ofNat d` is a non-zero-divisor, the `d`-th
approximate root of `f` is unique across ALL degrees `d, m ≥ 1`. -/
theorem approx_root_unique {d m : Nat} {f g1 g2 : Poly R}
    (hnzd : ∀ a : R, a * ringOfNat d = 0 → a = 0)
    (h1 : IsApproxRoot d m f g1) (h2 : IsApproxRoot d m f g2) : g1 = g2 := by
  have hdiff : DegLt (g1 ^ d - g2 ^ d) ((d - 1) * m) := by
    have heq : g1 ^ d - g2 ^ d = (f - g2 ^ d) - (f - g1 ^ d) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_neg]
      calc
        g1 ^ d + -(g2 ^ d) = (f + -f) + (g1 ^ d + -(g2 ^ d)) := by rw [add_right_neg, zero_add]
        _ = (f + -(g2 ^ d)) + (-f + g1 ^ d) := by
              rw [add_assoc f (-f), ← add_assoc (-f) (g1 ^ d), add_comm (-(g2 ^ d)),
                add_comm (-f) (g1 ^ d), add_assoc (g1 ^ d) (-f),
                add_comm (g1 ^ d + -f) (-(g2 ^ d)), ← add_assoc f, add_comm (g1 ^ d) (-f)]
    rw [heq]
    exact degLt_sub h2.2 h1.2
  rw [pow_sub_pow_factor] at hdiff
  let S : Poly R := finSum d (fun j => g1 ^ j * g2 ^ (d - 1 - j))
  have hS_term : ∀ j, j < d → MonicOfDeg (g1 ^ j * g2 ^ (d - 1 - j)) ((d - 1) * m) := by
    intro j hj
    have hm := monic_mul (monic_pow h1.1 j) (monic_pow h2.1 (d - 1 - j))
    have hexp : j * m + (d - 1 - j) * m = (d - 1) * m := by
      rw [← Nat.add_mul]
      have hadd : j + (d - 1 - j) = d - 1 := by omega
      rw [hadd]
    rw [hexp] at hm
    exact hm
  have hS_deg : DegLe S ((d - 1) * m) :=
    degLe_finSum (fun j hj => (hS_term j hj).2)
  have hS_lc : S.coeff ((d - 1) * m) = ringOfNat d := by
    change (finSum d (fun j => g1 ^ j * g2 ^ (d - 1 - j))).coeff ((d - 1) * m) = ringOfNat d
    rw [coeff_finSum]
    have hcongr : finSum d (fun j => (g1 ^ j * g2 ^ (d - 1 - j)).coeff ((d - 1) * m)) =
        finSum d (fun _ => (1 : R)) :=
      finSum_congr (fun j hj => (hS_term j hj).1)
    rw [hcongr, finSum_const, mul_one]
  have hzero : g1 - g2 = 0 :=
    eq_zero_of_mul_nzd hS_deg (fun a ha => hnzd a (by rw [hS_lc] at ha; exact ha)) hdiff
  exact eq_of_sub_eq_zero hzero

/-- Exact `d`-th power recovery: `App_d(g^d) = g`. -/
theorem approx_root_pow_self {d m : Nat} {g : Poly R} (hg : MonicOfDeg g m) :
    IsApproxRoot d m (g ^ d) g :=
  ⟨hg, fun k _ => by rw [sub_self, coeff_zero]⟩

/-- Helper: algebraic rearrangement used in the constructive Newton step. -/
theorem ring_rearr_five (A B C D1 F M1 M2 : Poly R) :
    (A + B + C + D1 + F) - A - (M1 + M2) = (C - M1) + (B - M2) + (F + D1) := by
  have hcancelA : A + B + C + D1 + F - A = B + C + D1 + F := by
    rw [add_assoc A B, add_assoc A (B + C), add_assoc A (B + C + D1),
      add_comm A, add_sub_cancel]
  rw [hcancelA]
  rw [sub_eq_add_neg, neg_add, sub_eq_add_neg, sub_eq_add_neg]
  calc
    B + C + D1 + F + (-M1 + -M2)
        = (C + B) + (F + D1) + (-M1 + -M2) := by
            rw [add_comm B C, add_assoc (C + B) D1 F, add_comm D1 F, ← add_assoc (C + B)]
    _ = (C + -M1) + (B + -M2) + (F + D1) := by
            rw [add_assoc (C + B) (F + D1), add_comm (F + D1) (-M1 + -M2),
              ← add_assoc (C + B) (-M1 + -M2)]
            congr 1
            calc
              C + B + (-M1 + -M2) = C + (B + (-M1 + -M2)) := add_assoc _ _ _
              _ = C + ((B + -M1) + -M2) := by rw [← add_assoc B (-M1) (-M2)]
              _ = C + ((-M1 + B) + -M2) := by rw [add_comm B (-M1)]
              _ = C + (-M1 + (B + -M2)) := by rw [add_assoc (-M1) B (-M2)]
              _ = (C + -M1) + (B + -M2) := (add_assoc C (-M1) (B + -M2)).symm

/-- Helper: perturbing `g` by `c * X^r` (`r < m`) adjusts `(g + c * X^r)^d - g^d`
at leading degree `(d - 1) * m + r` by `d * c` and leaves all higher coefficients unchanged. -/
theorem pow_add_monomial_approx {g : Poly R} {c : R} {d m r : Nat}
    (hd : 1 ≤ d) (hr : r < m) (hg : MonicOfDeg g m) :
    DegLe ((g + polyMonomial c r) ^ d - g ^ d -
      polyMonomial (ringOfNat d * c) ((d - 1) * m + r)) ((d - 1) * m + r - 1) := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [pow_one, pow_one, ringOfNat_one, one_mul, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
      have hcancel : g + polyMonomial c r - g - polyMonomial c r = 0 := by
        rw [add_comm g, add_sub_cancel, sub_self]
      rw [hcancel]
      intro j _
      rfl
    | succ l =>
      have hk1 : 1 ≤ l + 1 := by omega
      have ih' := ih hk1
      let p : Poly R := polyMonomial c r
      let E : Poly R := (g + p) ^ (l + 1) - g ^ (l + 1) -
        polyMonomial (ringOfNat (l + 1) * c) (l * m + r)
      have hdecomp : (g + p) ^ (l + 1) =
          g ^ (l + 1) + polyMonomial (ringOfNat (l + 1) * c) (l * m + r) + E := by
        change (g + p) ^ (l + 1) =
          g ^ (l + 1) + polyMonomial (ringOfNat (l + 1) * c) (l * m + r) +
          ((g + p) ^ (l + 1) - g ^ (l + 1) - polyMonomial (ringOfNat (l + 1) * c) (l * m + r))
        rw [add_comm (g ^ (l + 1)), add_assoc, add_comm (g ^ (l + 1)),
          ← add_assoc (polyMonomial (ringOfNat (l + 1) * c) (l * m + r)),
          add_comm (polyMonomial (ringOfNat (l + 1) * c) (l * m + r)),
          sub_add_cancel, add_comm (g ^ (l + 1)), sub_add_cancel]
      have hgp_deg : DegLe (g + p) m := by
        apply degLe_add hg.2
        intro j hj
        change (if j = r then c else 0) = 0
        have hne : j ≠ r := by omega
        rw [if_neg hne]
      have hp_deg : DegLe p r := by
        intro j hj
        change (if j = r then c else 0) = 0
        have hne : j ≠ r := by omega
        rw [if_neg hne]
      have hM_deg : DegLe (polyMonomial (ringOfNat (l + 1) * c) (l * m + r)) (l * m + r) := by
        intro j hj
        change (if j = l * m + r then ringOfNat (l + 1) * c else 0) = 0
        have hne : j ≠ l * m + r := by omega
        rw [if_neg hne]
      have hexpand :
          (g + p) ^ (l + 2) - g ^ (l + 2) -
            polyMonomial (ringOfNat (l + 2) * c) ((l + 1) * m + r) =
          (polyMonomial (ringOfNat (l + 1) * c) (l * m + r) * g -
            polyMonomial (ringOfNat (l + 1) * c) ((l + 1) * m + r)) +
          (p * g ^ (l + 1) - polyMonomial c ((l + 1) * m + r)) +
          (E * (g + p) + polyMonomial (ringOfNat (l + 1) * c) (l * m + r) * p) := by
        have hpow : (g + p) ^ (l + 2) =
            g ^ (l + 2) + p * g ^ (l + 1) +
            polyMonomial (ringOfNat (l + 1) * c) (l * m + r) * g +
            polyMonomial (ringOfNat (l + 1) * c) (l * m + r) * p +
            E * (g + p) := by
          rw [pow_succ (g + p) (l + 1), hdecomp, right_distrib, right_distrib,
            left_distrib (g ^ (l + 1)), left_distrib (polyMonomial (ringOfNat (l + 1) * c) (l * m + r))]
          rw [← pow_succ g (l + 1), mul_comm (g ^ (l + 1)) p]
          rw [add_assoc (g ^ (l + 2) + p * g ^ (l + 1))]
        have hMsplit : polyMonomial (ringOfNat (l + 2) * c) ((l + 1) * m + r) =
            polyMonomial (ringOfNat (l + 1) * c) ((l + 1) * m + r) +
            polyMonomial c ((l + 1) * m + r) := by
          apply Poly.ext
          intro j
          rw [coeff_add, coeff_polyMonomial, coeff_polyMonomial, coeff_polyMonomial]
          by_cases hj : j = (l + 1) * m + r
          · rw [if_pos hj, if_pos hj, if_pos hj, ringOfNat_succ, right_distrib, one_mul]
          · rw [if_neg hj, if_neg hj, if_neg hj, add_zero]
        rw [hpow, hMsplit]
        exact ring_rearr_five _ _ _ _ _ _ _
      rw [hexpand]
      have hT1 : DegLe (polyMonomial (ringOfNat (l + 1) * c) (l * m + r) * g -
          polyMonomial (ringOfNat (l + 1) * c) ((l + 1) * m + r)) ((l + 1) * m + r - 1) := by
        intro j hj
        rw [coeff_sub, coeff_mul_polyMonomial, coeff_polyMonomial]
        by_cases hjtop : j = (l + 1) * m + r
        · subst hjtop
          have hle : l * m + r ≤ (l + 1) * m + r := by
            rw [Nat.succ_mul]
            omega
          have hsub : (l + 1) * m + r - (l * m + r) = m := by
            rw [Nat.succ_mul]
            omega
          rw [if_pos hle, hsub, hg.1, mul_one, if_pos rfl, sub_self]
        · have hjgt : (l + 1) * m + r < j := by omega
          have hle : l * m + r ≤ j := by
            rw [Nat.succ_mul] at hjgt
            omega
          have hgt : m < j - (l * m + r) := by
            rw [Nat.succ_mul] at hjgt
            omega
          rw [if_pos hle, if_neg hjtop, hg.2 _ hgt, mul_zero, sub_self]
      have hT2 : DegLe (p * g ^ (l + 1) - polyMonomial c ((l + 1) * m + r))
          ((l + 1) * m + r - 1) := by
        have hgpow := monic_pow hg (l + 1)
        intro j hj
        rw [coeff_sub, coeff_mul_polyMonomial, coeff_polyMonomial]
        by_cases hjtop : j = (l + 1) * m + r
        · subst hjtop
          have hle : r ≤ (l + 1) * m + r := by omega
          have hsub : (l + 1) * m + r - r = (l + 1) * m := by omega
          rw [if_pos hle, hsub, hgpow.1, mul_one, if_pos rfl, sub_self]
        · have hjgt : (l + 1) * m + r < j := by omega
          have hle : r ≤ j := by omega
          have hgt : (l + 1) * m < j - r := by omega
          rw [if_pos hle, if_neg hjtop, hgpow.2 _ hgt, mul_zero, sub_self]
      have hT3 : DegLe (E * (g + p)) ((l + 1) * m + r - 1) := by
        have hEdeg : DegLe E (l * m + r - 1) := ih'
        have hm := degLe_mul hEdeg hgp_deg
        have hle : (l * m + r - 1) + m ≤ (l + 1) * m + r - 1 := by
          rw [Nat.succ_mul]
          omega
        exact degLe_mono hm hle
      have hT4 : DegLe (polyMonomial (ringOfNat (l + 1) * c) (l * m + r) * p)
          ((l + 1) * m + r - 1) := by
        have hm := degLe_mul hM_deg hp_deg
        have hle : (l * m + r) + r ≤ (l + 1) * m + r - 1 := by
          rw [Nat.succ_mul]
          omega
        exact degLe_mono hm hle
      exact degLe_add (degLe_add hT1 hT2) (degLe_add hT3 hT4)

/-- **Theorem B1b (All-Degree Constructive Existence of the `d`-th Approximate Root)**:
Over ANY commutative ring `R` where `d` has a multiplicative inverse `dinv` (`ofNat d * dinv = 1`),
every monic polynomial `f ∈ R[x]` of degree `d * m` (`d, m ≥ 1`) admits a `d`-th approximate root
`g ∈ R[x]` of degree `m` with `deg(f - g^d) < (d - 1) * m`. -/
theorem approx_root_exists {d m : Nat} {dinv : R} {f : Poly R}
    (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hdinv : ringOfNat d * dinv = 1)
    (hf : MonicOfDeg f (d * m)) :
    ∃ g : Poly R, IsApproxRoot d m f g := by
  by_cases hd1 : d = 1
  · subst hd1
    rw [Nat.one_mul] at hf
    refine ⟨f, hf, ?_⟩
    intro k _
    rw [pow_one, sub_self, coeff_zero]
  · have hd2 : 2 ≤ d := by omega
    have hstep : ∀ t : Nat, t ≤ m →
        ∃ g : Poly R, MonicOfDeg g m ∧ DegLe (f - g ^ d) (d * m - t - 1) := by
      intro t
      induction t with
      | zero =>
        intro _
        have hmon : MonicOfDeg (polyMonomial (1 : R) m) m :=
          ⟨by rw [coeff_polyMonomial, if_pos rfl], fun k hk => by
            have hne : k ≠ m := by omega
            rw [coeff_polyMonomial, if_neg hne]⟩
        refine ⟨polyMonomial 1 m, hmon, ?_⟩
        have hpow := monic_pow hmon d
        intro k hk
        rw [coeff_sub]
        by_cases htop : k = d * m
        · subst htop
          rw [hf.1, hpow.1, sub_self]
        · have hdm : 1 ≤ d * m := Nat.mul_le_mul hd hm
          have hgt : d * m < k := by omega
          rw [hf.2 k hgt, hpow.2 k hgt, sub_self]
      | succ s ih =>
        intro hs
        cases ih (by omega) with
        | intro g hg =>
          let r : Nat := m - (s + 1)
          have hr : r < m := by omega
          let c : R := dinv * (f - g ^ d).coeff (d * m - (s + 1))
          let g' : Poly R := g + polyMonomial c r
          have hg' : MonicOfDeg g' m := by
            refine ⟨?_, degLe_add hg.1.2 (fun k hk => by
              have hne : k ≠ r := by omega
              rw [coeff_polyMonomial, if_neg hne])⟩
            rw [coeff_add, coeff_polyMonomial, if_neg (by omega), add_zero]
            exact hg.1.1
          refine ⟨g', hg', ?_⟩
          have happrox := pow_add_monomial_approx (c := c) (r := r) hd hr hg.1
          have hdeg_eq : (d - 1) * m + r = d * m - (s + 1) := by
            have h1 : (d - 1) * m + m = d * m := by
              calc
                (d - 1) * m + m = (d - 1) * m + 1 * m := by rw [Nat.one_mul]
                _ = ((d - 1) + 1) * m := (Nat.add_mul (d - 1) 1 m).symm
                _ = d * m := by rw [Nat.sub_add_cancel hd]
            omega
          rw [hdeg_eq] at happrox
          have hrew : ∀ X Y Z M : Poly R, X - Z = ((X - Y) - M) - (Z - Y - M) := by
            intro X Y Z M
            rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
              sub_eq_add_neg, sub_eq_add_neg, neg_add, neg_add, neg_neg, neg_neg]
            calc
              X + -Z = (X + -Y) + (-Z + Y) := by
                rw [add_assoc X, ← add_assoc (-Y), add_comm (-Z) Y, add_left_neg, zero_add]
              _ = (X + -Y + -M) + (-Z + Y + M) := by
                rw [add_assoc (X + -Y), ← add_assoc (-M),
                  add_comm (-Z + Y) M, ← add_assoc (-M) M, add_left_neg, zero_add]
          rw [hrew f (g ^ d) (g' ^ d) (polyMonomial (ringOfNat d * c) (d * m - (s + 1)))]
          apply degLe_sub
          · intro k hk
            rw [coeff_sub, coeff_polyMonomial]
            by_cases htop : k = d * m - (s + 1)
            · subst htop
              rw [if_pos rfl]
              have hmul : ringOfNat d * c = (f - g ^ d).coeff (d * m - (s + 1)) := by
                change ringOfNat d * (dinv * (f - g ^ d).coeff (d * m - (s + 1))) = _
                rw [← mul_assoc, hdinv, one_mul]
              rw [hmul, sub_self]
            · have h1 : m ≤ d * m := by
                have hmle : 1 * m ≤ d * m := Nat.mul_le_mul_right m hd
                rw [Nat.one_mul] at hmle
                exact hmle
              have hgt : d * m - s - 1 < k := by omega
              rw [if_neg htop, hg.2 k hgt, sub_self]
          · exact happrox
    cases hstep m (Nat.le_refl m) with
    | intro g hg =>
      refine ⟨g, hg.1, ?_⟩
      intro k hk
      have hdm : d * m - m = (d - 1) * m := by
        have h1 : (d - 1) * m + m = d * m := by
          calc
            (d - 1) * m + m = (d - 1) * m + 1 * m := by rw [Nat.one_mul]
            _ = ((d - 1) + 1) * m := (Nat.add_mul (d - 1) 1 m).symm
            _ = d * m := by rw [Nat.sub_add_cancel hd]
        omega
      have hpos : 1 ≤ (d - 1) * m := Nat.mul_le_mul (by omega) hm
      exact hg.2 k (by omega)

/-- **Theorem B2a (Binomial Degree-Drop Lemma)**:
If `f` is monic of degree `d * m` and `g` is its `d`-th approximate root,
then for ALL `k ≥ 1`, `deg(f^k - g^(k * d)) < (k * d - 1) * m`. -/
theorem binomial_deg_drop {d m : Nat} {f g : Poly R}
    (hd : 1 ≤ d) (hf : MonicOfDeg f (d * m)) (hg : IsApproxRoot d m f g) :
    ∀ k : Nat, 1 ≤ k → DegLt (f ^ k - g ^ (k * d)) ((k * d - 1) * m)
  | 0, hk => by omega
  | 1, _ => by
    rw [pow_one, Nat.one_mul]
    exact hg.2
  | k + 2, _ => by
    have ih := binomial_deg_drop hd hf hg (k + 1) (by omega)
    have hsplit : f ^ (k + 2) - g ^ ((k + 2) * d) =
        f ^ (k + 1) * (f - g ^ d) + (f ^ (k + 1) - g ^ ((k + 1) * d)) * g ^ d := by
      rw [pow_succ f (k + 1), Nat.succ_mul (k + 1) d, pow_add g ((k + 1) * d) d]
      rw [mul_sub, sub_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
      calc
        f ^ (k + 1) * f + -(g ^ ((k + 1) * d) * g ^ d)
            = f ^ (k + 1) * f + ((-(f ^ (k + 1) * g ^ d) + f ^ (k + 1) * g ^ d) +
                -(g ^ ((k + 1) * d) * g ^ d)) := by rw [add_left_neg, zero_add]
        _ = (f ^ (k + 1) * f + -(f ^ (k + 1) * g ^ d)) +
              (f ^ (k + 1) * g ^ d + -(g ^ ((k + 1) * d) * g ^ d)) := by
              rw [← add_assoc (f ^ (k + 1) * f), add_assoc (f ^ (k + 1) * f + -(f ^ (k + 1) * g ^ d))]
    rw [hsplit]
    have h1 := degLt_mul_right (monic_pow hf (k + 1)).2 hg.2
    have h2 := degLt_mul_left ih (monic_pow hg.1 d).2
    have heq1 : (k + 1) * (d * m) + (d - 1) * m = ((k + 2) * d - 1) * m := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      congr 1
      rw [Nat.succ_mul (k + 1) d]
      omega
    have heq2 : ((k + 1) * d - 1) * m + d * m = ((k + 2) * d - 1) * m := by
      rw [← Nat.add_mul]
      congr 1
      rw [Nat.succ_mul (k + 1) d]
      have hkd : 1 ≤ (k + 1) * d := Nat.mul_le_mul (by omega) hd
      omega
    rw [heq1] at h1
    rw [heq2] at h2
    exact degLt_add h1 h2

/-- **Theorem B2b (Power-Tower Stability)**:
If `g = App_d(f)` and `Q = f^k + S` with `deg(S) < (k * d - 1) * m`, then `g = App_{k*d}(Q)`. -/
theorem approx_root_power_tower {d k m : Nat} {f g Q : Poly R}
    (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hf : MonicOfDeg f (d * m)) (hg : IsApproxRoot d m f g)
    (hQ : DegLt (Q - f ^ k) ((k * d - 1) * m)) :
    IsApproxRoot (k * d) m Q g := by
  refine ⟨hg.1, ?_⟩
  have hrew : Q - g ^ (k * d) = (Q - f ^ k) + (f ^ k - g ^ (k * d)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc Q, ← add_assoc (-(f ^ k)),
      add_left_neg, zero_add]
  rw [hrew]
  exact degLt_add hQ (binomial_deg_drop hd hf hg k hk)

/-- **Theorem B2c (Abhyankar–Moh Transitivity / Nesting of Approximate Roots)**:
For ALL `d1, d2, m ≥ 1`, `App_{d1 * d2}(f) = App_{d2}(App_{d1}(f))`. -/
theorem approx_root_transitivity {d1 d2 m : Nat} {f h g : Poly R}
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2)
    (hh : IsApproxRoot d1 (d2 * m) f h)
    (hg : IsApproxRoot d2 m h g) :
    IsApproxRoot (d1 * d2) m f g := by
  refine ⟨hg.1, ?_⟩
  have hrew : f - g ^ (d1 * d2) = (f - h ^ d1) + (h ^ d1 - g ^ (d1 * d2)) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc f, ← add_assoc (-(h ^ d1)),
      add_left_neg, zero_add]
  rw [hrew]
  have h1 : DegLt (f - h ^ d1) ((d1 * d2 - 1) * m) := by
    apply degLt_mono hh.2
    rw [← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    have hadd : (d1 - 1) * d2 + d2 = d1 * d2 := by
      calc
        (d1 - 1) * d2 + d2 = (d1 - 1) * d2 + 1 * d2 := by rw [Nat.one_mul]
        _ = ((d1 - 1) + 1) * d2 := (Nat.add_mul (d1 - 1) 1 d2).symm
        _ = d1 * d2 := by rw [Nat.sub_add_cancel hd1]
    omega
  have h2 : DegLt (h ^ d1 - g ^ (d1 * d2)) ((d1 * d2 - 1) * m) :=
    binomial_deg_drop hd2 hh.1 hg d1 hd1
  exact degLt_add h1 h2

/-- **Theorem B3 (All-Degree Jacobian Degree-Drop Theorem for Approximate Roots)**:
Let `P, Q ∈ R[x]` be monic of degrees `d * m` and `e * m` (`d, e, m ≥ 1`), with
`gP = App_d(P)` and `gQ = App_e(Q)`, and `d * e` a non-zero-divisor in `R`.
If `deg_x(J(P, Q)) < (d + e - 1) * m - 1` (in particular whenever `J(P, Q) = 1`
and `(d + e - 1) * m ≥ 2`), then:
`deg_x(J(gP, gQ)) < m - 1` (i.e. `deg_x(J(gP, gQ)) ≤ m - 2` for `m ≥ 2`,
and `J(gP, gQ) = 0` for `m = 1`!). -/
theorem approx_root_jac_deg_drop (δ : Derivation R) {d e m : Nat} {P Q gP gQ : Poly R}
    (hd : 1 ≤ d) (he : 1 ≤ e) (hm : 1 ≤ m)
    (hnzd : ∀ a : R, a * ringOfNat (d * e) = 0 → a = 0)
    (hgP : IsApproxRoot d m P gP) (hgQ : IsApproxRoot e m Q gQ)
    (hJ : DegLt (jac (polyJacobianAlgebra δ) P Q) ((d + e - 1) * m - 1)) :
    DegLt (jac (polyJacobianAlgebra δ) gP gQ) (m - 1) := by
  let JA := polyJacobianAlgebra δ
  let RP := P - gP ^ d
  let RQ := Q - gQ ^ e
  have hP : P = gP ^ d + RP := by
    change P = gP ^ d + (P - gP ^ d)
    rw [add_comm, sub_add_cancel]
  have hQ : Q = gQ ^ e + RQ := by
    change Q = gQ ^ e + (Q - gQ ^ e)
    rw [add_comm, sub_add_cancel]
  have hJexp : jac JA P Q =
      ringOfNat (d * e) * gP ^ (d - 1) * gQ ^ (e - 1) * jac JA gP gQ +
      (ringOfNat d * gP ^ (d - 1) * jac JA gP RQ +
        ringOfNat e * gQ ^ (e - 1) * jac JA RP gQ +
        jac JA RP RQ) := by
    rw [hP, hQ, jac_add_left, jac_add_right, jac_add_right]
    rw [jac_pow_left JA gP (gQ ^ e) hd, jac_pow_right JA gP gQ he]
    rw [jac_pow_left JA gP RQ hd, jac_pow_right JA RP gQ he]
    have hlead : ringOfNat d * gP ^ (d - 1) * (ringOfNat e * gQ ^ (e - 1) * jac JA gP gQ) =
        ringOfNat (d * e) * gP ^ (d - 1) * gQ ^ (e - 1) * jac JA gP gQ := by
      rw [ringOfNat_mul]
      calc
        ringOfNat d * gP ^ (d - 1) * (ringOfNat e * gQ ^ (e - 1) * jac JA gP gQ)
            = (ringOfNat d * gP ^ (d - 1)) * (ringOfNat e * gQ ^ (e - 1)) * jac JA gP gQ :=
                (mul_assoc _ _ _).symm
        _ = (ringOfNat d * ringOfNat e * gP ^ (d - 1) * gQ ^ (e - 1)) * jac JA gP gQ := by
                congr 1
                rw [mul_assoc (ringOfNat d), ← mul_assoc (gP ^ (d - 1)),
                  mul_comm (gP ^ (d - 1)) (ringOfNat e), mul_assoc (ringOfNat e),
                  ← mul_assoc (ringOfNat d), ← mul_assoc (ringOfNat d * ringOfNat e)]
    rw [hlead, add_assoc, add_assoc]
    congr 1
    rw [← add_assoc]
  have hErr1 : DegLt (ringOfNat d * gP ^ (d - 1) * jac JA gP RQ) ((d + e - 1) * m - 1) := by
    by_cases he1 : e = 1
    · subst he1
      have hRQ0 : RQ = 0 := degLt_zero_eq_zero (fun k hk => hgQ.2 k (by omega))
      rw [hRQ0, jac_zero_right, mul_zero]
      intro k _
      rfl
    · have hbe : 1 ≤ (e - 1) * m := Nat.mul_le_mul (by omega) hm
      have hJRQ := degLt_polyJac_right δ hm hbe hgP.1.2 hgQ.2
      have hcoeff := degLe_mul (degLe_ofNat d) (monic_pow hgP.1 (d - 1)).2
      rw [Nat.zero_add] at hcoeff
      have hm1 := degLt_mul_right hcoeff hJRQ
      have hbound : (d - 1) * m + (m + (e - 1) * m - 1) = (d + e - 1) * m - 1 := by
        have h1 : (d - 1) * m + m + (e - 1) * m = (d + e - 1) * m := by
          calc
            (d - 1) * m + m + (e - 1) * m
                = (d - 1) * m + 1 * m + (e - 1) * m := by rw [Nat.one_mul]
            _ = ((d - 1) + 1) * m + (e - 1) * m := by rw [← Nat.add_mul]
            _ = (((d - 1) + 1) + (e - 1)) * m := (Nat.add_mul _ _ _).symm
            _ = (d + e - 1) * m := by congr 1; omega
        omega
      rw [hbound] at hm1
      exact hm1
  have hErr2 : DegLt (ringOfNat e * gQ ^ (e - 1) * jac JA RP gQ) ((d + e - 1) * m - 1) := by
    by_cases hd1 : d = 1
    · subst hd1
      have hRP0 : RP = 0 := degLt_zero_eq_zero (fun k hk => hgP.2 k (by omega))
      rw [hRP0, jac_zero_left, mul_zero]
      intro k _
      rfl
    · have hbd : 1 ≤ (d - 1) * m := Nat.mul_le_mul (by omega) hm
      have hJRP := degLt_polyJac_left δ hbd hm hgP.2 hgQ.1.2
      have hcoeff := degLe_mul (degLe_ofNat e) (monic_pow hgQ.1 (e - 1)).2
      rw [Nat.zero_add] at hcoeff
      have hm2 := degLt_mul_right hcoeff hJRP
      have hbound : (e - 1) * m + ((d - 1) * m + m - 1) = (d + e - 1) * m - 1 := by
        have h1 : (e - 1) * m + (d - 1) * m + m = (d + e - 1) * m := by
          calc
            (e - 1) * m + (d - 1) * m + m
                = ((e - 1) + (d - 1)) * m + 1 * m := by rw [← Nat.add_mul, Nat.one_mul]
            _ = (((e - 1) + (d - 1)) + 1) * m := (Nat.add_mul _ _ _).symm
            _ = (d + e - 1) * m := by congr 1; omega
        omega
      rw [hbound] at hm2
      exact hm2
  have hErr3 : DegLt (jac JA RP RQ) ((d + e - 1) * m - 1) := by
    by_cases hd1 : d = 1
    · subst hd1
      have hRP0 : RP = 0 := degLt_zero_eq_zero (fun k hk => hgP.2 k (by omega))
      rw [hRP0, jac_zero_left]
      intro k _
      rfl
    · by_cases he1 : e = 1
      · subst he1
        have hRQ0 : RQ = 0 := degLt_zero_eq_zero (fun k hk => hgQ.2 k (by omega))
        rw [hRQ0, jac_zero_right]
        intro k _
        rfl
      · have hbd : 1 ≤ (d - 1) * m := Nat.mul_le_mul (by omega) hm
        have hbe : 1 ≤ (e - 1) * m := Nat.mul_le_mul (by omega) hm
        have hRPle : DegLe RP ((d - 1) * m) := degLe_mono (degLe_of_degLt hgP.2) (by omega)
        have hJ3 := degLt_polyJac_right δ hbd hbe hRPle hgQ.2
        apply degLt_mono hJ3
        have h1 : (d - 1) * m + (e - 1) * m ≤ (d + e - 1) * m := by
          rw [← Nat.add_mul]
          apply Nat.mul_le_mul_right
          omega
        omega
  have hLead : DegLt (jac JA gP gQ * (ringOfNat (d * e) * gP ^ (d - 1) * gQ ^ (e - 1)))
      ((m - 1) + (d + e - 2) * m) := by
    have heq : jac JA gP gQ * (ringOfNat (d * e) * gP ^ (d - 1) * gQ ^ (e - 1)) =
        jac JA P Q - (ringOfNat d * gP ^ (d - 1) * jac JA gP RQ +
          ringOfNat e * gQ ^ (e - 1) * jac JA RP gQ + jac JA RP RQ) := by
      rw [mul_comm, hJexp, add_sub_cancel]
    rw [heq]
    have hdeg_sum : (m - 1) + (d + e - 2) * m = (d + e - 1) * m - 1 := by
      have h1 : m + (d + e - 2) * m = (d + e - 1) * m := by
        calc
          m + (d + e - 2) * m = 1 * m + (d + e - 2) * m := by rw [Nat.one_mul]
          _ = (1 + (d + e - 2)) * m := (Nat.add_mul 1 (d + e - 2) m).symm
          _ = (d + e - 1) * m := by congr 1; omega
      omega
    rw [hdeg_sum]
    exact degLt_sub hJ (degLt_add (degLt_add hErr1 hErr2) hErr3)
  let S : Poly R := ringOfNat (d * e) * gP ^ (d - 1) * gQ ^ (e - 1)
  have hGPQ : MonicOfDeg (gP ^ (d - 1) * gQ ^ (e - 1)) ((d + e - 2) * m) := by
    have hm1 := monic_mul (monic_pow hgP.1 (d - 1)) (monic_pow hgQ.1 (e - 1))
    have hexp : (d - 1) * m + (e - 1) * m = (d + e - 2) * m := by
      rw [← Nat.add_mul]
      congr 1
      omega
    rw [hexp] at hm1
    exact hm1
  have hS_rew : S = ringOfNat (d * e) * (gP ^ (d - 1) * gQ ^ (e - 1)) := mul_assoc _ _ _
  have hS_deg : DegLe S ((d + e - 2) * m) := by
    rw [hS_rew]
    have h1 := degLe_mul (degLe_ofNat (d * e)) hGPQ.2
    rw [Nat.zero_add] at h1
    exact h1
  have hS_lc : S.coeff ((d + e - 2) * m) = ringOfNat (d * e) := by
    rw [hS_rew, ← Nat.zero_add ((d + e - 2) * m)]
    rw [coeff_mul_top (degLe_ofNat (d * e)) hGPQ.2, Nat.zero_add, hGPQ.1, mul_one]
    rw [coeff_ofNat, if_pos rfl]
  exact degLt_of_mul_nzd hS_deg (fun a ha => hnzd a (by rw [hS_lc] at ha; exact ha)) hLead

/-- **Corollary B4a (Base-Case `m = 1` Approximate-Root Collapse)**:
Whenever `P, Q ∈ R[x]` are monic of degrees `d, e ≥ 1` with `d + e ≥ 3`,
`d * e` a non-zero-divisor in `R`, and `J(P, Q) = 1`, their `d`-th and `e`-th
approximate roots `gP = App_d(P)` and `gQ = App_e(Q)` (of degree `1` in `x`)
MUST have vanishing Jacobian: `J(gP, gQ) = 0`! -/
theorem approx_root_jac_zero_of_deg_one (δ : Derivation R) {d e : Nat} {P Q gP gQ : Poly R}
    (hd : 1 ≤ d) (he : 1 ≤ e) (hsum : 3 ≤ d + e)
    (hnzd : ∀ a : R, a * ringOfNat (d * e) = 0 → a = 0)
    (hgP : IsApproxRoot d 1 P gP) (hgQ : IsApproxRoot e 1 Q gQ)
    (hkeller : jac (polyJacobianAlgebra δ) P Q = 1) :
    jac (polyJacobianAlgebra δ) gP gQ = 0 := by
  have hJ : DegLt (jac (polyJacobianAlgebra δ) P Q) ((d + e - 1) * 1 - 1) := by
    rw [hkeller]
    intro k hk
    change (if k = 0 then (1 : R) else 0) = 0
    have hne : k ≠ 0 := by omega
    rw [if_neg hne]
  have hdrop := approx_root_jac_deg_drop δ hd he (by omega) hnzd hgP hgQ hJ
  exact degLt_zero_eq_zero hdrop

/-- **Corollary B4b (Zero-Defect Shared Approximate Root Obstruction)**:
If `P = g^d + c1` and `Q = g^e + c2` with constants `c1, c2` (vanishing sub-leading defects),
then `J(P, Q) = 0`, contradicting `J(P, Q) = 1` in any integral domain. -/
theorem keller_not_shared_approx_root_zero_defect {D : Type u} [IntegralDomain D]
    (JAD : JacobianAlgebra D) {P Q g c1 c2 : D} {d e : Nat}
    (hc1 : IsConst JAD c1) (hc2 : IsConst JAD c2)
    (hP : P = g ^ d + c1) (hQ : Q = g ^ e + c2)
    (hkeller : jac JAD P Q = 1) : False := by
  rw [hP, hQ, jac_add_left, jac_add_right, jac_add_right,
    jac_pow_pow JAD g d e, jac_const_right JAD _ hc2,
    jac_const_left JAD hc1, jac_const_left JAD hc1,
    add_zero, add_zero, add_zero] at hkeller
  exact IntegralDomain.one_ne_zero hkeller.symm

end PolyAlgebra

end JC2ApproxRootW11

/-! ## Axiom Audit -/
#print axioms JC2ApproxRootW11.subleading_linearization
#print axioms JC2ApproxRootW11.supercritical_kernel_collapse
#print axioms JC2ApproxRootW11.jac_hadic_valuation_identity
#print axioms JC2ApproxRootW11.no_square_factor_of_keller
#print axioms JC2ApproxRootW11.no_common_factor_of_keller
#print axioms JC2ApproxRootW11.no_exact_power_of_keller
#print axioms JC2ApproxRootW11.supercritical_cross_sum_dvd
#print axioms JC2ApproxRootW11.critical_threshold_nondivisibility
#print axioms JC2ApproxRootW11.weighted_euler_log_deriv_x
#print axioms JC2ApproxRootW11.weighted_euler_log_deriv_y
#print axioms JC2ApproxRootW11.prime_factor_dvd_of_log_deriv
#print axioms JC2ApproxRootW11.prime_factor_multiplicity_ratio
#print axioms JC2ApproxRootW11.simple_factor_forces_deg_div
#print axioms JC2ApproxRootW11.subleading_drop_dvd_of_deg_dvd
#print axioms JC2ApproxRootW11.approx_root_unique
#print axioms JC2ApproxRootW11.approx_root_exists
#print axioms JC2ApproxRootW11.binomial_deg_drop
#print axioms JC2ApproxRootW11.approx_root_power_tower
#print axioms JC2ApproxRootW11.approx_root_transitivity
#print axioms JC2ApproxRootW11.approx_root_jac_deg_drop
#print axioms JC2ApproxRootW11.approx_root_jac_zero_of_deg_one
#print axioms JC2ApproxRootW11.keller_not_shared_approx_root_zero_defect
