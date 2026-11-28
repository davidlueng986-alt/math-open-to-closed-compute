import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Belyi Orbit Frontier for the ABC Conjecture

Self-contained Lean 4 formalization (zero `sorry`, standard axioms only) covering:
1. Fixed Squaring Orbit — Pairwise Coprimality & Exact Wieferich–Sylow Lifting Theory
2. Exact `j = 8000` CM Elliptic Twist Identity & Elementary 2-Descent Non-Divisibility
3. Generalized Degree-3 Critical Belyi Orbits (Chebyshev `T_3` with non-CM `j = 790272` twist,
   `j = 0` Lattès `[√(-3)]`, and Non-Abelian Superattracting Belyi `3x^2 - 2x^3` ABC-Refutation)
-/

namespace ABC.BelyiOrbitFrontier

/-- Radical of a natural number: product of its distinct prime divisors. -/
noncomputable def rad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

lemma rad_le_self {n : ℕ} (hn : 0 < n) : rad n ≤ n := by
  unfold rad
  exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

lemma rad_mul_le (m n : ℕ) : rad (m * n) ≤ rad m * rad n := by
  by_cases hm : m = 0
  · subst hm
    simp [rad]
    exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (rad_pos n))
  by_cases hn : n = 0
  · subst hn
    simp [rad]
    exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (rad_pos m))
  unfold rad
  rw [Nat.primeFactors_mul hm hn]
  have hsub :
      (∏ p ∈ m.primeFactors ∪ n.primeFactors, p) ∣
        (∏ p ∈ m.primeFactors, p) * (∏ p ∈ n.primeFactors, p) := by
    rw [← Finset.prod_union_inter]
    exact dvd_mul_right _ _
  exact Nat.le_of_dvd (mul_pos (rad_pos m) (rad_pos n)) hsub

/-- The ABC Conjecture (Oesterlé–Masser). -/
def ABCConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-! ## Section 1: Fixed Squaring Orbit — Pairwise Coprimality & Wieferich–Sylow Lifting -/

/-- Quadratic integer ring `ℤ[√(-D)]` represented explicitly as pairs `(re, im)`. -/
structure QuadInt (D : ℤ) where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace QuadInt

variable {D : ℤ}

def mul (x y : QuadInt D) : QuadInt D :=
  ⟨x.re * y.re - D * x.im * y.im, x.re * y.im + x.im * y.re⟩

def one : QuadInt D := ⟨1, 0⟩

def norm (x : QuadInt D) : ℤ := x.re ^ 2 + D * x.im ^ 2

def pow (x : QuadInt D) : ℕ → QuadInt D
  | 0 => one
  | n + 1 => mul (pow x n) x

lemma mul_assoc (x y z : QuadInt D) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z; simp [mul]; constructor <;> ring

lemma mul_one (x : QuadInt D) : mul x one = x := by
  cases x; simp [mul, one]

lemma norm_mul (x y : QuadInt D) : norm (mul x y) = norm x * norm y := by
  cases x; cases y; simp [norm, mul]; ring

lemma pow_add (x : QuadInt D) (m n : ℕ) : pow x (m + n) = mul (pow x m) (pow x n) := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ n ih => rw [← Nat.add_assoc, pow, ih, pow, mul_assoc]

lemma pow_mul (x : QuadInt D) (m n : ℕ) : pow x (m * n) = pow (pow x m) n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => rw [Nat.mul_succ, pow_add, ih, pow]

/-- Congruence modulo `m` on `ℤ[√(-D)]`. -/
def ModEq (m : ℤ) (x y : QuadInt D) : Prop :=
  m ∣ (x.re - y.re) ∧ m ∣ (x.im - y.im)

lemma modEq_refl (m : ℤ) (x : QuadInt D) : ModEq m x x :=
  ⟨by simp, by simp⟩

lemma modEq_symm {m : ℤ} {x y : QuadInt D} (h : ModEq m x y) : ModEq m y x := by
  refine ⟨?_, ?_⟩
  · rcases h.1 with ⟨k, hk⟩
    exact ⟨-k, by linarith⟩
  · rcases h.2 with ⟨k, hk⟩
    exact ⟨-k, by linarith⟩

lemma modEq_trans {m : ℤ} {x y z : QuadInt D} (h1 : ModEq m x y) (h2 : ModEq m y z) :
    ModEq m x z := by
  refine ⟨?_, ?_⟩
  · have := dvd_add h1.1 h2.1
    simpa [sub_add_sub_cancel] using this
  · have := dvd_add h1.2 h2.2
    simpa [sub_add_sub_cancel] using this

lemma modEq_of_dvd {m n : ℤ} {x y : QuadInt D} (hmn : m ∣ n) (h : ModEq n x y) :
    ModEq m x y :=
  ⟨dvd_trans hmn h.1, dvd_trans hmn h.2⟩

lemma modEq_mul {m : ℤ} {x₁ x₂ y₁ y₂ : QuadInt D}
    (hx : ModEq m x₁ x₂) (hy : ModEq m y₁ y₂) :
    ModEq m (mul x₁ y₁) (mul x₂ y₂) := by
  rcases hx.1 with ⟨k₁, hk₁⟩
  rcases hx.2 with ⟨k₂, hk₂⟩
  rcases hy.1 with ⟨l₁, hl₁⟩
  rcases hy.2 with ⟨l₂, hl₂⟩
  have hx1 : x₁.re = x₂.re + m * k₁ := by linarith
  have hx2 : x₁.im = x₂.im + m * k₂ := by linarith
  have hy1 : y₁.re = y₂.re + m * l₁ := by linarith
  have hy2 : y₁.im = y₂.im + m * l₂ := by linarith
  refine ⟨?_, ?_⟩
  · refine ⟨k₁ * y₂.re + x₂.re * l₁ + m * k₁ * l₁ - D * (k₂ * y₂.im + x₂.im * l₂ + m * k₂ * l₂), ?_⟩
    simp only [mul, hx1, hx2, hy1, hy2]; ring
  · refine ⟨k₁ * y₂.im + x₂.re * l₂ + m * k₁ * l₂ + k₂ * y₂.re + x₂.im * l₁ + m * k₂ * l₁, ?_⟩
    simp only [mul, hx1, hx2, hy1, hy2]; ring

lemma modEq_pow {m : ℤ} {x y : QuadInt D} (h : ModEq m x y) (n : ℕ) :
    ModEq m (pow x n) (pow y n) := by
  induction n with
  | zero => exact modEq_refl m one
  | succ n ih => exact modEq_mul ih h

/-- First-order binomial expansion modulo `m^2`:
    `(u + m * y)^L ≡ u^L + L * u^(L - 1) * m * y (mod m^2)` for all `L ≥ 1`. -/
lemma pow_linear_mod_sq (u m : ℤ) (y : QuadInt D) (L : ℕ) (hL : 1 ≤ L) :
    ModEq (m ^ 2)
      (pow (⟨u + m * y.re, m * y.im⟩ : QuadInt D) L)
      ⟨u ^ L + (L : ℤ) * u ^ (L - 1) * m * y.re, (L : ℤ) * u ^ (L - 1) * m * y.im⟩ := by
  induction L with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [pow, mul, one, Nat.cast_one, Nat.sub_self, _root_.pow_zero, _root_.pow_one]
      refine ⟨⟨0, by ring⟩, ⟨0, by ring⟩⟩
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have hih := ih hk
      rcases hih.1 with ⟨r₁, hr₁⟩
      rcases hih.2 with ⟨r₂, hr₂⟩
      set x : QuadInt D := ⟨u + m * y.re, m * y.im⟩
      have hre : (pow x (k + 1)).re =
          u ^ (k + 1) + ((k + 1 : ℕ) : ℤ) * u ^ k * m * y.re + m ^ 2 * r₁ := by
        simpa using eq_add_of_sub_eq hr₁
      have him : (pow x (k + 1)).im =
          ((k + 1 : ℕ) : ℤ) * u ^ k * m * y.im + m ^ 2 * r₂ := by
        simpa using eq_add_of_sub_eq hr₂
      refine ⟨?_, ?_⟩
      · refine ⟨((k + 1 : ℕ) : ℤ) * u ^ k * y.re ^ 2 + r₁ * u + m * r₁ * y.re -
          D * (((k + 1 : ℕ) : ℤ) * u ^ k * y.im ^ 2 + m * r₂ * y.im), ?_⟩
        change (mul (pow x (k + 1)) x).re -
            (u ^ (k + 2) + ((k + 2 : ℕ) : ℤ) * u ^ (k + 1) * m * y.re) = _
        simp only [mul, x, hre, him]
        push_cast
        ring
      · refine ⟨((k + 1 : ℕ) : ℤ) * u ^ k * y.re * y.im + m * r₁ * y.im +
          ((k + 1 : ℕ) : ℤ) * u ^ k * y.im * y.re + r₂ * u + m * r₂ * y.re, ?_⟩
        change (mul (pow x (k + 1)) x).im -
            (((k + 2 : ℕ) : ℤ) * u ^ (k + 1) * m * y.im) = _
        simp only [mul, x, hre, him]
        push_cast
        ring

/-- Exact `p`-adic lifting in `ℤ[√(-D)]`: if `p` is prime, `p ∤ u`, `p ∤ L`, `x ≡ u (mod p)`,
    and `x^L ≡ u^L (mod p^e)`, then `x ≡ u (mod p^e)`. -/
lemma padic_lift_cancel {p : ℕ} (hp : p.Prime) {u : ℤ} {L e : ℕ}
    (hu : ¬ ((p : ℤ) ∣ u)) (hL : ¬ ((p : ℤ) ∣ (L : ℤ))) (he : 1 ≤ e)
    {x : QuadInt D} (h1 : ModEq (p : ℤ) x ⟨u, 0⟩)
    (hpow : ModEq ((p : ℤ) ^ e) (pow x L) ⟨u ^ L, 0⟩) :
    ModEq ((p : ℤ) ^ e) x ⟨u, 0⟩ := by
  have hLpos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0
    exact hL (by simp)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp.pos
  induction e with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using h1
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hpow_prev : ModEq ((p : ℤ) ^ (m + 1)) (pow x L) ⟨u ^ L, 0⟩ :=
        modEq_of_dvd (pow_dvd_pow (p : ℤ) (by omega)) hpow
      have hprev : ModEq ((p : ℤ) ^ (m + 1)) x ⟨u, 0⟩ := ih hm1 hpow_prev
      rcases hprev.1 with ⟨y₁, hy₁⟩
      rcases hprev.2 with ⟨y₂, hy₂⟩
      set M : ℤ := (p : ℤ) ^ (m + 1)
      have hx_eq : x = ⟨u + M * y₁, M * y₂⟩ := by
        cases x
        simp only [QuadInt.mk.injEq] at *
        exact ⟨by linarith, by linarith⟩
      have hlin := pow_linear_mod_sq (D := D) u M ⟨y₁, y₂⟩ L hLpos
      rw [← hx_eq] at hlin
      have hM2_dvd : (p : ℤ) ^ (m + 2) ∣ M ^ 2 := by
        have : M ^ 2 = (p : ℤ) ^ (2 * (m + 1)) := by
          dsimp [M]; rw [← _root_.pow_mul]; ring_nf
        rw [this]
        exact pow_dvd_pow (p : ℤ) (by omega)
      have hlin' : ModEq ((p : ℤ) ^ (m + 2)) (pow x L)
          ⟨u ^ L + (L : ℤ) * u ^ (L - 1) * M * y₁, (L : ℤ) * u ^ (L - 1) * M * y₂⟩ :=
        modEq_of_dvd hM2_dvd hlin
      have hdiff := modEq_trans (modEq_symm hlin') hpow
      have hM_ne : M ≠ 0 := pow_ne_zero _ (ne_of_gt hp_pos)
      have hre_dvd : (p : ℤ) ∣ (L : ℤ) * u ^ (L - 1) * y₁ := by
        rcases hdiff.1 with ⟨q, hq⟩
        refine ⟨-q, ?_⟩
        have h1 : (p : ℤ) ^ (m + 2) = M * (p : ℤ) := by dsimp [M]; ring
        rw [h1] at hq
        have h2 : M * ((L : ℤ) * u ^ (L - 1) * y₁) = M * ((p : ℤ) * (-q)) := by linarith
        exact mul_left_cancel₀ hM_ne h2
      have him_dvd : (p : ℤ) ∣ (L : ℤ) * u ^ (L - 1) * y₂ := by
        rcases hdiff.2 with ⟨q, hq⟩
        refine ⟨-q, ?_⟩
        have h1 : (p : ℤ) ^ (m + 2) = M * (p : ℤ) := by dsimp [M]; ring
        rw [h1] at hq
        have h2 : M * ((L : ℤ) * u ^ (L - 1) * y₂) = M * ((p : ℤ) * (-q)) := by linarith
        exact mul_left_cancel₀ hM_ne h2
      have hcoeff : ¬ ((p : ℤ) ∣ (L : ℤ) * u ^ (L - 1)) := by
        intro h
        rcases hp_int.dvd_or_dvd h with h1 | h2
        · exact hL h1
        · exact hu (hp_int.dvd_of_dvd_pow h2)
      have hy1_dvd : (p : ℤ) ∣ y₁ := by
        rcases hp_int.dvd_or_dvd hre_dvd with h1 | h2
        · exact (hcoeff h1).elim
        · exact h2
      have hy2_dvd : (p : ℤ) ∣ y₂ := by
        rcases hp_int.dvd_or_dvd him_dvd with h1 | h2
        · exact (hcoeff h1).elim
        · exact h2
      rcases hy1_dvd with ⟨z₁, hz₁⟩
      rcases hy2_dvd with ⟨z₂, hz₂⟩
      refine ⟨⟨z₁, ?_⟩, ⟨z₂, ?_⟩⟩
      · rw [hx_eq]; dsimp [M]; rw [hz₁]; ring
      · rw [hx_eq]; dsimp [M]; rw [hz₂]; ring

end QuadInt

lemma prime_pow_dvd_of_dvd_mul_left {p a b : ℤ} (hp : Prime p) (ha : ¬ p ∣ a) :
    ∀ e : ℕ, p ^ e ∣ a * b → p ^ e ∣ b := by
  intro e
  induction e generalizing b with
  | zero => intro _; exact one_dvd b
  | succ k ih =>
    intro h
    have hp_ab : p ∣ a * b := dvd_trans (dvd_pow_self p (Nat.succ_ne_zero k)) h
    have hp_b : p ∣ b := (hp.dvd_or_dvd hp_ab).resolve_left ha
    rcases hp_b with ⟨r, hr⟩
    rw [hr] at h ⊢
    have h' : p ^ k ∣ a * r := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hne : p ≠ 0 := hp.ne_zero
      have hmul : p * (a * r) = p * (p ^ k * q) := by
        calc p * (a * r) = a * (p * r) := by ring
          _ = p ^ (k + 1) * q := hq
          _ = p * (p ^ k * q) := by rw [pow_succ]; ring
      exact mul_left_cancel₀ hne hmul
    rcases ih h' with ⟨q, hq⟩
    exact ⟨q, by rw [hq, pow_succ]; ring⟩

/-- Fixed squaring orbit `(d_j, c_j)` generated from seed `(a₀, b₀)` with `c₀ = a₀ + b₀`, `d₀ = a₀ - b₀`. -/
def sqOrbit (a₀ b₀ : ℤ) : ℕ → ℤ × ℤ
  | 0 => (a₀ - b₀, a₀ + b₀)
  | j + 1 =>
    let (d, c) := sqOrbit a₀ b₀ j
    (2 * d ^ 2 - c ^ 2, c ^ 2)

lemma sqOrbit_c (a₀ b₀ : ℤ) (j : ℕ) : (sqOrbit a₀ b₀ j).2 = (a₀ + b₀) ^ (2 ^ j) := by
  induction j with
  | zero => simp [sqOrbit]
  | succ j ih =>
    simp only [sqOrbit, ih]
    rw [← pow_mul, pow_succ]

/-- Exact Lucas–Fermat representation: `α₀^(2^j)` has real part `d_j` and norm `c_j^2`. -/
theorem squaring_lucas_norm (a₀ b₀ : ℤ) (j : ℕ) :
    let α₀ : QuadInt (a₀ * b₀) := ⟨a₀ - b₀, 2⟩
    (QuadInt.pow α₀ (2 ^ j)).re = (sqOrbit a₀ b₀ j).1 ∧
    QuadInt.norm (QuadInt.pow α₀ (2 ^ j)) = (sqOrbit a₀ b₀ j).2 ^ 2 := by
  induction j with
  | zero =>
    simp only [sqOrbit, pow_zero, QuadInt.pow, QuadInt.mul, QuadInt.one, QuadInt.norm]
    constructor <;> ring
  | succ j ih =>
    rcases ih with ⟨hre, hnorm⟩
    set α₀ : QuadInt (a₀ * b₀) := ⟨a₀ - b₀, 2⟩
    have hpow2 : QuadInt.pow α₀ (2 ^ (j + 1)) =
        QuadInt.mul (QuadInt.pow α₀ (2 ^ j)) (QuadInt.pow α₀ (2 ^ j)) := by
      rw [pow_succ, mul_two, QuadInt.pow_add]
    rw [hpow2]
    constructor
    · simp only [QuadInt.mul, sqOrbit]
      have hD : a₀ * b₀ * (QuadInt.pow α₀ (2 ^ j)).im ^ 2 =
          (sqOrbit a₀ b₀ j).2 ^ 2 - (sqOrbit a₀ b₀ j).1 ^ 2 := by
        unfold QuadInt.norm at hnorm
        linarith [hre, hnorm]
      calc (QuadInt.pow α₀ (2 ^ j)).re * (QuadInt.pow α₀ (2 ^ j)).re -
              a₀ * b₀ * (QuadInt.pow α₀ (2 ^ j)).im * (QuadInt.pow α₀ (2 ^ j)).im
          = (sqOrbit a₀ b₀ j).1 ^ 2 - a₀ * b₀ * (QuadInt.pow α₀ (2 ^ j)).im ^ 2 := by
              rw [hre]; ring
        _ = 2 * (sqOrbit a₀ b₀ j).1 ^ 2 - (sqOrbit a₀ b₀ j).2 ^ 2 := by linarith
    · rw [QuadInt.norm_mul, hnorm]
      simp only [sqOrbit]
      ring

/-- Pairwise coprimality of orbit differences: any prime dividing `d_j` and not dividing `c_j`
    cannot divide `d_k` for any `k > j`. -/
theorem squaring_diff_coprime (a₀ b₀ : ℤ) {p : ℤ} (hp : Prime p) (j : ℕ)
    (hd : p ∣ (sqOrbit a₀ b₀ j).1) (hc : ¬ p ∣ (sqOrbit a₀ b₀ j).2) :
    ∀ m : ℕ, 1 ≤ m → ¬ p ∣ (sqOrbit a₀ b₀ (j + m)).1 := by
  have hstep1 : p ∣ (sqOrbit a₀ b₀ (j + 1)).1 + (sqOrbit a₀ b₀ j).2 ^ 2 := by
    simp only [sqOrbit]
    have : 2 * (sqOrbit a₀ b₀ j).1 ^ 2 - (sqOrbit a₀ b₀ j).2 ^ 2 + (sqOrbit a₀ b₀ j).2 ^ 2 =
        2 * (sqOrbit a₀ b₀ j).1 ^ 2 := by ring
    rw [this]
    exact dvd_mul_of_dvd_right (dvd_pow hd (by omega)) 2
  have hstep_ge2 : ∀ t : ℕ, p ∣ (sqOrbit a₀ b₀ (j + 2 + t)).1 - (sqOrbit a₀ b₀ (j + 2 + t)).2 := by
    intro t
    induction t with
    | zero =>
      simp only [Nat.add_zero, sqOrbit]
      rcases hstep1 with ⟨k, hk⟩
      have h1 : (sqOrbit a₀ b₀ (j + 1)).1 = p * k - (sqOrbit a₀ b₀ j).2 ^ 2 := by linarith
      have h2 : (sqOrbit a₀ b₀ (j + 1)).2 = (sqOrbit a₀ b₀ j).2 ^ 2 := by simp [sqOrbit]
      refine ⟨2 * p * k ^ 2 - 4 * k * (sqOrbit a₀ b₀ j).2 ^ 2, ?_⟩
      rw [h1, h2]; ring
    | succ t iht =>
      have h_idx : j + 2 + (t + 1) = (j + 2 + t) + 1 := by omega
      rw [h_idx]
      simp only [sqOrbit]
      rcases iht with ⟨k, hk⟩
      have h1 : (sqOrbit a₀ b₀ (j + 2 + t)).1 = (sqOrbit a₀ b₀ (j + 2 + t)).2 + p * k := by linarith
      refine ⟨2 * p * k ^ 2 + 4 * k * (sqOrbit a₀ b₀ (j + 2 + t)).2, ?_⟩
      rw [h1]; ring
  intro m hm hdiv
  cases m with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      have hsub : p ∣ (sqOrbit a₀ b₀ j).2 ^ 2 := by
        have := dvd_sub hstep1 hdiv
        simpa using this
      exact hc (hp.dvd_of_dvd_pow hsub)
    | succ t =>
      have h_idx : j + (t + 2) = j + 2 + t := by omega
      rw [h_idx] at hdiv
      have hsub : p ∣ (sqOrbit a₀ b₀ (j + 2 + t)).2 := by
        have := dvd_sub hdiv (hstep_ge2 t)
        simpa using this
      rw [sqOrbit_c] at hsub
      have hc0 : p ∣ a₀ + b₀ := hp.dvd_of_dvd_pow hsub
      have hcj : p ∣ (sqOrbit a₀ b₀ j).2 := by
        rw [sqOrbit_c]
        exact dvd_pow hc0 (by positivity)
      exact hc hcj

/-- Exact Wieferich–Sylow Lifting Criterion for the fixed squaring orbit:
    for any odd prime `p ∤ c_0`, `e ≥ 1`, and `L ≥ 1` with `p ∤ L`, if `p ∣ d_j`, then
    `p^e ∣ d_j ↔ α₀^(2^(j+1) * L) ≡ ((-c_j^2)^L, 0) (mod p^e)` in `ℤ[√(-a₀ b₀)]`. -/
theorem squaring_wieferich_lift_iff (a₀ b₀ : ℤ) {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hc0 : ¬ ((p : ℤ) ∣ a₀ + b₀)) (j e L : ℕ) (he : 1 ≤ e)
    (hL : ¬ ((p : ℤ) ∣ (L : ℤ))) (hd1 : (p : ℤ) ∣ (sqOrbit a₀ b₀ j).1) :
    ((p : ℤ) ^ e ∣ (sqOrbit a₀ b₀ j).1) ↔
      QuadInt.ModEq ((p : ℤ) ^ e)
        (QuadInt.pow (⟨a₀ - b₀, 2⟩ : QuadInt (a₀ * b₀)) (2 ^ (j + 1) * L))
        ⟨(-(sqOrbit a₀ b₀ j).2 ^ 2) ^ L, 0⟩ := by
  set α₀ : QuadInt (a₀ * b₀) := ⟨a₀ - b₀, 2⟩
  set β : QuadInt (a₀ * b₀) := QuadInt.pow α₀ (2 ^ j)
  set γ : QuadInt (a₀ * b₀) := QuadInt.pow α₀ (2 ^ (j + 1))
  set u : ℤ := -(sqOrbit a₀ b₀ j).2 ^ 2
  have hluc := squaring_lucas_norm a₀ b₀ j
  have hβ_re : β.re = (sqOrbit a₀ b₀ j).1 := hluc.1
  have hβ_norm : β.re ^ 2 + a₀ * b₀ * β.im ^ 2 = (sqOrbit a₀ b₀ j).2 ^ 2 := hluc.2
  have hγ_eq : γ = QuadInt.mul β β := by
    dsimp [γ, β]; rw [pow_succ, mul_two, QuadInt.pow_add]
  have hγ_re : γ.re = u + 2 * β.re ^ 2 := by
    rw [hγ_eq]; simp only [QuadInt.mul]; linarith
  have hγ_im : γ.im = 2 * β.re * β.im := by
    rw [hγ_eq]; simp only [QuadInt.mul]; ring
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_not_2 : ¬ ((p : ℤ) ∣ 2) := by
    intro h2
    have h2n : p ∣ 2 := Int.natCast_dvd_natCast.mp h2
    rcases (Nat.dvd_prime Nat.prime_two).mp h2n with h1 | h2'
    · exact hp.ne_one h1
    · exact hp_odd h2'
  have hcj_ndvd : ¬ ((p : ℤ) ∣ (sqOrbit a₀ b₀ j).2) := by
    rw [sqOrbit_c]
    intro h; exact hc0 (hp_int.dvd_of_dvd_pow h)
  have hu_ndvd : ¬ ((p : ℤ) ∣ u) := by
    intro h
    have h' : (p : ℤ) ∣ (sqOrbit a₀ b₀ j).2 ^ 2 := by
      dsimp [u] at h; exact dvd_neg.mp h
    exact hcj_ndvd (hp_int.dvd_of_dvd_pow h')
  have hβ_im_ndvd : ¬ ((p : ℤ) ∣ β.im) := by
    intro him
    have h1 : (p : ℤ) ∣ β.re ^ 2 := dvd_pow (by rwa [hβ_re]) (by omega)
    have h2 : (p : ℤ) ∣ a₀ * b₀ * β.im ^ 2 := dvd_mul_of_dvd_right (dvd_pow him (by omega)) _
    have h3 : (p : ℤ) ∣ (sqOrbit a₀ b₀ j).2 ^ 2 := by rw [← hβ_norm]; exact dvd_add h1 h2
    exact hcj_ndvd (hp_int.dvd_of_dvd_pow h3)
  have hγ_mod_p : QuadInt.ModEq (p : ℤ) γ ⟨u, 0⟩ := by
    refine ⟨?_, ?_⟩
    · rw [hγ_re]; simp only [add_sub_cancel_left]
      exact dvd_mul_of_dvd_right (dvd_pow (by rwa [hβ_re]) (by omega)) 2
    · rw [hγ_im]; simp only [sub_zero]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rwa [hβ_re]) 2) β.im
  have hpow_rewrite : QuadInt.pow α₀ (2 ^ (j + 1) * L) = QuadInt.pow γ L :=
    QuadInt.pow_mul α₀ (2 ^ (j + 1)) L
  rw [hpow_rewrite]
  constructor
  · intro hde
    have hγ_mode : QuadInt.ModEq ((p : ℤ) ^ e) γ ⟨u, 0⟩ := by
      refine ⟨?_, ?_⟩
      · rw [hγ_re]; simp only [add_sub_cancel_left]
        have : (p : ℤ) ^ e ∣ β.re ^ 2 := by
          rw [hβ_re, sq]
          exact dvd_mul_of_dvd_left hde _
        exact dvd_mul_of_dvd_right this 2
      · rw [hγ_im]; simp only [sub_zero]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rwa [hβ_re]) 2) β.im
    have hpow_e := QuadInt.modEq_pow hγ_mode L
    have h_u_pow : QuadInt.pow (⟨u, 0⟩ : QuadInt (a₀ * b₀)) L = ⟨u ^ L, 0⟩ := by
      induction L with
      | zero => rfl
      | succ k ih =>
        rw [QuadInt.pow, ih]; simp [QuadInt.mul, _root_.pow_succ]
    rwa [h_u_pow] at hpow_e
  · intro hpow_e
    have hγ_mode := QuadInt.padic_lift_cancel hp hu_ndvd hL he hγ_mod_p hpow_e
    have him_e : (p : ℤ) ^ e ∣ 2 * β.re * β.im := by
      have := hγ_mode.2
      rw [hγ_im, sub_zero] at this
      exact this
    have him_e' : (p : ℤ) ^ e ∣ (2 * β.im) * β.re := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using him_e
    have h2im_ndvd : ¬ ((p : ℤ) ∣ 2 * β.im) := by
      intro h
      rcases hp_int.dvd_or_dvd h with h2 | him
      · exact hp_not_2 h2
      · exact hβ_im_ndvd him
    rw [← hβ_re]
    exact prime_pow_dvd_of_dvd_mul_left hp_int h2im_ndvd e him_e'

/-! ## Section 2: Exact `j = 8000` CM Elliptic Twist Identity & 2-Descent Non-Divisibility -/

/-- Exact 2-step squaring identity: `d_{j+2} = 8 d_j^4 - 8 d_j^2 c_j^2 + c_j^4`. -/
lemma sqOrbit_two_step (a₀ b₀ : ℤ) (j : ℕ) :
    (sqOrbit a₀ b₀ (j + 2)).1 =
      8 * (sqOrbit a₀ b₀ j).1 ^ 4 -
      8 * (sqOrbit a₀ b₀ j).1 ^ 2 * (sqOrbit a₀ b₀ j).2 ^ 2 +
      (sqOrbit a₀ b₀ j).2 ^ 4 := by
  simp only [sqOrbit]; ring

/-- Exact `j = 8000` CM elliptic twist point identity on `E^(2t) : y^2 = x^3 - 8t x^2 + 8t^2 x`. -/
theorem cm_j8000_twist_identity (d c t s : ℚ) (hc : c ≠ 0)
    (h : 8 * d ^ 4 - 8 * d ^ 2 * c ^ 2 + c ^ 4 = t * s ^ 2) :
    let D : ℚ := 2 * t
    let x : ℚ := 8 * t * d ^ 2 / c ^ 2
    let y : ℚ := 8 * t ^ 2 * d * s / c ^ 3
    y ^ 2 = x ^ 3 - 4 * D * x ^ 2 + 2 * D ^ 2 * x := by
  intro D x y
  dsimp [D, x, y]
  field_simp [hc]
  linear_combination 64 * t ^ 3 * d ^ 2 * h

/-- On `E^(D) : y^2 = x^3 - 4 D x^2 + 2 D^2 x`, the duplication x-coordinate `x([2]Q)` is
    always a rational square `((u^2 - 2 D^2) / (2 v))^2`. -/
theorem cm_j8000_double_x_sq (D u v : ℚ) (hv : v ≠ 0)
    (hQ : v ^ 2 = u ^ 3 - 4 * D * u ^ 2 + 2 * D ^ 2 * u) :
    let lam : ℚ := (3 * u ^ 2 - 8 * D * u + 2 * D ^ 2) / (2 * v)
    lam ^ 2 + 4 * D - 2 * u = ((u ^ 2 - 2 * D ^ 2) / (2 * v)) ^ 2 := by
  intro lam
  dsimp [lam]
  field_simp [hv]
  linear_combination (4 * D - 2 * u) * 4 * hQ

/-- Adding the 2-torsion point `T = (0, 0)` on `E^(D)` maps `x ↦ 2 D^2 / x`,
    so `x([2]Q + T) = 2 * (2 D v / (u^2 - 2 D^2))^2` is `2 * square`. -/
theorem cm_j8000_double_plus_tors_x (D u v : ℚ) (hv : v ≠ 0) (hnum : u ^ 2 - 2 * D ^ 2 ≠ 0) :
    2 * D ^ 2 / (((u ^ 2 - 2 * D ^ 2) / (2 * v)) ^ 2) =
      2 * (2 * D * v / (u ^ 2 - 2 * D ^ 2)) ^ 2 := by
  field_simp [hv, hnum]

/-- If an integer equals a rational square, it is an integer square. -/
lemma int_eq_rat_sq_imp_int_sq {n : ℤ} {q : ℚ} (h : (n : ℚ) = q ^ 2) :
    ∃ m : ℤ, n = m ^ 2 := by
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hq] at h
  have hmul : (n : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2 := by
    field_simp [hden_ne] at h ⊢
    linarith
  have hint : n * (q.den : ℤ) ^ 2 = q.num ^ 2 := by exact_mod_cast hmul
  have hnat : n.natAbs * q.den ^ 2 = q.num.natAbs ^ 2 := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hdvd : q.den ∣ q.num.natAbs ^ 2 := ⟨n.natAbs * q.den, by linarith⟩
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := q.reduced.symm.pow_right 2
  have hden1 : q.den = 1 := by
    have h1 : q.den = Nat.gcd q.den (q.num.natAbs ^ 2) := (Nat.gcd_eq_left hdvd).symm
    rw [hcop.gcd_eq_one] at h1
    exact h1
  refine ⟨q.num, ?_⟩
  rw [hden1] at hint
  simpa using hint

/-- Elementary 2-descent non-divisibility on `E^(2t)`:
    if `t : ℤ` is squarefree with `t ≠ 1` and `t ≠ 2`, and `d ≠ 0, c ≠ 0`, then
    `x(P) = 8 t (d/c)^2` is neither a rational square nor `2 * (rational square)`.
    Hence `P ∉ 2 E^(2t)(ℚ) + E^(2t)(ℚ)[2]`. -/
theorem cm_j8000_not_in_2E_plus_tors (t : ℤ) (ht_sf : ∀ k : ℤ, k ^ 2 ∣ t → k = 1 ∨ k = -1)
    (ht1 : t ≠ 1) (ht2 : t ≠ 2) (d c : ℚ) (hd : d ≠ 0) (hc : c ≠ 0) :
    (∀ q : ℚ, 8 * (t : ℚ) * d ^ 2 / c ^ 2 ≠ q ^ 2) ∧
    (∀ q : ℚ, 8 * (t : ℚ) * d ^ 2 / c ^ 2 ≠ 2 * q ^ 2) := by
  constructor
  · intro q hq
    have h2t : ((2 * t : ℤ) : ℚ) = (q * c / (2 * d)) ^ 2 := by
      push_cast
      field_simp [hd, hc] at hq ⊢
      linarith
    rcases int_eq_rat_sq_imp_int_sq h2t with ⟨m, hm⟩
    have hm_even : (2 : ℤ) ∣ m := by
      have h2m2 : (2 : ℤ) ∣ m ^ 2 := ⟨t, hm.symm⟩
      exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2m2
    rcases hm_even with ⟨k, hk⟩
    have htk : t = 2 * k ^ 2 := by
      have : 2 * t = 4 * k ^ 2 := by rw [hm, hk]; ring
      linarith
    have hk_unit : k = 1 ∨ k = -1 := ht_sf k ⟨2, by linarith⟩
    rcases hk_unit with rfl | rfl <;> omega
  · intro q hq
    have ht_sq : (t : ℚ) = (q * c / (2 * d)) ^ 2 := by
      field_simp [hd, hc] at hq ⊢
      linarith
    rcases int_eq_rat_sq_imp_int_sq ht_sq with ⟨m, hm⟩
    have hm_unit : m = 1 ∨ m = -1 := ht_sf m ⟨1, by linarith⟩
    rcases hm_unit with rfl | rfl <;> omega

/-! ## Section 3: Generalized Degree-3 Critical Belyi Orbits -/

/-- Degree-3 Chebyshev `T_3` Belyi identity. -/
theorem belyi_T3_identity (a b : ℤ) :
    a * (a - 3 * b) ^ 2 + b * (3 * a - b) ^ 2 = (a + b) ^ 3 := by ring

/-- 1-step non-CM `j = 790272` elliptic twist identity for the `T_3` Belyi orbit:
    writing `a = a_j, b = b_j = b_0 B^2`, `u_{j+1} = a_{j+1} - 3 b_{j+1} = t s^2`
    yields a rational point on `y^2 = x^3 - 33 D x^2 + 27 D^2 x - 3 D^3` with `D = b_0 t`. -/
theorem belyi_T3_nonCM_j790272_twist (a b b₀ B t s : ℚ) (hb₀ : b₀ ≠ 0) (hB : B ≠ 0)
    (hb : b = b₀ * B ^ 2)
    (hu : a * (a - 3 * b) ^ 2 - 3 * b * (3 * a - b) ^ 2 = t * s ^ 2) :
    let D : ℚ := b₀ * t
    let x : ℚ := D * a / b
    let y : ℚ := D ^ 2 * s / (b₀ * B ^ 3)
    y ^ 2 = x ^ 3 - 33 * D * x ^ 2 + 27 * D ^ 2 * x - 3 * D ^ 3 := by
  intro D x y
  have hbnz : b ≠ 0 := by rw [hb]; positivity
  dsimp [D, x, y]
  field_simp [hb₀, hB, hbnz]
  rw [hb] at hu ⊢
  linear_combination b₀ ^ 3 * t ^ 3 * hu

/-- Degree-3 `j = 0` Lattès `[√(-3)]` Belyi identity. -/
theorem belyi_lattes_j0_identity (a b : ℤ) :
    27 * a ^ 2 * b + (a - 8 * b) ^ 2 * (a + b) = (a + 4 * b) ^ 3 := by ring

/-- Degree-3 Non-Abelian Superattracting Belyi identity `f(x) = 3x^2 - 2x^3`. -/
theorem belyi_superattracting_identity (a b : ℕ) :
    a ^ 2 * (a + 3 * b) + b ^ 2 * (3 * a + b) = (a + b) ^ 3 := by ring

/-- The superattracting Belyi orbit `(a_j, b_j)` starting from `(a₀, b₀)`. -/
def superOrbit (a₀ b₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a₀, b₀)
  | j + 1 =>
    let (a, b) := superOrbit a₀ b₀ j
    (a ^ 2 * (a + 3 * b), b ^ 2 * (3 * a + b))

lemma superOrbit_sum (a₀ b₀ : ℕ) (j : ℕ) :
    (superOrbit a₀ b₀ j).1 + (superOrbit a₀ b₀ j).2 = (a₀ + b₀) ^ (3 ^ j) := by
  induction j with
  | zero => simp [superOrbit]
  | succ j ih =>
    simp only [superOrbit]
    rw [belyi_superattracting_identity, ih, ← pow_mul, pow_succ]

lemma superOrbit_pos {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (j : ℕ) :
    0 < (superOrbit a₀ b₀ j).1 ∧ 0 < (superOrbit a₀ b₀ j).2 := by
  induction j with
  | zero => exact ⟨ha₀, hb₀⟩
  | succ j ih =>
    rcases ih with ⟨ha, hb⟩
    simp only [superOrbit]
    exact ⟨by positivity, by positivity⟩

/-- Coprimality, parity, and mod-3 invariants for the superattracting Belyi orbit. -/
theorem superOrbit_invariants {a₀ b₀ : ℕ}
    (hcop : Nat.Coprime a₀ b₀) (hpar : 2 ∣ a₀ * b₀) (h3 : ¬ 3 ∣ a₀ * b₀) (j : ℕ) :
    Nat.Coprime (superOrbit a₀ b₀ j).1 (superOrbit a₀ b₀ j).2 ∧
    2 ∣ (superOrbit a₀ b₀ j).1 * (superOrbit a₀ b₀ j).2 ∧
    ¬ 3 ∣ (superOrbit a₀ b₀ j).1 * (superOrbit a₀ b₀ j).2 := by
  induction j with
  | zero => exact ⟨hcop, hpar, h3⟩
  | succ j ih =>
    rcases ih with ⟨hcop_j, hpar_j, h3_j⟩
    set a := (superOrbit a₀ b₀ j).1
    set b := (superOrbit a₀ b₀ j).2
    have h3a : ¬ 3 ∣ a := fun h => h3_j (dvd_mul_of_dvd_left h b)
    have h3b : ¬ 3 ∣ b := fun h => h3_j (dvd_mul_of_dvd_right h a)
    have h_odd_u : ¬ 2 ∣ (a + 3 * b) := by
      rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp hpar_j with h2a | h2b
      · have h2nb : ¬ 2 ∣ b := fun h => by
          have : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h
          rw [hcop_j.gcd_eq_one] at this; omega
        omega
      · have h2na : ¬ 2 ∣ a := fun h => by
          have : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h h2b
          rw [hcop_j.gcd_eq_one] at this; omega
        omega
    have hcop_next : Nat.Coprime (a ^ 2 * (a + 3 * b)) (b ^ 2 * (3 * a + b)) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      rcases Nat.exists_prime_and_dvd hne with ⟨p, hp, hpd⟩
      have hp1 : p ∣ a ^ 2 * (a + 3 * b) := dvd_trans hpd (Nat.gcd_dvd_left _ _)
      have hp2 : p ∣ b ^ 2 * (3 * a + b) := dvd_trans hpd (Nat.gcd_dvd_right _ _)
      have hpa_or : p ∣ a ∨ p ∣ (a + 3 * b) := by
        rcases hp.dvd_mul.mp hp1 with h | h
        · exact Or.inl (hp.dvd_of_dvd_pow h)
        · exact Or.inr h
      have hpb_or : p ∣ b ∨ p ∣ (3 * a + b) := by
        rcases hp.dvd_mul.mp hp2 with h | h
        · exact Or.inl (hp.dvd_of_dvd_pow h)
        · exact Or.inr h
      have h_no_ab : ¬ (p ∣ a ∧ p ∣ b) := by
        rintro ⟨ha, hb⟩
        have : p ∣ 1 := hcop_j.gcd_eq_one ▸ Nat.dvd_gcd ha hb
        exact hp.not_dvd_one this
      rcases hpa_or with hpa | hpu <;> rcases hpb_or with hpb | hpv
      · exact h_no_ab ⟨hpa, hpb⟩
      · have hp3a : p ∣ 3 * a := dvd_mul_of_dvd_right hpa 3
        exact h_no_ab ⟨hpa, (Nat.dvd_add_right hp3a).mp hpv⟩
      · have hp3b : p ∣ 3 * b := dvd_mul_of_dvd_right hpb 3
        exact h_no_ab ⟨(Nat.dvd_add_left hp3b).mp hpu, hpb⟩
      · have hp8b : p ∣ 8 * b := by
          have h1 : p ∣ 3 * (a + 3 * b) := dvd_mul_of_dvd_right hpu 3
          have heq : 3 * (a + 3 * b) = (3 * a + b) + 8 * b := by ring
          rw [heq] at h1
          exact (Nat.dvd_add_right hpv).mp h1
        have hp8a : p ∣ 8 * a := by
          have h1 : p ∣ 3 * (3 * a + b) := dvd_mul_of_dvd_right hpv 3
          have heq : 3 * (3 * a + b) = (a + 3 * b) + 8 * a := by ring
          rw [heq] at h1
          exact (Nat.dvd_add_right hpu).mp h1
        have hp8 : p ∣ 8 := by
          rcases hp.dvd_mul.mp hp8a with h8 | ha
          · exact h8
          · rcases hp.dvd_mul.mp hp8b with h8 | hb
            · exact h8
            · exact (h_no_ab ⟨ha, hb⟩).elim
        have hp2 : p = 2 := by
          have : p ∣ 2 ^ 3 := by simpa using hp8
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow this)
        subst hp2
        exact h_odd_u hpu
    have hpar_next : 2 ∣ (a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) := by
      have : (a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) =
          (a * b) * (a * b * (a + 3 * b) * (3 * a + b)) := by ring
      rw [this]
      exact dvd_mul_of_dvd_left hpar_j _
    have h3_next : ¬ 3 ∣ (a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) := by
      intro h3d
      have h3u : ¬ 3 ∣ (a + 3 * b) := fun h => h3a ((Nat.dvd_add_left (dvd_mul_right 3 b)).mp h)
      have h3v : ¬ 3 ∣ (3 * a + b) := fun h => h3b ((Nat.dvd_add_right (dvd_mul_right 3 a)).mp h)
      rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h3d with h1 | h2
      · rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h1 with h1a | h1u
        · exact h3a (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h1a)
        · exact h3u h1u
      · rcases Nat.Prime.dvd_mul Nat.prime_three |>.mp h2 with h2b | h2v
        · exact h3b (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2b)
        · exact h3v h2v
    exact ⟨hcop_next, hpar_next, h3_next⟩

/-- Radical recurrence along the superattracting Belyi orbit. -/
lemma superOrbit_rad_step (a b : ℕ) :
    rad ((a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) * ((a + b) ^ 3)) ≤
      rad (a * b * (a + b)) * rad (a + 3 * b) * rad (3 * a + b) := by
  have heq :
      (a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) * ((a + b) ^ 3) =
        ((a * b * (a + b)) ^ 2 * (a + b)) * ((a + 3 * b) * (3 * a + b)) := by ring
  rw [heq]
  have h1 := rad_mul_le ((a * b * (a + b)) ^ 2 * (a + b)) ((a + 3 * b) * (3 * a + b))
  have h2 : rad ((a * b * (a + b)) ^ 2 * (a + b)) ≤ rad (a * b * (a + b)) := by
    by_cases h0 : a * b * (a + b) = 0
    · have : (a * b * (a + b)) ^ 2 * (a + b) = 0 := by rw [h0]; simp
      rw [h0, this]
    · unfold rad
      apply Nat.le_of_dvd (Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos))
      apply Finset.prod_dvd_prod_of_subset
      intro p hp
      rw [Nat.mem_primeFactors] at hp ⊢
      refine ⟨hp.1, ?_, h0⟩
      rcases hp.1.dvd_mul.mp hp.2.1 with h | h
      · exact hp.1.dvd_of_dvd_pow h
      · exact dvd_mul_of_dvd_right h (a * b)
  have h3 := rad_mul_le (a + 3 * b) (3 * a + b)
  calc rad (((a * b * (a + b)) ^ 2 * (a + b)) * ((a + 3 * b) * (3 * a + b)))
      ≤ rad ((a * b * (a + b)) ^ 2 * (a + b)) * rad ((a + 3 * b) * (3 * a + b)) := h1
    _ ≤ rad (a * b * (a + b)) * (rad (a + 3 * b) * rad (3 * a + b)) := Nat.mul_le_mul h2 h3
    _ = rad (a * b * (a + b)) * rad (a + 3 * b) * rad (3 * a + b) := by ring

/-- AM–GM bound on the new factor product: `(a + 3b)(3a + b) ≤ 4(a + b)^2`. -/
lemma superOrbit_new_prod_le (a b : ℕ) :
    (a + 3 * b) * (3 * a + b) ≤ 4 * (a + b) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((a : ℤ) - (b : ℤ))]

/-- Repeated prime mass factor at step `m` of the superattracting Belyi orbit. -/
noncomputable def superRepMass (a₀ b₀ m : ℕ) : ℝ :=
  let (a, b) := superOrbit a₀ b₀ m
  (((a + 3 * b) * (3 * a + b) : ℕ) : ℝ) / ((rad (a + 3 * b) * rad (3 * a + b) : ℕ) : ℝ)

lemma one_le_superRepMass {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (m : ℕ) :
    1 ≤ superRepMass a₀ b₀ m := by
  unfold superRepMass
  rcases superOrbit_pos ha₀ hb₀ m with ⟨ha, hb⟩
  set a := (superOrbit a₀ b₀ m).1
  set b := (superOrbit a₀ b₀ m).2
  have hden_pos : (0 : ℝ) < ((rad (a + 3 * b) * rad (3 * a + b) : ℕ) : ℝ) := by
    exact_mod_cast mul_pos (rad_pos _) (rad_pos _)
  rw [one_le_div hden_pos]
  exact_mod_cast Nat.mul_le_mul (rad_le_self (by omega)) (rad_le_self (by omega))

/-- Cumulative radical–mass inequality along the superattracting Belyi orbit. -/
theorem superOrbit_rad_mass_bound {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (j : ℕ) :
    let (a, b) := superOrbit a₀ b₀ j
    (rad (a * b * (a + b)) : ℝ) * (∏ m ∈ Finset.range j, superRepMass a₀ b₀ m) * ((a₀ + b₀ : ℕ) : ℝ) ≤
      (rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) * (4 : ℝ) ^ j * ((a + b : ℕ) : ℝ) := by
  induction j with
  | zero =>
    simp [superOrbit]
  | succ j ih =>
    set a := (superOrbit a₀ b₀ j).1
    set b := (superOrbit a₀ b₀ j).2
    have hstep : (rad ((a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) *
        ((a ^ 2 * (a + 3 * b)) + (b ^ 2 * (3 * a + b)))) : ℝ) ≤
        (rad (a * b * (a + b)) : ℝ) * (rad (a + 3 * b) : ℝ) * (rad (3 * a + b) : ℝ) := by
      rw [belyi_superattracting_identity]
      exact_mod_cast superOrbit_rad_step a b
    have hmass_prod :
        (rad (a + 3 * b) : ℝ) * (rad (3 * a + b) : ℝ) * superRepMass a₀ b₀ j =
          (((a + 3 * b) * (3 * a + b) : ℕ) : ℝ) := by
      unfold superRepMass
      have hden_ne : ((rad (a + 3 * b) * rad (3 * a + b) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast ne_of_gt (mul_pos (rad_pos _) (rad_pos _))
      push_cast at hden_ne ⊢
      field_simp [hden_ne]
    have hprod_nonneg : 0 ≤ ∏ m ∈ Finset.range j, superRepMass a₀ b₀ m :=
      Finset.prod_nonneg (fun m _ => le_trans zero_le_one (one_le_superRepMass ha₀ hb₀ m))
    have hmass_nonneg : 0 ≤ superRepMass a₀ b₀ j :=
      le_trans zero_le_one (one_le_superRepMass ha₀ hb₀ j)
    have hc0_nonneg : (0 : ℝ) ≤ ((a₀ + b₀ : ℕ) : ℝ) := by positivity
    have h4 : (((a + 3 * b) * (3 * a + b) : ℕ) : ℝ) ≤ 4 * ((a + b : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast superOrbit_new_prod_le a b
    change (rad ((a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) *
        ((a ^ 2 * (a + 3 * b)) + (b ^ 2 * (3 * a + b)))) : ℝ) *
        (∏ m ∈ Finset.range (j + 1), superRepMass a₀ b₀ m) * ((a₀ + b₀ : ℕ) : ℝ) ≤
      (rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) * (4 : ℝ) ^ (j + 1) *
        (((a ^ 2 * (a + 3 * b)) + (b ^ 2 * (3 * a + b)) : ℕ) : ℝ)
    rw [Finset.prod_range_succ]
    calc (rad ((a ^ 2 * (a + 3 * b)) * (b ^ 2 * (3 * a + b)) *
            ((a ^ 2 * (a + 3 * b)) + (b ^ 2 * (3 * a + b)))) : ℝ) *
            ((∏ m ∈ Finset.range j, superRepMass a₀ b₀ m) * superRepMass a₀ b₀ j) *
            ((a₀ + b₀ : ℕ) : ℝ)
        ≤ ((rad (a * b * (a + b)) : ℝ) * (rad (a + 3 * b) : ℝ) * (rad (3 * a + b) : ℝ)) *
            ((∏ m ∈ Finset.range j, superRepMass a₀ b₀ m) * superRepMass a₀ b₀ j) *
            ((a₀ + b₀ : ℕ) : ℝ) := by
          gcongr
      _ = ((rad (a * b * (a + b)) : ℝ) * (∏ m ∈ Finset.range j, superRepMass a₀ b₀ m) *
            ((a₀ + b₀ : ℕ) : ℝ)) *
            ((rad (a + 3 * b) : ℝ) * (rad (3 * a + b) : ℝ) * superRepMass a₀ b₀ j) := by ring
      _ = ((rad (a * b * (a + b)) : ℝ) * (∏ m ∈ Finset.range j, superRepMass a₀ b₀ m) *
            ((a₀ + b₀ : ℕ) : ℝ)) *
            (((a + 3 * b) * (3 * a + b) : ℕ) : ℝ) := by rw [hmass_prod]
      _ ≤ ((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) * (4 : ℝ) ^ j * ((a + b : ℕ) : ℝ)) *
            (4 * ((a + b : ℕ) : ℝ) ^ 2) := by
          gcongr
      _ = (rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) * (4 : ℝ) ^ (j + 1) *
            (((a + b) ^ 3 : ℕ) : ℝ) := by push_cast; ring
      _ = (rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) * (4 : ℝ) ^ (j + 1) *
            (((a ^ 2 * (a + 3 * b)) + (b ^ 2 * (3 * a + b)) : ℕ) : ℝ) := by
          rw [belyi_superattracting_identity]

/-- Main Degree-3 Non-Abelian Belyi ABC-Refutation Theorem:
    if a coprime seed `(a₀, b₀)` with `2 ∣ a₀ b₀` and `3 ∤ a₀ b₀` has frequent exponential
    repeated prime mass along the superattracting Belyi orbit `f(x) = 3x^2 - 2x^3`,
    then `¬ ABCConjecture`. -/
theorem abc_false_of_frequent_superattracting_repeatedMass
    {a₀ b₀ : ℕ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀)
    (hcop : Nat.Coprime a₀ b₀) (hpar : 2 ∣ a₀ * b₀) (h3 : ¬ 3 ∣ a₀ * b₀)
    (hfreq : ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ j : ℕ, N ≤ j ∧
      (((a₀ + b₀) ^ (3 ^ j) : ℕ) : ℝ) ^ δ ≤ ∏ m ∈ Finset.range j, superRepMass a₀ b₀ m) :
    ¬ ABCConjecture := by
  intro habc
  rcases hfreq with ⟨δ, hδ_pos, hfreq⟩
  set η : ℝ := min δ (1 / 2)
  have hη_pos : 0 < η := lt_min hδ_pos (by norm_num)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  set ε : ℝ := η / 4
  have hε_pos : 0 < ε := by positivity
  rcases habc ε hε_pos with ⟨K, hK_pos, hK⟩
  have hc0_ge2 : 2 ≤ a₀ + b₀ := by omega
  have hc0_pos : (0 : ℝ) < ((a₀ + b₀ : ℕ) : ℝ) := by positivity
  set C₀ : ℝ := max 1 (K * ((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) ^ (1 + ε))
  have hr_gt1 : (1 : ℝ) < (2 : ℝ) ^ (η / 2) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  rcases exists_pow_gt hr_gt1 (max C₀ 16) with ⟨B, hB⟩
  have h_pow3 : ∀ n : ℕ, 4 ≤ n → 2 * n * n ≤ 3 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk4 : k < 4
      · have hk3 : k = 3 := by omega
        subst hk3; norm_num
      · have hk : 4 ≤ k := by omega
        have ihk := ih hk
        have hstep : 2 * (k + 1) * (k + 1) ≤ 3 * (2 * k * k) := by nlinarith
        rw [pow_succ]; nlinarith
  rcases hfreq (B + 4) with ⟨j, hjN, hj_mass⟩
  set a := (superOrbit a₀ b₀ j).1
  set b := (superOrbit a₀ b₀ j).2
  set c := a + b
  have hc_eq : c = (a₀ + b₀) ^ (3 ^ j) := superOrbit_sum a₀ b₀ j
  have hpos_ab := superOrbit_pos ha₀ hb₀ j
  have hinv_ab := superOrbit_invariants hcop hpar h3 j
  have habc_j := hK a b c hpos_ab.1 hpos_ab.2 rfl hinv_ab.1
  have hbound_j := superOrbit_rad_mass_bound ha₀ hb₀ j
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by
    have : 1 ≤ c := by omega
    exact_mod_cast this
  have hmass_ge : (c : ℝ) ^ η ≤ ∏ m ∈ Finset.range j, superRepMass a₀ b₀ m := by
    rw [hc_eq]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hc_ge1 hη_le_δ) hj_mass
  have hrad_le : (rad (a * b * c) : ℝ) ≤
      ((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) * (4 : ℝ) ^ j * (c : ℝ) ^ (1 - η) := by
    have h1 : (rad (a * b * c) : ℝ) * (c : ℝ) ^ η * ((a₀ + b₀ : ℕ) : ℝ) ≤
        (rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) * (4 : ℝ) ^ j * (c : ℝ) := by
      calc (rad (a * b * c) : ℝ) * (c : ℝ) ^ η * ((a₀ + b₀ : ℕ) : ℝ)
          ≤ (rad (a * b * c) : ℝ) * (∏ m ∈ Finset.range j, superRepMass a₀ b₀ m) *
              ((a₀ + b₀ : ℕ) : ℝ) := by gcongr
        _ ≤ (rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) * (4 : ℝ) ^ j * (c : ℝ) := hbound_j
    have h2 : (c : ℝ) = (c : ℝ) ^ (1 - η) * (c : ℝ) ^ η := by
      rw [← Real.rpow_add hc_pos]; simp
    have h3' : (rad (a * b * c) : ℝ) * ((c : ℝ) ^ η * ((a₀ + b₀ : ℕ) : ℝ)) ≤
        (((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) * (4 : ℝ) ^ j * (c : ℝ) ^ (1 - η)) *
          ((c : ℝ) ^ η * ((a₀ + b₀ : ℕ) : ℝ)) := by
      have hc0_ne : ((a₀ + b₀ : ℕ) : ℝ) ≠ 0 := ne_of_gt hc0_pos
      calc (rad (a * b * c) : ℝ) * ((c : ℝ) ^ η * ((a₀ + b₀ : ℕ) : ℝ))
          = (rad (a * b * c) : ℝ) * (c : ℝ) ^ η * ((a₀ + b₀ : ℕ) : ℝ) := by ring
        _ ≤ (rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) * (4 : ℝ) ^ j * (c : ℝ) := h1
        _ = (rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) * (4 : ℝ) ^ j * ((c : ℝ) ^ (1 - η) * (c : ℝ) ^ η) := by rw [h2]
        _ = (((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) * (4 : ℝ) ^ j * (c : ℝ) ^ (1 - η)) *
              ((c : ℝ) ^ η * ((a₀ + b₀ : ℕ) : ℝ)) := by field_simp [hc0_ne]
    exact le_of_mul_le_mul_right h3' (mul_pos (Real.rpow_pos_of_pos hc_pos η) hc0_pos)
  have h1e_pos : (0 : ℝ) ≤ 1 + ε := by positivity
  have h1e_le2 : 1 + ε ≤ 2 := by dsimp [ε]; linarith
  have h4j_pow : ((4 : ℝ) ^ j) ^ (1 + ε) ≤ (4 : ℝ) ^ (2 * j) := by
    have h4j_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    calc ((4 : ℝ) ^ j) ^ (1 + ε) ≤ ((4 : ℝ) ^ j) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h4j_ge1 h1e_le2
      _ = ((4 : ℝ) ^ j) ^ (2 : ℕ) := Real.rpow_two _
      _ = (4 : ℝ) ^ (2 * j) := by rw [← pow_mul, mul_comm]
  have hrad_pow : (rad (a * b * c) : ℝ) ^ (1 + ε) ≤
      (((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) ^ (1 + ε)) *
        (4 : ℝ) ^ (2 * j) * (c : ℝ) ^ ((1 - η) * (1 + ε)) := by
    have h_nonneg1 : 0 ≤ (rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ) := by positivity
    have h_nonneg2 : 0 ≤ (4 : ℝ) ^ j := by positivity
    have h_nonneg3 : 0 ≤ (c : ℝ) ^ (1 - η) := by positivity
    calc (rad (a * b * c) : ℝ) ^ (1 + ε)
        ≤ (((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) * (4 : ℝ) ^ j * (c : ℝ) ^ (1 - η)) ^ (1 + ε) :=
          Real.rpow_le_rpow (by positivity) hrad_le h1e_pos
      _ = (((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) * (4 : ℝ) ^ j) ^ (1 + ε) *
            ((c : ℝ) ^ (1 - η)) ^ (1 + ε) :=
          Real.mul_rpow (mul_nonneg h_nonneg1 h_nonneg2) h_nonneg3
      _ = (((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) ^ (1 + ε) * ((4 : ℝ) ^ j) ^ (1 + ε)) *
            (c : ℝ) ^ ((1 - η) * (1 + ε)) := by
          rw [Real.mul_rpow h_nonneg1 h_nonneg2, ← Real.rpow_mul (le_of_lt hc_pos)]
      _ ≤ (((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) ^ (1 + ε) * (4 : ℝ) ^ (2 * j)) *
            (c : ℝ) ^ ((1 - η) * (1 + ε)) := by gcongr
      _ = (((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) ^ (1 + ε)) *
            (4 : ℝ) ^ (2 * j) * (c : ℝ) ^ ((1 - η) * (1 + ε)) := by ring
  have hexp_le : (1 - η) * (1 + ε) ≤ 1 - η / 2 := by
    dsimp [ε]; nlinarith [hη_pos]
  have hc_le_final : (c : ℝ) ≤ C₀ * (4 : ℝ) ^ (2 * j) * (c : ℝ) ^ (1 - η / 2) := by
    calc (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε) := habc_j
      _ ≤ K * ((((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) ^ (1 + ε)) *
            (4 : ℝ) ^ (2 * j) * (c : ℝ) ^ ((1 - η) * (1 + ε))) := by gcongr
      _ = (K * (((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) ^ (1 + ε))) *
            (4 : ℝ) ^ (2 * j) * (c : ℝ) ^ ((1 - η) * (1 + ε)) := by ring
      _ ≤ C₀ * (4 : ℝ) ^ (2 * j) * (c : ℝ) ^ (1 - η / 2) := by
          have hC1 : K * (((rad (a₀ * b₀ * (a₀ + b₀)) : ℝ) / ((a₀ + b₀ : ℕ) : ℝ)) ^ (1 + ε)) ≤ C₀ :=
            le_max_right _ _
          have hc_pow_le : (c : ℝ) ^ ((1 - η) * (1 + ε)) ≤ (c : ℝ) ^ (1 - η / 2) :=
            Real.rpow_le_rpow_of_exponent_le hc_ge1 hexp_le
          gcongr
  have hc_eta : (c : ℝ) ^ (η / 2) ≤ C₀ * (4 : ℝ) ^ (2 * j) := by
    have hsplit : (c : ℝ) = (c : ℝ) ^ (η / 2) * (c : ℝ) ^ (1 - η / 2) := by
      rw [← Real.rpow_add hc_pos]; ring_nf; exact (Real.rpow_one _).symm
    have hpos_r : (0 : ℝ) < (c : ℝ) ^ (1 - η / 2) := Real.rpow_pos_of_pos hc_pos _
    rw [hsplit] at hc_le_final
    exact le_of_mul_le_mul_right hc_le_final hpos_r
  have hc_lower : ((2 : ℝ) ^ (η / 2)) ^ (3 ^ j) ≤ (c : ℝ) ^ (η / 2) := by
    have h2c : (2 : ℝ) ^ (3 ^ j) ≤ (c : ℝ) := by
      rw [hc_eq]
      have : 2 ^ (3 ^ j) ≤ (a₀ + b₀) ^ (3 ^ j) := Nat.pow_le_pow_left hc0_ge2 _
      exact_mod_cast this
    calc ((2 : ℝ) ^ (η / 2)) ^ (3 ^ j)
        = ((2 : ℝ) ^ (3 ^ j)) ^ (η / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (c : ℝ) ^ (η / 2) := Real.rpow_le_rpow (by positivity) h2c (by positivity)
  have hC0_lt : C₀ < ((2 : ℝ) ^ (η / 2)) ^ B := lt_of_le_of_lt (le_max_left _ _) hB
  have h16_le : (16 : ℝ) ≤ ((2 : ℝ) ^ (η / 2)) ^ B := le_trans (le_max_right _ _) (le_of_lt hB)
  have h4j_le : (4 : ℝ) ^ (2 * j) ≤ ((2 : ℝ) ^ (η / 2)) ^ (B * j) := by
    calc (4 : ℝ) ^ (2 * j) = (16 : ℝ) ^ j := by rw [pow_mul]; norm_num
      _ ≤ (((2 : ℝ) ^ (η / 2)) ^ B) ^ j := pow_le_pow_left₀ (by norm_num) h16_le j
      _ = ((2 : ℝ) ^ (η / 2)) ^ (B * j) := by rw [← pow_mul]
  have hexp_3j : B + B * j ≤ 3 ^ j := by
    have hj4 : 4 ≤ j := by omega
    have hsq := h_pow3 j hj4
    nlinarith
  have hprod_lt : C₀ * (4 : ℝ) ^ (2 * j) < ((2 : ℝ) ^ (η / 2)) ^ (3 ^ j) := by
    calc C₀ * (4 : ℝ) ^ (2 * j)
        < ((2 : ℝ) ^ (η / 2)) ^ B * (4 : ℝ) ^ (2 * j) := by
          exact mul_lt_mul_of_pos_right hC0_lt (by positivity)
      _ ≤ ((2 : ℝ) ^ (η / 2)) ^ B * ((2 : ℝ) ^ (η / 2)) ^ (B * j) := by gcongr
      _ = ((2 : ℝ) ^ (η / 2)) ^ (B + B * j) := by rw [← pow_add]
      _ ≤ ((2 : ℝ) ^ (η / 2)) ^ (3 ^ j) := pow_le_pow_right₀ (le_of_lt hr_gt1) hexp_3j
  linarith

#print axioms squaring_lucas_norm
#print axioms squaring_diff_coprime
#print axioms squaring_wieferich_lift_iff
#print axioms cm_j8000_twist_identity
#print axioms cm_j8000_double_x_sq
#print axioms cm_j8000_double_plus_tors_x
#print axioms cm_j8000_not_in_2E_plus_tors
#print axioms belyi_T3_identity
#print axioms belyi_T3_nonCM_j790272_twist
#print axioms belyi_lattes_j0_identity
#print axioms superOrbit_invariants
#print axioms superOrbit_rad_mass_bound
#print axioms abc_false_of_frequent_superattracting_repeatedMass

end ABC.BelyiOrbitFrontier
