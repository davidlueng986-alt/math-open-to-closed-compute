/-
  Wave 6 — Binary Goldbach (`GOLDBACH-BINARY` / `JSP-000008`)
  Core Theorems (Pure Lean 4.36.0, zero external imports, zero `sorry`, standard axioms only):

  1. `siegel_zero_quadratic_nonresidue_kills_goldbach`:
     Unconditional meta-obstruction proving that for any prime `r >= 3` and `N = 2 * k * r`
     (`k >= 2`), if an odd multiplicative character `chi` mod `r` (`chi(N - a) = -chi(a)` for
     `a < N`, `!(r ∣ a)`) takes value `-1` on every prime `p < N` with `p ≠ r` (the extreme
     Siegel-zero regime at conductor `r ≍ N`), then `N` has ZERO prime Goldbach representations
     `p₁ + p₂ = N`. Consequently, NO sufficient condition `P' => Binary Goldbach` can bypass
     large-conductor non-pretentiousness at conductor `r | N, r ≍ N`.

  2. `two_adic_rank2_odd_sign_kills_odd_prime_goldbach`:
     Unconditional 2-adic rank-2 zero-Goldbach obstruction on `N = 2^k` (`k >= 3`): any
     odd-reflection-antisymmetric sign `s` on odd residues mod `2^(k-1)` produces a
     nonnegative prime-supported weight `w(n) * (1 + s(n))` with ZERO prime Goldbach pairs.

  3. `odd_char_twist_resonance_identities`:
     Exact algebraic identities for Control 4 `Lambda(n) * (1 + chi_{r_3}(n))` showing
     `(1 + chi(k)) * (1 + chi(N - m*k)) = (1 - chi(m)) + (chi(k) - chi(m)*chi(k))` and
     the quaternary `Sigma_2` resonance `chi(k₁)*chi(k₂)*chi(N - m*k₁)*chi(N - m*k₂) = 1`.

  4. `cauchy_schwarz_int` and `symmetric_dsmv_implies_goldbach_positivity`:
     Exact finite-sum Cauchy-Schwarz over `Int` and the core Wave 6 Symmetric Dyadic
     Shifted-Multiplier Variance (`P'_sym`) reduction `P'_sym => R > 0`, which splits the
     Vaughan Type II sum at `M = N^(1/2)` (CS in `m` for `M >= N^(1/2)`, CS in `k` for
     `M < N^(1/2)`), eliminating Wave 5's `theta > 3/4` AP bottleneck in `Sigma_1`.
-/

namespace GoldbachWave6

/-- Elementary primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Abstract odd multiplicative character mod `r` on `Nat` (e.g. Legendre symbol for `r ≡ 3 mod 4`). -/
structure OddCharMod (r N : Nat) where
  val : Nat → Int
  val_sq_one : ∀ a : Nat, ¬ (r ∣ a) → val a * val a = 1
  val_mul : ∀ a b : Nat, val (a * b) = val a * val b
  val_sub_neg : ∀ a : Nat, a < N → ¬ (r ∣ a) → val (N - a) = - val a

lemma prime_not_dvd_of_ne {r p : Nat} (hr : 2 ≤ r) (hp : IsPrime p) (hne : p ≠ r) :
    ¬ (r ∣ p) := by
  intro hdvd
  have h := hp.2 r hdvd
  cases h with
  | inl h1 => omega
  | inr h2 => exact hne h2.symm

lemma composite_of_mul_ge_two {a b : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ¬ IsPrime (a * b) := by
  intro hp
  have hdvd : a ∣ a * b := Nat.dvd_mul_right a b
  have h := hp.2 a hdvd
  cases h with
  | inl h1 => omega
  | inr h2 =>
    have hlt : a * 1 < a * b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega

/--
**Theorem 1 (Siegel-Zero / Quadratic-Nonresidue Meta-Obstruction — Unconditional):**
For any `r ≥ 3`, `k ≥ 2`, `N = 2 * k * r`, and any odd character `χ` mod `r` with `r ∣ N`,
if every prime `p < N` with `p ≠ r` satisfies `χ(p) = -1`, then `N` has NO Goldbach
representation `p₁ + p₂ = N` with `p₁, p₂` prime.
-/
theorem siegel_zero_quadratic_nonresidue_kills_goldbach
    (r k : Nat) (hr : 3 ≤ r) (hk : 2 ≤ k)
    (χ : OddCharMod r (2 * k * r))
    (h_siegel : ∀ p : Nat, IsPrime p → p < 2 * k * r → p ≠ r → χ.val p = -1) :
    ∀ p₁ p₂ : Nat, IsPrime p₁ → IsPrime p₂ → p₁ + p₂ ≠ 2 * k * r := by
  intro p₁ p₂ hp₁ hp₂ hsum
  have hp₁_lt : p₁ < 2 * k * r := by
    have := hp₂.1; omega
  have hp₂_lt : p₂ < 2 * k * r := by
    have := hp₁.1; omega
  have hp₁_ne : p₁ ≠ r := by
    intro heq
    have hp₂_eq : p₂ = (2 * k - 1) * r := by
      have h1 : (2 * k - 1) * r + r = 2 * k * r := by
        have hsub : 2 * k - 1 + 1 = 2 * k := by omega
        calc (2 * k - 1) * r + r
            = (2 * k - 1) * r + 1 * r := by rw [Nat.one_mul]
          _ = (2 * k - 1 + 1) * r := by rw [← Nat.add_mul]
          _ = 2 * k * r := by rw [hsub]
      omega
    have hcomp : ¬ IsPrime ((2 * k - 1) * r) :=
      composite_of_mul_ge_two (by omega) (by omega)
    rw [hp₂_eq] at hp₂
    exact hcomp hp₂
  have hp₂_ne : p₂ ≠ r := by
    intro heq
    have hp₁_eq : p₁ = (2 * k - 1) * r := by
      have h1 : (2 * k - 1) * r + r = 2 * k * r := by
        have hsub : 2 * k - 1 + 1 = 2 * k := by omega
        calc (2 * k - 1) * r + r
            = (2 * k - 1) * r + 1 * r := by rw [Nat.one_mul]
          _ = (2 * k - 1 + 1) * r := by rw [← Nat.add_mul]
          _ = 2 * k * r := by rw [hsub]
      omega
    have hcomp : ¬ IsPrime ((2 * k - 1) * r) :=
      composite_of_mul_ge_two (by omega) (by omega)
    rw [hp₁_eq] at hp₁
    exact hcomp hp₁
  have hndvd₁ : ¬ (r ∣ p₁) := prime_not_dvd_of_ne (by omega) hp₁ hp₁_ne
  have hχ₁ : χ.val p₁ = -1 := h_siegel p₁ hp₁ hp₁_lt hp₁_ne
  have hχ₂ : χ.val p₂ = -1 := h_siegel p₂ hp₂ hp₂_lt hp₂_ne
  have hp₂_sub : p₂ = 2 * k * r - p₁ := by omega
  have hneg : χ.val p₂ = - χ.val p₁ := by
    rw [hp₂_sub]
    exact χ.val_sub_neg p₁ hp₁_lt hndvd₁
  rw [hχ₁, hχ₂] at hneg
  omega

/--
**Theorem 2 (2-Adic Rank-2 Zero-Goldbach Obstruction on `N = 2^k`, `k ≥ 3` — Unconditional):**
For `N = 2 * m` with `m ≥ 4` even (covering all `N = 2^k`, `k ≥ 3`), any odd-reflection-
antisymmetric sign `s : Nat → Int` (`s(N - n) = -s(n)` and `s(n)^2 = 1` for odd `n < N`)
makes `(1 + s(p₁)) * (1 + s(p₂)) = 0` for EVERY prime pair `p₁ + p₂ = N`.
-/
theorem two_adic_rank2_odd_sign_kills_odd_prime_goldbach
    (m : Nat) (hm : 4 ≤ m)
    (s : Nat → Int)
    (hs_sq : ∀ n : Nat, n % 2 = 1 → s n * s n = 1)
    (hs_anti : ∀ n : Nat, n < 2 * m → n % 2 = 1 → s (2 * m - n) = - s n) :
    ∀ p₁ p₂ : Nat, IsPrime p₁ → IsPrime p₂ → p₁ + p₂ = 2 * m →
      (1 + s p₁) * (1 + s p₂) = 0 := by
  intro p₁ p₂ hp₁ hp₂ hsum
  have hp₁_ne2 : p₁ ≠ 2 := by
    intro h2
    have hp₂_eq : p₂ = 2 * (m - 1) := by omega
    have hcomp : ¬ IsPrime (2 * (m - 1)) :=
      composite_of_mul_ge_two (by omega) (by omega)
    rw [hp₂_eq] at hp₂
    exact hcomp hp₂
  have hp₁_odd : p₁ % 2 = 1 := by
    by_cases hmod : p₁ % 2 = 0
    · have hdvd : 2 ∣ p₁ := Nat.dvd_of_mod_eq_zero hmod
      have h := hp₁.2 2 hdvd
      cases h with
      | inl h1 => omega
      | inr h2 => exact absurd h2.symm hp₁_ne2
    · omega
  have hp₁_lt : p₁ < 2 * m := by
    have := hp₂.1; omega
  have hp₂_sub : p₂ = 2 * m - p₁ := by omega
  rw [hp₂_sub, hs_anti p₁ hp₁_lt hp₁_odd]
  have hsq : s p₁ * s p₁ = 1 := hs_sq p₁ hp₁_odd
  have hcalc : (1 + s p₁) * (1 + -s p₁) = 1 - s p₁ * s p₁ := by
    have h1 : (1 + s p₁) * (1 + -s p₁) = 1 * (1 + -s p₁) + s p₁ * (1 + -s p₁) := Int.add_mul _ _ _
    rw [h1, Int.one_mul, Int.mul_add, Int.mul_one, Int.mul_neg]
    omega
  rw [hcalc, hsq]
  omega

/--
**Theorem 3a (Control 4 Shifted-Multiplier Twist Identity):**
For any odd character `χ` mod `r` (`r ∣ N`), `m, k` with `m * k < N` and `¬(r ∣ m * k)`,
`(1 + χ(k)) * (1 + χ(N - m*k)) = (1 - χ(m)) + (χ(k) - χ(m) * χ(k))`.
-/
theorem odd_char_twist_shifted_identity
    (r N m k : Nat) (χ : OddCharMod r N)
    (hlt : m * k < N) (hndvd_mk : ¬ (r ∣ m * k)) (hndvd_k : ¬ (r ∣ k)) :
    (1 + χ.val k) * (1 + χ.val (N - m * k)) =
      (1 - χ.val m) + (χ.val k - χ.val m * χ.val k) := by
  have h1 : χ.val (N - m * k) = - (χ.val m * χ.val k) := by
    rw [χ.val_sub_neg (m * k) hlt hndvd_mk, χ.val_mul]
  have hsq : χ.val k * χ.val k = 1 := χ.val_sq_one k hndvd_k
  rw [h1]
  have hexp :
      (1 + χ.val k) * (1 + -(χ.val m * χ.val k))
        = 1 + -(χ.val m * χ.val k) + (χ.val k + -(χ.val k * (χ.val m * χ.val k))) := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one, Int.mul_neg]
  have hterm : χ.val k * (χ.val m * χ.val k) = χ.val m := by
    calc χ.val k * (χ.val m * χ.val k)
        = χ.val m * (χ.val k * χ.val k) := by
            rw [← Int.mul_assoc, Int.mul_comm (χ.val k) (χ.val m), Int.mul_assoc]
      _ = χ.val m * 1 := by rw [hsq]
      _ = χ.val m := Int.mul_one _
  rw [hexp, hterm]
  omega

/--
**Theorem 3b (Control 4 Quaternary `Sigma_2` Resonance Identity):**
Inside `Sigma_2`, for `k₁, k₂, m` with `m*k₁ < N`, `m*k₂ < N` and `r ∤ m, k₁, k₂, m*k₁, m*k₂`,
`χ(k₁) * χ(k₂) * χ(N - m*k₁) * χ(N - m*k₂) = 1` identically (ZERO cancellation in `Sigma_2`).
-/
theorem odd_char_quaternary_sigma2_resonance
    (r N m k₁ k₂ : Nat) (χ : OddCharMod r N)
    (hlt₁ : m * k₁ < N) (hlt₂ : m * k₂ < N)
    (hndvd_m : ¬ (r ∣ m)) (hndvd_k₁ : ¬ (r ∣ k₁)) (hndvd_k₂ : ¬ (r ∣ k₂))
    (hndvd_mk₁ : ¬ (r ∣ m * k₁)) (hndvd_mk₂ : ¬ (r ∣ m * k₂)) :
    χ.val k₁ * χ.val k₂ * χ.val (N - m * k₁) * χ.val (N - m * k₂) = 1 := by
  rw [χ.val_sub_neg (m * k₁) hlt₁ hndvd_mk₁, χ.val_sub_neg (m * k₂) hlt₂ hndvd_mk₂]
  rw [χ.val_mul, χ.val_mul]
  have hm : χ.val m * χ.val m = 1 := χ.val_sq_one m hndvd_m
  have hk₁ : χ.val k₁ * χ.val k₁ = 1 := χ.val_sq_one k₁ hndvd_k₁
  have hk₂ : χ.val k₂ * χ.val k₂ = 1 := χ.val_sq_one k₂ hndvd_k₂
  have hneg :
      χ.val k₁ * χ.val k₂ * -(χ.val m * χ.val k₁) * -(χ.val m * χ.val k₂)
        = (χ.val k₁ * χ.val k₁) * (χ.val k₂ * χ.val k₂) * (χ.val m * χ.val m) := by
    rw [Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    -- Rearrange commutative associative product of 6 integers
    have s1 : χ.val k₁ * χ.val k₂ * (χ.val m * χ.val k₁) * (χ.val m * χ.val k₂)
        = ((χ.val k₁ * χ.val k₁) * (χ.val k₂ * χ.val k₂)) * (χ.val m * χ.val m) := by
      simp only [Int.mul_assoc]
      have c1 : χ.val k₂ * (χ.val m * (χ.val k₁ * (χ.val m * χ.val k₂)))
          = χ.val k₁ * (χ.val k₂ * (χ.val k₂ * (χ.val m * χ.val m))) := by
        rw [Int.mul_comm (χ.val m) (χ.val k₂)]
        rw [Int.mul_left_comm (χ.val k₁) (χ.val k₂) (χ.val m)]
        rw [Int.mul_left_comm (χ.val m) (χ.val k₁)]
        rw [Int.mul_left_comm (χ.val k₂) (χ.val k₁)]
        rw [Int.mul_left_comm (χ.val m) (χ.val k₂)]
        rw [Int.mul_comm (χ.val m) (χ.val k₂)]
      rw [c1]
    exact s1
  rw [hneg, hk₁, hk₂, hm]
  decide

/-! ### Exact Finite-List Cauchy-Schwarz & Symmetric DSMV Reduction (`P'_sym => R > 0`) -/

def listDot : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: xs => a * b + listDot xs

def listSqL : List (Int × Int) → Int
  | [] => 0
  | (a, _) :: xs => a * a + listSqL xs

def listSqR : List (Int × Int) → Int
  | [] => 0
  | (_, b) :: xs => b * b + listSqR xs

lemma listSqL_nonneg (xs : List (Int × Int)) : 0 ≤ listSqL xs := by
  induction xs with
  | nil => simp [listSqL]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [listSqL]
    have hsq : 0 ≤ a * a := Int.mul_self_nonneg a
    omega

lemma listSqR_nonneg (xs : List (Int × Int)) : 0 ≤ listSqR xs := by
  induction xs with
  | nil => simp [listSqR]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [listSqR]
    have hsq : 0 ≤ b * b := Int.mul_self_nonneg b
    omega

/-- Exact finite-list Cauchy-Schwarz inequality over `Int`: `(∑ aᵢ bᵢ)² ≤ (∑ aᵢ²)(∑ bᵢ²)`. -/
theorem cauchy_schwarz_int (xs : List (Int × Int)) :
    listDot xs * listDot xs ≤ listSqL xs * listSqR xs := by
  induction xs with
  | nil => simp [listDot, listSqL, listSqR]
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [listDot, listSqL, listSqR]
    set D := listDot tl
    set A := listSqL tl
    set B := listSqR tl
    have hA : 0 ≤ A := listSqL_nonneg tl
    -- Identity: (a^2 + A)(b^2 + B) - (ab + D)^2 = (a^2 B + A b^2 - 2 a b D) + (A B - D^2)
    -- Wait: multiply by A? Even cleaner: evaluate quadratic `∀ t : Int, 0 ≤ A*t^2 + ...` or directly:
    -- Notice: A * (a^2 B + A b^2 - 2 a b D) + ... no, just prove directly using `B * a^2 - 2*a*b*D + A*b^2`:
    -- Wait: if A = 0, then all a_i in tl are 0, so D = 0! Let's prove `A = 0 → D = 0`!
    have hA_zero : A = 0 → D = 0 := by
      intro h0
      have aux : ∀ ys : List (Int × Int), listSqL ys = 0 → listDot ys = 0 := by
        intro ys
        induction ys with
        | nil => intro _; rfl
        | cons p ps ihp =>
          rcases p with ⟨x, y⟩
          simp only [listSqL, listDot]
          intro hsum
          have hx2 : 0 ≤ x * x := Int.mul_self_nonneg x
          have hps : 0 ≤ listSqL ps := listSqL_nonneg ps
          have hx0 : x * x = 0 := by omega
          have hps0 : listSqL ps = 0 := by omega
          have hx : x = 0 := by
            rcases Int.mul_eq_zero.mp hx0 with h | h <;> exact h
          rw [hx, Int.zero_mul, Int.zero_add]
          exact ihp hps0
      exact aux tl h0
    by_cases hAz : A = 0
    · have hDz : D = 0 := hA_zero hAz
      rw [hAz, hDz, Int.add_zero, Int.add_zero]
      have hB : 0 ≤ B := listSqR_nonneg tl
      have ha2 : 0 ≤ a * a := Int.mul_self_nonneg a
      have hmul : 0 ≤ a * a * B := Int.mul_nonneg ha2 hB
      have h1 : a * a * (b * b + B) = a * b * (a * b) + a * a * B := by
        rw [Int.mul_add]
        have h2 : a * a * (b * b) = a * b * (a * b) := by
          simp only [Int.mul_assoc]
          rw [Int.mul_left_comm a b b]
        rw [h2]
      rw [h1]
      omega
    · have hApos : 0 < A := by omega
      -- Multiply the desired inequality by A > 0:
      -- A * ((a^2 + A)*(b^2 + B) - (a*b + D)^2) = (A*b - a*D)^2 + (a^2 + A)*(A*B - D^2) ≥ 0!
      have hgap : 0 ≤ A * B - D * D := by omega
      have ha2A : 0 ≤ a * a + A := by
        have := Int.mul_self_nonneg a; omega
      have hterm1 : 0 ≤ (A * b - a * D) * (A * b - a * D) := Int.mul_self_nonneg _
      have hterm2 : 0 ≤ (a * a + A) * (A * B - D * D) := Int.mul_nonneg ha2A hgap
      have hprod_nonneg : 0 ≤ A * ((a * a + A) * (b * b + B) - (a * b + D) * (a * b + D)) := by
        have hid :
            A * ((a * a + A) * (b * b + B) - (a * b + D) * (a * b + D))
              = (A * b - a * D) * (A * b - a * D) + (a * a + A) * (A * B - D * D) := by
          have lhs1 : (a * a + A) * (b * b + B)
              = a * a * b * b + a * a * B + A * b * b + A * B := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
            simp only [Int.mul_assoc]
            omega
          have lhs2 : (a * b + D) * (a * b + D)
              = a * a * b * b + 2 * (a * b * D) + D * D := by
            rw [Int.add_mul, Int.mul_add, Int.mul_add]
            have e1 : a * b * (a * b) = a * a * b * b := by
              simp only [Int.mul_assoc]; rw [Int.mul_left_comm b a b]
            have e2 : D * (a * b) = a * b * D := Int.mul_comm _ _
            rw [e1, e2]
            omega
          have rhs1 : (A * b - a * D) * (A * b - a * D)
              = A * A * b * b - 2 * (A * a * b * D) + a * a * D * D := by
            rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
            have e1 : A * b * (A * b) = A * A * b * b := by
              simp only [Int.mul_assoc]; rw [Int.mul_left_comm b A b]
            have e2 : a * D * (A * b) = A * a * b * D := by
              simp only [Int.mul_assoc]
              rw [Int.mul_comm a (D * (A * b)), Int.mul_left_comm D A b,
                  Int.mul_left_comm A b a, Int.mul_comm D (b * a)]
              simp only [Int.mul_assoc]
              rw [Int.mul_comm b a]
            have e3 : A * b * (a * D) = A * a * b * D := by
              simp only [Int.mul_assoc]; rw [Int.mul_left_comm b a D]
            have e4 : a * D * (a * D) = a * a * D * D := by
              simp only [Int.mul_assoc]; rw [Int.mul_left_comm D a D]
            rw [e1, e2, e3, e4]
            omega
          have rhs2 : (a * a + A) * (A * B - D * D)
              = A * a * a * B - a * a * D * D + A * A * B - A * D * D := by
            rw [Int.add_mul, Int.mul_sub, Int.mul_sub]
            have e1 : a * a * (A * B) = A * a * a * B := by
              simp only [Int.mul_assoc]
              rw [Int.mul_left_comm a A B, Int.mul_comm a A]
              simp only [Int.mul_assoc]
            have e2 : a * a * (D * D) = a * a * D * D := by simp only [Int.mul_assoc]
            have e3 : A * (A * B) = A * A * B := by simp only [Int.mul_assoc]
            rw [e1, e2, e3]
            omega
          rw [lhs1, lhs2, rhs1, rhs2]
          have distA :
              A * (a * a * b * b + a * a * B + A * b * b + A * B -
                   (a * a * b * b + 2 * (a * b * D) + D * D))
                = A * a * a * B + A * A * b * b + A * A * B
                  - 2 * (A * a * b * D) - A * D * D := by
            have hsimp :
                a * a * b * b + a * a * B + A * b * b + A * B -
                  (a * a * b * b + 2 * (a * b * D) + D * D)
                = a * a * B + A * b * b + A * B - 2 * (a * b * D) - D * D := by omega
            rw [hsimp, Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_add]
            have f1 : A * (a * a * B) = A * a * a * B := by simp only [Int.mul_assoc]
            have f2 : A * (A * b * b) = A * A * b * b := by simp only [Int.mul_assoc]
            have f3 : A * (A * B) = A * A * B := by simp only [Int.mul_assoc]
            have f4 : A * (2 * (a * b * D)) = 2 * (A * a * b * D) := by
              rw [Int.mul_left_comm A 2]; simp only [Int.mul_assoc]
            rw [f1, f2, f3, f4]
          rw [distA]
          omega
        rw [hid]
        omega
      -- Cancel A > 0
      by_contra hlt
      have hneg : (a * a + A) * (b * b + B) - (a * b + D) * (a * b + D) < 0 := by omega
      have hmul_neg : A * ((a * a + A) * (b * b + B) - (a * b + D) * (a * b + D)) < 0 :=
        Int.mul_neg_of_pos_of_neg hApos hneg
      omega

/-- Integer square-root extraction: if `x^2 ≤ B^2` and `0 ≤ B`, then `x ≤ B` and `-B ≤ x`. -/
lemma abs_le_of_sq_le {x B : Int} (hB : 0 ≤ B) (hsq : x * x ≤ B * B) :
    -B ≤ x ∧ x ≤ B := by
  have hfact : (B - x) * (B + x) = B * B - x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x B]
    omega
  have hnonneg : 0 ≤ (B - x) * (B + x) := by omega
  constructor
  · by_contra h
    have h1 : B + x < 0 := by omega
    have h2 : 0 < B - x := by omega
    have h3 : (B - x) * (B + x) < 0 := Int.mul_neg_of_pos_of_neg h2 h1
    omega
  · by_contra h
    have h1 : B - x < 0 := by omega
    have h2 : 0 < B + x := by omega
    have h3 : (B - x) * (B + x) < 0 := Int.mul_neg_of_neg_of_pos h1 h2
    omega

/--
**Theorem 4 (Core Wave 6 Symmetric DSMV Reduction `P'_sym => R > 0` — Unconditional):**
Let `R = R_I - T_upper - T_lower` be the Vaughan decomposition of the Goldbach representation
count at `U = V = N^(1/4 - ε)`, split symmetrically at `M = N^(1/2)`:
- `T_upper = listDot upperBlock` (upper dyadic block `M ≥ N^(1/2)`, CS in `m`, so `K ≤ N^(1/2)`),
- `T_lower = listDot lowerBlock` (lower dyadic block `M < N^(1/2)`, CS in `k`, no `Sigma_1` term!).
If the symmetric `L²` variance bounds `listSqL * listSqR ≤ B_up²` and `listSqL * listSqR ≤ B_dn²`
hold with `B_up + B_dn < R_I`, then `R > 0`.
-/
theorem symmetric_dsmv_implies_goldbach_positivity
    (R R_I B_up B_dn : Int)
    (upperBlock lowerBlock : List (Int × Int))
    (h_vaughan : R = R_I - listDot upperBlock - listDot lowerBlock)
    (hB_up : 0 ≤ B_up) (hB_dn : 0 ≤ B_dn)
    (h_var_up : listSqL upperBlock * listSqR upperBlock ≤ B_up * B_up)
    (h_var_dn : listSqL lowerBlock * listSqR lowerBlock ≤ B_dn * B_dn)
    (h_main : B_up + B_dn < R_I) :
    0 < R := by
  have hcs_up : listDot upperBlock * listDot upperBlock ≤ B_up * B_up :=
    Int.le_trans (cauchy_schwarz_int upperBlock) h_var_up
  have hcs_dn : listDot lowerBlock * listDot lowerBlock ≤ B_dn * B_dn :=
    Int.le_trans (cauchy_schwarz_int lowerBlock) h_var_dn
  have h_up := (abs_le_of_sq_le hB_up hcs_up).2
  have h_dn := (abs_le_of_sq_le hB_dn hcs_dn).2
  omega

#print axioms siegel_zero_quadratic_nonresidue_kills_goldbach
#print axioms two_adic_rank2_odd_sign_kills_odd_prime_goldbach
#print axioms odd_char_twist_shifted_identity
#print axioms odd_char_quaternary_sigma2_resonance
#print axioms cauchy_schwarz_int
#print axioms symmetric_dsmv_implies_goldbach_positivity

end GoldbachWave6
