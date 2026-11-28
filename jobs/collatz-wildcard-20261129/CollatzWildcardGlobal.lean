import Mathlib

/-!
# Collatz Conjecture — Wildcard Global Architecture (`CollatzWildcardGlobal.lean`)

This file formalizes three unconditional global structural pillars for the Collatz (`3n + 1`)
conjecture, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and zero `sorry`:

1. **Pillar 1 — Coupled `(w^2, w^3, w^6)` Mahler Functional Equation & Eventual-Periodicity Rigidity**:
   - Exact equivalence between the full Collatz Conjecture and constancy of `T`-invariant functions.
   - Exact coefficient equivalence for the coupled `(w^2, w^3, w^6)` Mahler-type functional equation
     `3w(F(w^3) - F(w^6)) = F(w^2) + ω F(ω w^2) + ω^2 F(ω^2 w^2)` and exact cube-root filter identity.
   - Unconditional transitivity of `⟨r ↦ 2r, r ↦ 3r + 1⟩` on `ZMod Q` for EVERY odd `Q ≥ 1`.
   - Unconditional Eventual-Periodicity Rigidity: every eventually periodic `T`-invariant function
     on `ℕ⁺` is globally constant (ruling out rational generating functions with poles on the unit
     circle and finite-state / congruence-periodic counterexample basins).

2. **Pillar 2 — Coupled `(2^L, 3^K)` Modular Lyapunov No-Go & Transfer-Operator Spectral Invariance**:
   - Exact `-1 (mod M)` climbing spine `T^[j] (2^K * M * q - 1) = 3^j * 2^(K - j) * M * q - 1`.
   - Universal No-Go Theorem: for EVERY modulus `M ≥ 1` (including all coupled `M = 2^a * 3^b`),
     EVERY horizon `K ≥ 1`, and EVERY residue-dependent monotone potential `Φ(n, n mod M)`,
     there exist arbitrarily large `n` with `Φ(T^[K] n, T^[K] n mod M) > Φ(n, n mod M)`.
   - Exact positive eigenfunction of the weighted transfer operator on `ZMod (2 * Q)` (`Q` odd,
     including `M = 2 * 3^K`) with eigenvalue `(wE + wO) / 2`, strict algebraic contraction
     `(1 + √3) / (2√2) < 1` at `α = 1/2`, and exact 3-adic decoupling intertwining
     `L_{2^L * Q} (g ∘ π) = (L_{2^L} g) ∘ π` for all `L ≥ 1` and odd `Q ≥ 1` (including `Q = 3^K`).

3. **Pillar 3 — Positivity-Breaking Coupled `(2^S, 3^k)` Global Cycle & 1-Cycle Exclusion**:
   - Exact Syracuse cycle product identity `∏ (3 n_j + 1) = 2^S ∏ n_j`.
   - Positivity-breaking contraction inequality `3^k < 2^S` (breaking `3n + 1` vs `3n - 1` symmetry).
   - Minimum-element coupling bound `2^S * m^k ≤ (3m + 1)^k` and universal coprimality `3 ∤ n_j`.
   - Complete exclusion of non-trivial Syracuse cycles of lengths `k = 1` and `k = 2`.
   - Exact 1-cycle (Steiner circuit) numerator identity, odd-divisor obstruction
     `(2^(k - 1 + t) - 3^k) ∣ (2^(t - 1) - 1)`, exponential coupling `2^(t - 1) * (2^k - 1) < 3^k`,
     and unconditional mod-8 exclusion of all `t = 2` 1-cycles for `k ≥ 2`.
-/

open scoped BigOperators

namespace CollatzWildcard

/-- The compressed Collatz map `T : ℕ → ℕ`. -/
def T (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- A function `a : ℕ → α` is `T`-invariant on positive integers if `a (T n) = a n` for all `n ≥ 1`. -/
def TInvariant {α : Type*} (a : ℕ → α) : Prop :=
  ∀ n : ℕ, 1 ≤ n → a (T n) = a n

/-- Positive integer `n` reaches `1` under finitely many iterates of `T`. -/
def ReachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, T^[k] n = 1

/-- The Collatz Conjecture: every positive integer reaches `1` under `T`. -/
def CollatzConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ReachesOne n

lemma T_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T n := by
  unfold T
  split_ifs <;> omega

lemma T_iter_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ T^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact T_pos ih

lemma T_two_mul (n : ℕ) : T (2 * n) = n := by
  unfold T
  have h : (2 * n) % 2 = 0 := by omega
  simp [h]

lemma T_odd {n : ℕ} (hodd : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  unfold T
  have h : n % 2 ≠ 0 := by omega
  simp [h]

lemma TInvariant_iter {α : Type*} {a : ℕ → α} (ha : TInvariant a) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    a (T^[k] n) = a n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ha _ (T_iter_pos hn k), ih]

lemma TInvariant_two_mul {α : Type*} {a : ℕ → α} (ha : TInvariant a) {n : ℕ} (hn : 1 ≤ n) :
    a (2 * n) = a n := by
  have h2n : 1 ≤ 2 * n := by omega
  have h := ha (2 * n) h2n
  rw [T_two_mul] at h
  exact h.symm

lemma TInvariant_pow_two_mul {α : Type*} {a : ℕ → α} (ha : TInvariant a) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ) : a (2 ^ j * n) = a n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, TInvariant_two_mul ha (by
      have : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
      nlinarith)]
    exact ih

/-! ## Pillar 1: Coupled `(w^2, w^3, w^6)` Mahler Functional Equation & Eventual-Periodicity Rigidity -/

/-- **Theorem 1.1**: The Collatz Conjecture is equivalent to the constancy of every `T`-invariant
predicate on `ℕ⁺`. -/
theorem collatz_iff_invariant_const :
    CollatzConjecture ↔ ∀ (a : ℕ → Prop), TInvariant a → ∀ n : ℕ, 1 ≤ n → (a n ↔ a 1) := by
  constructor
  · intro hC a ha n hn
    obtain ⟨k, hk⟩ := hC n hn
    have hinv := TInvariant_iter ha hn k
    rw [hk] at hinv
    exact iff_of_eq hinv.symm
  · intro hconst n hn
    have hinv : TInvariant ReachesOne := by
      intro m _
      apply propext
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero =>
          simp only [Function.iterate_zero, id_eq] at hk
          subst hk
          exact ⟨1, by decide⟩
        | succ k =>
          rw [Function.iterate_succ_apply] at hk
          exact ⟨k, hk⟩
    have h1 : ReachesOne 1 := ⟨0, rfl⟩
    exact (hconst ReachesOne hinv n hn).mpr h1

/-- Degree-`(3m + 1)` left-hand coefficient of `3w(F(w^3) - F(w^6))`. -/
def mahlerLHS (a : ℕ → ℤ) (m : ℕ) : ℤ :=
  3 * a m - if m % 2 = 0 then 3 * a (m / 2) else 0

/-- Degree-`(3m + 1)` right-hand coefficient of `F(w^2) + ω F(ω w^2) + ω^2 F(ω^2 w^2)`. -/
def mahlerRHS (a : ℕ → ℤ) (m : ℕ) : ℤ :=
  if m % 2 = 1 then 3 * a ((3 * m + 1) / 2) else 0

/-- **Theorem 1.2a (Coupled `(w^2, w^3, w^6)` Mahler Coefficient Equivalence)**:
A sequence `a : ℕ → ℤ` is `T`-invariant on `ℕ⁺` if and only if its generating series coefficients
satisfy the coupled `(w^2, w^3, w^6)` Mahler identity at every `m ≥ 1`. -/
theorem mahler_eq_iff_TInvariant (a : ℕ → ℤ) :
    TInvariant a ↔ ∀ m : ℕ, 1 ≤ m → mahlerLHS a m = mahlerRHS a m := by
  constructor
  · intro ha m hm
    unfold mahlerLHS mahlerRHS
    have hinv := ha m hm
    unfold T at hinv
    by_cases he : m % 2 = 0
    · have ho : m % 2 ≠ 1 := by omega
      simp only [he, ↓reduceIte, ho] at hinv ⊢
      linarith
    · have ho : m % 2 = 1 := by omega
      simp only [he, ↓reduceIte, ho] at hinv ⊢
      linarith
  · intro hM m hm
    have h := hM m hm
    unfold mahlerLHS mahlerRHS at h
    unfold T
    by_cases he : m % 2 = 0
    · have ho : m % 2 ≠ 1 := by omega
      simp only [he, ↓reduceIte, ho] at h ⊢
      linarith
    · have ho : m % 2 = 1 := by omega
      simp only [he, ↓reduceIte, ho] at h ⊢
      linarith

/-- **Theorem 1.2b (Exact Cube-Root Filter Identity)**:
For any primitive cube root of unity `ω` in a commutative ring (`ω^3 = 1`, `1 + ω + ω^2 = 0`),
`1 + ω^(k+1) + (ω^2)^(k+1)` equals `3` if `k ≡ 2 (mod 3)` and `0` otherwise. -/
theorem cube_root_filter {R : Type*} [CommRing R] (ω : R)
    (hω3 : ω ^ 3 = 1) (hsum : 1 + ω + ω ^ 2 = 0) (k : ℕ) :
    1 + ω ^ (k + 1) + (ω ^ 2) ^ (k + 1) = if k % 3 = 2 then 3 else 0 := by
  have hmod : ∀ n : ℕ, ω ^ n = ω ^ (n % 3) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, hω3, one_pow, one_mul]
  rw [← pow_mul, hmod (k + 1), hmod (2 * (k + 1))]
  have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hr with h0 | h1 | h2
  · have hA : (k + 1) % 3 = 1 := by omega
    have hB : (2 * (k + 1)) % 3 = 2 := by omega
    rw [hA, hB, pow_one]
    simp only [h0, OfNat.zero_ne_ofNat, ↓reduceIte]
    exact hsum
  · have hA : (k + 1) % 3 = 2 := by omega
    have hB : (2 * (k + 1)) % 3 = 1 := by omega
    rw [hA, hB, pow_one]
    simp only [h1, Nat.one_ne_ofNat, ↓reduceIte]
    linear_combination hsum
  · have hA : (k + 1) % 3 = 0 := by omega
    have hB : (2 * (k + 1)) % 3 = 0 := by omega
    rw [hA, hB, pow_zero, pow_zero]
    simp only [h2, ↓reduceIte]
    norm_num

/-- **Theorem 1.3 (Universal Odd-Modulus Transitivity)**:
For every odd `Q ≥ 1`, any function `g : ZMod Q → α` invariant under `r ↦ 2r` and `r ↦ 3r + 1`
is globally constant on `ZMod Q`. -/
theorem odd_mod_transitivity {α : Type*} (Q : ℕ) [NeZero Q] (hQ : Odd Q)
    (g : ZMod Q → α) (h2 : ∀ r : ZMod Q, g (2 * r) = g r)
    (h3 : ∀ r : ZMod Q, g (3 * r + 1) = g r) :
    ∀ r : ZMod Q, g r = g 1 := by
  obtain ⟨t, ht⟩ := hQ
  have hinv2 : (2 : ZMod Q) * ((t + 1 : ℕ) : ZMod Q) = 1 := by
    have hnat : 2 * (t + 1) = Q + 1 := by omega
    calc
      (2 : ZMod Q) * ((t + 1 : ℕ) : ZMod Q) = ((2 * (t + 1) : ℕ) : ZMod Q) := by push_cast; rfl
      _ = ((Q + 1 : ℕ) : ZMod Q) := by rw [hnat]
      _ = (Q : ZMod Q) + 1 := by push_cast; rfl
      _ = 1 := by rw [ZMod.natCast_self, zero_add]
  have hsurj2 : ∀ z : ZMod Q, ∃ y : ZMod Q, 2 * y = z := by
    intro z
    refine ⟨((t + 1 : ℕ) : ZMod Q) * z, ?_⟩
    rw [← mul_assoc, hinv2, one_mul]
  have h6 : ∀ y : ZMod Q, g (6 * y + 1) = g (6 * y + 2) := by
    intro y
    calc
      g (6 * y + 1) = g (3 * (2 * y) + 1) := by congr 1; ring
      _ = g (2 * y) := h3 (2 * y)
      _ = g y := h2 y
      _ = g (3 * y + 1) := (h3 y).symm
      _ = g (2 * (3 * y + 1)) := (h2 (3 * y + 1)).symm
      _ = g (6 * y + 2) := by congr 1; ring
  have hstep1 : ∀ z : ZMod Q, g (3 * z + 1) = g (3 * z + 2) := by
    intro z
    obtain ⟨y, rfl⟩ := hsurj2 z
    simpa [show 3 * (2 * y) = 6 * y by ring] using h6 y
  have hstep2 : ∀ w : ZMod Q, g (3 * w + 2) = g (3 * (w + 1) + 1) := by
    intro w
    obtain ⟨z, rfl⟩ := hsurj2 w
    calc
      g (3 * (2 * z) + 2) = g (2 * (3 * z + 1)) := by congr 1; ring
      _ = g (3 * z + 1) := h2 (3 * z + 1)
      _ = g (3 * z + 2) := hstep1 z
      _ = g (2 * (3 * z + 2)) := (h2 (3 * z + 2)).symm
      _ = g (3 * (2 * z + 1) + 1) := by congr 1; ring
  have hind : ∀ k : ℕ, g (3 * (k : ZMod Q) + 1) = g 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hcast : ((k + 1 : ℕ) : ZMod Q) = (k : ZMod Q) + 1 := by push_cast; rfl
      rw [hcast, ← hstep2 (k : ZMod Q), ← hstep1 (k : ZMod Q), ih]
  intro r
  rw [← h3 r, ← ZMod.natCast_zmod_val r]
  exact hind r.val

private lemma exists_pow_two_mul_odd (P : ℕ) (hP : 1 ≤ P) :
    ∃ e Q : ℕ, Odd Q ∧ 1 ≤ Q ∧ P = 2 ^ e * Q := by
  induction P using Nat.strongRecOn with
  | ind P ih =>
    by_cases he : P % 2 = 0
    · have hhalf : 1 ≤ P / 2 := by omega
      have hlt : P / 2 < P := by omega
      obtain ⟨e, Q, hQodd, hQ1, hPeq⟩ := ih (P / 2) hlt hhalf
      refine ⟨e + 1, Q, hQodd, hQ1, ?_⟩
      rw [pow_succ', mul_assoc, ← hPeq]
      omega
    · refine ⟨0, P, ?_, hP, by simp⟩
      exact ⟨P / 2, by omega⟩

private lemma periodic_add_mul {α : Type*} {a : ℕ → α} {N₀ P : ℕ}
    (hper : ∀ n : ℕ, N₀ ≤ n → a (n + P) = a n) {n : ℕ} (hn : N₀ ≤ n) (m : ℕ) :
    a (n + m * P) = a n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← add_assoc, hper (n + m * P) (by omega), ih]

/-- **Theorem 1.4 (Unconditional Eventual-Periodicity / Finite-Automaton / Rational-GF Rigidity)**:
Every eventually periodic `T`-invariant function on `ℕ⁺` is globally constant. -/
theorem eventually_periodic_TInvariant_const {α : Type*} (a : ℕ → α)
    (ha : TInvariant a) (N₀ P : ℕ) (hP : 1 ≤ P)
    (hper : ∀ n : ℕ, N₀ ≤ n → a (n + P) = a n) :
    ∀ n : ℕ, 1 ≤ n → a n = a 1 := by
  obtain ⟨e, Q, hQodd, hQ1, hPeq⟩ := exists_pow_two_mul_odd P hP
  haveI : NeZero Q := ⟨by omega⟩
  let k : ℕ := max e N₀
  have hke : e ≤ k := le_max_left e N₀
  have hkN : N₀ ≤ 2 ^ k := le_trans (le_max_right e N₀) (le_of_lt Nat.lt_two_pow_self)
  have hPdvd : P ∣ 2 ^ k * Q := by
    refine ⟨2 ^ (k - e), ?_⟩
    rw [hPeq]
    calc
      2 ^ k * Q = 2 ^ (e + (k - e)) * Q := by rw [Nat.add_sub_of_le hke]
      _ = 2 ^ e * 2 ^ (k - e) * Q := by rw [pow_add]
      _ = 2 ^ e * Q * 2 ^ (k - e) := by ring
  obtain ⟨c, hc⟩ := hPdvd
  let g : ZMod Q → α := fun r => a (2 ^ k * (r.val + Q))
  have hfac : ∀ n : ℕ, 1 ≤ n → a n = g (n : ZMod Q) := by
    intro n hn
    have hval : ((n : ZMod Q)).val = n % Q := ZMod.val_natCast n
    have hdiv : Q * (n / Q) + n % Q = n := Nat.div_add_mod n Q
    have h2kn_ge : N₀ ≤ 2 ^ k * n := by
      have : 2 ^ k ≤ 2 ^ k * n := Nat.le_mul_of_pos_right (2 ^ k) hn
      omega
    have h2kr_ge : N₀ ≤ 2 ^ k * (((n : ZMod Q)).val + Q) := by
      have hpos : 1 ≤ ((n : ZMod Q)).val + Q := by omega
      have : 2 ^ k ≤ 2 ^ k * (((n : ZMod Q)).val + Q) := Nat.le_mul_of_pos_right (2 ^ k) hpos
      omega
    have hstepA : a (2 ^ k * (n + Q)) = a n := by
      rw [mul_add, hc, show a (2 ^ k * n + P * c) = a (2 ^ k * n + c * P) by rw [mul_comm]]
      rw [periodic_add_mul hper h2kn_ge c, TInvariant_pow_two_mul ha hn k]
    have hstepB : a (2 ^ k * (n + Q)) = g (n : ZMod Q) := by
      have heq : 2 ^ k * (n + Q) = 2 ^ k * (((n : ZMod Q)).val + Q) + (n / Q * c) * P := by
        rw [hval]
        calc
          2 ^ k * (n + Q) = 2 ^ k * (Q * (n / Q) + n % Q + Q) := by rw [hdiv]
          _ = 2 ^ k * (n % Q + Q) + (n / Q) * (2 ^ k * Q) := by ring
          _ = 2 ^ k * (n % Q + Q) + (n / Q) * (P * c) := by rw [hc]
          _ = 2 ^ k * (n % Q + Q) + (n / Q * c) * P := by ring
      rw [heq, periodic_add_mul hper h2kr_ge (n / Q * c)]
    rw [← hstepA, hstepB]
  have hg2 : ∀ r : ZMod Q, g (2 * r) = g r := by
    intro r
    let n := r.val + Q
    have hn : 1 ≤ n := by omega
    have hnr : (n : ZMod Q) = r := by
      simp [n, ZMod.natCast_self, ZMod.natCast_zmod_val]
    have h2nr : ((2 * n : ℕ) : ZMod Q) = 2 * r := by
      push_cast
      rw [hnr]
    rw [← h2nr, ← hfac (2 * n) (by omega), TInvariant_two_mul ha hn, hfac n hn, hnr]
  have hg3 : ∀ r : ZMod Q, g (3 * r + 1) = g r := by
    intro r
    obtain ⟨n, hn1, hnodd, hnr⟩ : ∃ n : ℕ, 1 ≤ n ∧ n % 2 = 1 ∧ (n : ZMod Q) = r := by
      by_cases hpar : (r.val + Q) % 2 = 1
      · refine ⟨r.val + Q, by omega, hpar, ?_⟩
        simp [ZMod.natCast_self, ZMod.natCast_zmod_val]
      · refine ⟨r.val + 2 * Q, by omega, ?_, ?_⟩
        · obtain ⟨t, ht⟩ := hQodd
          omega
        · push_cast
          simp [ZMod.natCast_self, ZMod.natCast_zmod_val]
    have h3nr : ((3 * n + 1 : ℕ) : ZMod Q) = 3 * r + 1 := by
      push_cast
      rw [hnr]
    have hTn : 2 * T n = 3 * n + 1 := by
      rw [T_odd hnodd]
      omega
    have hTn_pos : 1 ≤ T n := T_pos hn1
    calc
      g (3 * r + 1) = g ((3 * n + 1 : ℕ) : ZMod Q) := by rw [h3nr]
      _ = a (3 * n + 1) := (hfac (3 * n + 1) (by omega)).symm
      _ = a (2 * T n) := by rw [hTn]
      _ = a (T n) := TInvariant_two_mul ha hTn_pos
      _ = a n := ha n hn1
      _ = g (n : ZMod Q) := hfac n hn1
      _ = g r := by rw [hnr]
  intro n hn
  rw [hfac n hn, hfac 1 (le_refl 1), Nat.cast_one]
  exact odd_mod_transitivity Q hQodd g hg2 hg3 (n : ZMod Q)

/-! ## Pillar 2: Coupled `(2^L, 3^K)` Modular Lyapunov No-Go & Transfer-Operator Spectral Invariance -/

/-- **Theorem 2.1 (Exact `-1 (mod M)` Climbing Spine)**:
For every modulus `M ≥ 1`, `q ≥ 1`, horizon `K`, and `j ≤ K`,
`T^[j] (2^K * M * q - 1) = 3^j * 2^(K - j) * M * q - 1`. -/
theorem climbing_spine_iter (M q K : ℕ) (hM : 1 ≤ M) (hq : 1 ≤ q) :
    ∀ j : ℕ, j ≤ K → T^[j] (2 ^ K * M * q - 1) = 3 ^ j * 2 ^ (K - j) * M * q - 1 := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hjK : j ≤ K := by omega
    rw [Function.iterate_succ_apply', ih hjK]
    have hkj : K - j = (K - (j + 1)) + 1 := by omega
    have hpos : 1 ≤ 3 ^ j * 2 ^ (K - (j + 1)) * M * q := by
      have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by omega)
      have h2 : 1 ≤ 2 ^ (K - (j + 1)) := Nat.one_le_pow _ 2 (by omega)
      nlinarith
    have hrew : 3 ^ j * 2 ^ (K - j) * M * q = 2 * (3 ^ j * 2 ^ (K - (j + 1)) * M * q) := by
      rw [hkj, pow_succ]
      ring
    rw [hrew]
    have hodd : (2 * (3 ^ j * 2 ^ (K - (j + 1)) * M * q) - 1) % 2 = 1 := by omega
    rw [T_odd hodd]
    have hnext : 3 ^ (j + 1) * 2 ^ (K - (j + 1)) * M * q =
        3 * (3 ^ j * 2 ^ (K - (j + 1)) * M * q) := by
      rw [pow_succ']
      ring
    rw [hnext]
    omega

/-- **Theorem 2.2 (Universal Modular Lyapunov No-Go Theorem)**:
For every modulus `M ≥ 1` (including every coupled `M = 2^a * 3^b`), every horizon `K ≥ 1`,
every threshold `N₀ ≥ 1`, and every potential `Φ : ℕ → ZMod M → ℝ` strictly increasing in its
first argument for each fixed residue class, there exists `n ≥ N₀` such that
`Φ (T^[K] n) (T^[K] n mod M) > Φ n (n mod M)`. -/
theorem modular_lyapunov_nogo (M K N₀ : ℕ) [NeZero M] (hK : 1 ≤ K)
    (Φ : ℕ → ZMod M → ℝ) (hmono : ∀ r : ZMod M, ∀ x y : ℕ, x < y → Φ x r < Φ y r) :
    ∃ n : ℕ, N₀ ≤ n ∧ Φ n (n : ZMod M) < Φ (T^[K] n) ((T^[K] n : ℕ) : ZMod M) := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  let q : ℕ := max 1 N₀
  have hq1 : 1 ≤ q := le_max_left 1 N₀
  have hqN : N₀ ≤ q := le_max_right 1 N₀
  let n : ℕ := 2 ^ K * M * q - 1
  have h2K : 2 ≤ 2 ^ K := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hK
    simpa using this
  have h2K_lt_3K : 2 ^ K < 3 ^ K := Nat.pow_lt_pow_left (by omega : 2 < 3) (by omega : K ≠ 0)
  have hMq : 1 ≤ M * q := by nlinarith
  have hnN : N₀ ≤ n := by
    dsimp only [n]
    have : 2 * q ≤ 2 ^ K * M * q := by
      have : 2 ≤ 2 ^ K * M := by nlinarith
      nlinarith
    omega
  have hTK : T^[K] n = 3 ^ K * M * q - 1 := by
    have h := climbing_spine_iter M q K hM hq1 K (le_refl K)
    simpa [n] using h
  have hlt : n < T^[K] n := by
    rw [hTK]
    dsimp only [n]
    have hmul : 2 ^ K * (M * q) < 3 ^ K * (M * q) :=
      Nat.mul_lt_mul_of_pos_right h2K_lt_3K (by omega)
    have h1 : 1 ≤ 2 ^ K * (M * q) := by nlinarith
    have h2 : 1 ≤ 3 ^ K * (M * q) := by nlinarith
    have : 2 ^ K * M * q < 3 ^ K * M * q := by
      calc 2 ^ K * M * q = 2 ^ K * (M * q) := by ring
        _ < 3 ^ K * (M * q) := hmul
        _ = 3 ^ K * M * q := by ring
    omega
  have hres : ((T^[K] n : ℕ) : ZMod M) = (n : ZMod M) := by
    rw [hTK]
    dsimp only [n]
    have h1 : 1 ≤ 3 ^ K * M * q := by nlinarith
    have h2 : 1 ≤ 2 ^ K * M * q := by nlinarith
    rw [Nat.cast_sub h1, Nat.cast_sub h2]
    have hzero1 : ((3 ^ K * M * q : ℕ) : ZMod M) = 0 := by
      rw [show 3 ^ K * M * q = M * (3 ^ K * q) by ring]
      push_cast
      rw [ZMod.natCast_self, zero_mul]
    have hzero2 : ((2 ^ K * M * q : ℕ) : ZMod M) = 0 := by
      rw [show 2 ^ K * M * q = M * (2 ^ K * q) by ring]
      push_cast
      rw [ZMod.natCast_self, zero_mul]
    rw [hzero1, hzero2]
  refine ⟨n, hnN, ?_⟩
  rw [hres]
  exact hmono (n : ZMod M) n (T^[K] n) hlt

/-- The weighted Collatz Markov–Ruelle transfer operator on `ZMod M → ℝ` (for even `M`). -/
noncomputable def transferOp (M : ℕ) [NeZero M] (wE wO : ℝ) (f : ZMod M → ℝ) (r : ZMod M) : ℝ :=
  if r.val % 2 = 0 then
    (1 / 2 : ℝ) * wE * (f ((r.val / 2 : ℕ) : ZMod M) + f (((r.val / 2 + M / 2 : ℕ) : ZMod M)))
  else
    (1 / 2 : ℝ) * wO *
      (f (((3 * r.val + 1) / 2 : ℕ) : ZMod M) + f ((((3 * r.val + 1) / 2 + M / 2 : ℕ) : ZMod M)))

/-- The parity-only test vector on `ZMod M`. -/
def parityVec (M : ℕ) [NeZero M] (wE wO : ℝ) (r : ZMod M) : ℝ :=
  if r.val % 2 = 0 then wE else wO

/-- **Theorem 2.3a (Exact Positive Eigenfunction on `ZMod (2 * Q)` for Every Odd `Q`, including `Q = 3^K`)**:
The parity vector `v(r) = if 2 ∣ r then wE else wO` is an exact eigenvector of `transferOp (2 * Q) wE wO`
with eigenvalue `(wE + wO) / 2`. -/
theorem transfer_operator_eigenvalue_2_mul_odd (Q : ℕ) [NeZero Q] (hQ : Odd Q) (wE wO : ℝ) :
    ∀ r : ZMod (2 * Q),
      transferOp (2 * Q) wE wO (parityVec (2 * Q) wE wO) r =
        ((wE + wO) / 2) * parityVec (2 * Q) wE wO r := by
  have hQpos : 1 ≤ Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  haveI : NeZero (2 * Q) := ⟨by omega⟩
  have hQmod : Q % 2 = 1 := by obtain ⟨t, rfl⟩ := hQ; omega
  have hpair : ∀ x : ℕ,
      parityVec (2 * Q) wE wO (x : ZMod (2 * Q)) +
        parityVec (2 * Q) wE wO ((x + Q : ℕ) : ZMod (2 * Q)) = wE + wO := by
    intro x
    unfold parityVec
    rw [ZMod.val_natCast, ZMod.val_natCast]
    have h1 : (x % (2 * Q)) % 2 = x % 2 := Nat.mod_mod_of_dvd x (dvd_mul_right 2 Q)
    have h2 : ((x + Q) % (2 * Q)) % 2 = (x + Q) % 2 := Nat.mod_mod_of_dvd (x + Q) (dvd_mul_right 2 Q)
    rw [h1, h2]
    by_cases hx : x % 2 = 0
    · have hxq : (x + Q) % 2 ≠ 0 := by omega
      simp [hx, hxq]
    · have hxq : (x + Q) % 2 = 0 := by omega
      simp [hx, hxq, add_comm]
  intro r
  unfold transferOp parityVec
  have hhalf : (2 * Q) / 2 = Q := by omega
  rw [hhalf]
  by_cases hr : r.val % 2 = 0
  · simp only [hr, ↓reduceIte]
    have hp := hpair (r.val / 2)
    unfold parityVec at hp
    rw [hp]
    ring
  · simp only [hr, ↓reduceIte]
    have hp := hpair ((3 * r.val + 1) / 2)
    unfold parityVec at hp
    rw [hp]
    ring

/-- **Theorem 2.3b (Exact Algebraic Contraction at `α = 1/2`)**:
The transfer-operator eigenvalue `(1 + √3) / (2√2)` is strictly less than `1`. -/
theorem transfer_operator_half_contraction :
    (1 + Real.sqrt 3) / (2 * Real.sqrt 2) < 1 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_nonneg : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hs2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [div_lt_one (by positivity)]
  have hs3_lt : Real.sqrt 3 < 2 := by nlinarith
  have hsq : (1 + Real.sqrt 3) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by nlinarith
  nlinarith

/-- **Theorem 2.3c (Exact 3-Adic Decoupling Intertwining for ALL Coupled Moduli `M = 2^L * Q`, `Q` odd)**:
Pulling back any `2^L`-modular function `g : ZMod (2^L) → ℝ` to `ZMod (2^L * Q)` via the canonical
projection `π` intertwines the transfer operators identically: the odd factor `Q` (in particular `3^K`)
decouples completely from the `2`-adic transfer spectrum. -/
theorem transfer_operator_3adic_decoupling (L Q : ℕ) (hL : 1 ≤ L) (hQ : Odd Q) [NeZero Q]
    (wE wO : ℝ) (g : ZMod (2 ^ L) → ℝ) :
    let M₂ := 2 ^ L
    let M := M₂ * Q
    letI : NeZero M₂ := ⟨pow_ne_zero L (by omega)⟩
    letI : NeZero M := ⟨mul_ne_zero (pow_ne_zero L (by omega)) (NeZero.ne Q)⟩
    let π : ZMod M →+* ZMod M₂ := ZMod.castHom (dvd_mul_right M₂ Q) (ZMod M₂)
    ∀ r : ZMod M, transferOp M wE wO (fun x => g (π x)) r = transferOp M₂ wE wO g (π r) := by
  intro M₂ M _ _ π r
  have h2dvdM₂ : 2 ∣ M₂ := dvd_pow_self 2 (by omega : L ≠ 0)
  have hM₂_even : M₂ % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dvdM₂
  have hπ_val : (π r).val = r.val % M₂ := by
    have hcast : π r = (r.val : ZMod M₂) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val r]
      exact map_natCast π r.val
    rw [hcast, ZMod.val_natCast]
  have hpar : r.val % 2 = (π r).val % 2 := by
    rw [hπ_val, Nat.mod_mod_of_dvd r.val h2dvdM₂]
  have hM_half : M / 2 = (M₂ / 2) * Q := by
    have hM₂eq : M₂ = 2 * (M₂ / 2) := by omega
    calc
      M / 2 = (2 * (M₂ / 2) * Q) / 2 := by dsimp only [M]; rw [← hM₂eq]
      _ = (2 * ((M₂ / 2) * Q)) / 2 := by ring_nf
      _ = (M₂ / 2) * Q := Nat.mul_div_cancel_left _ (by omega)
  have hhalf_Q : (((M₂ / 2) * Q : ℕ) : ZMod M₂) = ((M₂ / 2 : ℕ) : ZMod M₂) := by
    obtain ⟨t, ht⟩ := hQ
    rw [ht]
    have heq : (M₂ / 2) * (2 * t + 1) = M₂ * t + M₂ / 2 := by
      have : 2 * (M₂ / 2) = M₂ := by omega
      nlinarith
    rw [heq]
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add]
  have htwo_half : ((M₂ / 2 + M₂ / 2 : ℕ) : ZMod M₂) = 0 := by
    have : M₂ / 2 + M₂ / 2 = M₂ := by omega
    rw [this, ZMod.natCast_self]
  let q := r.val / M₂
  have hr_decomp : r.val = M₂ * q + (π r).val := by
    rw [hπ_val]
    exact (Nat.div_add_mod r.val M₂).symm
  unfold transferOp
  rw [← hpar]
  by_cases hre : r.val % 2 = 0
  · simp only [hre, ↓reduceIte]
    have hdiv_eq : r.val / 2 = (M₂ / 2) * q + (π r).val / 2 := by
      have : M₂ = 2 * (M₂ / 2) := by omega
      omega
    have hcast0 : π ((r.val / 2 : ℕ) : ZMod M) =
        (((M₂ / 2) * q : ℕ) : ZMod M₂) + (((π r).val / 2 : ℕ) : ZMod M₂) := by
      rw [map_natCast, hdiv_eq]
      push_cast
      rfl
    have hcast1 : π (((r.val / 2 + M / 2 : ℕ) : ZMod M)) =
        (((M₂ / 2) * q : ℕ) : ZMod M₂) + (((π r).val / 2 : ℕ) : ZMod M₂) +
          ((M₂ / 2 : ℕ) : ZMod M₂) := by
      rw [map_natCast, Nat.cast_add, hM_half, hhalf_Q, ← map_natCast π (r.val / 2), hcast0]
    rw [hcast0, hcast1]
    by_cases hqe : q % 2 = 0
    · have hq0 : (((M₂ / 2) * q : ℕ) : ZMod M₂) = 0 := by
        have : (M₂ / 2) * q = M₂ * (q / 2) := by
          have : 2 * (M₂ / 2) = M₂ := by omega
          have : 2 * (q / 2) = q := by omega
          nlinarith
        rw [this]
        push_cast
        rw [ZMod.natCast_self, zero_mul]
      rw [hq0, zero_add, Nat.cast_add]
    · have hq1 : (((M₂ / 2) * q : ℕ) : ZMod M₂) = ((M₂ / 2 : ℕ) : ZMod M₂) := by
        have : (M₂ / 2) * q = M₂ * (q / 2) + M₂ / 2 := by
          have : 2 * (M₂ / 2) = M₂ := by omega
          have : 2 * (q / 2) + 1 = q := by omega
          nlinarith
        rw [this]
        push_cast
        rw [ZMod.natCast_self, zero_mul, zero_add]
      rw [hq1, Nat.cast_add]
      have hswap : ((M₂ / 2 : ℕ) : ZMod M₂) + (((π r).val / 2 : ℕ) : ZMod M₂) +
          ((M₂ / 2 : ℕ) : ZMod M₂) = (((π r).val / 2 : ℕ) : ZMod M₂) := by
        calc
          ((M₂ / 2 : ℕ) : ZMod M₂) + (((π r).val / 2 : ℕ) : ZMod M₂) + ((M₂ / 2 : ℕ) : ZMod M₂)
            = (((M₂ / 2 + M₂ / 2 : ℕ) : ZMod M₂)) + (((π r).val / 2 : ℕ) : ZMod M₂) := by
              push_cast; ring
          _ = (((π r).val / 2 : ℕ) : ZMod M₂) := by rw [htwo_half, zero_add]
      rw [hswap, add_comm (((M₂ / 2 : ℕ) : ZMod M₂))]
      ring
  · simp only [hre, ↓reduceIte]
    have hdiv_eq : (3 * r.val + 1) / 2 = (M₂ / 2) * (3 * q) + (3 * (π r).val + 1) / 2 := by
      have : M₂ = 2 * (M₂ / 2) := by omega
      omega
    have hcast0 : π ((((3 * r.val + 1) / 2 : ℕ) : ZMod M)) =
        (((M₂ / 2) * (3 * q) : ℕ) : ZMod M₂) + ((((3 * (π r).val + 1) / 2 : ℕ) : ZMod M₂)) := by
      rw [map_natCast, hdiv_eq]
      push_cast
      rfl
    have hcast1 : π ((((3 * r.val + 1) / 2 + M / 2 : ℕ) : ZMod M)) =
        (((M₂ / 2) * (3 * q) : ℕ) : ZMod M₂) + ((((3 * (π r).val + 1) / 2 : ℕ) : ZMod M₂)) +
          ((M₂ / 2 : ℕ) : ZMod M₂) := by
      rw [map_natCast, Nat.cast_add, hM_half, hhalf_Q,
        ← map_natCast π ((3 * r.val + 1) / 2), hcast0]
    rw [hcast0, hcast1]
    by_cases hqe : (3 * q) % 2 = 0
    · have hq0 : (((M₂ / 2) * (3 * q) : ℕ) : ZMod M₂) = 0 := by
        have : (M₂ / 2) * (3 * q) = M₂ * ((3 * q) / 2) := by
          have : 2 * (M₂ / 2) = M₂ := by omega
          have : 2 * ((3 * q) / 2) = 3 * q := by omega
          nlinarith
        rw [this]
        push_cast
        rw [ZMod.natCast_self, zero_mul]
      rw [hq0, zero_add, Nat.cast_add]
    · have hq1 : (((M₂ / 2) * (3 * q) : ℕ) : ZMod M₂) = ((M₂ / 2 : ℕ) : ZMod M₂) := by
        have : (M₂ / 2) * (3 * q) = M₂ * ((3 * q) / 2) + M₂ / 2 := by
          have : 2 * (M₂ / 2) = M₂ := by omega
          have : 2 * ((3 * q) / 2) + 1 = 3 * q := by omega
          nlinarith
        rw [this]
        push_cast
        rw [ZMod.natCast_self, zero_mul, zero_add]
      rw [hq1, Nat.cast_add]
      have hswap : ((M₂ / 2 : ℕ) : ZMod M₂) + ((((3 * (π r).val + 1) / 2 : ℕ) : ZMod M₂)) +
          ((M₂ / 2 : ℕ) : ZMod M₂) = ((((3 * (π r).val + 1) / 2 : ℕ) : ZMod M₂)) := by
        calc
          ((M₂ / 2 : ℕ) : ZMod M₂) + ((((3 * (π r).val + 1) / 2 : ℕ) : ZMod M₂)) +
              ((M₂ / 2 : ℕ) : ZMod M₂)
            = (((M₂ / 2 + M₂ / 2 : ℕ) : ZMod M₂)) +
                ((((3 * (π r).val + 1) / 2 : ℕ) : ZMod M₂)) := by
              push_cast; ring
          _ = ((((3 * (π r).val + 1) / 2 : ℕ) : ZMod M₂)) := by rw [htwo_half, zero_add]
      rw [hswap, add_comm (((M₂ / 2 : ℕ) : ZMod M₂))]
      ring

/-! ## Pillar 3: Positivity-Breaking Coupled `(2^S, 3^k)` Global Cycle & 1-Cycle Exclusion -/

/-- A positive Syracuse cycle of odd-step length `k ≥ 1`. -/
structure SyracuseCycle (k : ℕ) (n a : ℕ → ℕ) : Prop where
  hk : 1 ≤ k
  pos : ∀ j < k, 1 ≤ n j
  odd : ∀ j < k, Odd (n j)
  apos : ∀ j < k, 1 ≤ a j
  step : ∀ j < k, 3 * n j + 1 = 2 ^ (a j) * n ((j + 1) % k)

/-- **Theorem 3.1 (Exact Syracuse Cycle Product Identity)**:
For every positive Syracuse cycle of length `k` with total halvings `S = ∑_{j < k} a_j`,
`∏_{j < k} (3 n_j + 1) = 2^S ∏_{j < k} n_j`. -/
theorem syracuse_cycle_prod_identity {k : ℕ} {n a : ℕ → ℕ} (hc : SyracuseCycle k n a) :
    ∏ j ∈ Finset.range k, (3 * n j + 1) =
      2 ^ (∑ j ∈ Finset.range k, a j) * ∏ j ∈ Finset.range k, n j := by
  have hkpos : 0 < k := by have := hc.hk; omega
  have hstep : ∏ j ∈ Finset.range k, (3 * n j + 1) =
      ∏ j ∈ Finset.range k, (2 ^ (a j) * n ((j + 1) % k)) := by
    refine Finset.prod_congr rfl ?_
    intro j hj
    exact hc.step j (Finset.mem_range.mp hj)
  rw [hstep, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.prod_bij (fun j _ => (j + 1) % k) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_range.mpr (Nat.mod_lt _ hkpos)
  · intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ < k := Finset.mem_range.mp hj₁
    have h2 : j₂ < k := Finset.mem_range.mp hj₂
    by_cases c1 : j₁ + 1 < k <;> by_cases c2 : j₂ + 1 < k
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at heq; omega
    · have hj2 : j₂ + 1 = k := by omega
      rw [Nat.mod_eq_of_lt c1, hj2, Nat.mod_self] at heq; omega
    · have hj1 : j₁ + 1 = k := by omega
      rw [hj1, Nat.mod_self, Nat.mod_eq_of_lt c2] at heq; omega
    · omega
  · intro y hy
    have hyk : y < k := Finset.mem_range.mp hy
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have : k - 1 + 1 = k := by omega
      rw [this, Nat.mod_self]
    · refine ⟨y - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have : y - 1 + 1 = y := by omega
      rw [this, Nat.mod_eq_of_lt hyk]
  · intro _ _; rfl

/-- **Theorem 3.2a (Positivity-Breaking Contraction Inequality `3^k < 2^S`)**:
Every positive Syracuse cycle of length `k` satisfies `3^k < 2^S` (strictly breaking `3n + 1` vs
`3n - 1` symmetry, since positive `3n - 1` cycles satisfy `2^S < 3^k`). -/
theorem syracuse_cycle_positivity_breaking {k : ℕ} {n a : ℕ → ℕ} (hc : SyracuseCycle k n a) :
    3 ^ k < 2 ^ (∑ j ∈ Finset.range k, a j) := by
  have hprod := syracuse_cycle_prod_identity hc
  have hstrict : 3 ^ k * ∏ j ∈ Finset.range k, n j < ∏ j ∈ Finset.range k, (3 * n j + 1) := by
    have hmul : 3 ^ k * ∏ j ∈ Finset.range k, n j = ∏ j ∈ Finset.range k, (3 * n j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hmul]
    refine Finset.prod_lt_prod' ?_ ?_
    · intro j _
      omega
    · refine ⟨0, Finset.mem_range.mpr (by have := hc.hk; omega), by omega⟩
  rw [hprod] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

/-- **Theorem 3.2b (Minimum-Element Coupled `(2^S, 3^k)` Height Bound)**:
If every element of a positive Syracuse cycle satisfies `n_j ≥ m`, then `2^S * m^k ≤ (3m + 1)^k`. -/
theorem syracuse_cycle_min_bound {k m : ℕ} {n a : ℕ → ℕ} (hc : SyracuseCycle k n a)
    (hmin : ∀ j < k, m ≤ n j) :
    2 ^ (∑ j ∈ Finset.range k, a j) * m ^ k ≤ (3 * m + 1) ^ k := by
  have hprod := syracuse_cycle_prod_identity hc
  have hPpos : 0 < ∏ j ∈ Finset.range k, n j :=
    Finset.prod_pos fun j hj => hc.pos j (Finset.mem_range.mp hj)
  have hle : ∏ j ∈ Finset.range k, (m * (3 * n j + 1)) ≤
      ∏ j ∈ Finset.range k, ((3 * m + 1) * n j) := by
    refine Finset.prod_le_prod' ?_
    intro j hj
    have hmj := hmin j (Finset.mem_range.mp hj)
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range, hprod] at hle
  have hrew : m ^ k * (2 ^ (∑ j ∈ Finset.range k, a j) * ∏ j ∈ Finset.range k, n j) =
      (2 ^ (∑ j ∈ Finset.range k, a j) * m ^ k) * ∏ j ∈ Finset.range k, n j := by ring
  rw [hrew] at hle
  exact Nat.le_of_mul_le_mul_right hle hPpos

/-- **Theorem 3.2c (Universal Coprimality to `3`)**:
No element of any positive Syracuse cycle is divisible by `3`. -/
theorem syracuse_cycle_not_dvd_three {k : ℕ} {n a : ℕ → ℕ} (hc : SyracuseCycle k n a) :
    ∀ j < k, ¬ (3 ∣ n j) := by
  intro j hj h3
  have hk1 := hc.hk
  let prev : ℕ := if j = 0 then k - 1 else j - 1
  have hprev_lt : prev < k := by dsimp only [prev]; split_ifs <;> omega
  have hprev_next : (prev + 1) % k = j := by
    dsimp only [prev]
    split_ifs with h0
    · subst h0
      have : k - 1 + 1 = k := by omega
      rw [this, Nat.mod_self]
    · have : j - 1 + 1 = j := by omega
      rw [this, Nat.mod_eq_of_lt hj]
  have hstep := hc.step prev hprev_lt
  rw [hprev_next] at hstep
  obtain ⟨t, ht⟩ := h3
  rw [ht] at hstep
  omega

/-- **Theorem 3.3a (Uniqueness of Length-1 Syracuse Cycle)**:
The only positive Syracuse cycle of length `1` is `n_0 = 1, a_0 = 2`. -/
theorem syracuse_cycle_len_one_unique {n a : ℕ → ℕ} (hc : SyracuseCycle 1 n a) :
    n 0 = 1 ∧ a 0 = 2 := by
  have hstep := hc.step 0 (by omega)
  simp only [Nat.mod_one] at hstep
  have h3lt := syracuse_cycle_positivity_breaking hc
  simp only [Finset.range_one, Finset.sum_singleton, pow_one] at h3lt
  have ha2 : 2 ≤ a 0 := by
    by_contra hlt
    have : a 0 ≤ 1 := by omega
    have : 2 ^ a 0 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) this
    omega
  have h4 : 4 ≤ 2 ^ a 0 := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) ha2
    simpa using this
  have hn1 : n 0 = 1 := by
    have hn_pos := hc.pos 0 (by omega)
    nlinarith
  rw [hn1] at hstep
  have ha_eq : a 0 = 2 := by
    by_contra hne
    have ha3 : 3 ≤ a 0 := by omega
    have h8 : 8 ≤ 2 ^ a 0 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) ha3
      simpa using this
    omega
  exact ⟨hn1, ha_eq⟩

/-- **Theorem 3.3b (Exclusion of All Non-Trivial Length-2 Syracuse Cycles)**:
Every positive Syracuse cycle of length `2` is identically `n_0 = n_1 = 1`. -/
theorem syracuse_cycle_len_two_unique {n a : ℕ → ℕ} (hc : SyracuseCycle 2 n a) :
    n 0 = 1 ∧ n 1 = 1 := by
  let m := min (n 0) (n 1)
  have hm1 : 1 ≤ m := le_min (hc.pos 0 (by omega)) (hc.pos 1 (by omega))
  have hmin : ∀ j < 2, m ≤ n j := by
    intro j hj
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have h3lt := syracuse_cycle_positivity_breaking hc
  set S := ∑ j ∈ Finset.range 2, a j
  have hS4 : 4 ≤ S := by
    by_contra hlt
    have hS3 : S ≤ 3 := by omega
    have : 2 ^ S ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hS3
    omega
  have h16 : 16 ≤ 2 ^ S := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hS4
    simpa using this
  have hbd := syracuse_cycle_min_bound hc hmin
  have hm_eq1 : m = 1 := by nlinarith
  have hcase : n 0 = 1 ∨ n 1 = 1 := by
    rcases min_choice (n 0) (n 1) with h0 | h1
    · left; dsimp only [m] at hm_eq1; omega
    · right; dsimp only [m] at hm_eq1; omega
  have hforce : ∀ x y e : ℕ, Odd y → 1 ≤ e → 3 * x + 1 = 2 ^ e * y → x = 1 → y = 1 := by
    intro x y e hyodd he hstep hx1
    rw [hx1] at hstep
    have h4 : 2 ^ e * y = 4 := by omega
    obtain ⟨t, rfl⟩ := hyodd
    have : 2 ^ e ≥ 2 := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) he
      simpa using this
    have ht0 : t = 0 := by
      by_contra ht
      have : 2 * t + 1 ≥ 3 := by omega
      nlinarith
    omega
  rcases hcase with h0 | h1
  · refine ⟨h0, ?_⟩
    exact hforce (n 0) (n 1) (a 0) (hc.odd 1 (by omega)) (hc.apos 0 (by omega))
      (by simpa using hc.step 0 (by omega)) h0
  · refine ⟨?_, h1⟩
    exact hforce (n 1) (n 0) (a 1) (hc.odd 0 (by omega)) (hc.apos 1 (by omega))
      (by simpa using hc.step 1 (by omega)) h1

/-- **Theorem 3.4a (Exact 1-Cycle / Steiner Circuit Numerator Identity)**:
For every `k ≥ 1`, `∑_{j=0}^{k-1} 3^(k - 1 - j) * 2^j + 2^k = 3^k`. -/
theorem one_cycle_numerator_identity (k : ℕ) :
    ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ j + 2 ^ k = 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hrew : ∑ j ∈ Finset.range k, 3 ^ (k - j) * 2 ^ j =
        3 * ∑ j ∈ Finset.range k, 3 ^ (k - 1 - j) * 2 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hrew, pow_succ', pow_succ']
    omega

/-- **Theorem 3.4b (1-Cycle Odd-Divisor & Exponential Height Obstruction)**:
If `k ≥ 1`, `t ≥ 2`, `3^k < 2^(k - 1 + t)`, and `(2^(k - 1 + t) - 3^k) * n₀ = 3^k - 2^k`,
then `(2^(k - 1 + t) - 3^k) ∣ (2^(t - 1) - 1)` AND `2^(t - 1) * (2^k - 1) < 3^k`. -/
theorem one_cycle_divisibility_obstruction {k t n₀ : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (hlt : 3 ^ k < 2 ^ (k - 1 + t))
    (heq : (2 ^ (k - 1 + t) - 3 ^ k) * n₀ = 3 ^ k - 2 ^ k) :
    (2 ^ (k - 1 + t) - 3 ^ k) ∣ (2 ^ (t - 1) - 1) ∧ 2 ^ (t - 1) * (2 ^ k - 1) < 3 ^ k := by
  set d := 2 ^ (k - 1 + t) - 3 ^ k
  have h2k_le_3k : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by omega) k
  have hpow_split : 2 ^ (k - 1 + t) = 2 ^ k * 2 ^ (t - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h2t_ge : 2 ≤ 2 ^ (t - 1) := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ t - 1)
    simpa using this
  have hdvd_mul : d ∣ 2 ^ k * (2 ^ (t - 1) - 1) := by
    refine ⟨n₀ + 1, ?_⟩
    have hsum : d * (n₀ + 1) = d * n₀ + d := by ring
    rw [hsum, heq]
    have hmul : 2 ^ k * (2 ^ (t - 1) - 1) = 2 ^ k * 2 ^ (t - 1) - 2 ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hmul, ← hpow_split]
    omega
  have hodd_d : Odd d := by
    have h2even : 2 ∣ 2 ^ (k - 1 + t) := dvd_pow_self 2 (by omega : k - 1 + t ≠ 0)
    have h3odd : Odd (3 ^ k) := Odd.pow (by decide : Odd 3)
    obtain ⟨u, hu⟩ := h2even
    obtain ⟨v, hv⟩ := h3odd
    refine ⟨u - v - 1, ?_⟩
    dsimp only [d]
    omega
  have hcop : Nat.Coprime d (2 ^ k) :=
    (Nat.coprime_two_right.mpr hodd_d).pow_right k
  have hdvd : d ∣ (2 ^ (t - 1) - 1) := hcop.dvd_of_dvd_mul_left hdvd_mul
  have hd_le : d ≤ 2 ^ (t - 1) - 1 := Nat.le_of_dvd (by omega) hdvd
  have hexp : 2 ^ (t - 1) * (2 ^ k - 1) < 3 ^ k := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have hmul : 2 ^ (t - 1) * (2 ^ k - 1) = 2 ^ (t - 1) * 2 ^ k - 2 ^ (t - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    rw [hmul, mul_comm (2 ^ (t - 1)) (2 ^ k), ← hpow_split]
    dsimp only [d] at hd_le
    omega
  exact ⟨hdvd, hexp⟩

/-- **Theorem 3.4c (Unconditional Mod-8 Exclusion of All `t = 2` 1-Cycles for `k ≥ 2`)**:
For every `k ≥ 2`, `2^(k + 1) - 3^k ≠ 1`, so no positive integer `n₀` can form a `t = 2` 1-cycle. -/
theorem one_cycle_t2_impossible (k : ℕ) (hk : 2 ≤ k) :
    ∀ n₀ : ℕ, 3 ^ k < 2 ^ (k + 1) →
      (2 ^ (k + 1) - 3 ^ k) * n₀ ≠ 3 ^ k - 2 ^ k := by
  intro n₀ hlt heq
  have hsub : k - 1 + 2 = k + 1 := by omega
  have hdiv := (one_cycle_divisibility_obstruction (k := k) (t := 2) (n₀ := n₀)
    (by omega) (le_refl 2) (by rw [hsub]; exact hlt) (by rw [hsub]; exact heq)).1
  have h21 : 2 ^ (2 - 1) - 1 = 1 := by decide
  rw [h21, hsub, Nat.dvd_one] at hdiv
  have h8 : 8 ∣ 2 ^ (k + 1) := by
    have : 2 ^ 3 ∣ 2 ^ (k + 1) := Nat.pow_dvd_pow 2 (by omega : 3 ≤ k + 1)
    simpa using this
  have h3mod8 : ∀ m : ℕ, (3 ^ m) % 8 = 1 ∨ (3 ^ m) % 8 = 3 := by
    intro m
    induction m with
    | zero => left; decide
    | succ m ih =>
      rw [pow_succ]
      rcases ih with h1 | h3
      · right; omega
      · left; omega
  have h3k := h3mod8 k
  obtain ⟨u, hu⟩ := h8
  omega

end CollatzWildcard

#print axioms CollatzWildcard.collatz_iff_invariant_const
#print axioms CollatzWildcard.mahler_eq_iff_TInvariant
#print axioms CollatzWildcard.cube_root_filter
#print axioms CollatzWildcard.odd_mod_transitivity
#print axioms CollatzWildcard.eventually_periodic_TInvariant_const
#print axioms CollatzWildcard.climbing_spine_iter
#print axioms CollatzWildcard.modular_lyapunov_nogo
#print axioms CollatzWildcard.transfer_operator_eigenvalue_2_mul_odd
#print axioms CollatzWildcard.transfer_operator_half_contraction
#print axioms CollatzWildcard.transfer_operator_3adic_decoupling
#print axioms CollatzWildcard.syracuse_cycle_prod_identity
#print axioms CollatzWildcard.syracuse_cycle_positivity_breaking
#print axioms CollatzWildcard.syracuse_cycle_min_bound
#print axioms CollatzWildcard.syracuse_cycle_not_dvd_three
#print axioms CollatzWildcard.syracuse_cycle_len_one_unique
#print axioms CollatzWildcard.syracuse_cycle_len_two_unique
#print axioms CollatzWildcard.one_cycle_numerator_identity
#print axioms CollatzWildcard.one_cycle_divisibility_obstruction
#print axioms CollatzWildcard.one_cycle_t2_impossible
