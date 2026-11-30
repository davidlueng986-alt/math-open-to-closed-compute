/-!
# CollatzWave23.UCBReduction

Wave 23-6 Centralized Lean 4 Core Formalization (Zero `sorry`, Zero Mathlib, Standard Axioms Only).
-/

namespace CollatzWave23.UCBReduction

/-- Standard Collatz map on `Nat`. -/
def collatzStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Compressed (Terras / parity) Collatz map $T(n)$. -/
def compressedStep (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- 2-adic valuation $v_2(n)$ for $n > 0$ (and $0$ for $n = 0$). -/
def v2 (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + v2 (n / 2)
  else 0
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Syracuse map $S(n) = (3n + 1) / 2^{v_2(3n + 1)}$. -/
def syracuse (n : Nat) : Nat :=
  (3 * n + 1) / (2 ^ v2 (3 * n + 1))

/-- $t$-fold iteration of a function $f : \mathbb{N} \to \mathbb{N}$. -/
def iterateN (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | t + 1, n => iterateN f t (f n)

theorem iterateN_zero (f : Nat → Nat) (n : Nat) : iterateN f 0 n = n := rfl

theorem iterateN_succ (f : Nat → Nat) (t n : Nat) :
    iterateN f (t + 1) n = iterateN f t (f n) := rfl

theorem iterateN_add (f : Nat → Nat) (s t n : Nat) :
    iterateN f (s + t) n = iterateN f t (iterateN f s n) := by
  induction s generalizing n with
  | zero => simp [iterateN]
  | succ s ih =>
    rw [Nat.succ_add, iterateN_succ, iterateN_succ]
    exact ih (f n)

theorem collatzStep_even (n : Nat) (h : n % 2 = 0) : collatzStep n = n / 2 := by
  simp [collatzStep, h]

theorem collatzStep_odd (n : Nat) (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  have hne : n % 2 ≠ 0 := by omega
  simp [collatzStep, hne]

theorem compressedStep_even (n : Nat) (h : n % 2 = 0) : compressedStep n = n / 2 := by
  simp [compressedStep, h]

theorem compressedStep_odd_eq (n : Nat) (h : n % 2 = 1) : compressedStep n = (3 * n + 1) / 2 := by
  have hne : n % 2 ≠ 0 := by omega
  simp [compressedStep, hne]

theorem compressedStep_odd_mul_two (n : Nat) (h : n % 2 = 1) :
    2 * compressedStep n = 3 * n + 1 := by
  rw [compressedStep_odd_eq n h]
  omega

theorem collatz_two_steps_eq_compressed (n : Nat) (h : n % 2 = 1) :
    collatzStep (collatzStep n) = compressedStep n := by
  rw [collatzStep_odd n h]
  have heven : (3 * n + 1) % 2 = 0 := by omega
  rw [collatzStep_even (3 * n + 1) heven, compressedStep_odd_eq n h]

theorem collatz_cycle_1_4_2 : iterateN collatzStep 3 1 = 1 := by decide
theorem compressed_cycle_1_2 : iterateN compressedStep 2 1 = 1 := by decide

theorem v2_four : v2 4 = 2 := by
  unfold v2
  simp only [show (4 : Nat) ≠ 0 by decide, ↓reduceDIte, show (4 : Nat) % 2 = 0 by decide, ↓reduceIte]
  unfold v2
  simp only [show (2 : Nat) ≠ 0 by decide, ↓reduceDIte, show (2 : Nat) % 2 = 0 by decide, ↓reduceIte]
  unfold v2
  simp

theorem syracuse_one : syracuse 1 = 1 := by
  unfold syracuse
  have h4 : 3 * 1 + 1 = 4 := rfl
  rw [h4, v2_four]

/-- Exact divisibility and odd-quotient theorem for $v_2(n)$. -/
theorem pow2_v2_mul_odd (n : Nat) (hn : n > 0) :
    (n / 2 ^ v2 n) * 2 ^ v2 n = n ∧ (n / 2 ^ v2 n) % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hne : n ≠ 0 := by omega
    unfold v2
    simp only [hne, ↓reduceDIte]
    split
    · rename_i heven
      have hdiv_pos : n / 2 > 0 := by omega
      have hdiv_lt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have ⟨hmul, hodd⟩ := ih (n / 2) hdiv_lt hdiv_pos
      have hpow : 2 ^ (1 + v2 (n / 2)) = 2 ^ v2 (n / 2) * 2 := by
        rw [Nat.add_comm, Nat.pow_succ]
      have hdiv_eq : n / 2 ^ (1 + v2 (n / 2)) = (n / 2) / 2 ^ v2 (n / 2) := by
        rw [hpow, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [hdiv_eq]
      constructor
      · rw [hpow, ← Nat.mul_assoc, hmul]
        omega
      · exact hodd
    · rename_i hnot_even
      constructor
      · simp [Nat.pow_zero]
      · simp [Nat.pow_zero]
        omega

theorem syracuse_mul_pow2 (n : Nat) :
    syracuse n * 2 ^ v2 (3 * n + 1) = 3 * n + 1 := by
  unfold syracuse
  exact (pow2_v2_mul_odd (3 * n + 1) (by omega)).1

theorem syracuse_odd (n : Nat) : syracuse n % 2 = 1 := by
  unfold syracuse
  exact (pow2_v2_mul_odd (3 * n + 1) (by omega)).2

/-- `ReachesOne n` means the Collatz trajectory of `n` eventually reaches 1. -/
def ReachesOne (n : Nat) : Prop :=
  ∃ t : Nat, iterateN collatzStep t n = 1

/-- The full Collatz Conjecture. -/
def FullCollatz : Prop :=
  ∀ n : Nat, n ≥ 1 → ReachesOne n

/-- The bad set $B_+ = \{n \ge 1 : \neg \mathrm{ReachesOne}(n)\}$. -/
def BadSet (n : Nat) : Prop :=
  n ≥ 1 ∧ ¬ ReachesOne n

theorem reachesOne_one : ReachesOne 1 := ⟨0, rfl⟩

theorem reachesOne_of_step (n : Nat) (h : ReachesOne (collatzStep n)) : ReachesOne n := by
  rcases h with ⟨t, ht⟩
  exact ⟨t + 1, ht⟩

theorem reachesOne_of_double (n : Nat) (h : ReachesOne n) : ReachesOne (2 * n) := by
  apply reachesOne_of_step
  have heven : (2 * n) % 2 = 0 := by omega
  rw [collatzStep_even (2 * n) heven]
  have hdiv : (2 * n) / 2 = n := by omega
  rw [hdiv]
  exact h

theorem reachesOne_of_pow2_mul (k n : Nat) (h : ReachesOne n) : ReachesOne (2 ^ k * n) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hrewrite : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [hrewrite]
    exact reachesOne_of_double (2 ^ k * n) ih

theorem reachesOne_step_of_reachesOne (n : Nat) (h : ReachesOne n) :
    ReachesOne (collatzStep n) := by
  rcases h with ⟨t, ht⟩
  cases t with
  | zero =>
    have hn : n = 1 := ht
    subst hn
    exact ⟨2, by decide⟩
  | succ t' =>
    exact ⟨t', ht⟩

theorem badSet_collatzStep (n : Nat) (hb : BadSet n) : BadSet (collatzStep n) := by
  rcases hb with ⟨hn, hnr⟩
  constructor
  · unfold collatzStep
    split <;> omega
  · intro hstep
    exact hnr (reachesOne_of_step n hstep)

theorem badSet_mul_pow2 (k n : Nat) (hb : BadSet n) : BadSet (2 ^ k * n) := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    rcases ih with ⟨hpos, hnr⟩
    have hrewrite : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [hrewrite]
    refine ⟨by omega, ?_⟩
    intro hreach
    have hstep := reachesOne_step_of_reachesOne (2 * (2 ^ k * n)) hreach
    have heven : (2 * (2 ^ k * n)) % 2 = 0 := by omega
    rw [collatzStep_even _ heven] at hstep
    have hdiv : (2 * (2 ^ k * n)) / 2 = 2 ^ k * n := by omega
    rw [hdiv] at hstep
    exact hnr hstep

/-- Uniform Coalescence / Backward-Tree Cover `UCB(L)`:
    every window $[a, a + L)$ ($a \ge 1$) contains an integer reaching 1. -/
def UCB (L : Nat) : Prop :=
  L ≥ 1 ∧ ∀ a : Nat, a ≥ 1 → ∃ j : Nat, j < L ∧ ReachesOne (a + j)

/-- Quantitative upper Banach density bound $d^*(B_+) \le K / L < 1$ in pure integer form. -/
def UpperBanachDensityLtOne (L K : Nat) : Prop :=
  L ≥ 1 ∧ K < L ∧ ∀ a : Nat, a ≥ 1 → ∃ j : Nat, j < L ∧ ¬ BadSet (a + j)

/-- A set $S \subseteq \mathbb{N}$ is *thick* if it contains arbitrarily long intervals. -/
def IsThick (S : Nat → Prop) : Prop :=
  ∀ L : Nat, ∃ a : Nat, a ≥ 1 ∧ ∀ j : Nat, j < L → S (a + j)

/-- Step 1 of the UCB reduction chain: `UCB(L)` implies $d^*(B_+) \le (L - 1) / L < 1$. -/
theorem ucb_implies_density_lt_one (L : Nat) (hucb : UCB L) :
    UpperBanachDensityLtOne L (L - 1) := by
  rcases hucb with ⟨hL, hcov⟩
  refine ⟨hL, by omega, ?_⟩
  intro a ha
  rcases hcov a ha with ⟨j, hj, hreach⟩
  exact ⟨j, hj, fun hbad => hbad.2 hreach⟩

/-- Step 2 of the UCB reduction chain: $d^*(B_+) < 1$ rules out thickness of $B_+$. -/
theorem density_lt_one_implies_not_thick (L K : Nat) (hd : UpperBanachDensityLtOne L K) :
    ¬ IsThick BadSet := by
  rcases hd with ⟨_, _, hmiss⟩
  intro hthick
  rcases hthick L with ⟨a, ha, hall⟩
  rcases hmiss a ha with ⟨j, hj, hnotbad⟩
  exact hnotbad (hall j hj)

/-- Step 3 of the UCB reduction chain (`UCB(L)` + thickness bridge $\implies$ `FullCollatz`). -/
theorem ucb_and_thickness_implies_full_collatz (L : Nat)
    (hucb : UCB L)
    (hthick : (∃ n : Nat, BadSet n) → IsThick BadSet) :
    FullCollatz := by
  have hnot_thick : ¬ IsThick BadSet :=
    density_lt_one_implies_not_thick L (L - 1) (ucb_implies_density_lt_one L hucb)
  intro n hn
  by_cases h : ReachesOne n
  · exact h
  · exfalso
    exact hnot_thick (hthick ⟨n, hn, h⟩)

/-- Coprime-Target Lift Lemma (existence):
    every odd positive integer $m$ coprime to $3$ lifts via $3u + 1 = 2^e m$
    to an odd positive preimage $u$ with $e \in \{1, 2\}$. -/
theorem coprime_target_lift_exists (m : Nat) (hm : m ≥ 1) (hodd : m % 2 = 1) (h3 : m % 3 ≠ 0) :
    ∃ u : Nat, ∃ e : Nat, u ≥ 1 ∧ u % 2 = 1 ∧ (e = 1 ∨ e = 2) ∧ 3 * u + 1 = 2 ^ e * m := by
  by_cases hmod : m % 3 = 1
  · refine ⟨(4 * m - 1) / 3, 2, ?_, ?_, Or.inr rfl, ?_⟩
    · omega
    · omega
    · simp only [Nat.pow_succ, Nat.pow_zero]
      omega
  · have hmod2 : m % 3 = 2 := by omega
    refine ⟨(2 * m - 1) / 3, 1, ?_, ?_, Or.inl rfl, ?_⟩
    · omega
    · omega
    · simp only [Nat.pow_succ, Nat.pow_zero]
      omega

/-- Coprime-Target Lift Lemma (convergence preservation):
    if $3u + 1 = 2^e m$ for odd $u$ and $m$ reaches 1, then $u$ reaches 1. -/
theorem coprime_target_lift_reachesOne (m u e : Nat)
    (hodd : u % 2 = 1) (heq : 3 * u + 1 = 2 ^ e * m) (hm : ReachesOne m) :
    ReachesOne u := by
  apply reachesOne_of_step
  rw [collatzStep_odd u hodd, heq]
  exact reachesOne_of_pow2_mul e m hm

end CollatzWave23.UCBReduction
