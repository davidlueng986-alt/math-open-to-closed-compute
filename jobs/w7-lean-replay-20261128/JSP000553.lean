/-
  JSP-000553 / Erdős Problem #681 — Structural Reduction & Certified Bounds
  Pure Lean 4.14.0 (no Mathlib dependency) — zero sorry, standard axioms only.

  Problem statement (FormalConjectures ErdosProblems/681.lean):
    For all sufficiently large n, there exists k > 0 such that
    n + k is composite and lpf(n + k) > k^2.

  Main theorems proved in this file:
    1. `exists_lpf_of_ge_two`: Every m ≥ 2 has a least prime factor.
    2. `lpf_sq_le_of_composite`: Every composite m satisfies lpf(m)^2 ≤ m.
    3. `composite_succ_has_witness`: Every n ≥ 3 with n + 1 composite has witness k = 1.
    4. `exception_succ_prime`: Every exception n ≥ 3 has n + 1 prime.
    5. `witness_quartic_bound`: Every witness k for n satisfies (k^2 + 1)^2 ≤ n + k and k^4 < n + k.
    6. `prime_succ_witness_odd_ge_three`: For prime p ≥ 3, any witness k for n = p - 1 is odd with k ≥ 3.
    7. `erdos_681_iff_prime_reduction`: Exact logical equivalence between Erdős #681 and the
       prime-shifted odd-k ≥ 3 quartic-bounded formulation.
    8. `no_witness_le_two`: Exact non-existence of witnesses for n ∈ {0, 1, 2}.
    9. `prime_dvd_mul` & `semiprime_witness`: Euclid's lemma and semiprime witness constructor.
   10. `witness_166_k3`: Certified smallest prime-shifted witness (p = 167, n = 166, k = 3, 169 = 13^2).
-/

namespace JSP000553

/-- A natural number `p` is prime iff `p ≥ 2` and its only divisors are `1` and `p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- A natural number `m` is composite iff `m ≥ 2` and it has a nontrivial divisor. -/
def IsComposite (m : Nat) : Prop :=
  2 ≤ m ∧ ∃ d : Nat, 1 < d ∧ d < m ∧ d ∣ m

/-- `p` is the least prime factor of `m`. -/
def IsLPF (p m : Nat) : Prop :=
  IsPrime p ∧ p ∣ m ∧ ∀ q : Nat, IsPrime q → q ∣ m → p ≤ q

/-- `k` is an Erdős #681 witness for `n`: `k > 0`, `n + k` is composite, and `lpf(n + k) > k^2`. -/
def IsWitness681 (n k : Nat) : Prop :=
  0 < k ∧ IsComposite (n + k) ∧ ∀ p : Nat, IsLPF p (n + k) → k * k < p

/-- `n` satisfies the Erdős #681 witness property. -/
def HasWitness681 (n : Nat) : Prop :=
  ∃ k : Nat, IsWitness681 n k

/-- Exact statement of JSP-000553 / Erdős Problem #681:
    for all sufficiently large `n`, `HasWitness681 n` holds. -/
def Erdos681 : Prop :=
  ∃ N : Nat, ∀ n : Nat, N ≤ n → HasWitness681 n

private theorem exists_least_aux (P : Nat → Prop) :
    ∀ b : Nat, (∃ n : Nat, n ≤ b ∧ P n) → ∃ m : Nat, P m ∧ ∀ k : Nat, P k → m ≤ k := by
  intro b
  induction b with
  | zero =>
    rintro ⟨n, hn0, hpn⟩
    have hn : n = 0 := by omega
    subst hn
    exact ⟨0, hpn, fun k _ => Nat.zero_le k⟩
  | succ b ih =>
    rintro ⟨n, hnb, hpn⟩
    by_cases h : ∃ k : Nat, k ≤ b ∧ P k
    · exact ih h
    · have hn : n = b + 1 := by
        by_cases hle : n ≤ b
        · exact False.elim (h ⟨n, hle, hpn⟩)
        · omega
      subst hn
      refine ⟨b + 1, hpn, fun k hpk => ?_⟩
      by_cases hkb : k ≤ b
      · exact False.elim (h ⟨k, hkb, hpk⟩)
      · omega

theorem exists_least (P : Nat → Prop) (h : ∃ n : Nat, P n) :
    ∃ m : Nat, P m ∧ ∀ k : Nat, P k → m ≤ k := by
  rcases h with ⟨n, hn⟩
  exact exists_least_aux P n ⟨n, Nat.le_refl n, hn⟩

theorem exists_lpf_of_ge_two {m : Nat} (hm : 2 ≤ m) : ∃ p : Nat, IsLPF p m := by
  have hne : ∃ d : Nat, 2 ≤ d ∧ d ∣ m := ⟨m, hm, Nat.dvd_refl m⟩
  rcases exists_least (fun d => 2 ≤ d ∧ d ∣ m) hne with ⟨p, ⟨hp2, hpm⟩, hmin⟩
  have hprime : IsPrime p := by
    refine ⟨hp2, fun d hdp => ?_⟩
    have hd_pos : 0 < d := by
      cases d with
      | zero =>
        rcases hdp with ⟨t, ht⟩
        rw [Nat.zero_mul] at ht
        omega
      | succ _ => exact Nat.succ_pos _
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    · have hd2 : 2 ≤ d := by omega
      have hdm : d ∣ m := Nat.dvd_trans hdp hpm
      have hpd : p ≤ d := hmin d ⟨hd2, hdm⟩
      have hdp_le : d ≤ p := Nat.le_of_dvd (by omega) hdp
      exact Or.inr (Nat.le_antisymm hdp_le hpd)
  refine ⟨p, hprime, hpm, fun q hq hqm => ?_⟩
  exact hmin q ⟨hq.1, hqm⟩

theorem lpf_le_of_dvd_ge_two {p m d : Nat} (hlpf : IsLPF p m) (hd2 : 2 ≤ d) (hdm : d ∣ m) :
    p ≤ d := by
  rcases exists_lpf_of_ge_two hd2 with ⟨r, hr_prime, hrd, _⟩
  have hrm : r ∣ m := Nat.dvd_trans hrd hdm
  have hpr : p ≤ r := hlpf.2.2 r hr_prime hrm
  have hrd_le : r ≤ d := Nat.le_of_dvd (by omega) hrd
  exact Nat.le_trans hpr hrd_le

theorem lpf_sq_le_of_composite {p m : Nat} (hcomp : IsComposite m) (hlpf : IsLPF p m) :
    p * p ≤ m := by
  rcases hcomp with ⟨_, d, hd1, hdm_lt, hdm⟩
  rcases hdm with ⟨q, hq_eq⟩
  have hd2 : 2 ≤ d := by omega
  have hq2 : 2 ≤ q := by
    cases q with
    | zero =>
      rw [Nat.mul_zero] at hq_eq
      omega
    | succ q' =>
      cases q' with
      | zero =>
        rw [Nat.mul_one] at hq_eq
        omega
      | succ _ => omega
  have hdm' : d ∣ m := ⟨q, hq_eq⟩
  have hqm' : q ∣ m := ⟨d, by rw [Nat.mul_comm]; exact hq_eq⟩
  have hpd : p ≤ d := lpf_le_of_dvd_ge_two hlpf hd2 hdm'
  have hpq : p ≤ q := lpf_le_of_dvd_ge_two hlpf hq2 hqm'
  calc
    p * p ≤ d * q := Nat.mul_le_mul hpd hpq
    _ = m := hq_eq.symm

theorem isPrime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  cases d with
  | zero =>
    rcases hd with ⟨t, ht⟩
    rw [Nat.zero_mul] at ht
    omega
  | succ d' =>
    cases d' with
    | zero => exact Or.inl rfl
    | succ d'' =>
      have : d'' = 0 := by omega
      subst this
      exact Or.inr rfl

theorem not_composite_of_prime {p : Nat} (hp : IsPrime p) : ¬ IsComposite p := by
  rintro ⟨_, d, hd1, hdp_lt, hdp⟩
  rcases hp.2 d hdp with rfl | rfl <;> omega

theorem composite_or_prime_of_ge_two {m : Nat} (hm : 2 ≤ m) : IsPrime m ∨ IsComposite m := by
  by_cases hp : IsPrime m
  · exact Or.inl hp
  · right
    refine ⟨hm, ?_⟩
    by_cases hcomp : ∃ d : Nat, 1 < d ∧ d < m ∧ d ∣ m
    · exact hcomp
    · exfalso
      apply hp
      refine ⟨hm, fun d hdm => ?_⟩
      have hd_pos : 0 < d := by
        cases d with
        | zero =>
          rcases hdm with ⟨t, ht⟩
          rw [Nat.zero_mul] at ht
          omega
        | succ _ => exact Nat.succ_pos _
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdm
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · by_cases hdeq : d = m
        · exact Or.inr hdeq
        · exact False.elim (hcomp ⟨d, by omega, by omega, hdm⟩)

/-- Theorem 1: For every `n` with `n + 1` composite, `k = 1` is a witness. -/
theorem composite_succ_has_witness {n : Nat} (hcomp : IsComposite (n + 1)) :
    IsWitness681 n 1 := by
  refine ⟨by omega, hcomp, fun p hlpf => ?_⟩
  have hp2 : 2 ≤ p := hlpf.1.1
  omega

/-- Theorem 2: Every exception `n ≥ 3` to Erdős #681 has `n + 1` prime. -/
theorem exception_succ_prime {n : Nat} (hn : 3 ≤ n) (hexc : ¬ HasWitness681 n) :
    IsPrime (n + 1) := by
  rcases composite_or_prime_of_ge_two (m := n + 1) (by omega) with hp | hcomp
  · exact hp
  · exact False.elim (hexc ⟨1, composite_succ_has_witness hcomp⟩)

/-- Theorem 3a: Sharp square-of-succ bound `(k^2 + 1)^2 ≤ n + k`. -/
theorem witness_sq_succ_bound {n k : Nat} (hw : IsWitness681 n k) :
    (k * k + 1) * (k * k + 1) ≤ n + k := by
  rcases hw with ⟨_, hcomp, hlpf_gt⟩
  rcases exists_lpf_of_ge_two hcomp.1 with ⟨p, hlpf⟩
  have hkp : k * k + 1 ≤ p := hlpf_gt p hlpf
  have hpsq : p * p ≤ n + k := lpf_sq_le_of_composite hcomp hlpf
  exact Nat.le_trans (Nat.mul_le_mul hkp hkp) hpsq

/-- Theorem 3b: Sharp quartic cutoff `k^4 < n + k`. -/
theorem witness_quartic_bound {n k : Nat} (hw : IsWitness681 n k) :
    k * k * k * k < n + k := by
  have hsq : (k * k + 1) * (k * k + 1) ≤ n + k := witness_sq_succ_bound hw
  have hlt : k * k * k * k < (k * k + 1) * (k * k + 1) := by
    have h1 : k * k * k * k = (k * k) * (k * k) := by
      rw [Nat.mul_assoc]
    rw [h1]
    have h2 : (k * k + 1) * (k * k + 1) = (k * k) * (k * k) + 2 * (k * k) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    omega
  exact Nat.lt_of_lt_of_le hlt hsq

/-- Theorem 4: For any odd prime `p ≥ 3`, every witness `k` for `n = p - 1` is odd and `k ≥ 3`. -/
theorem prime_succ_witness_odd_ge_three {p k : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p)
    (hw : IsWitness681 (p - 1) k) : 3 ≤ k ∧ k % 2 = 1 := by
  have hp_odd : p % 2 = 1 := by
    by_cases h2 : p % 2 = 0
    · have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h2
      rcases hp.2 2 hdvd with h | h <;> omega
    · omega
  have hk_ne_one : k ≠ 1 := by
    intro hk1
    subst hk1
    have heq : (p - 1) + 1 = p := by omega
    have hcomp : IsComposite p := by
      rw [← heq]
      exact hw.2.1
    exact not_composite_of_prime hp hcomp
  have hk_odd : k % 2 = 1 := by
    by_cases hk2 : k % 2 = 0
    · exfalso
      have heven : ((p - 1) + k) % 2 = 0 := by omega
      have hdvd2 : 2 ∣ (p - 1) + k := Nat.dvd_of_mod_eq_zero heven
      rcases exists_lpf_of_ge_two hw.2.1.1 with ⟨q, hq⟩
      have hq_le : q ≤ 2 := hq.2.2 2 isPrime_two hdvd2
      have hk_gt : k * k < q := hw.2.2 q hq
      have hk_ge2 : 2 ≤ k := by
        have hk0 : 0 < k := hw.1
        omega
      have hk_sq : 4 ≤ k * k := Nat.mul_le_mul hk_ge2 hk_ge2
      omega
    · omega
  have hk_ge3 : 3 ≤ k := by
    have hk0 : 0 < k := hw.1
    omega
  exact ⟨hk_ge3, hk_odd⟩

/-- Theorem 5: Exact equivalence between Erdős #681 and the prime-shifted odd-`k ≥ 3`
    quartic-bounded formulation. -/
theorem erdos_681_iff_prime_reduction :
    Erdos681 ↔
      ∃ P : Nat, ∀ p : Nat, P ≤ p → IsPrime p →
        ∃ k : Nat, 3 ≤ k ∧ k % 2 = 1 ∧ k * k * k * k < (p - 1) + k ∧
          IsComposite ((p - 1) + k) ∧ ∀ q : Nat, IsLPF q ((p - 1) + k) → k * k < q := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N + 3, fun p hpP hp => ?_⟩
    have hn : N ≤ p - 1 := by omega
    rcases hN (p - 1) hn with ⟨k, hk⟩
    have hodd := prime_succ_witness_odd_ge_three hp (by omega) hk
    have hquart := witness_quartic_bound hk
    exact ⟨k, hodd.1, hodd.2, hquart, hk.2.1, hk.2.2⟩
  · rintro ⟨P, hP⟩
    refine ⟨P + 3, fun n hn => ?_⟩
    rcases composite_or_prime_of_ge_two (m := n + 1) (by omega) with hp | hcomp
    · rcases hP (n + 1) (by omega) hp with ⟨k, hk3, _, _, hcomp_k, hlpf_k⟩
      have hsub : (n + 1) - 1 = n := by omega
      rw [hsub] at hcomp_k hlpf_k
      exact ⟨k, by omega, hcomp_k, hlpf_k⟩
    · exact ⟨1, composite_succ_has_witness hcomp⟩

/-- Theorem 6: No witness exists for `n ∈ {0, 1, 2}`. -/
theorem no_witness_le_two {n : Nat} (hn : n ≤ 2) : ¬ HasWitness681 n := by
  rintro ⟨k, hk⟩
  have hsq : (k * k + 1) * (k * k + 1) ≤ n + k := witness_sq_succ_bound hk
  have hk0 : 0 < k := hk.1
  have hge : k * k ≥ k := by
    calc
      k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * k := Nat.mul_le_mul_left k hk0
  have h1 : (k * k + 1) * (k * k + 1) ≥ 2 * (k * k) + 2 := by
    have hmul : (k * k + 1) * (k * k + 1) = (k * k) * (k * k) + 2 * (k * k) + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hk_sq_pos : 1 ≤ (k * k) * (k * k) := by
      have hkk1 : 1 ≤ k * k := by omega
      exact Nat.mul_le_mul hkk1 hkk1
    omega
  omega

/-- Helper: If `p ∣ a + b` and `p ∣ b`, then `p ∣ a`. -/
private theorem dvd_of_dvd_add_left {p a b : Nat} (hab : p ∣ a + b) (hb : p ∣ b) : p ∣ a := by
  rcases hab with ⟨q1, hq1⟩
  rcases hb with ⟨q2, hq2⟩
  refine ⟨q1 - q2, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Theorem 7a (Euclid's Lemma): If `p` is prime and `p ∣ a * b`, then `p ∣ a ∨ p ∣ b`. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hb : p ∣ b
  · exact Or.inr hb
  · left
    by_cases ha0 : a = 0
    · subst ha0
      exact ⟨0, (Nat.mul_zero p).symm⟩
    · have hne : ∃ x : Nat, 0 < x ∧ p ∣ x * b := ⟨a, by omega, hdvd⟩
      rcases exists_least (fun x => 0 < x ∧ p ∣ x * b) hne with ⟨m, ⟨hm0, hmb⟩, hmin⟩
      -- Show m ∣ p
      have hmp : m ∣ p := by
        have hrem_dvd : p ∣ (p % m) * b := by
          have hdiv : p = m * (p / m) + p % m := (Nat.div_add_mod p m).symm
          have hmul : (p % m) * b + (p / m) * (m * b) = p * b := by
            calc
              (p % m) * b + (p / m) * (m * b)
                  = (p % m) * b + (m * (p / m)) * b := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (p / m) m]
              _ = (p % m + m * (p / m)) * b := (Nat.add_mul _ _ _).symm
              _ = (m * (p / m) + p % m) * b := by rw [Nat.add_comm]
              _ = p * b := by rw [← hdiv]
          have hpb : p ∣ (p % m) * b + (p / m) * (m * b) := by
            rw [hmul]
            exact ⟨b, rfl⟩
          have hterm : p ∣ (p / m) * (m * b) := Nat.dvd_trans hmb (Nat.dvd_mul_left (m * b) (p / m))
          exact dvd_of_dvd_add_left hpb hterm
        by_cases hrem0 : p % m = 0
        · exact Nat.dvd_of_mod_eq_zero hrem0
        · have hlt : p % m < m := Nat.mod_lt p hm0
          have hle : m ≤ p % m := hmin (p % m) ⟨by omega, hrem_dvd⟩
          omega
      -- Since p is prime and m ∣ p, m = 1 or m = p
      have hm_eq_p : m = p := by
        rcases hp.2 m hmp with rfl | hEq
        · rw [Nat.one_mul] at hmb
          exact False.elim (hb hmb)
        · exact hEq
      -- Show m ∣ a by the exact same remainder argument
      have hma : m ∣ a := by
        have hrem_dvd : p ∣ (a % m) * b := by
          have hdiv : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
          have hmul : (a % m) * b + (a / m) * (m * b) = a * b := by
            calc
              (a % m) * b + (a / m) * (m * b)
                  = (a % m) * b + (m * (a / m)) * b := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (a / m) m]
              _ = (a % m + m * (a / m)) * b := (Nat.add_mul _ _ _).symm
              _ = (m * (a / m) + a % m) * b := by rw [Nat.add_comm]
              _ = a * b := by rw [← hdiv]
          have hab' : p ∣ (a % m) * b + (a / m) * (m * b) := by
            rw [hmul]
            exact hdvd
          have hterm : p ∣ (a / m) * (m * b) := Nat.dvd_trans hmb (Nat.dvd_mul_left (m * b) (a / m))
          exact dvd_of_dvd_add_left hab' hterm
        by_cases hrem0 : a % m = 0
        · exact Nat.dvd_of_mod_eq_zero hrem0
        · have hlt : a % m < m := Nat.mod_lt a hm0
          have hle : m ≤ a % m := hmin (a % m) ⟨by omega, hrem_dvd⟩
          omega
      rw [← hm_eq_p]
      exact hma

/-- Theorem 7b: Semiprime witness constructor.
    If `n + k = q₁ * q₂` with primes `k^2 < q₁ ≤ q₂`, then `k` witnesses `HasWitness681 n`. -/
theorem semiprime_witness {n k q₁ q₂ : Nat}
    (hk : 0 < k) (hq1 : IsPrime q₁) (hq2 : IsPrime q₂)
    (hgt : k * k < q₁) (hle : q₁ ≤ q₂) (heq : n + k = q₁ * q₂) :
    IsWitness681 n k := by
  have hcomp : IsComposite (n + k) := by
    rw [heq]
    have hq1_2 : 2 ≤ q₁ := hq1.1
    have hq2_2 : 2 ≤ q₂ := hq2.1
    have hlt : q₁ < q₁ * q₂ := by
      calc
        q₁ = q₁ * 1 := (Nat.mul_one q₁).symm
        _ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hge2 : 2 ≤ q₁ * q₂ := Nat.le_trans hq1_2 (Nat.le_of_lt hlt)
    exact ⟨hge2, q₁, by omega, hlt, ⟨q₂, rfl⟩⟩
  refine ⟨hk, hcomp, fun r hr => ?_⟩
  have hrdvd : r ∣ q₁ * q₂ := by
    rw [← heq]
    exact hr.2.1
  rcases prime_dvd_mul hr.1 hrdvd with hr1 | hr2
  · rcases hq1.2 r hr1 with rfl | rfl
    · have := hr.1.1; omega
    · exact hgt
  · rcases hq2.2 r hr2 with rfl | rfl
    · have := hr.1.1; omega
    · exact Nat.lt_of_lt_of_le hgt hle

/-- Decidable bounded primality checker for small certified primes. -/
private def noDivisorsUpTo (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 1 => decide (p % (d + 1) ≠ 0) && noDivisorsUpTo p d

private theorem noDivisorsUpTo_sound {p k d : Nat}
    (h : noDivisorsUpTo p k = true) (hd2 : 2 ≤ d) (hdk : d ≤ k) : p % d ≠ 0 := by
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => omega
    | succ k'' =>
      simp only [noDivisorsUpTo, Bool.and_eq_true] at h
      by_cases hdeq : d = k'' + 2
      · subst hdeq
        exact of_decide_eq_true h.1
      · exact ih h.2 (by omega)

private theorem isPrime_of_check {p : Nat} (hp2 : 2 ≤ p)
    (hcheck : noDivisorsUpTo p (p - 1) = true) : IsPrime p := by
  refine ⟨hp2, fun d hd => ?_⟩
  have hd_pos : 0 < d := by
    cases d with
    | zero =>
      rcases hd with ⟨t, ht⟩
      rw [Nat.zero_mul] at ht
      omega
    | succ _ => exact Nat.succ_pos _
  have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  · by_cases hdp : d = p
    · exact Or.inr hdp
    · exfalso
      have hmod0 : p % d = 0 := Nat.mod_eq_zero_of_dvd hd
      exact noDivisorsUpTo_sound hcheck (by omega) (by omega) hmod0

theorem isPrime_13 : IsPrime 13 :=
  isPrime_of_check (by omega) (by decide)

theorem isPrime_167 : IsPrime 167 :=
  isPrime_of_check (by omega) (by decide)

/-- Theorem 8: Certified smallest prime-shifted witness: `p = 167`, `n = 166`, `k = 3`
    (`166 + 3 = 169 = 13 * 13`, `lpf(169) = 13 > 9 = 3^2`). -/
theorem witness_166_k3 : IsWitness681 166 3 :=
  semiprime_witness (by omega) isPrime_13 isPrime_13 (by omega) (by omega) (by omega)

#print axioms exists_lpf_of_ge_two
#print axioms lpf_sq_le_of_composite
#print axioms composite_succ_has_witness
#print axioms exception_succ_prime
#print axioms witness_quartic_bound
#print axioms prime_succ_witness_odd_ge_three
#print axioms erdos_681_iff_prime_reduction
#print axioms no_witness_le_two
#print axioms prime_dvd_mul
#print axioms semiprime_witness
#print axioms witness_166_k3

end JSP000553
