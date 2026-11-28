/-
  CollatzDisproofObstructions.lean
  Collatz Explorer 4 (Disproof & Counterexample)

  100% self-contained pure Lean 4 formalization (Init only, zero Mathlib,
  zero `sorry`, standard axioms only) proving structural obstructions to
  disproving the Collatz conjecture:
    1. affine_orbit_identity: 2^k * T^k(n) = 3^{w_k(n)} * n + C_k(n)
    2. affine_lift_shift: T^k(r + 2^k * m) = T^k(r) + 3^{w_k(r)} * m
    3. odd_has_inv_mod_pow2: Hensel modular inverse for all odd a mod 2^k
    4. surjective_mod_pow2_mixed: full surjectivity mod 2^k for any mixed modulus 2^k * d (d odd)
    5. no_proper_invariant_congruence_family & no_proper_T_invariant_congruence_family:
       no finite-modulus self-sustaining escaping family exists
    6. parity_injective_mod_pow2: exact 2-adic parity-vector injectivity mod 2^k
    7. no_eventually_periodic_parity_divergence: eventually periodic parity forces
       exact periodicity T^{t0+p}(n) = T^{t0}(n), ruling out divergence
    8. cycle_equation_exact: if T^k(n) = n with n > 0 and oddCount k n > 0, then
       3^{w_k(n)} < 2^k, (2^k - 3^{w_k(n)}) * n = C_k(n), and (2^k - 3^{w_k(n)}) ∣ C_k(n).
-/

namespace CollatzExplorer4

/-- Compressed Collatz map: T(n) = n/2 if n is even, (3n+1)/2 if n is odd. -/
def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- k-fold iterate of T. -/
def Titer : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => Titer k (T n)

/-- Number of odd steps encountered in the first k steps starting from n. -/
def oddCount : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => n % 2 + oddCount k (T n)

/-- Exact Böhm–Sontacchi affine constant C_k(n). -/
def affineConst : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => (n % 2) * 3 ^ (oddCount k (T n)) + 2 * affineConst k (T n)

theorem two_pow_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)

theorem T_even (n : Nat) (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

theorem T_odd (n : Nat) (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  have hne : n % 2 ≠ 0 := by omega
  simp [T, hne]

theorem two_mul_T_even (n : Nat) (h : n % 2 = 0) : 2 * T n = n := by
  rw [T_even n h]; omega

theorem two_mul_T_odd (n : Nat) (h : n % 2 = 1) : 2 * T n = 3 * n + 1 := by
  rw [T_odd n h]; omega

theorem Titer_add (a b n : Nat) : Titer (a + b) n = Titer b (Titer a n) := by
  induction a generalizing n with
  | zero => simp [Titer]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    simp only [Titer]
    exact ih (T n)

/-- Theorem 1: Exact affine orbit identity 2^k * T^k(n) = 3^{w_k(n)} * n + C_k(n). -/
theorem affine_orbit_identity (k n : Nat) :
    2 ^ k * Titer k n = 3 ^ (oddCount k n) * n + affineConst k n := by
  induction k generalizing n with
  | zero =>
    simp [Titer, oddCount, affineConst]
  | succ k ih =>
    simp only [Titer, oddCount, affineConst]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, Nat.mul_assoc, ih (T n)]
    by_cases he : n % 2 = 0
    · rw [he, Nat.zero_add, Nat.zero_mul, Nat.zero_add, Nat.mul_add]
      have h2T : 2 * (3 ^ oddCount k (T n) * T n) = 3 ^ oddCount k (T n) * n := by
        calc 2 * (3 ^ oddCount k (T n) * T n)
            = 3 ^ oddCount k (T n) * (2 * T n) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
          _ = 3 ^ oddCount k (T n) * n := by rw [two_mul_T_even n he]
      rw [h2T]
    · have ho : n % 2 = 1 := by omega
      rw [ho, Nat.one_mul, Nat.mul_add]
      have h2T : 2 * (3 ^ oddCount k (T n) * T n) = 3 ^ oddCount k (T n) * (3 * n + 1) := by
        calc 2 * (3 ^ oddCount k (T n) * T n)
            = 3 ^ oddCount k (T n) * (2 * T n) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
          _ = 3 ^ oddCount k (T n) * (3 * n + 1) := by rw [two_mul_T_odd n ho]
      rw [h2T, Nat.mul_add, Nat.mul_one]
      have h3pow : 3 ^ (1 + oddCount k (T n)) * n = 3 ^ oddCount k (T n) * (3 * n) := by
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_assoc]
      rw [h3pow, Nat.add_assoc]

/-- Theorem 2: Exact 2-adic affine lift formula. -/
theorem affine_lift_shift (k r m : Nat) :
    Titer k (r + 2 ^ k * m) = Titer k r + 3 ^ (oddCount k r) * m ∧
    oddCount k (r + 2 ^ k * m) = oddCount k r := by
  induction k generalizing r m with
  | zero =>
    simp [Titer, oddCount]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hmod : (r + 2 ^ (k + 1) * m) % 2 = r % 2 := by
      rw [hpow, Nat.mul_assoc]
      omega
    by_cases he : r % 2 = 0
    · have he' : (r + 2 ^ (k + 1) * m) % 2 = 0 := by omega
      have hT : T (r + 2 ^ (k + 1) * m) = T r + 2 ^ k * m := by
        rw [T_even _ he', T_even _ he, hpow, Nat.mul_assoc]
        omega
      simp only [Titer, oddCount, hmod, he, Nat.zero_add]
      rw [hT]
      exact ih (T r) m
    · have ho : r % 2 = 1 := by omega
      have ho' : (r + 2 ^ (k + 1) * m) % 2 = 1 := by omega
      have hT : T (r + 2 ^ (k + 1) * m) = T r + 2 ^ k * (3 * m) := by
        rw [T_odd _ ho', T_odd _ ho, hpow]
        have hcalc : 3 * (r + 2 * 2 ^ k * m) + 1 = (3 * r + 1) + 2 * (2 ^ k * (3 * m)) := by
          have : 3 * (2 * 2 ^ k * m) = 2 * (2 ^ k * (3 * m)) := by
            calc 3 * (2 * 2 ^ k * m)
                = 3 * (2 * (2 ^ k * m)) := by rw [Nat.mul_assoc 2]
              _ = 2 * (3 * (2 ^ k * m)) := by rw [Nat.mul_left_comm]
              _ = 2 * (2 ^ k * (3 * m)) := by rw [Nat.mul_left_comm 3]
          omega
        rw [hcalc]
        omega
      simp only [Titer, oddCount, hmod, ho]
      rw [hT]
      have hih := ih (T r) (3 * m)
      refine ⟨?_, ?_⟩
      · rw [hih.1]
        have h3 : 3 ^ (1 + oddCount k (T r)) * m = 3 ^ oddCount k (T r) * (3 * m) := by
          rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_assoc]
        rw [h3]
      · have h2 := hih.2
        omega

theorem pow3_odd (w : Nat) : 3 ^ w % 2 = 1 := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [Nat.pow_succ]
    omega

theorem mul_odd (a b : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) : (a * b) % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

/-- Theorem 3 (Hensel lifting mod 2^k): Every odd integer has a multiplicative inverse mod 2^k. -/
theorem odd_has_inv_mod_pow2 (k a : Nat) (ha : a % 2 = 1) :
    ∃ u : Nat, u < 2 ^ k ∧ (a * u) % 2 ^ k = 1 % 2 ^ k := by
  induction k with
  | zero =>
    exact ⟨0, by decide, by simp⟩
  | succ k ih =>
    let ⟨u, hu_lt, hu_inv⟩ := ih
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2 ^ k := two_pow_pos k
    have h2pos : 1 < 2 ^ (k + 1) := by rw [hpow]; omega
    have h1mod : 1 % 2 ^ (k + 1) = 1 := Nat.mod_eq_of_lt h2pos
    by_cases hgood : (a * u) % 2 ^ (k + 1) = 1
    · refine ⟨u, ?_, ?_⟩
      · rw [hpow]; omega
      · rw [hgood, h1mod]
    · refine ⟨u + 2 ^ k, ?_, ?_⟩
      · rw [hpow]; omega
      · rw [h1mod]
        cases k with
        | zero =>
          simp only [Nat.pow_zero, Nat.pow_one] at *
          have : u = 0 := by omega
          subst this
          simp at hgood
          omega
        | succ k' =>
          have h1k : 1 % 2 ^ (k' + 1) = 1 := Nat.mod_eq_of_lt (by
            have := two_pow_pos k'
            rw [Nat.pow_succ]; omega)
          rw [h1k] at hu_inv
          let M := 2 ^ (k' + 1)
          have hM_pos : 0 < M := two_pow_pos (k' + 1)
          have hrem : (a * u) % (2 * M) = M + 1 := by
            have hdiv := Nat.div_add_mod (a * u) (2 * M)
            have hlt := Nat.mod_lt (a * u) (by omega : 0 < 2 * M)
            have hsub : ((a * u) % (2 * M)) % M = 1 := by
              have h1 : (a * u) % M = ((a * u) % (2 * M)) % M := by
                have h2 : a * u = 2 * M * ((a * u) / (2 * M)) + (a * u) % (2 * M) := by omega
                conv_lhs => rw [h2]
                rw [show 2 * M * ((a * u) / (2 * M)) = M * (2 * ((a * u) / (2 * M))) by
                  rw [Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]]
                rw [Nat.mul_add_mod]
              change (a * u) % M = 1 at hu_inv
              omega
            change (a * u) % (2 * M) ≠ 1 at hgood
            omega
          have ha_decomp : a = 2 * (a / 2) + 1 := by omega
          have hexp : a * (u + M) = a * u + M + 2 * M * (a / 2) := by
            calc a * (u + M)
                = a * u + a * M := Nat.mul_add a u M
              _ = a * u + (2 * (a / 2) + 1) * M := by conv_lhs => rw [ha_decomp]
              _ = a * u + (2 * (a / 2) * M + 1 * M) := by rw [Nat.add_mul]
              _ = a * u + M + 2 * M * (a / 2) := by
                    rw [Nat.one_mul]
                    have : 2 * (a / 2) * M = 2 * M * (a / 2) := by
                      rw [Nat.mul_assoc, Nat.mul_comm (a / 2) M, ← Nat.mul_assoc]
                    omega
          change (a * (u + M)) % (2 * M) = 1
          rw [hexp, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod, Nat.add_mod, hrem]
          rw [Nat.mod_eq_of_lt (by omega : M < 2 * M)]
          have h2M : M + 1 + M = 2 * M * 1 + 1 := by omega
          rw [h2M, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]

/-- Theorem 4 (Full 2-adic Surjectivity mod 2^k for any mixed modulus 2^k * d, d odd). -/
theorem surjective_mod_pow2_mixed (k r s d : Nat) (hd : d % 2 = 1) :
    ∃ m : Nat, m < 2 ^ k ∧ Titer k (r + 2 ^ k * d * m) % 2 ^ k = s % 2 ^ k := by
  have hcoef_odd : (3 ^ oddCount k r * d) % 2 = 1 :=
    mul_odd _ _ (pow3_odd (oddCount k r)) hd
  let ⟨u, _, hu⟩ := odd_has_inv_mod_pow2 k (3 ^ oddCount k r * d) hcoef_odd
  let M := 2 ^ k
  have hM_pos : 0 < M := two_pow_pos k
  let delta := (s % M + M - Titer k r % M) % M
  let m := (u * delta) % M
  refine ⟨m, Nat.mod_lt _ hM_pos, ?_⟩
  have hshift := (affine_lift_shift k r (d * m)).1
  rw [Nat.mul_assoc (2 ^ k) d m, hshift]
  have hmul : (3 ^ oddCount k r * (d * m)) % M = delta % M := by
    rw [← Nat.mul_assoc]
    calc (3 ^ oddCount k r * d * m) % M
        = ((3 ^ oddCount k r * d) * ((u * delta) % M)) % M := rfl
      _ = ((3 ^ oddCount k r * d) * (u * delta)) % M := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (((3 ^ oddCount k r * d) * u) * delta) % M := by rw [Nat.mul_assoc]
      _ = ((((3 ^ oddCount k r * d) * u) % M) * (delta % M)) % M := by rw [Nat.mul_mod]
      _ = ((1 % M) * (delta % M)) % M := by rw [hu]
      _ = (1 * delta) % M := by rw [← Nat.mul_mod]
      _ = delta % M := by rw [Nat.one_mul]
  change (Titer k r + 3 ^ oddCount k r * (d * m)) % M = s % M
  rw [Nat.add_mod, hmul]
  have htr_lt : Titer k r % M < M := Nat.mod_lt _ hM_pos
  have hs_lt : s % M < M := Nat.mod_lt _ hM_pos
  have hdelta_eq : delta % M = (s % M + M - Titer k r % M) % M := Nat.mod_mod _ M
  rw [hdelta_eq, Nat.add_mod_mod]
  have hsum : Titer k r % M + (s % M + M - Titer k r % M) = s % M + M := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_mod]

/-- Theorem 5 (No Finite-Modulus Self-Sustaining Escaping Family under T^k). -/
theorem no_proper_invariant_congruence_family (k : Nat) (S : Nat → Prop)
    (hper : ∀ x y, x % 2 ^ k = y % 2 ^ k → (S x ↔ S y))
    (hne : ∃ r, S r)
    (hinv : ∀ n, S n → S (Titer k n)) :
    ∀ x, S x := by
  intro x
  let ⟨r, hr⟩ := hne
  let ⟨m, _, hm⟩ := surjective_mod_pow2_mixed k r x 1 (by decide)
  have hrm : (r + 2 ^ k * 1 * m) % 2 ^ k = r % 2 ^ k := by
    rw [Nat.mul_one, Nat.add_mul_mod_self_left]
  have hSrm : S (r + 2 ^ k * 1 * m) := (hper _ _ hrm).mpr hr
  have hST : S (Titer k (r + 2 ^ k * 1 * m)) := hinv _ hSrm
  exact (hper _ _ hm).mp hST

/-- Corollary 5b (No Finite-Modulus Self-Sustaining Escaping Family under single-step T). -/
theorem no_proper_T_invariant_congruence_family (k : Nat) (S : Nat → Prop)
    (hper : ∀ x y, x % 2 ^ k = y % 2 ^ k → (S x ↔ S y))
    (hne : ∃ r, S r)
    (hinv1 : ∀ n, S n → S (T n)) :
    ∀ x, S x := by
  have hinvk : ∀ j n, S n → S (Titer j n) := by
    intro j
    induction j with
    | zero => intro n hn; exact hn
    | succ j ih => intro n hn; exact ih (T n) (hinv1 n hn)
  exact no_proper_invariant_congruence_family k S hper hne (hinvk k)

/-- Theorem 6 (2-adic Parity-Vector Injectivity mod 2^k). -/
theorem parity_injective_mod_pow2 (k a b : Nat)
    (hpar : ∀ j, j < k → Titer j a % 2 = Titer j b % 2) :
    a % 2 ^ k = b % 2 ^ k := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    have h0 : a % 2 = b % 2 := hpar 0 (Nat.zero_lt_succ k)
    have htail : ∀ j, j < k → Titer j (T a) % 2 = Titer j (T b) % 2 := by
      intro j hj
      exact hpar (j + 1) (Nat.succ_lt_succ hj)
    have hTmod : T a % 2 ^ k = T b % 2 ^ k := ih (T a) (T b) htail
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h2Tmod : (2 * T a) % 2 ^ (k + 1) = (2 * T b) % 2 ^ (k + 1) := by
      rw [hpow, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hTmod]
    by_cases he : a % 2 = 0
    · have heb : b % 2 = 0 := by omega
      rw [two_mul_T_even a he, two_mul_T_even b heb] at h2Tmod
      exact h2Tmod
    · have hoa : a % 2 = 1 := by omega
      have hob : b % 2 = 1 := by omega
      rw [two_mul_T_odd a hoa, two_mul_T_odd b hob] at h2Tmod
      let M := 2 ^ (k + 1)
      have hM_pos : 0 < M := two_pow_pos (k + 1)
      have h3ab : (3 * a) % M = (3 * b) % M := by
        have h1 : (3 * a + 1) % M = ((3 * a) % M + 1) % M := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : (3 * b + 1) % M = ((3 * b) % M + 1) % M := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hla := Nat.mod_lt (3 * a) hM_pos
        have hlb := Nat.mod_lt (3 * b) hM_pos
        have hxy : ((3 * a) % M + 1) % M = ((3 * b) % M + 1) % M := by
          rw [← h1, ← h2]; exact h2Tmod
        by_cases hax : (3 * a) % M + 1 = M
        · have hax0 : ((3 * a) % M + 1) % M = 0 := by rw [hax, Nat.mod_self]
          rw [hax0] at hxy
          have hbx : (3 * b) % M + 1 = M := Classical.byContradiction fun hne => by
            have hlt : (3 * b) % M + 1 < M := by omega
            rw [Nat.mod_eq_of_lt hlt] at hxy
            omega
          omega
        · have hlt_a : (3 * a) % M + 1 < M := by omega
          rw [Nat.mod_eq_of_lt hlt_a] at hxy
          by_cases hbx : (3 * b) % M + 1 = M
          · rw [hbx, Nat.mod_self] at hxy; omega
          · have hlt_b : (3 * b) % M + 1 < M := by omega
            rw [Nat.mod_eq_of_lt hlt_b] at hxy
            omega
      let ⟨u, _, hu⟩ := odd_has_inv_mod_pow2 (k + 1) 3 (by decide)
      calc a % M
          = (1 * a) % M := by rw [Nat.one_mul]
        _ = ((1 % M) * (a % M)) % M := by rw [Nat.mul_mod]
        _ = (((3 * u) % M) * (a % M)) % M := by rw [hu]
        _ = ((3 * u) * a) % M := by rw [← Nat.mul_mod]
        _ = (u * (3 * a)) % M := by rw [Nat.mul_comm 3 u, Nat.mul_assoc]
        _ = ((u % M) * ((3 * a) % M)) % M := by rw [Nat.mul_mod]
        _ = ((u % M) * ((3 * b) % M)) % M := by rw [h3ab]
        _ = (u * (3 * b)) % M := by rw [← Nat.mul_mod]
        _ = ((3 * u) * b) % M := by rw [Nat.mul_comm 3 u, Nat.mul_assoc]
        _ = (((3 * u) % M) * (b % M)) % M := by rw [Nat.mul_mod]
        _ = ((1 % M) * (b % M)) % M := by rw [hu]
        _ = (1 * b) % M := by rw [← Nat.mul_mod]
        _ = b % M := by rw [Nat.one_mul]

theorem lt_two_pow_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Theorem 7 (No Divergent Orbit with Eventually Periodic Parity Sequence). -/
theorem no_eventually_periodic_parity_divergence (n t0 p : Nat)
    (hper : ∀ j, Titer (t0 + j + p) n % 2 = Titer (t0 + j) n % 2) :
    Titer (t0 + p) n = Titer t0 n := by
  let x := Titer t0 n
  let y := Titer (t0 + p) n
  let K := x + y + 1
  have hpar : ∀ j, j < K → Titer j y % 2 = Titer j x % 2 := by
    intro j _
    change Titer j (Titer (t0 + p) n) % 2 = Titer j (Titer t0 n) % 2
    rw [← Titer_add (t0 + p) j n, ← Titer_add t0 j n]
    have hidx : t0 + p + j = t0 + j + p := by omega
    rw [hidx]
    exact hper j
  have hmod : y % 2 ^ K = x % 2 ^ K := parity_injective_mod_pow2 K y x hpar
  have hK_lt : K < 2 ^ K := lt_two_pow_self K
  have hx_lt : x < 2 ^ K := by omega
  have hy_lt : y < 2 ^ K := by omega
  rw [Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hx_lt] at hmod
  exact hmod

theorem affineConst_pos_of_oddCount_pos (k n : Nat) (h : 0 < oddCount k n) :
    0 < affineConst k n := by
  induction k generalizing n with
  | zero => simp [oddCount] at h
  | succ k ih =>
    simp only [oddCount, affineConst] at *
    by_cases he : n % 2 = 0
    · rw [he] at *
      have h1 : 0 < oddCount k (T n) := by omega
      have h2 := ih (T n) h1
      omega
    · have ho : n % 2 = 1 := by omega
      rw [ho]
      have h3pos : 0 < 3 ^ oddCount k (T n) := Nat.pow_pos (by decide)
      omega

/-- Theorem 8 (Exact Cycle Integrality & Strict Exponent Bound). -/
theorem cycle_equation_exact (k n : Nat) (hn : 0 < n)
    (hcyc : Titer k n = n) (hodd : 0 < oddCount k n) :
    3 ^ (oddCount k n) < 2 ^ k ∧
    (2 ^ k - 3 ^ (oddCount k n)) * n = affineConst k n ∧
    (2 ^ k - 3 ^ (oddCount k n)) ∣ affineConst k n := by
  have hid := affine_orbit_identity k n
  rw [hcyc] at hid
  have hcpos : 0 < affineConst k n := affineConst_pos_of_oddCount_pos k n hodd
  have hlt_mul : 3 ^ (oddCount k n) * n < 2 ^ k * n := by omega
  have hlt : 3 ^ (oddCount k n) < 2 ^ k := Classical.byContradiction fun hge => by
    have hle : 2 ^ k ≤ 3 ^ (oddCount k n) := by omega
    have hmul_le : 2 ^ k * n ≤ 3 ^ (oddCount k n) * n := Nat.mul_le_mul_right n hle
    omega
  have heq : (2 ^ k - 3 ^ (oddCount k n)) * n = affineConst k n := by
    rw [Nat.sub_mul]
    omega
  exact ⟨hlt, heq, ⟨n, heq.symm⟩⟩

end CollatzExplorer4

#print axioms CollatzExplorer4.affine_orbit_identity
#print axioms CollatzExplorer4.affine_lift_shift
#print axioms CollatzExplorer4.odd_has_inv_mod_pow2
#print axioms CollatzExplorer4.surjective_mod_pow2_mixed
#print axioms CollatzExplorer4.no_proper_invariant_congruence_family
#print axioms CollatzExplorer4.no_proper_T_invariant_congruence_family
#print axioms CollatzExplorer4.parity_injective_mod_pow2
#print axioms CollatzExplorer4.no_eventually_periodic_parity_divergence
#print axioms CollatzExplorer4.cycle_equation_exact
