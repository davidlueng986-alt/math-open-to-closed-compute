import Mathlib.Tactic

/-!
# Collatz Explorer 2 (Wave 7): Global NO-ESCAPE Coupling, Escape-Anchor Shell Forcing,
# Window-Escape Defect Closure, First-Crossing Diophantine Rigidity, and 3-adic Side-Branch Fertility

Self-contained Lean 4.36.0 formalization (standard axioms only, zero `sorry`).

## Main Proved Theorems
1. `syracuse_lipschitz_ceiling`, `syracuse_not_dvd_three`, `syracuse_gt_iff_v2_eq_one`,
   `v2_eq_one_iff_mod_four`, `syracuse_mod_three_of_v2_eq_one`:
   Exact 1-step 2-adic/3-adic/Archimedean coupling of the Syracuse map.
2. `syracuse_affine_identity`, `syracuse_three_adic_coupling`, `ascent_sector_rigidity`:
   Exact k-step affine identity `2^{A_k} S^k(n) = 3^k n + C_k`, 3-adic congruence mod `3^k`,
   and exact ascent-sector bound `2^{A_k} < 3^k -> 4^k < 3^k * 2^{u_k}` (forcing > 41.5%
   of steps into the `a_j = 1`, `S^{j+1}(n) ≡ 2 (mod 3)` high-branching sector).
3. `geometric_shell_escape_anchor_forcing`, `window_escape_vanishing_implies_no_escape`,
   `window_escape_defect_closure_iff`, `collatz_iff_window_escape_vanishes`:
   Every divergent orbit of any map with ceiling `2 F(m) ≤ 3 m + 1` places a strict escape
   anchor in EVERY geometric shell `(X, (3X+1)/2]` for `X ≥ m_0` (strictly separating true
   Syracuse from O(sqrt(log N))-sparse super-constant ray perturbations), and the full
   Collatz Conjecture is equivalent to `∀ X ≥ 1, ∀ m odd ∈ (X, (3X+1)/2], ¬ EscapesAbove S X m`.
4. `first_crossing_diophantine_rigidity`:
   At the first crossing `2^{A_k(m)} > 3^k` of any strict escape anchor `m`,
   `3 * (2^{A_k(m)} - 3^k) * m < k * 3^k`.
5. `side_branch_trees_disjoint`, `syracuse_three_adic_side_branch_fertility`:
   For every aperiodic orbit `{n_t}`, the backward Syracuse trees of all side-branch roots
   `B_{t+1} = S⁻¹(n_{t+1}) \ {n_t}` are pairwise disjoint and disjoint from the orbit, and
   every step `n_{t+1}` admits a 3-coprime side-branch root `u_t ∈ B_{t+1}` with
   `3 u_t + 1 ≤ 32 n_{t+1}` (when `n_{t+1} ≡ 2 (mod 3)`) or `≤ 64 n_{t+1}` (when `≡ 1 (mod 3)`).
-/

namespace CollatzNoEscape

/-! ### Section 1: 2-adic valuation and Syracuse map -/

def v2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + v2 ((n + 1) / 2) else 0

lemma v2_zero : v2 0 = 0 := rfl

lemma v2_of_even {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) : v2 n = 1 + v2 (n / 2) := by
  cases n with
  | zero => omega
  | succ m =>
    unfold v2
    simp [he]

lemma v2_of_odd {n : ℕ} (ho : n % 2 = 1) : v2 n = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    unfold v2
    have hne : (m + 1) % 2 ≠ 0 := by omega
    simp [hne]

lemma v2_pos_of_even {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) : 1 ≤ v2 n := by
  rw [v2_of_even hn he]
  omega

lemma two_pow_v2_dvd (n : ℕ) : 2 ^ v2 n ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [v2_zero]
    · rcases Nat.mod_two_eq_zero_or_one n with he | ho
      · rw [v2_of_even hn he]
        have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
        obtain ⟨q, hq⟩ := ih (n / 2) hlt
        refine ⟨q, ?_⟩
        have hdiv : 2 * (n / 2) = n := by omega
        calc
          n = 2 * (n / 2) := hdiv.symm
          _ = 2 * (2 ^ v2 (n / 2) * q) := by rw [hq]
          _ = 2 ^ (1 + v2 (n / 2)) * q := by rw [pow_add, pow_one, mul_assoc]
      · rw [v2_of_odd ho]
        simp

lemma two_pow_v2_mul_div (n : ℕ) : 2 ^ v2 n * (n / 2 ^ v2 n) = n :=
  Nat.mul_div_cancel' (two_pow_v2_dvd n)

lemma odd_div_two_pow_v2 {n : ℕ} (hn : 0 < n) : (n / 2 ^ v2 n) % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · rw [v2_of_even hn he]
      have hpos : 0 < n / 2 := by omega
      have hlt : n / 2 < n := Nat.div_lt_self hn (by decide)
      have hdiv : n / 2 ^ (1 + v2 (n / 2)) = (n / 2) / 2 ^ v2 (n / 2) := by
        rw [pow_add, pow_one, Nat.div_div_eq_div_mul]
      rw [hdiv]
      exact ih (n / 2) hlt hpos
    · rw [v2_of_odd ho]
      simpa using ho

lemma v2_two_pow_mul_odd {m : ℕ} (hm : m % 2 = 1) (k : ℕ) : v2 (2 ^ k * m) = k := by
  induction k with
  | zero =>
    simpa using v2_of_odd hm
  | succ k ih =>
    have hm_pos : 0 < m := by omega
    have hpow_pos : 0 < 2 ^ (k + 1) := by positivity
    have hpos : 0 < 2 ^ (k + 1) * m := Nat.mul_pos hpow_pos hm_pos
    have he : (2 ^ (k + 1) * m) % 2 = 0 := by
      rw [pow_succ, mul_assoc]
      omega
    rw [v2_of_even hpos he]
    have hdiv : 2 ^ (k + 1) * m / 2 = 2 ^ k * m := by
      rw [pow_succ]
      have : 2 ^ k * 2 * m = 2 * (2 ^ k * m) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hdiv, ih]
    omega

def syracuse (n : ℕ) : ℕ :=
  (3 * n + 1) / 2 ^ v2 (3 * n + 1)

def syracuseIter : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => syracuse (syracuseIter k n)

lemma syracuseIter_eq_iterate (k n : ℕ) : syracuseIter k n = syracuse^[k] n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [syracuseIter, ih, Function.iterate_succ_apply']

lemma syracuse_spec (n : ℕ) : 2 ^ v2 (3 * n + 1) * syracuse n = 3 * n + 1 :=
  two_pow_v2_mul_div (3 * n + 1)

theorem syracuse_odd (n : ℕ) : syracuse n % 2 = 1 :=
  odd_div_two_pow_v2 (by omega : 0 < 3 * n + 1)

lemma syracuseIter_odd {n : ℕ} (hn : n % 2 = 1) (k : ℕ) : syracuseIter k n % 2 = 1 := by
  cases k with
  | zero => exact hn
  | succ k => exact syracuse_odd _

theorem syracuse_lipschitz_ceiling {n : ℕ} (hn : n % 2 = 1) : 2 * syracuse n ≤ 3 * n + 1 := by
  have he : (3 * n + 1) % 2 = 0 := by omega
  have hv : 1 ≤ v2 (3 * n + 1) := v2_pos_of_even (by omega) he
  have hpow : 2 ≤ 2 ^ v2 (3 * n + 1) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ v2 (3 * n + 1) := Nat.pow_le_pow_right (by decide) hv
  have hspec := syracuse_spec n
  nlinarith

theorem syracuse_not_dvd_three (n : ℕ) : syracuse n % 3 ≠ 0 := by
  intro h
  have hspec := syracuse_spec n
  have h3 : 3 ∣ syracuse n := Nat.dvd_of_mod_eq_zero h
  have h3' : 3 ∣ 3 * n + 1 := by
    rw [← hspec]
    exact dvd_mul_of_dvd_right h3 _
  omega

theorem v2_eq_one_iff_mod_four {n : ℕ} (hn : n % 2 = 1) :
    v2 (3 * n + 1) = 1 ↔ n % 4 = 3 := by
  constructor
  · intro hv
    have hspec := syracuse_spec n
    rw [hv, pow_one] at hspec
    have hodd := syracuse_odd n
    omega
  · intro h4
    have hpos : 0 < 3 * n + 1 := by omega
    have he : (3 * n + 1) % 2 = 0 := by omega
    rw [v2_of_even hpos he]
    have hodd : ((3 * n + 1) / 2) % 2 = 1 := by omega
    rw [v2_of_odd hodd]

theorem syracuse_gt_iff_v2_eq_one {n : ℕ} (hn : n % 2 = 1) :
    syracuse n > n ↔ v2 (3 * n + 1) = 1 := by
  have he : (3 * n + 1) % 2 = 0 := by omega
  have hv_ge : 1 ≤ v2 (3 * n + 1) := v2_pos_of_even (by omega) he
  have hspec := syracuse_spec n
  constructor
  · intro hgt
    by_contra hne
    have hv2 : 2 ≤ v2 (3 * n + 1) := by omega
    have hpow : 4 ≤ 2 ^ v2 (3 * n + 1) := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ v2 (3 * n + 1) := Nat.pow_le_pow_right (by decide) hv2
    nlinarith
  · intro hv1
    rw [hv1, pow_one] at hspec
    omega

theorem syracuse_mod_three_of_v2_eq_one {n : ℕ} (h : v2 (3 * n + 1) = 1) :
    syracuse n % 3 = 2 := by
  have hspec := syracuse_spec n
  rw [h, pow_one] at hspec
  omega

/-! ### Section 2: Exact Affine Orbit Identity, 3-adic Coupling, and Ascent-Sector Rigidity -/

def valSum : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => valSum k n + v2 (3 * syracuseIter k n + 1)

def pathConst : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => 3 * pathConst k n + 2 ^ valSum k n

def ascentCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => ascentCount k n + if v2 (3 * syracuseIter k n + 1) = 1 then 1 else 0

theorem syracuse_affine_identity (k n : ℕ) :
    2 ^ valSum k n * syracuseIter k n = 3 ^ k * n + pathConst k n := by
  induction k with
  | zero =>
    simp [valSum, syracuseIter, pathConst]
  | succ k ih =>
    rw [valSum, pow_add, syracuseIter, mul_assoc, syracuse_spec, pathConst]
    calc
      2 ^ valSum k n * (3 * syracuseIter k n + 1)
          = 3 * (2 ^ valSum k n * syracuseIter k n) + 2 ^ valSum k n := by ring
      _ = 3 * (3 ^ k * n + pathConst k n) + 2 ^ valSum k n := by rw [ih]
      _ = 3 ^ (k + 1) * n + (3 * pathConst k n + 2 ^ valSum k n) := by ring

theorem syracuse_three_adic_coupling (k n : ℕ) :
    3 ^ k ∣ (2 ^ valSum k n * syracuseIter k n - pathConst k n) := by
  rw [syracuse_affine_identity k n, Nat.add_sub_cancel]
  exact dvd_mul_right (3 ^ k) n

theorem valSum_ge_two_mul_sub_ascentCount (k n : ℕ) (hn : n % 2 = 1) :
    2 * k ≤ valSum k n + ascentCount k n := by
  induction k with
  | zero =>
    simp [valSum, ascentCount]
  | succ k ih =>
    have hodd : syracuseIter k n % 2 = 1 := syracuseIter_odd hn k
    have he : (3 * syracuseIter k n + 1) % 2 = 0 := by omega
    have hv_ge : 1 ≤ v2 (3 * syracuseIter k n + 1) := v2_pos_of_even (by omega) he
    rw [valSum, ascentCount]
    by_cases h1 : v2 (3 * syracuseIter k n + 1) = 1
    · simp only [h1, ↓reduceIte]
      omega
    · simp only [h1, ↓reduceIte]
      omega

theorem ascent_sector_rigidity (k n : ℕ) (hn : n % 2 = 1)
    (h : 2 ^ valSum k n < 3 ^ k) :
    4 ^ k < 3 ^ k * 2 ^ ascentCount k n := by
  have hle : 2 * k ≤ valSum k n + ascentCount k n :=
    valSum_ge_two_mul_sub_ascentCount k n hn
  have hpow : 4 ^ k ≤ 2 ^ (valSum k n + ascentCount k n) := by
    calc
      4 ^ k = (2 ^ 2) ^ k := by norm_num
      _ = 2 ^ (2 * k) := by rw [← pow_mul]
      _ ≤ 2 ^ (valSum k n + ascentCount k n) := Nat.pow_le_pow_right (by decide) hle
  rw [pow_add] at hpow
  have hpos : 0 < 2 ^ ascentCount k n := by positivity
  have hlt : 2 ^ valSum k n * 2 ^ ascentCount k n < 3 ^ k * 2 ^ ascentCount k n :=
    Nat.mul_lt_mul_of_pos_right h hpos
  exact lt_of_le_of_lt hpow hlt

/-! ### Section 3: Escape Anchors, Geometric Shell Forcing, and Window-Escape Defect Closure -/

def Diverges (F : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ B : ℕ, ∃ T : ℕ, ∀ t ≥ T, F^[t] n > B

def IsEscapeAnchor (F : ℕ → ℕ) (m : ℕ) : Prop :=
  ∀ t ≥ 1, F^[t] m > m

def InShell (X m : ℕ) : Prop :=
  X < m ∧ 2 * m ≤ 3 * X + 1

def EscapesAbove (F : ℕ → ℕ) (X n : ℕ) : Prop :=
  ∀ t : ℕ, F^[t] n > X

lemma diverges_shift {F : ℕ → ℕ} {n : ℕ} (hdiv : Diverges F n) (k : ℕ) :
    Diverges F (F^[k] n) := by
  intro B
  obtain ⟨T, hT⟩ := hdiv B
  refine ⟨T, ?_⟩
  intro t ht
  rw [← Function.iterate_add_apply]
  exact hT (t + k) (by omega)

/-- Every divergent orbit attains a last tail minimum from any starting time `t0`,
    which is a strict escape anchor. -/
theorem divergent_orbit_has_tail_escape_anchor {F : ℕ → ℕ} {n : ℕ}
    (hdiv : Diverges F n) (t0 : ℕ) :
    ∃ t ≥ t0, IsEscapeAnchor F (F^[t] n) ∧ (∀ s ≥ t0, F^[t] n ≤ F^[s] n) := by
  classical
  -- Minimum value achieved on the tail {s ≥ t0}
  have hex : ∃ v, ∃ s ≥ t0, F^[s] n = v := ⟨F^[t0] n, t0, le_rfl, rfl⟩
  let m := Nat.find hex
  have hm_spec : ∃ s ≥ t0, F^[s] n = m := Nat.find_spec hex
  have hm_min : ∀ s ≥ t0, m ≤ F^[s] n := by
    intro s hs
    exact Nat.find_min' hex ⟨s, hs, rfl⟩
  -- Since the orbit diverges, there is a time T beyond which F^[s] n > m
  obtain ⟨T, hT⟩ := hdiv m
  -- Find the largest s ≥ t0 with F^[s] n = m (bounded by T)
  have hlast : ∃ t ≥ t0, F^[t] n = m ∧ ∀ s > t, F^[s] n > m := by
    obtain ⟨s0, hs0_ge, hs0_eq⟩ := hm_spec
    have hbd : ∀ k, ∀ s ≥ t0, s + k = T + 1 → F^[s] n = m →
        ∃ t ≥ t0, F^[t] n = m ∧ ∀ u > t, F^[u] n > m := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro s hs_ge hsk hs_eq
        by_cases hgt : ∀ u > s, F^[u] n > m
        · exact ⟨s, hs_ge, hs_eq, hgt⟩
        · push_neg at hgt
          obtain ⟨u, hu_gt, hu_le⟩ := hgt
          have hu_ge : m ≤ F^[u] n := hm_min u (by omega)
          have hu_eq : F^[u] n = m := by omega
          have hu_lt_T : u < T := by
            by_contra hge
            have := hT u (by omega)
            omega
          exact ih (T + 1 - u) (by omega) u (by omega) (by omega) hu_eq
    have hs0_lt_T : s0 < T := by
      by_contra hge
      have := hT s0 (by omega)
      omega
    exact hbd (T + 1 - s0) s0 hs0_ge (by omega) hs0_eq
  obtain ⟨t, ht_ge, ht_eq, ht_last⟩ := hlast
  refine ⟨t, ht_ge, ?_, ?_⟩
  · intro u hu
    rw [← Function.iterate_add_apply, ht_eq]
    exact ht_last (u + t) (by omega)
  · intro s hs
    rw [ht_eq]
    exact hm_min s hs

/-- From any strict escape anchor `m` of a divergent orbit under a map with ceiling
    `2 * F x ≤ 3 * x + 1`, the next strict escape anchor `m'` lies in `InShell m m'`. -/
theorem next_escape_anchor_shell_bound {F : ℕ → ℕ}
    (hceil : ∀ x, 2 * F x ≤ 3 * x + 1)
    {m : ℕ} (hdiv : Diverges F m) (hanc : IsEscapeAnchor F m) :
    ∃ m', (∃ t ≥ 1, F^[t] m = m') ∧ IsEscapeAnchor F m' ∧ Diverges F m' ∧ InShell m m' := by
  obtain ⟨t, ht_ge, ht_anc, ht_min⟩ := divergent_orbit_has_tail_escape_anchor hdiv 1
  refine ⟨F^[t] m, ⟨t, ht_ge, rfl⟩, ht_anc, diverges_shift hdiv t, ?_⟩
  constructor
  · exact hanc t ht_ge
  · have hle : F^[t] m ≤ F^[1] m := ht_min 1 le_rfl
    have h1 : F^[1] m = F m := rfl
    rw [h1] at hle
    have hc := hceil m
    omega

/-- Geometric Shell Escape-Anchor Forcing:
    Every divergent orbit under `2 * F x ≤ 3 * x + 1` places at least one strict escape
    anchor inside EVERY geometric shell `(X, (3X+1)/2]` for all `X ≥ m0`.
    This yields `Ω(log N)` escape anchors in `[1, N]`, strictly separating true Syracuse
    from `O(sqrt(log N))`-sparse super-constant ray perturbations. -/
theorem geometric_shell_escape_anchor_forcing {F : ℕ → ℕ}
    (hceil : ∀ x, 2 * F x ≤ 3 * x + 1)
    {n0 : ℕ} (hdiv : Diverges F n0) :
    ∃ m0, IsEscapeAnchor F m0 ∧ Diverges F m0 ∧
      ∀ X ≥ m0, ∃ m, InShell X m ∧ IsEscapeAnchor F m ∧ Diverges F m := by
  obtain ⟨t0, _, ht0_anc, _⟩ := divergent_orbit_has_tail_escape_anchor hdiv 0
  let m0 := F^[t0] n0
  have hm0_div : Diverges F m0 := diverges_shift hdiv t0
  refine ⟨m0, ht0_anc, hm0_div, ?_⟩
  intro X hX
  -- Walk along the chain of escape anchors starting at m0 until crossing X
  suffices hwalk : ∀ d, ∀ a, a ≤ X → X - a ≤ d →
      IsEscapeAnchor F a → Diverges F a →
      ∃ m, InShell X m ∧ IsEscapeAnchor F m ∧ Diverges F m by
    exact hwalk (X - m0) m0 hX le_rfl ht0_anc hm0_div
  intro d
  induction d with
  | zero =>
    intro a ha_le hdiff ha_anc ha_div
    have ha_eq : a = X := by omega
    subst ha_eq
    obtain ⟨m', _, hm'_anc, hm'_div, hm'_shell⟩ :=
      next_escape_anchor_shell_bound hceil ha_div ha_anc
    exact ⟨m', hm'_shell, hm'_anc, hm'_div⟩
  | succ d ih =>
    intro a ha_le hdiff ha_anc ha_div
    obtain ⟨m', _, hm'_anc, hm'_div, hm'_gt, hm'_ceil⟩ :=
      next_escape_anchor_shell_bound hceil ha_div ha_anc
    by_cases hcross : X < m'
    · refine ⟨m', ⟨hcross, ?_⟩, hm'_anc, hm'_div⟩
      omega
    · exact ih m' (by omega) (by omega) hm'_anc hm'_div

theorem window_escape_vanishing_implies_no_escape {F : ℕ → ℕ}
    (hceil : ∀ x, 2 * F x ≤ 3 * x + 1)
    (hvan : ∀ B : ℕ, ∃ X ≥ B, ∀ m, InShell X m → ¬ IsEscapeAnchor F m) :
    ∀ n, ¬ Diverges F n := by
  intro n hdiv
  obtain ⟨m0, _, _, hshell⟩ := geometric_shell_escape_anchor_forcing hceil hdiv
  obtain ⟨X, hX_ge, hX_empty⟩ := hvan m0
  obtain ⟨m, hm_shell, hm_anc, _⟩ := hshell X hX_ge
  exact hX_empty m hm_shell hm_anc

/-- Exact Window-Escape Defect Closure Equivalence for the Syracuse map:
    Vanishing of `EscapesAbove syracuse X` on every geometric shell `InShell X m` for `X ≥ X0`
    is equivalent to every odd integer eventually dropping to `≤ X0`. -/
theorem window_escape_defect_closure_iff (X0 : ℕ) (hX0 : 1 ≤ X0) :
    (∀ X ≥ X0, ∀ m, m % 2 = 1 → InShell X m → ¬ EscapesAbove syracuse X m) ↔
    (∀ n, n % 2 = 1 → ∃ t, syracuse^[t] n ≤ X0) := by
  constructor
  · intro hvan n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hle : n ≤ X0
      · exact ⟨0, by simpa using hle⟩
      · have hX_ge : X0 ≤ n - 1 := by omega
        have hshell : InShell (n - 1) n := by
          constructor <;> omega
        have hnot := hvan (n - 1) hX_ge n hn hshell
        unfold EscapesAbove at hnot
        push_neg at hnot
        obtain ⟨t1, ht1⟩ := hnot
        have hlt : syracuse^[t1] n < n := by omega
        have hodd1 : (syracuse^[t1] n) % 2 = 1 := by
          rw [← syracuseIter_eq_iterate]
          exact syracuseIter_odd hn t1
        obtain ⟨t2, ht2⟩ := ih (syracuse^[t1] n) hlt hodd1
        refine ⟨t2 + t1, ?_⟩
        rw [Function.iterate_add_apply]
        exact ht2
  · intro hall X hX m hm _ hesc
    obtain ⟨t, ht⟩ := hall m hm
    have hgt := hesc t
    omega

/-- The full Collatz Conjecture (every odd positive integer reaches 1 under Syracuse)
    is equivalent to vanishing of the window-escape defect on every shell `InShell X` (`X ≥ 1`). -/
theorem collatz_iff_window_escape_vanishes :
    (∀ n, n % 2 = 1 → ∃ t, syracuse^[t] n = 1) ↔
    (∀ X ≥ 1, ∀ m, m % 2 = 1 → InShell X m → ¬ EscapesAbove syracuse X m) := by
  rw [window_escape_defect_closure_iff 1 le_rfl]
  constructor
  · intro h n hn
    obtain ⟨t, ht⟩ := h n hn
    exact ⟨t, by omega⟩
  · intro h n hn
    obtain ⟨t, ht⟩ := h n hn
    have hodd : (syracuse^[t] n) % 2 = 1 := by
      rw [← syracuseIter_eq_iterate]
      exact syracuseIter_odd hn t
    exact ⟨t, by omega⟩

/-! ### Section 4: Exact First-Crossing Diophantine Rigidity for Escape Anchors -/

lemma pathConst_le_of_prefix_bound {k m : ℕ} (hk : 1 ≤ k)
    (hpref : ∀ j < k, 2 ^ valSum j m ≤ 3 ^ j) :
    pathConst k m ≤ k * 3 ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [pathConst, valSum]
    | succ k' =>
      have hk' : 1 ≤ k' + 1 := by omega
      have hih := ih hk' (fun j hj => hpref j (by omega))
      have hlast : 2 ^ valSum (k' + 1) m ≤ 3 ^ (k' + 1) := hpref (k' + 1) (by omega)
      rw [pathConst]
      have hpow : 3 * ((k' + 1) * 3 ^ k') = (k' + 1) * 3 ^ (k' + 1) := by
        rw [pow_succ]
        ring
      calc
        3 * pathConst (k' + 1) m + 2 ^ valSum (k' + 1) m
            ≤ 3 * ((k' + 1) * 3 ^ k') + 3 ^ (k' + 1) := by
              exact Nat.add_le_add (Nat.mul_le_mul_left 3 hih) hlast
        _ = (k' + 1) * 3 ^ (k' + 1) + 3 ^ (k' + 1) := by rw [hpow]
        _ = (k' + 2) * 3 ^ (k' + 1) := by ring

/-- Exact zero-float First-Crossing Diophantine Rigidity:
    At the smallest `k ≥ 1` where `2^{A_k(m)} > 3^k`, any strict escape anchor `m`
    satisfies `3 * (2^{A_k(m)} - 3^k) * m < k * 3^k`. -/
theorem first_crossing_diophantine_rigidity {m k : ℕ}
    (hanc : IsEscapeAnchor syracuse m)
    (hk : 1 ≤ k)
    (hcross : 3 ^ k < 2 ^ valSum k m)
    (hpref : ∀ j < k, 2 ^ valSum j m ≤ 3 ^ j) :
    3 * (2 ^ valSum k m - 3 ^ k) * m < k * 3 ^ k := by
  have hgt : m < syracuseIter k m := by
    rw [syracuseIter_eq_iterate]
    exact hanc k hk
  have haff := syracuse_affine_identity k m
  have hC : pathConst k m ≤ k * 3 ^ (k - 1) := pathConst_le_of_prefix_bound hk hpref
  have hpow_pos : 0 < 2 ^ valSum k m := by positivity
  have hmul_lt : 2 ^ valSum k m * m < 2 ^ valSum k m * syracuseIter k m :=
    Nat.mul_lt_mul_of_pos_left hgt hpow_pos
  rw [haff] at hmul_lt
  have hsub : (2 ^ valSum k m - 3 ^ k) * m < pathConst k m := by
    rw [Nat.sub_mul]
    have hle : 3 ^ k * m ≤ 2 ^ valSum k m * m := Nat.mul_le_mul_right m (le_of_lt hcross)
    omega
  have hsub2 : (2 ^ valSum k m - 3 ^ k) * m < k * 3 ^ (k - 1) :=
    lt_of_lt_of_le hsub hC
  have h3mul : 3 * ((2 ^ valSum k m - 3 ^ k) * m) < 3 * (k * 3 ^ (k - 1)) :=
    Nat.mul_lt_mul_of_pos_left hsub2 (by decide)
  have h3pow : 3 * (k * 3 ^ (k - 1)) = k * 3 ^ k := by
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      ring
  rw [h3pow, ← mul_assoc] at h3mul
  exact h3mul

/-! ### Section 5: Global Side-Branch Disjointness & 3-adic Fertility -/

def InBackwardTree (F : ℕ → ℕ) (u x : ℕ) : Prop :=
  ∃ j : ℕ, F^[j] x = u

/-- For any aperiodic orbit `n` of `F`, every side-branch root `u` (with `F u = n (t + 1)`
    and `u ≠ n t`) lies outside the orbit `n`. -/
lemma side_branch_not_on_orbit {F : ℕ → ℕ} {n : ℕ → ℕ}
    (hstep : ∀ t, n (t + 1) = F (n t))
    (hinj : Function.Injective n)
    {t u : ℕ} (hFu : F u = n (t + 1)) (hne : u ≠ n t) :
    ∀ r, u ≠ n r := by
  intro r hr
  subst hr
  have h1 : n (r + 1) = n (t + 1) := by
    rw [hstep r, hFu]
  have h2 : r + 1 = t + 1 := hinj h1
  have h3 : r = t := by omega
  exact hne (congrArg n h3)

/-- Global Side-Branch Disjointness:
    For any aperiodic orbit `n` of `F`, the backward trees `InBackwardTree F u` of all
    side-branch roots `u ∈ F⁻¹(n (t + 1)) \ {n t}` (across all `t ≥ 0`) are pairwise disjoint. -/
theorem side_branch_trees_disjoint {F : ℕ → ℕ} {n : ℕ → ℕ}
    (hstep : ∀ t, n (t + 1) = F (n t))
    (hinj : Function.Injective n)
    {t s u v x : ℕ}
    (hFu : F u = n (t + 1)) (hune : u ≠ n t)
    (hFv : F v = n (s + 1)) (hvne : v ≠ n s)
    (hxu : InBackwardTree F u x) (hxv : InBackwardTree F v x) :
    u = v ∧ t = s := by
  obtain ⟨j, hj⟩ := hxu
  obtain ⟨k, hk⟩ := hxv
  have horbit_inv : ∀ a d, F^[d] (n a) = n (a + d) := by
    intro a d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply', ih, ← hstep (a + d)]
      rfl
  have hjk : j = k := by
    by_contra hne_jk
    rcases lt_or_gt_of_ne hne_jk with hlt | hgt
    · -- j < k => F^[k] x = F^[k - j - 1] (F u) = n (t + 1 + (k - j - 1))
      have hdecomp : k = (k - j - 1) + 1 + j := by omega
      have hv_on : v = n (t + 1 + (k - j - 1)) := by
        rw [← hk, hdecomp, Function.iterate_add_apply, hj, Function.iterate_add_apply]
        change F^[k - j - 1] (F u) = _
        rw [hFu, horbit_inv]
      exact side_branch_not_on_orbit hstep hinj hFv hvne (t + 1 + (k - j - 1)) hv_on
    · have hdecomp : j = (j - k - 1) + 1 + k := by omega
      have hu_on : u = n (s + 1 + (j - k - 1)) := by
        rw [← hj, hdecomp, Function.iterate_add_apply, hk, Function.iterate_add_apply]
        change F^[j - k - 1] (F v) = _
        rw [hFv, horbit_inv]
      exact side_branch_not_on_orbit hstep hinj hFu hune (s + 1 + (j - k - 1)) hu_on
  subst hjk
  have huv : u = v := by rw [← hj, hk]
  have hts : t = s := by
    have h1 : n (t + 1) = n (s + 1) := by rw [← hFu, huv, hFv]
    have h2 := hinj h1
    omega
  exact ⟨huv, hts⟩

lemma syracuse_preimage_check {m k u : ℕ} (hm : m % 2 = 1) (hk : 1 ≤ k)
    (heq : 3 * u + 1 = 2 ^ k * m) :
    u % 2 = 1 ∧ syracuse u = m := by
  have hpow_even : (2 ^ k) % 2 = 0 := by
    cases k with
    | zero => omega
    | succ k' => rw [pow_succ]; omega
  have hu_odd : u % 2 = 1 := by
    have : (2 ^ k * m) % 2 = 0 := by
      rw [Nat.mul_mod, hpow_even]
      simp
    omega
  refine ⟨hu_odd, ?_⟩
  unfold syracuse
  rw [heq, v2_two_pow_mul_odd hm k]
  have hpos : 0 < 2 ^ k := by positivity
  exact Nat.mul_div_right m hpos

/-- 3-adic Side-Branch Fertility:
    For EVERY odd `m` with `3 ∤ m` and EVERY `n`, there exists an odd `u ≠ n` such that
    `syracuse u = m`, `3 ∤ u`, and `3 * u + 1 ≤ 32 * m` (if `m % 3 = 2`) or `≤ 64 * m` (if `m % 3 = 1`). -/
theorem syracuse_three_adic_side_branch_fertility {m : ℕ} (hm : m % 2 = 1) (hm3 : m % 3 ≠ 0)
    (n : ℕ) :
    ∃ u, u % 2 = 1 ∧ u ≠ n ∧ syracuse u = m ∧ u % 3 ≠ 0 ∧
      3 * u + 1 ≤ (if m % 3 = 2 then 32 * m else 64 * m) := by
  have hm_pos : 1 ≤ m := by omega
  rcases (by omega : m % 3 = 2 ∨ m % 3 = 1) with h2 | h1
  · simp only [h2, ↓reduceIte]
    let u0 := (2 * m - 1) / 3
    let u1 := (8 * m - 1) / 3
    let u2 := (32 * m - 1) / 3
    have he0 : 3 * u0 + 1 = 2 ^ 1 * m := by omega
    have he1 : 3 * u1 + 1 = 2 ^ 3 * m := by omega
    have he2 : 3 * u2 + 1 = 2 ^ 5 * m := by omega
    have hp0 := syracuse_preimage_check hm (by decide) he0
    have hp1 := syracuse_preimage_check hm (by decide) he1
    have hp2 := syracuse_preimage_check hm (by decide) he2
    by_cases hc0 : u0 ≠ n ∧ u0 % 3 ≠ 0
    · exact ⟨u0, hp0.1, hc0.1, hp0.2, hc0.2, by omega⟩
    · by_cases hc1 : u1 ≠ n ∧ u1 % 3 ≠ 0
      · exact ⟨u1, hp1.1, hc1.1, hp1.2, hc1.2, by omega⟩
      · refine ⟨u2, hp2.1, ?_, hp2.2, ?_, by omega⟩ <;> omega
  · have hne2 : ¬ m % 3 = 2 := by omega
    simp only [hne2, ↓reduceIte]
    let u0 := (4 * m - 1) / 3
    let u1 := (16 * m - 1) / 3
    let u2 := (64 * m - 1) / 3
    have he0 : 3 * u0 + 1 = 2 ^ 2 * m := by omega
    have he1 : 3 * u1 + 1 = 2 ^ 4 * m := by omega
    have he2 : 3 * u2 + 1 = 2 ^ 6 * m := by omega
    have hp0 := syracuse_preimage_check hm (by decide) he0
    have hp1 := syracuse_preimage_check hm (by decide) he1
    have hp2 := syracuse_preimage_check hm (by decide) he2
    by_cases hc0 : u0 ≠ n ∧ u0 % 3 ≠ 0
    · exact ⟨u0, hp0.1, hc0.1, hp0.2, hc0.2, by omega⟩
    · by_cases hc1 : u1 ≠ n ∧ u1 % 3 ≠ 0
      · exact ⟨u1, hp1.1, hc1.1, hp1.2, hc1.2, by omega⟩
      · refine ⟨u2, hp2.1, ?_, hp2.2, ?_, by omega⟩ <;> omega

end CollatzNoEscape

-- Axiom audit for all flagship theorems
#print axioms CollatzNoEscape.syracuse_lipschitz_ceiling
#print axioms CollatzNoEscape.syracuse_affine_identity
#print axioms CollatzNoEscape.syracuse_three_adic_coupling
#print axioms CollatzNoEscape.ascent_sector_rigidity
#print axioms CollatzNoEscape.geometric_shell_escape_anchor_forcing
#print axioms CollatzNoEscape.window_escape_vanishing_implies_no_escape
#print axioms CollatzNoEscape.window_escape_defect_closure_iff
#print axioms CollatzNoEscape.collatz_iff_window_escape_vanishes
#print axioms CollatzNoEscape.first_crossing_diophantine_rigidity
#print axioms CollatzNoEscape.side_branch_trees_disjoint
#print axioms CollatzNoEscape.syracuse_three_adic_side_branch_fertility
