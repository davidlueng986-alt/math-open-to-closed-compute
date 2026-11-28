/-
  JSP-000186 / Erdős Problem #197:
  Structural Obstruction Theorems & Run-Length Spectrum Equivalence
  for Monotone-3-AP-Free Two-Set Partitions of ℕ

  Pure Lean 4 (zero external dependencies; standard axioms only).
  Verified on davidlueng986-alt/math-open-to-closed-compute (ci/jsp-w8-07-20261128).
-/

namespace Erdos197

/-- A sequence `a : Nat → Nat` has a strictly increasing 3-term arithmetic progression
    at indices `i < j < k`. -/
def HasIncreasing3AP (a : Nat → Nat) : Prop :=
  ∃ i j k : Nat, i < j ∧ j < k ∧ a i < a j ∧ a j < a k ∧ a i + a k = 2 * a j

/-- A sequence `a : Nat → Nat` has a strictly decreasing 3-term arithmetic progression
    at indices `i < j < k`. -/
def HasDecreasing3AP (a : Nat → Nat) : Prop :=
  ∃ i j k : Nat, i < j ∧ j < k ∧ a k < a j ∧ a j < a i ∧ a i + a k = 2 * a j

/-- A sequence `a : Nat → Nat` has a monotone 3-term arithmetic progression. -/
def HasMonotone3AP (a : Nat → Nat) : Prop :=
  HasIncreasing3AP a ∨ HasDecreasing3AP a

/-- `f : Nat → Nat` is a bijection from `Nat` onto `{x | A x}`. -/
def IsPermOf (A : Nat → Prop) (f : Nat → Nat) : Prop :=
  (∀ n, A (f n)) ∧ (∀ i j, f i = f j → i = j) ∧ (∀ x, A x → ∃ n, f n = x)

/-- `A ⊆ ℕ` is admissibly permutable if it admits an order-type-ω permutation
    avoiding monotone 3-term arithmetic progressions. -/
def Admissible (A : Nat → Prop) : Prop :=
  ∃ f : Nat → Nat, IsPermOf A f ∧ ¬ HasMonotone3AP f

/-- `(A, B)` is a two-set partition of `ℕ`. -/
def IsTwoPartition (A B : Nat → Prop) : Prop :=
  (∀ n, A n ∨ B n) ∧ (∀ n, ¬ (A n ∧ B n))

/-- `A` contains a contiguous block of length `G`. -/
def HasBlock (A : Nat → Prop) (G : Nat) : Prop :=
  ∃ x : Nat, ∀ r : Nat, r < G → A (x + r)

/-- `A` contains infinitely many contiguous blocks of length `G`. -/
def HasInfBlocks (A : Nat → Prop) (G : Nat) : Prop :=
  ∀ N : Nat, ∃ x : Nat, x ≥ N ∧ ∀ r : Nat, r < G → A (x + r)

/-- `A` is eventually `G`-syndetic: every `G` consecutive naturals `≥ N0` meet `A`. -/
def EventuallySyndetic (A : Nat → Prop) (G : Nat) : Prop :=
  ∃ N0 : Nat, ∀ m : Nat, m ≥ N0 → ∃ r : Nat, r < G ∧ A (m + r)

/-- Helper 1: No strictly decreasing sequence `Nat → Nat` exists. -/
theorem no_strictly_decreasing_nat (g : Nat → Nat) (h : ∀ k, g (k + 1) < g k) : False := by
  have hle : ∀ k, g k + k ≤ g 0 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      have hk := h k
      omega
  have hbad := hle (g 0 + 1)
  omega

/-- Helper 2: Maximum value of `f` on `{0, ..., n}`. -/
def maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => max (maxUpTo f n) (f (n + 1))

theorem le_maxUpTo (f : Nat → Nat) : ∀ n i, i ≤ n → f i ≤ maxUpTo f n := by
  intro n
  induction n with
  | zero =>
    intro i hi
    have : i = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ n ih =>
    intro i hi
    unfold maxUpTo
    by_cases h : i ≤ n
    · exact Nat.le_trans (ih i h) (Nat.le_max_left _ _)
    · have : i = n + 1 := by omega
      subst this
      exact Nat.le_max_right _ _

/-- Helper 3: Noncomputable inverse of `f` on `A`. -/
noncomputable def invPos {A : Nat → Prop} {f : Nat → Nat} (hf : IsPermOf A f)
    (x : Nat) (hx : A x) : Nat :=
  Classical.choose (hf.2.2 x hx)

theorem invPos_spec {A : Nat → Prop} {f : Nat → Nat} (hf : IsPermOf A f)
    (x : Nat) (hx : A x) : f (invPos hf x hx) = x :=
  Classical.choose_spec (hf.2.2 x hx)

theorem invPos_gt_of_gt_maxUpTo {A : Nat → Prop} {f : Nat → Nat} (hf : IsPermOf A f)
    (P : Nat) (x : Nat) (hx : A x) (hgt : maxUpTo f P < x) : P < invPos hf x hx := by
  apply Classical.byContradiction
  intro hle
  have hle' : invPos hf x hx ≤ P := by omega
  have hbound := le_maxUpTo f P (invPos hf x hx) hle'
  rw [invPos_spec hf x hx] at hbound
  omega

/-! ## Theorem 1: Doubling-Orbit Obstruction -/

/-- If `A` admits a permutation avoiding strictly increasing 3-APs, then `A` cannot
    contain `x` together with the entire doubling orbit `{x + 2^k * d | k ∈ ℕ}` for `d > 0`. -/
theorem doubling_orbit_obstruction {A : Nat → Prop} {f : Nat → Nat}
    (hf : IsPermOf A f) (hno : ¬ HasIncreasing3AP f)
    (x d : Nat) (hd : 0 < d) (hx : A x) (horb : ∀ k, A (x + 2 ^ k * d)) : False := by
  let px := invPos hf x hx
  let M := maxUpTo f px + 1
  have hpow : ∀ n, n < 2 ^ n := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      have : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
        rw [Nat.pow_succ]; omega
      omega
  have hgt : ∀ k, maxUpTo f px < x + 2 ^ (M + k) * d := by
    intro k
    have h1 : M + k < 2 ^ (M + k) := hpow (M + k)
    have h2 : 2 ^ (M + k) ≤ 2 ^ (M + k) * d := Nat.le_mul_of_pos_right _ hd
    omega
  let g : Nat → Nat := fun k => invPos hf (x + 2 ^ (M + k) * d) (horb (M + k))
  apply no_strictly_decreasing_nat g
  intro k
  have hp1 : px < g k := invPos_gt_of_gt_maxUpTo hf px _ (horb (M + k)) (hgt k)
  have hp2 : px < g (k + 1) := invPos_gt_of_gt_maxUpTo hf px _ (horb (M + (k + 1))) (hgt (k + 1))
  have hval_k : f (g k) = x + 2 ^ (M + k) * d := invPos_spec hf _ (horb (M + k))
  have hval_k1 : f (g (k + 1)) = x + 2 ^ (M + (k + 1)) * d := invPos_spec hf _ (horb (M + (k + 1)))
  have hpow_step : 2 ^ (M + (k + 1)) * d = 2 * (2 ^ (M + k) * d) := by
    have h1 : M + (k + 1) = (M + k) + 1 := by omega
    rw [h1, Nat.pow_succ, Nat.mul_comm (2 ^ (M + k)) 2, Nat.mul_assoc]
  have hpow_pos : 0 < 2 ^ (M + k) * d := by
    have h1 : 0 < 2 ^ (M + k) := Nat.pos_of_ne_zero (by
      have := hpow (M + k); omega)
    exact Nat.mul_pos h1 hd
  have hneq : g k ≠ g (k + 1) := by
    intro heq
    have hfeq : f (g k) = f (g (k + 1)) := congrArg f heq
    rw [hval_k, hval_k1, hpow_step] at hfeq
    omega
  apply Classical.byContradiction
  intro hnotlt
  have hlt : g k < g (k + 1) := by omega
  apply hno
  refine ⟨px, g k, g (k + 1), hp1, hlt, ?_, ?_, ?_⟩
  · rw [invPos_spec hf x hx, hval_k]; omega
  · rw [hval_k, hval_k1, hpow_step]; omega
  · rw [invPos_spec hf x hx, hval_k, hval_k1, hpow_step]; omega

/-- Eventual doubling-orbit obstruction: if `x ∈ A` and `x + 2^k * d ∈ A` for all `k ≥ K`,
    then `A` is not admissibly permutable. -/
theorem eventually_doubling_orbit_obstruction {A : Nat → Prop}
    (hA : Admissible A) (x d K : Nat) (hd : 0 < d) (hx : A x)
    (horb : ∀ k, k ≥ K → A (x + 2 ^ k * d)) : False := by
  rcases hA with ⟨f, hf, hno⟩
  have hno_inc : ¬ HasIncreasing3AP f := fun h => hno (Or.inl h)
  have hd' : 0 < 2 ^ K * d := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hd
  apply doubling_orbit_obstruction hf hno_inc x (2 ^ K * d) hd' hx
  intro k
  have h1 : x + 2 ^ k * (2 ^ K * d) = x + 2 ^ (K + k) * d := by
    rw [Nat.pow_add, Nat.mul_comm (2 ^ K) (2 ^ k), Nat.mul_assoc]
  rw [h1]
  exact horb (K + k) (by omega)

/-! ## Theorem 2: No Infinite Arithmetic Progression & No Eventually Periodic 2-Partition -/

/-- No admissibly permutable subset of `ℕ` can contain an infinite arithmetic progression. -/
theorem no_infinite_ap {A : Nat → Prop} (hA : Admissible A)
    (a d : Nat) (hd : 0 < d) (hap : ∀ m, A (a + m * d)) : False := by
  rcases hA with ⟨f, hf, hno⟩
  have hno_inc : ¬ HasIncreasing3AP f := fun h => hno (Or.inl h)
  have ha : A a := by
    have := hap 0
    simpa using this
  exact doubling_orbit_obstruction hf hno_inc a d hd ha (fun k => hap (2 ^ k))

/-- Davis–Entringer–Graham–Simmons (1977): `ℕ` itself is not admissibly permutable. -/
theorem degs_nat_not_admissible : ¬ Admissible (fun _ => True) := by
  intro h
  exact no_infinite_ap h 0 1 (by decide) (fun _ => trivial)

/-- No eventually periodic 2-partition of `ℕ` can solve Erdős Problem #197. -/
theorem no_periodic_two_partition {A B : Nat → Prop}
    (hpart : IsTwoPartition A B) (p N0 : Nat) (hp : 0 < p)
    (hper : ∀ n, n ≥ N0 → (A (n + p) ↔ A n)) :
    ¬ (Admissible A ∧ Admissible B) := by
  rintro ⟨hA, hB⟩
  have hshiftA : ∀ m, A (N0 + m * p) ↔ A N0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 : N0 + (m + 1) * p = (N0 + m * p) + p := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [h1, hper (N0 + m * p) (by omega), ih]
  cases hpart.1 N0 with
  | inl hAN0 =>
    exact no_infinite_ap hA N0 p hp (fun m => (hshiftA m).mpr hAN0)
  | inr hBN0 =>
    apply no_infinite_ap hB N0 p hp
    intro m
    cases hpart.1 (N0 + m * p) with
    | inl hAm =>
      have hAN0 : A N0 := (hshiftA m).mp hAm
      exact False.elim (hpart.2 N0 ⟨hAN0, hBN0⟩)
    | inr hBm => exact hBm

/-! ## Theorem 3: Multi-Anchor Block-Gap Obstruction (General `G ≥ 1`) -/

/-- Maximum position `invPos hf (x + r)` over `r < k`. -/
noncomputable def maxAnchorPos {A : Nat → Prop} {f : Nat → Nat} (hf : IsPermOf A f)
    (x G : Nat) (hblk : ∀ r, r < G → A (x + r)) : (k : Nat) → k ≤ G → Nat
  | 0, _ => 0
  | k + 1, hk =>
    max (maxAnchorPos hf x G hblk k (by omega))
        (invPos hf (x + k) (hblk k (by omega)))

theorem invPos_le_maxAnchorPos {A : Nat → Prop} {f : Nat → Nat} (hf : IsPermOf A f)
    (x G : Nat) (hblk : ∀ r, r < G → A (x + r)) :
    ∀ k (hk : k ≤ G) r (hr : r < k),
      invPos hf (x + r) (hblk r (by omega)) ≤ maxAnchorPos hf x G hblk k hk := by
  intro k
  induction k with
  | zero => intro _ r hr; omega
  | succ k ih =>
    intro hk r hr
    unfold maxAnchorPos
    by_cases h : r < k
    · exact Nat.le_trans (ih (by omega) r h) (Nat.le_max_left _ _)
    · have hrk : r = k := by omega
      subst hrk
      exact Nat.le_max_right _ _

/-- **Main Structural Theorem (Block-Syndetic Obstruction)**:
    For any `G ≥ 1`, if `A ⊆ ℕ` contains a contiguous block of length `G` AND is
    eventually `G`-syndetic, then `A` admits NO permutation avoiding strictly increasing 3-APs
    (hence is not admissibly permutable). -/
theorem block_syndetic_obstruction {A : Nat → Prop} {G : Nat} (hG : 1 ≤ G)
    (hblk : HasBlock A G) (hsyn : EventuallySyndetic A G) : ¬ Admissible A := by
  rintro ⟨f, hf, hno⟩
  have hno_inc : ¬ HasIncreasing3AP f := fun h => hno (Or.inl h)
  rcases hblk with ⟨x, hx⟩
  rcases hsyn with ⟨N0, hN0⟩
  let P := maxAnchorPos hf x G hx G (Nat.le_refl G)
  let M := max (x + G) (max (N0 + x + G) (maxUpTo f P + 1))
  have hM_xG : x + G ≤ M := Nat.le_max_left _ _
  have hM_N0 : N0 + x + G ≤ M := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hM_max : maxUpTo f P + 1 ≤ M := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hstep : ∀ z : Nat, z ≥ M → A z →
      ∃ z' : Nat, z' > z ∧ z' ≥ M ∧ A z' ∧ ∃ r : Nat, r < G ∧ (x + r) + z' = 2 * z := by
    intro z hz _
    let m := 2 * z - (x + G - 1)
    have hm_gt : z < m := by omega
    have hm_N0 : m ≥ N0 := by omega
    rcases hN0 m hm_N0 with ⟨s, hs, hAs⟩
    refine ⟨m + s, by omega, by omega, hAs, G - 1 - s, by omega, ?_⟩
    omega
  have hinit : ∃ z0 : Nat, z0 ≥ M ∧ A z0 := by
    rcases hN0 M (by omega) with ⟨r, _, hAr⟩
    exact ⟨M + r, by omega, hAr⟩
  let State := { z : Nat // z ≥ M ∧ A z }
  let s0 : State := ⟨Classical.choose hinit, Classical.choose_spec hinit⟩
  let nextState : State → State := fun st =>
    let hex := hstep st.1 st.2.1 st.2.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).2.2.1⟩
  let seq : Nat → State := Nat.rec s0 (fun _ st => nextState st)
  let g : Nat → Nat := fun k => invPos hf (seq k).1 (seq k).2.2
  apply no_strictly_decreasing_nat g
  intro k
  have hspec := Classical.choose_spec (hstep (seq k).1 (seq k).2.1 (seq k).2.2)
  have hseq_succ : (seq (k + 1)).1 = Classical.choose (hstep (seq k).1 (seq k).2.1 (seq k).2.2) := rfl
  have hz_lt : (seq k).1 < (seq (k + 1)).1 := by rw [hseq_succ]; exact hspec.1
  rcases hspec.2.2.2 with ⟨r, hr, hap⟩
  rw [← hseq_succ] at hap
  have hpr_le : invPos hf (x + r) (hx r hr) ≤ P := invPos_le_maxAnchorPos hf x G hx G (Nat.le_refl G) r hr
  have hpk_gt : P < g k := invPos_gt_of_gt_maxUpTo hf P (seq k).1 (seq k).2.2 (by
    have := (seq k).2.1; omega)
  have hpk1_gt : P < g (k + 1) := invPos_gt_of_gt_maxUpTo hf P (seq (k + 1)).1 (seq (k + 1)).2.2 (by
    have := (seq (k + 1)).2.1; omega)
  have hpr_lt_k : invPos hf (x + r) (hx r hr) < g k := by omega
  have hneq : g k ≠ g (k + 1) := by
    intro heq
    have hfeq : f (g k) = f (g (k + 1)) := congrArg f heq
    rw [invPos_spec hf (seq k).1 (seq k).2.2, invPos_spec hf (seq (k + 1)).1 (seq (k + 1)).2.2] at hfeq
    omega
  apply Classical.byContradiction
  intro hnotlt
  have hlt : g k < g (k + 1) := by omega
  apply hno_inc
  refine ⟨invPos hf (x + r) (hx r hr), g k, g (k + 1), hpr_lt_k, hlt, ?_, ?_, ?_⟩
  · rw [invPos_spec hf (x + r) (hx r hr), invPos_spec hf (seq k).1 (seq k).2.2]
    have := (seq k).2.1
    omega
  · rw [invPos_spec hf (seq k).1 (seq k).2.2, invPos_spec hf (seq (k + 1)).1 (seq (k + 1)).2.2]
    exact hz_lt
  · rw [invPos_spec hf (x + r) (hx r hr), invPos_spec hf (seq k).1 (seq k).2.2,
        invPos_spec hf (seq (k + 1)).1 (seq (k + 1)).2.2]
    exact hap

/-! ## Theorem 4: Run-Length Spectrum Equivalence & Infinitely Many Adjacent Pairs -/

/-- In any 2-partition `(A, B)`, if `A` has only finitely many blocks of length `G`,
    then `B` is eventually `G`-syndetic. -/
theorem not_inf_blocks_imp_syndetic {A B : Nat → Prop} (hpart : IsTwoPartition A B)
    (G : Nat) (h : ¬ HasInfBlocks A G) : EventuallySyndetic B G := by
  have h1 : ∃ N, ∀ x, x ≥ N → ¬ ∀ r, r < G → A (x + r) := by
    apply Classical.byContradiction
    intro hneg
    apply h
    intro N
    apply Classical.byContradiction
    intro hnone
    apply hneg
    refine ⟨N, fun x hx hall => hnone ⟨x, hx, hall⟩⟩
  rcases h1 with ⟨N, hN⟩
  refine ⟨N, fun m hm => ?_⟩
  apply Classical.byContradiction
  intro hnoB
  apply hN m hm
  intro r hr
  cases hpart.1 (m + r) with
  | inl hA => exact hA
  | inr hB => exact False.elim (hnoB ⟨r, hr, hB⟩)

/-- **Theorem 4b (Four-Way Run-Length Spectrum Equivalence)**:
    In any solution `(A, B)` to Erdős Problem #197, for EVERY `G ≥ 1`:
    `HasBlock A G ↔ HasBlock B G ↔ HasInfBlocks A G ↔ HasInfBlocks B G`. -/
theorem run_length_four_way_equiv {A B : Nat → Prop}
    (hpart : IsTwoPartition A B) (hA : Admissible A) (hB : Admissible B)
    {G : Nat} (hG : 1 ≤ G) :
    (HasBlock A G ↔ HasBlock B G) ∧
    (HasBlock A G ↔ HasInfBlocks A G) ∧
    (HasBlock B G ↔ HasInfBlocks B G) := by
  have hpart_sym : IsTwoPartition B A :=
    ⟨fun n => (hpart.1 n).symm, fun n ⟨hb, ha⟩ => hpart.2 n ⟨ha, hb⟩⟩
  have hA_to_infB : HasBlock A G → HasInfBlocks B G := by
    intro hblkA
    apply Classical.byContradiction
    intro hnotinfB
    have hsynA : EventuallySyndetic A G := not_inf_blocks_imp_syndetic hpart_sym G hnotinfB
    exact block_syndetic_obstruction hG hblkA hsynA hA
  have hB_to_infA : HasBlock B G → HasInfBlocks A G := by
    intro hblkB
    apply Classical.byContradiction
    intro hnotinfA
    have hsynB : EventuallySyndetic B G := not_inf_blocks_imp_syndetic hpart G hnotinfA
    exact block_syndetic_obstruction hG hblkB hsynB hB
  have hinfA_to_A : HasInfBlocks A G → HasBlock A G := by
    intro hinf
    rcases hinf 0 with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  have hinfB_to_B : HasInfBlocks B G → HasBlock B G := by
    intro hinf
    rcases hinf 0 with ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  exact ⟨⟨fun h => hinfB_to_B (hA_to_infB h), fun h => hinfA_to_A (hB_to_infA h)⟩,
         ⟨fun h => hB_to_infA (hinfB_to_B (hA_to_infB h)), hinfA_to_A⟩,
         ⟨fun h => hA_to_infB (hinfA_to_A (hB_to_infA h)), hinfB_to_B⟩⟩

/-- **Theorem 4a (Infinitely Many Adjacent Pairs on Both Sides)**:
    In any solution `(A, B)` to Erdős Problem #197, BOTH `A` and `B` must contain
    infinitely many pairs of consecutive integers `{x, x + 1}`. -/
theorem both_sides_infinitely_many_adjacent_pairs {A B : Nat → Prop}
    (hpart : IsTwoPartition A B) (hA : Admissible A) (hB : Admissible B) :
    HasInfBlocks A 2 ∧ HasInfBlocks B 2 := by
  have heq := run_length_four_way_equiv hpart hA hB (by decide : 1 ≤ 2)
  have hblkA : HasBlock A 2 := by
    apply Classical.byContradiction
    intro hnoA
    have hnoB : ¬ HasBlock B 2 := fun h => hnoA (heq.1.mpr h)
    have hper : ∀ n, n ≥ 0 → (A (n + 2) ↔ A n) := by
      intro n _
      have hstep1 : ∀ m, A m → B (m + 1) := by
        intro m hAm
        cases hpart.1 (m + 1) with
        | inl hAm1 =>
          exfalso
          apply hnoA
          refine ⟨m, fun r hr => ?_⟩
          have : r = 0 ∨ r = 1 := by omega
          rcases this with rfl | rfl <;> simpa using ‹_›
        | inr hBm1 => exact hBm1
      have hstep2 : ∀ m, B m → A (m + 1) := by
        intro m hBm
        cases hpart.1 (m + 1) with
        | inl hAm1 => exact hAm1
        | inr hBm1 =>
          exfalso
          apply hnoB
          refine ⟨m, fun r hr => ?_⟩
          have : r = 0 ∨ r = 1 := by omega
          rcases this with rfl | rfl <;> simpa using ‹_›
      constructor
      · intro hAn2
        cases hpart.1 n with
        | inl hAn => exact hAn
        | inr hBn =>
          have hAn1 : A (n + 1) := hstep2 n hBn
          have hBn2 : B (n + 2) := hstep1 (n + 1) hAn1
          exact False.elim (hpart.2 (n + 2) ⟨hAn2, hBn2⟩)
      · intro hAn
        exact hstep2 (n + 1) (hstep1 n hAn)
    exact no_periodic_two_partition hpart 2 0 (by decide) hper ⟨hA, hB⟩
  exact ⟨heq.2.1.mp hblkA, heq.2.2.mp (heq.1.mp hblkA)⟩

/-! ## Theorem 5: Thue–Morse Partition Fails Erdős Problem #197 -/

/-- Binary popcount parity (Thue–Morse sequence): `false` for even popcount, `true` for odd. -/
def popcountParity (n : Nat) : Bool :=
  if h : n = 0 then false
  else xor (n % 2 == 1) (popcountParity (n / 2))
termination_by n
decreasing_by omega

theorem popcountParity_zero : popcountParity 0 = false := by
  unfold popcountParity
  simp

theorem popcountParity_one : popcountParity 1 = true := by
  unfold popcountParity
  simp [popcountParity_zero]

theorem popcountParity_three : popcountParity 3 = false := by
  unfold popcountParity
  simp [popcountParity_one]

theorem popcountParity_two_mul (n : Nat) : popcountParity (2 * n) = popcountParity n := by
  by_cases h : n = 0
  · subst h; rfl
  · conv => lhs; unfold popcountParity
    have hne : 2 * n ≠ 0 := by omega
    have hmod : (2 * n) % 2 = 0 := by omega
    have hdiv : (2 * n) / 2 = n := by omega
    simp [hne, hmod, hdiv]

theorem popcountParity_pow2_mul_three (k : Nat) : popcountParity (2 ^ k * 3) = false := by
  induction k with
  | zero => simpa using popcountParity_three
  | succ k ih =>
    have h : 2 ^ (k + 1) * 3 = 2 * (2 ^ k * 3) := by
      rw [Nat.pow_succ]; omega
    rw [h, popcountParity_two_mul, ih]

def ThueMorseA (n : Nat) : Prop := popcountParity n = false
def ThueMorseB (n : Nat) : Prop := popcountParity n = true

theorem thue_morse_is_partition : IsTwoPartition ThueMorseA ThueMorseB := by
  constructor
  · intro n
    unfold ThueMorseA ThueMorseB
    cases popcountParity n <;> simp
  · intro n ⟨h1, h2⟩
    unfold ThueMorseA at h1
    unfold ThueMorseB at h2
    rw [h1] at h2
    exact Bool.false_ne_true h2

/-- The Thue–Morse partition (which has bounded run length `L = 2` on both sides and
    contains no infinite AP) fails Erdős Problem #197. -/
theorem thue_morse_not_admissible : ¬ Admissible ThueMorseA := by
  rintro ⟨f, hf, hno⟩
  have hno_inc : ¬ HasIncreasing3AP f := fun h => hno (Or.inl h)
  apply doubling_orbit_obstruction hf hno_inc 0 3 (by decide) popcountParity_zero
  intro k
  simpa [ThueMorseA] using popcountParity_pow2_mul_three k

/-! ## Theorem 6: Positive Benchmark — Finite Bit-Reversal Permutation is 3-AP-Free -/

/-- Recursive odd-even (bit-reversal) permutation of `{0, ..., 2^m - 1}`. -/
def bitRev : Nat → List Nat
  | 0 => [0]
  | m + 1 => (bitRev m).map (fun x => 2 * x) ++ (bitRev m).map (fun x => 2 * x + 1)

/-- A list `L` avoids all monotone 3-APs (in fact all 3-APs in position order):
    for all `i < j < k < L.length`, `L[i] + L[k] ≠ 2 * L[j]`. -/
def No3APInOrder (L : List Nat) : Prop :=
  ∀ i j k (hi : i < L.length) (hj : j < L.length) (hk : k < L.length),
    i < j → j < k → L[i] + L[k] ≠ 2 * L[j]

theorem bitRev_length (m : Nat) : (bitRev m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [bitRev, ih, Nat.pow_succ]
    omega

/-- Every finite dyadic interval `{0, ..., 2^m - 1}` admits a monotone-3-AP-free ordering
    (demonstrating faithfulness of our `HasMonotone3AP` formalization). -/
theorem bitRev_no_3ap (m : Nat) : No3APInOrder (bitRev m) := by
  induction m with
  | zero =>
    intro i j k hi hj hk hij hjk
    simp [bitRev] at hk
    omega
  | succ m ih =>
    intro i j k hi hj hk hij hjk heq
    have hlen : (bitRev (m + 1)).length = (bitRev m).length + (bitRev m).length := by
      simp [bitRev]
    have hget_left : ∀ idx (hidx : idx < (bitRev m).length) (hidx' : idx < (bitRev (m + 1)).length),
        (bitRev (m + 1))[idx]'hidx' = 2 * (bitRev m)[idx]'hidx := by
      intro idx hidx hidx'
      simp only [bitRev]
      rw [List.getElem_append_left (by simp; exact hidx)]
      simp
    have hget_right : ∀ idx (hidx : (bitRev m).length ≤ idx) (hidx' : idx < (bitRev (m + 1)).length),
        (bitRev (m + 1))[idx]'hidx' = 2 * (bitRev m)[idx - (bitRev m).length]'(by omega) + 1 := by
      intro idx hidx hidx'
      simp only [bitRev]
      rw [List.getElem_append_right (by simp; exact hidx)]
      simp
    by_cases hk_lt : k < (bitRev m).length
    · rw [hget_left i (by omega) hi, hget_left j (by omega) hj, hget_left k hk_lt hk] at heq
      exact ih i j k (by omega) (by omega) hk_lt hij hjk (by omega)
    · by_cases hi_ge : (bitRev m).length ≤ i
      · rw [hget_right i hi_ge hi, hget_right j (by omega) hj, hget_right k (by omega) hk] at heq
        exact ih (i - (bitRev m).length) (j - (bitRev m).length) (k - (bitRev m).length)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [hget_left i (by omega) hi, hget_right k (by omega) hk] at heq
        omega

#print axioms doubling_orbit_obstruction
#print axioms eventually_doubling_orbit_obstruction
#print axioms no_infinite_ap
#print axioms degs_nat_not_admissible
#print axioms no_periodic_two_partition
#print axioms block_syndetic_obstruction
#print axioms run_length_four_way_equiv
#print axioms both_sides_infinitely_many_adjacent_pairs
#print axioms thue_morse_not_admissible
#print axioms bitRev_no_3ap

end Erdos197
