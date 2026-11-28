import Wave10Agent5Part3

/-!
# Wave 10 Agent 5 (Part 4) — Master Quantitative & Unbounded-n Spectral-Girth Closure Theorems
-/

open scoped BigOperators Matrix
open Matrix Polynomial

namespace E64Wave10Agent5

section MasterClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` is a connected `d`-regular `Λ`-expander if it is connected,
`d`-regular, and every eigenvalue `λ_i ∉ {d, -d}` of its adjacency matrix satisfies `|λ_i| ≤ Λ`. -/
def IsConnectedDRegularExpander (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (Λ : ℝ) : Prop :=
  G.Connected ∧
  (∀ u : V, (Finset.univ.filter (G.Adj u)).card = d) ∧
  (∀ i : V, (adjMatrix_isHermitian G).eigenvalues i ≠ (d : ℝ) →
    (adjMatrix_isHermitian G).eigenvalues i ≠ -(d : ℝ) →
    |(adjMatrix_isHermitian G).eigenvalues i| ≤ Λ)

theorem spectral_expander_tailless_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {Λ : ℝ} (hd : 3 ≤ d) (hexp : IsConnectedDRegularExpander G d Λ)
    (hΛ : 2 * Real.sqrt ((d : ℝ) - 1) ≤ Λ) {m : ℕ} (hm : 2 ≤ m) :
    let q : ℝ := (d : ℝ) - 1
    let ρ : ℝ := (Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2
    q ^ (2 * m) - 2 * (Fintype.card V : ℝ) * ρ ^ (2 * m) ≤
      (taillessCount G (2 * m) (by omega) : ℝ) := by
  intro q ρ
  have hA := adjMatrix_isHermitian G
  rw [d_regular_tailless_trace_eq_lucas_poly G hd hexp.2.1 m hm,
      hermitian_aeval_trace_eq_sum hA]
  have hinfo := connected_d_regular_extreme_eigenvalue_info G (by omega) hexp.1 hexp.2.1
  obtain ⟨i₀, hi₀⟩ := hinfo.1
  have hq1 : 1 ≤ q := by dsimp only [q]; have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd; linarith
  have hq_plus : q + 1 = (d : ℝ) := by dsimp only [q]; ring
  have hterm_i0 : (lucasPoly q (2 * m)).eval (hA.eigenvalues i₀) = q ^ (2 * m) + 1 := by
    rw [hi₀, ← hq_plus]; exact (lucasPoly_eval_d q (2 * m)).1
  have hother : ∀ i : V, i ≠ i₀ →
      -(2 * ρ ^ (2 * m)) ≤ (lucasPoly q (2 * m)).eval (hA.eigenvalues i) := by
    intro i hi
    by_cases hmd : hA.eigenvalues i = -(d : ℝ)
    · rw [hmd, ← hq_plus, (lucasPoly_eval_d q (2 * m)).2]
      have heven : (-1 : ℝ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [heven, one_mul]
      have hρ0 : 0 ≤ ρ := by
        dsimp only [ρ]
        have : 0 ≤ Λ := le_trans (by positivity) hΛ
        linarith [Real.sqrt_nonneg (Λ ^ 2 - 4 * q)]
      have : 0 ≤ q ^ (2 * m) + 1 := by positivity
      have : 0 ≤ 2 * ρ ^ (2 * m) := by positivity
      linarith
    · have hne_d : hA.eigenvalues i ≠ (d : ℝ) := fun hd_eq =>
        hi (hinfo.2.1 i i₀ (Or.inl hd_eq) (hd_eq.trans hi₀.symm))
      have hle := hexp.2.2 i hne_d hmd
      have hbd := lucasPoly_complex_root_bound hq1 hΛ hle (2 * m)
      exact neg_le_of_abs_le hbd
  have hsum_ge : q ^ (2 * m) + 1 - 2 * (Fintype.card V : ℝ) * ρ ^ (2 * m) ≤
      ∑ i : V, (lucasPoly q (2 * m)).eval (hA.eigenvalues i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hterm_i0]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, (-(2 * ρ ^ (2 * m))) ≤
        ∑ i ∈ Finset.univ.erase i₀, (lucasPoly q (2 * m)).eval (hA.eigenvalues i) :=
      Finset.sum_le_sum fun i hi => hother i (Finset.mem_erase.mp hi).1
    have hcard_erase : ((Finset.univ.erase i₀).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_erase_le
    have hρ0 : 0 ≤ ρ := by
      dsimp only [ρ]
      have : 0 ≤ Λ := le_trans (by positivity) hΛ
      linarith [Real.sqrt_nonneg (Λ ^ 2 - 4 * q)]
    have hconst_sum : ∑ _i ∈ Finset.univ.erase i₀, (-(2 * ρ ^ (2 * m))) =
        -(((Finset.univ.erase i₀).card : ℝ) * (2 * ρ ^ (2 * m))) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hconst_sum] at hrest
    have hmul_le : ((Finset.univ.erase i₀).card : ℝ) * (2 * ρ ^ (2 * m)) ≤
        (Fintype.card V : ℝ) * (2 * ρ ^ (2 * m)) := by
      exact mul_le_mul_of_nonneg_right hcard_erase (by positivity)
    linarith
  have hd2_nonneg : 0 ≤ ((d : ℝ) - 2) * (Fintype.card V : ℝ) := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    positivity
  linarith

theorem spectral_expander_vertex_nb_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} {Λ : ℝ} (hd : 3 ≤ d) (hexp : IsConnectedDRegularExpander G d Λ)
    (hΛ : 2 * Real.sqrt ((d : ℝ) - 1) ≤ Λ) {a : ℕ} (ha : 1 ≤ a) (v : V) :
    let q : ℝ := (d : ℝ) - 1
    let ρ : ℝ := (Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2
    (nbCount G a v v : ℝ) ≤ 3 * q ^ a / (Fintype.card V : ℝ) + 2 * (a : ℝ) * ρ ^ a := by
  intro q ρ
  have hA := adjMatrix_isHermitian G
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hdiag : (nbCount G a v v : ℝ) =
      ∑ i : V, (nbPoly q a).eval (hA.eigenvalues i) * (U v i) ^ 2 := by
    have h1 := nbMatrix_eq_aeval_nbPoly G (by omega) hexp.2.1 a
    have h2 := congrFun (congrFun h1 v) v
    simp only [nbMatrix, of_apply] at h2
    rw [h2, hermitian_aeval_diag_eq_sum hA]
  rw [hdiag]
  have hinfo := connected_d_regular_extreme_eigenvalue_info G (by omega) hexp.1 hexp.2.1
  have hq2 : 2 ≤ q := by dsimp only [q]; have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd; linarith
  have hq1 : 1 ≤ q := by linarith
  have hq_plus : q + 1 = (d : ℝ) := by dsimp only [q]; ring
  have hρ0 : 0 ≤ ρ := by
    dsimp only [ρ]
    have : 0 ≤ Λ := le_trans (by positivity) hΛ
    linarith [Real.sqrt_nonneg (Λ ^ 2 - 4 * q)]
  classical
  let Sext := Finset.univ.filter (fun i : V => hA.eigenvalues i = (d : ℝ) ∨ hA.eigenvalues i = -(d : ℝ))
  let Smid := Finset.univ.filter (fun i : V => ¬ (hA.eigenvalues i = (d : ℝ) ∨ hA.eigenvalues i = -(d : ℝ)))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : V => hA.eigenvalues i = (d : ℝ) ∨ hA.eigenvalues i = -(d : ℝ))]
  have hSext_card : Sext.card ≤ 2 := by
    let Spos := Finset.univ.filter (fun i : V => hA.eigenvalues i = (d : ℝ))
    let Sneg := Finset.univ.filter (fun i : V => hA.eigenvalues i = -(d : ℝ))
    have hsub : Sext ⊆ Spos ∪ Sneg := by
      intro i hi
      simp only [Sext, Spos, Sneg, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    have hpos_le : Spos.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
      simp only [Spos, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hinfo.2.1 i j (Or.inl hi) (hi.trans hj.symm)
    have hneg_le : Sneg.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
      simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact hinfo.2.1 i j (Or.inr hi) (hi.trans hj.symm)
    calc Sext.card ≤ (Spos ∪ Sneg).card := Finset.card_le_card hsub
      _ ≤ Spos.card + Sneg.card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  have hExt_bound : ∑ i ∈ Sext, (nbPoly q a).eval (hA.eigenvalues i) * (U v i) ^ 2 ≤
      3 * q ^ a / (Fintype.card V : ℝ) := by
    have hterm : ∀ i ∈ Sext, (nbPoly q a).eval (hA.eigenvalues i) * (U v i) ^ 2 ≤
        ((q + 1) * q ^ (a - 1)) * (1 / (Fintype.card V : ℝ)) := by
      intro i hi
      have hhi := (Finset.mem_filter.mp hi).2
      rw [hinfo.2.2 i v hhi]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rcases hhi with hpos | hneg
      · rw [hpos, ← hq_plus, (nbPoly_eval_d q a ha).1]
      · rw [hneg, ← hq_plus, (nbPoly_eval_d q a ha).2]
        have h1 : (-1 : ℝ) ^ a ≤ 1 := by
          rcases Nat.even_or_odd a with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · rw [← two_mul, pow_mul]; norm_num
          · rw [pow_add, pow_mul]; norm_num
        have hpos_val : 0 ≤ (q + 1) * q ^ (a - 1) := by positivity
        nlinarith
    calc ∑ i ∈ Sext, (nbPoly q a).eval (hA.eigenvalues i) * (U v i) ^ 2
        ≤ ∑ _i ∈ Sext, ((q + 1) * q ^ (a - 1)) * (1 / (Fintype.card V : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (Sext.card : ℝ) * (((q + 1) * q ^ (a - 1)) * (1 / (Fintype.card V : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (((q + 1) * q ^ (a - 1)) * (1 / (Fintype.card V : ℝ))) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hSext_card) (by positivity)
      _ ≤ 3 * q ^ a / (Fintype.card V : ℝ) := by
          have hqa : q ^ a = q * q ^ (a - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel ha, pow_succ, mul_comm]
          have h2q : 2 * (q + 1) ≤ 3 * q := by linarith
          have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hexp.1.nonempty.card_pos
          rw [hqa]
          have : 2 * ((q + 1) * q ^ (a - 1) * (1 / (Fintype.card V : ℝ))) =
              (2 * (q + 1)) * q ^ (a - 1) / (Fintype.card V : ℝ) := by ring
          rw [this]
          apply div_le_div_of_nonneg_right _ (le_of_lt hn_pos)
          have : 0 ≤ q ^ (a - 1) := by positivity
          nlinarith
  have hMid_bound : ∑ i ∈ Smid, (nbPoly q a).eval (hA.eigenvalues i) * (U v i) ^ 2 ≤
      2 * (a : ℝ) * ρ ^ a := by
    have hterm : ∀ i ∈ Smid, (nbPoly q a).eval (hA.eigenvalues i) * (U v i) ^ 2 ≤
        (2 * (a : ℝ) * ρ ^ a) * (U v i) ^ 2 := by
      intro i hi
      have hni := (Finset.mem_filter.mp hi).2
      push_neg at hni
      have hle := hexp.2.2 i hni.1 hni.2
      have hbd := nbPoly_complex_root_bound hq1 hΛ hle ha
      exact mul_le_mul_of_nonneg_right (le_trans (le_abs_self _) hbd) (sq_nonneg _)
    calc ∑ i ∈ Smid, (nbPoly q a).eval (hA.eigenvalues i) * (U v i) ^ 2
        ≤ ∑ i ∈ Smid, (2 * (a : ℝ) * ρ ^ a) * (U v i) ^ 2 := Finset.sum_le_sum hterm
      _ = (2 * (a : ℝ) * ρ ^ a) * ∑ i ∈ Smid, (U v i) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * (a : ℝ) * ρ ^ a) * ∑ i : V, (U v i) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      _ = 2 * (a : ℝ) * ρ ^ a := by rw [hermitian_unitary_row_sq_sum hA v, mul_one]
  exact add_le_add hExt_bound hMid_bound

theorem spectral_expander_hasSimpleCycle_of_ineq (G : SimpleGraph V) [DecidableRel G.Adj]
    {d g m : ℕ} {Λ : ℝ} (hd : 3 ≤ d) (hg : 3 ≤ g) (hm : 2 ≤ m)
    (hexp : IsConnectedDRegularExpander G d Λ)
    (hΛ : 2 * Real.sqrt ((d : ℝ) - 1) ≤ Λ)
    (hgirth : HasGirthAtLeast G g)
    (hineq :
      let q : ℝ := (d : ℝ) - 1
      let ρ : ℝ := (Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2
      let n : ℝ := (Fintype.card V : ℝ)
      let L : ℕ := 2 * m
      (L : ℝ) * ∑ a ∈ Finset.Icc g m,
        (3 * q ^ a / n + 2 * (a : ℝ) * ρ ^ a) * (3 * q ^ (L - a) + 2 * n * ((L - a : ℕ) : ℝ) * ρ ^ (L - a))
      < q ^ L - 2 * n * ρ ^ L) :
    HasSimpleCycle G (2 * m) := by
  let q : ℝ := (d : ℝ) - 1
  let ρ : ℝ := (Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2
  let n : ℝ := (Fintype.card V : ℝ)
  let L : ℕ := 2 * m
  have htl := spectral_expander_tailless_lower_bound G hd hexp hΛ hm
  have hns_le :
      ((L * ∑ a ∈ Finset.Icc g (L / 2), ∑ v : V, nbCount G a v v * nbCount G (L - a) v v : ℕ) : ℝ) ≤
      (L : ℝ) * ∑ a ∈ Finset.Icc g m,
        (3 * q ^ a / n + 2 * (a : ℝ) * ρ ^ a) * (3 * q ^ (L - a) + 2 * n * ((L - a : ℕ) : ℝ) * ρ ^ (L - a)) := by
    have hhalf : L / 2 = m := by omega
    rw [hhalf, Nat.cast_mul, Nat.cast_sum]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg L)
    apply Finset.sum_le_sum
    intro a ha
    have ha_bounds := Finset.mem_Icc.mp ha
    have ha1 : 1 ≤ a := by omega
    have hla1 : 1 ≤ L - a := by omega
    have h1 : ∀ v : V, (nbCount G a v v : ℝ) ≤ 3 * q ^ a / n + 2 * (a : ℝ) * ρ ^ a :=
      fun v => spectral_expander_vertex_nb_bound G hd hexp hΛ ha1 v
    have h2 : ∑ v : V, (nbCount G (L - a) v v : ℝ) ≤ 3 * q ^ (L - a) + 2 * n * ((L - a : ℕ) : ℝ) * ρ ^ (L - a) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hexp.1.nonempty.card_pos
      calc ∑ v : V, (nbCount G (L - a) v v : ℝ)
          ≤ ∑ _v : V, (3 * q ^ (L - a) / n + 2 * ((L - a : ℕ) : ℝ) * ρ ^ (L - a)) :=
            Finset.sum_le_sum fun v _ => spectral_expander_vertex_nb_bound G hd hexp hΛ hla1 v
        _ = n * (3 * q ^ (L - a) / n + 2 * ((L - a : ℕ) : ℝ) * ρ ^ (L - a)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = 3 * q ^ (L - a) + 2 * n * ((L - a : ℕ) : ℝ) * ρ ^ (L - a) := by
            field_simp [ne_of_gt hn_pos]
    rw [Nat.cast_sum]
    calc ∑ v : V, ((nbCount G a v v * nbCount G (L - a) v v : ℕ) : ℝ)
        = ∑ v : V, (nbCount G a v v : ℝ) * (nbCount G (L - a) v v : ℝ) := by
          simp only [Nat.cast_mul]
      _ ≤ ∑ v : V, (3 * q ^ a / n + 2 * (a : ℝ) * ρ ^ a) * (nbCount G (L - a) v v : ℝ) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (h1 v) (Nat.cast_nonneg _)
      _ = (3 * q ^ a / n + 2 * (a : ℝ) * ρ ^ a) * ∑ v : V, (nbCount G (L - a) v v : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (3 * q ^ a / n + 2 * (a : ℝ) * ρ ^ a) * (3 * q ^ (L - a) + 2 * n * ((L - a : ℕ) : ℝ) * ρ ^ (L - a)) := by
          have hq0 : 0 ≤ q := by dsimp only [q]; have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd; linarith
          have hρ0 : 0 ≤ ρ := by
            dsimp only [ρ]
            have : 0 ≤ Λ := le_trans (by positivity) hΛ
            linarith [Real.sqrt_nonneg (Λ ^ 2 - 4 * q)]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have hreal_lt :
      ((L * ∑ a ∈ Finset.Icc g (L / 2), ∑ v : V, nbCount G a v v * nbCount G (L - a) v v : ℕ) : ℝ) <
      (taillessCount G L (by omega) : ℝ) := lt_of_le_of_lt hns_le (lt_of_lt_of_le hineq htl)
  have hnat_lt :
      L * ∑ a ∈ Finset.Icc g (L / 2), ∑ v : V, nbCount G a v v * nbCount G (L - a) v v <
      taillessCount G L (by omega) := Nat.cast_lt.mp hreal_lt
  exact tailless_nb_gt_nonsimple_implies_simple_cycle G hg (by omega) hgirth hnat_lt

theorem exists_pow2_in_dyadic_interval {M : ℝ} (hM : 4 ≤ M) :
    ∃ k : ℕ, 2 ≤ k ∧ M ≤ (2 ^ k : ℝ) ∧ (2 ^ k : ℝ) < 2 * M := by
  have hex : ∃ k : ℕ, M ≤ (2 ^ k : ℝ) := by
    obtain ⟨n, hn⟩ := exists_nat_gt M
    refine ⟨n, le_trans (le_of_lt hn) ?_⟩
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
  classical
  let k := Nat.find hex
  have hk_ge : M ≤ (2 ^ k : ℝ) := Nat.find_spec hex
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have h01 : k = 0 ∨ k = 1 := by omega
    rcases h01 with h0 | h1 <;> rw [h0] at hk_ge <;> norm_num at hk_ge <;> linarith
  have hk_prev : (2 ^ (k - 1) : ℝ) < M := by
    by_contra hge
    push_neg at hge
    exact Nat.find_min hex (by omega) hge
  refine ⟨k, hk2, hk_ge, ?_⟩
  have hpow : (2 ^ k : ℝ) = 2 * (2 ^ (k - 1) : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ, mul_comm]
  linarith

lemma hashimoto_radius_lt_q {q Λ : ℝ} (hq : 2 ≤ q) (hΛ_lo : 2 * Real.sqrt q ≤ Λ)
    (hΛ_hi : Λ < q + 1) :
    let ρ := (Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2
    0 < ρ ∧ ρ < q := by
  intro ρ
  have hΛ0 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ_lo
  have hρ_pos : 0 < ρ := by
    dsimp only [ρ]; linarith [Real.sqrt_nonneg (Λ ^ 2 - 4 * q)]
  refine ⟨hρ_pos, ?_⟩
  dsimp only [ρ]
  have h2qΛ : 0 < 2 * q - Λ := by linarith
  have hsq : Λ ^ 2 - 4 * q < (2 * q - Λ) ^ 2 := by
    have : (2 * q - Λ) ^ 2 - (Λ ^ 2 - 4 * q) = 4 * q * (q + 1 - Λ) := by ring
    have : 0 < 4 * q * (q + 1 - Λ) := by nlinarith
    linarith
  have hsqrt_lt : Real.sqrt (Λ ^ 2 - 4 * q) < 2 * q - Λ := by
    rw [Real.sqrt_lt' h2qΛ]; exact hsq
  linarith

theorem spectral_expander_loglog_girth_erdos_gyarfas {d : ℕ} {Λ : ℝ}
    (hd : 3 ≤ d) (hΛ_lo : 2 * Real.sqrt ((d : ℝ) - 1) ≤ Λ) (hΛ_hi : Λ < (d : ℝ)) :
    ∃ (N₀ : ℕ) (C : ℝ), 0 < C ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {g : ℕ},
        N₀ ≤ Fintype.card V →
        IsConnectedDRegularExpander G d Λ →
        HasGirthAtLeast G g →
        C * Real.log (Real.log (Fintype.card V : ℝ)) ≤ (g : ℝ) →
        HasPow2Cycle G := by
  let q : ℝ := (d : ℝ) - 1
  have hq2 : 2 ≤ q := by dsimp only [q]; have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd; linarith
  have hq_pos : 0 < q := by linarith
  have hΛ_hi' : Λ < q + 1 := by dsimp only [q]; linarith
  obtain ⟨hρ_pos, hρ_lt_q⟩ := hashimoto_radius_lt_q hq2 hΛ_lo hΛ_hi'
  let ρ : ℝ := (Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2
  let α : ℝ := ρ / q
  have hα_pos : 0 < α := div_pos hρ_pos hq_pos
  have hα_lt1 : α < 1 := (div_lt_one hq_pos).mpr hρ_lt_q
  let γ : ℝ := -Real.log α
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; linarith [Real.log_neg hα_pos hα_lt1]
  let C : ℝ := 6 / γ
  have hC_pos : 0 < C := div_pos (by norm_num) hγ_pos
  have hlim_M : ∀ᶠ (n : ℕ) in Filter.atTop,
      let M : ℝ := (4 / γ) * Real.log (n : ℝ)
      (4 : ℝ) ≤ M ∧
      (1 : ℝ) < Real.log (n : ℝ) ∧
      (3 : ℝ) ≤ C * Real.log (Real.log (n : ℝ)) ∧
      2 * (n : ℝ) * Real.exp (-γ * M) ≤ 1 / 4 ∧
      9 * (2 * M) ^ 2 / (n : ℝ) ≤ 1 / 8 ∧
      6 * (2 * M) ^ 3 * (n : ℝ) * Real.exp (-γ * M / 2) ≤ 1 / 8 ∧
      6 * (2 * M) ^ 3 * Real.exp (-γ * (C * Real.log (Real.log (n : ℝ)))) ≤ 1 / 8 ∧
      4 * (n : ℝ) * (2 * M) ^ 4 * Real.exp (-γ * M) ≤ 1 / 8 := by
    have hlog_inf : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hloglog_inf : Filter.Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp hlog_inf
    have h1 : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) ≤ (4 / γ) * Real.log (n : ℝ) :=
      (Filter.Tendsto.const_mul_atTop (div_pos (by norm_num) hγ_pos) hlog_inf).eventually (Filter.eventually_ge_atTop 4)
    have h2 : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) < Real.log (n : ℝ) :=
      hlog_inf.eventually (Filter.eventually_gt_atTop 1)
    have h3 : ∀ᶠ n : ℕ in Filter.atTop, (3 : ℝ) ≤ C * Real.log (Real.log (n : ℝ)) :=
      (Filter.Tendsto.const_mul_atTop hC_pos hloglog_inf).eventually (Filter.eventually_ge_atTop 3)
    have hlog_div_n : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 4 / (n : ℝ)) Filter.atTop (nhds 0) := by
      have hpow := Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 (by norm_num : (1 : ℝ) ≠ 0)
      simpa using hpow.comp tendsto_natCast_atTop_atTop
    have hinv_n : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hinv_log : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (Real.log (n : ℝ)) ^ 3) Filter.atTop (nhds 0) := by
      have hcube : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 3) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop (by omega : 3 ≠ 0)).comp hlog_inf
      exact tendsto_const_nhds.div_atTop hcube
    have h4 : ∀ᶠ n : ℕ in Filter.atTop, 2 * (n : ℝ) * Real.exp (-γ * ((4 / γ) * Real.log (n : ℝ))) ≤ 1 / 4 := by
      filter_upwards [h2, hinv_n.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn hinv
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        by_contra hle; push_neg at hle
        have h0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
        rw [h0, Real.log_zero] at hn; linarith
      have hexp : Real.exp (-γ * ((4 / γ) * Real.log (n : ℝ))) = ((n : ℝ) ^ 4)⁻¹ := by
        have harg : -γ * ((4 / γ) * Real.log (n : ℝ)) = -(4 * Real.log (n : ℝ)) := by field_simp [ne_of_gt hγ_pos]
        rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
      rw [hexp]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : Real.exp 1 < (n : ℝ) := by rw [← Real.exp_log hn_pos]; exact Real.exp_lt_exp.mpr hn
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hpow4 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := by nlinarith
      have hle1 : 2 * (n : ℝ) * ((n : ℝ) ^ 4)⁻¹ ≤ 2 * (1 / (n : ℝ)) := by
        rw [one_div]; field_simp [ne_of_gt hn_pos]; nlinarith
      linarith
    have h5 : ∀ᶠ n : ℕ in Filter.atTop,
        9 * (2 * ((4 / γ) * Real.log (n : ℝ))) ^ 2 / (n : ℝ) ≤ 1 / 8 := by
      have hlim : Filter.Tendsto (fun n : ℕ => 9 * (2 * ((4 / γ) * Real.log (n : ℝ))) ^ 2 / (n : ℝ))
          Filter.atTop (nhds 0) := by
        have h2pow := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num : (1 : ℝ) ≠ 0)).comp
          tendsto_natCast_atTop_atTop
        have hscaled := h2pow.const_mul (9 * (8 / γ) ^ 2)
        simp only [mul_zero] at hscaled
        refine hscaled.congr fun n => ?_
        ring
      exact (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).mono fun _ h => le_of_lt h
    have h6 : ∀ᶠ n : ℕ in Filter.atTop,
        6 * (2 * ((4 / γ) * Real.log (n : ℝ))) ^ 3 * (n : ℝ) *
          Real.exp (-γ * ((4 / γ) * Real.log (n : ℝ)) / 2) ≤ 1 / 8 := by
      have hlim : Filter.Tendsto (fun n : ℕ => 6 * (8 / γ) ^ 3 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)))
          Filter.atTop (nhds 0) := by
        have h3pow := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 (by norm_num : (1 : ℝ) ≠ 0)).comp
          tendsto_natCast_atTop_atTop
        simpa using h3pow.const_mul (6 * (8 / γ) ^ 3)
      filter_upwards [h2, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn hlt
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        by_contra hle; push_neg at hle
        have h0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
        rw [h0, Real.log_zero] at hn; linarith
      have hexp : Real.exp (-γ * ((4 / γ) * Real.log (n : ℝ)) / 2) = ((n : ℝ) ^ 2)⁻¹ := by
        have harg : -γ * ((4 / γ) * Real.log (n : ℝ)) / 2 = -(2 * Real.log (n : ℝ)) := by
          field_simp [ne_of_gt hγ_pos]; ring
        rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
      rw [hexp]
      have heq : 6 * (2 * ((4 / γ) * Real.log (n : ℝ))) ^ 3 * (n : ℝ) * ((n : ℝ) ^ 2)⁻¹ =
          6 * (8 / γ) ^ 3 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) := by
        field_simp [ne_of_gt hn_pos]; ring
      rw [heq]; exact le_of_lt hlt
    have h7 : ∀ᶠ n : ℕ in Filter.atTop,
        6 * (2 * ((4 / γ) * Real.log (n : ℝ))) ^ 3 *
          Real.exp (-γ * (C * Real.log (Real.log (n : ℝ)))) ≤ 1 / 8 := by
      have hlim : Filter.Tendsto (fun n : ℕ => 6 * (8 / γ) ^ 3 * ((1 : ℝ) / (Real.log (n : ℝ)) ^ 3))
          Filter.atTop (nhds 0) := by
        simpa using hinv_log.const_mul (6 * (8 / γ) ^ 3)
      filter_upwards [h2, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn hlt
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      have hexp : Real.exp (-γ * (C * Real.log (Real.log (n : ℝ)))) = ((Real.log (n : ℝ)) ^ 6)⁻¹ := by
        have harg : -γ * (C * Real.log (Real.log (n : ℝ))) = -(6 * Real.log (Real.log (n : ℝ))) := by
          dsimp only [C]; field_simp [ne_of_gt hγ_pos]
        rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hlog_pos]
      rw [hexp]
      have heq : 6 * (2 * ((4 / γ) * Real.log (n : ℝ))) ^ 3 * ((Real.log (n : ℝ)) ^ 6)⁻¹ =
          6 * (8 / γ) ^ 3 * ((1 : ℝ) / (Real.log (n : ℝ)) ^ 3) := by
        field_simp [ne_of_gt hlog_pos]; ring
      rw [heq]; exact le_of_lt hlt
    have h8 : ∀ᶠ n : ℕ in Filter.atTop,
        4 * (n : ℝ) * (2 * ((4 / γ) * Real.log (n : ℝ))) ^ 4 *
          Real.exp (-γ * ((4 / γ) * Real.log (n : ℝ))) ≤ 1 / 8 := by
      have hlim : Filter.Tendsto (fun n : ℕ => 4 * (8 / γ) ^ 4 * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa using hlog_div_n.const_mul (4 * (8 / γ) ^ 4)
      filter_upwards [h2, hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))] with n hn hlt
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        by_contra hle; push_neg at hle
        have h0 : (n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg n)
        rw [h0, Real.log_zero] at hn; linarith
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : Real.exp 1 < (n : ℝ) := by rw [← Real.exp_log hn_pos]; exact Real.exp_lt_exp.mpr hn
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hexp : Real.exp (-γ * ((4 / γ) * Real.log (n : ℝ))) = ((n : ℝ) ^ 4)⁻¹ := by
        have harg : -γ * ((4 / γ) * Real.log (n : ℝ)) = -(4 * Real.log (n : ℝ)) := by
          field_simp [ne_of_gt hγ_pos]
        rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
      rw [hexp]
      have hle1 : 4 * (n : ℝ) * (2 * ((4 / γ) * Real.log (n : ℝ))) ^ 4 * ((n : ℝ) ^ 4)⁻¹ ≤
          4 * (8 / γ) ^ 4 * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ)) := by
        have hpow3 : (n : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
        have hsimp : 4 * (n : ℝ) * (2 * ((4 / γ) * Real.log (n : ℝ))) ^ 4 * ((n : ℝ) ^ 4)⁻¹ =
            4 * (8 / γ) ^ 4 * ((Real.log (n : ℝ)) ^ 4 / (n : ℝ) ^ 3) := by
          field_simp [ne_of_gt hn_pos]; ring
        rw [hsimp]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) hn_pos hpow3
      linarith
    filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with n c1 c2 c3 c4 c5 c6 c7 c8
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  rw [Filter.eventually_atTop] at hlim_M
  obtain ⟨N₀, hN₀⟩ := hlim_M
  refine ⟨N₀, C, hC_pos, ?_⟩
  intro V _ _ G _ g hn_ge hexp hgirth hg_ge
  obtain ⟨hM4, hlog1, hC3, hb1, hb2, hb3, hb4, hb5⟩ := hN₀ (Fintype.card V) hn_ge
  let n : ℝ := (Fintype.card V : ℝ)
  let M : ℝ := (4 / γ) * Real.log n
  have hn_pos : 0 < n := Nat.cast_pos.mpr hexp.1.nonempty.card_pos
  have hg3 : 3 ≤ g := by
    have : (3 : ℝ) ≤ (g : ℝ) := le_trans hC3 hg_ge
    exact_mod_cast this
  obtain ⟨k, hk2, hMk, hk2M⟩ := exists_pow2_in_dyadic_interval hM4
  refine ⟨k, hk2, ?_⟩
  let m : ℕ := 2 ^ (k - 1)
  have hm2 : 2 ≤ m := by
    have : 1 ≤ k - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) this
  have h2m_eq : 2 * m = 2 ^ k := by
    dsimp only [m]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  rw [← h2m_eq]
  apply spectral_expander_hasSimpleCycle_of_ineq G hd hg3 hm2 hexp hΛ_lo hgirth
  have hqL_pos : 0 < q ^ (2 * m) := by positivity
  have hα_exp : ∀ t : ℕ, α ^ t = Real.exp (-γ * (t : ℝ)) := by
    intro t
    have h1 : α = Real.exp (-γ) := by dsimp only [γ]; rw [neg_neg, Real.exp_log hα_pos]
    rw [h1, ← Real.exp_nat_mul]; ring_nf
  have hL_ge_M : M ≤ ((2 * m : ℕ) : ℝ) := by rw [h2m_eq]; exact_mod_cast hMk
  have hL_lt_2M : ((2 * m : ℕ) : ℝ) < 2 * M := by rw [h2m_eq]; exact_mod_cast hk2M
  have hL_le_2M : ((2 * m : ℕ) : ℝ) ≤ 2 * M := le_of_lt hL_lt_2M
  have hαL_le : α ^ (2 * m) ≤ Real.exp (-γ * M) := by
    rw [hα_exp (2 * m)]; apply Real.exp_le_exp.mpr; nlinarith
  have hLHS_ge : (3 / 4 : ℝ) * q ^ (2 * m) ≤ q ^ (2 * m) - 2 * n * ρ ^ (2 * m) := by
    have hρ_eq : ρ ^ (2 * m) = α ^ (2 * m) * q ^ (2 * m) := by
      dsimp only [α]; rw [div_pow, div_mul_cancel₀ _ (ne_of_gt hqL_pos)]
    rw [hρ_eq]
    have : 2 * n * α ^ (2 * m) ≤ 1 / 4 := le_trans (mul_le_mul_of_nonneg_left hαL_le (by positivity)) hb1
    nlinarith
  have hterm_le : ∀ a ∈ Finset.Icc g m,
      (3 * q ^ a / n + 2 * (a : ℝ) * ρ ^ a) *
        (3 * q ^ (2 * m - a) + 2 * n * ((2 * m - a : ℕ) : ℝ) * ρ ^ (2 * m - a)) ≤
      (9 / n + 6 * (2 * M) * n * Real.exp (-γ * M / 2) +
       6 * (2 * M) * Real.exp (-γ * (C * Real.log (Real.log n))) +
       4 * n * (2 * M) ^ 2 * Real.exp (-γ * M)) * q ^ (2 * m) := by
    intro a ha
    have ha_b := Finset.mem_Icc.mp ha
    have ha_le_L : a ≤ 2 * m := by omega
    have hq_split : q ^ a * q ^ (2 * m - a) = q ^ (2 * m) := by
      rw [← pow_add, Nat.add_sub_of_le ha_le_L]
    have hρa : ρ ^ a = α ^ a * q ^ a := by
      dsimp only [α]; rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    have hρla : ρ ^ (2 * m - a) = α ^ (2 * m - a) * q ^ (2 * m - a) := by
      dsimp only [α]; rw [div_pow, div_mul_cancel₀ _ (by positivity)]
    have ha_le_2M : (a : ℝ) ≤ 2 * M := by
      have : (a : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast ha_le_L
      linarith
    have hla_le_2M : ((2 * m - a : ℕ) : ℝ) ≤ 2 * M := by
      have : ((2 * m - a : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le (2 * m) a
      linarith
    have hαa_le : α ^ a ≤ Real.exp (-γ * (C * Real.log (Real.log n))) := by
      rw [hα_exp a]; apply Real.exp_le_exp.mpr
      have hga : (g : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_b.1
      nlinarith
    have hαla_le : α ^ (2 * m - a) ≤ Real.exp (-γ * M / 2) := by
      rw [hα_exp (2 * m - a)]; apply Real.exp_le_exp.mpr
      have hge_m : (m : ℝ) ≤ ((2 * m - a : ℕ) : ℝ) := by exact_mod_cast (show m ≤ 2 * m - a by omega)
      have h2m_ge : M / 2 ≤ (m : ℝ) := by
        have : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
        linarith
      nlinarith
    have hα_prod : α ^ a * α ^ (2 * m - a) = α ^ (2 * m) := by
      rw [← pow_add, Nat.add_sub_of_le ha_le_L]
    rw [hρa, hρla]
    have hexpand :
        (3 * q ^ a / n + 2 * (a : ℝ) * (α ^ a * q ^ a)) *
          (3 * q ^ (2 * m - a) + 2 * n * ((2 * m - a : ℕ) : ℝ) * (α ^ (2 * m - a) * q ^ (2 * m - a))) =
        (9 / n + 6 * ((2 * m - a : ℕ) : ℝ) * α ^ (2 * m - a) +
         6 * (a : ℝ) * α ^ a +
         4 * n * (a : ℝ) * ((2 * m - a : ℕ) : ℝ) * (α ^ a * α ^ (2 * m - a))) *
          (q ^ a * q ^ (2 * m - a)) := by
      field_simp [ne_of_gt hn_pos]; ring
    rw [hexpand, hq_split, hα_prod]
    apply mul_le_mul_of_nonneg_right _ (le_of_lt hqL_pos)
    have hn1 : 1 ≤ n := by
      have : Real.exp 1 < n := by rw [← Real.exp_log hn_pos]; exact Real.exp_lt_exp.mpr hlog1
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have ht2 : 6 * ((2 * m - a : ℕ) : ℝ) * α ^ (2 * m - a) ≤ 6 * (2 * M) * n * Real.exp (-γ * M / 2) := by
      have h1 : 6 * ((2 * m - a : ℕ) : ℝ) * α ^ (2 * m - a) ≤ 6 * (2 * M) * Real.exp (-γ * M / 2) := by
        have : 0 ≤ α ^ (2 * m - a) := by positivity
        nlinarith
      have h2 : 6 * (2 * M) * Real.exp (-γ * M / 2) ≤ 6 * (2 * M) * n * Real.exp (-γ * M / 2) := by
        have : 0 ≤ 6 * (2 * M) * Real.exp (-γ * M / 2) := by positivity
        nlinarith
      linarith
    have ht3 : 6 * (a : ℝ) * α ^ a ≤ 6 * (2 * M) * Real.exp (-γ * (C * Real.log (Real.log n))) := by
      have : 0 ≤ α ^ a := by positivity
      nlinarith
    have ht4 : 4 * n * (a : ℝ) * ((2 * m - a : ℕ) : ℝ) * α ^ (2 * m) ≤
        4 * n * (2 * M) ^ 2 * Real.exp (-γ * M) := by
      have ha_prod : (a : ℝ) * ((2 * m - a : ℕ) : ℝ) ≤ (2 * M) ^ 2 := by
        rw [sq]; exact mul_le_mul ha_le_2M hla_le_2M (Nat.cast_nonneg _) (by linarith)
      have h1 : 4 * n * (a : ℝ) * ((2 * m - a : ℕ) : ℝ) * α ^ (2 * m) ≤
          4 * n * (2 * M) ^ 2 * α ^ (2 * m) := by
        have : 0 ≤ α ^ (2 * m) := by positivity
        nlinarith
      have h2 : 4 * n * (2 * M) ^ 2 * α ^ (2 * m) ≤ 4 * n * (2 * M) ^ 2 * Real.exp (-γ * M) := by
        exact mul_le_mul_of_nonneg_left hαL_le (by positivity)
      linarith
    linarith
  have hcard_Icc : ((Finset.Icc g m).card : ℝ) ≤ 2 * M := by
    have h1 : (Finset.Icc g m).card ≤ 2 * m := by
      have := Finset.card_Icc g m; omega
    exact le_trans (by exact_mod_cast h1) hL_le_2M
  have hRHS_le :
      ((2 * m : ℕ) : ℝ) * ∑ a ∈ Finset.Icc g m,
        (3 * q ^ a / n + 2 * (a : ℝ) * ρ ^ a) *
          (3 * q ^ (2 * m - a) + 2 * n * ((2 * m - a : ℕ) : ℝ) * ρ ^ (2 * m - a)) ≤
      (1 / 2 : ℝ) * q ^ (2 * m) := by
    let B : ℝ := 9 / n + 6 * (2 * M) * n * Real.exp (-γ * M / 2) +
      6 * (2 * M) * Real.exp (-γ * (C * Real.log (Real.log n))) +
      4 * n * (2 * M) ^ 2 * Real.exp (-γ * M)
    have hB_nonneg : 0 ≤ B := by positivity
    have hsum_le : ∑ a ∈ Finset.Icc g m,
        (3 * q ^ a / n + 2 * (a : ℝ) * ρ ^ a) *
          (3 * q ^ (2 * m - a) + 2 * n * ((2 * m - a : ℕ) : ℝ) * ρ ^ (2 * m - a)) ≤
        (2 * M) * (B * q ^ (2 * m)) := by
      calc ∑ a ∈ Finset.Icc g m, _ ≤ ∑ _a ∈ Finset.Icc g m, (B * q ^ (2 * m)) :=
            Finset.sum_le_sum hterm_le
        _ = ((Finset.Icc g m).card : ℝ) * (B * q ^ (2 * m)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * M) * (B * q ^ (2 * m)) :=
            mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
    have htot : ((2 * m : ℕ) : ℝ) * ((2 * M) * (B * q ^ (2 * m))) ≤
        ((2 * M) ^ 2 * B) * q ^ (2 * m) := by
      have : ((2 * m : ℕ) : ℝ) * (2 * M) ≤ (2 * M) ^ 2 := by rw [sq]; nlinarith
      have : 0 ≤ B * q ^ (2 * m) := by positivity
      nlinarith
    have h4B : (2 * M) ^ 2 * B ≤ 1 / 2 := by
      dsimp only [B]
      have hring : (2 * M) ^ 2 * (9 / n + 6 * (2 * M) * n * Real.exp (-γ * M / 2) +
          6 * (2 * M) * Real.exp (-γ * (C * Real.log (Real.log n))) +
          4 * n * (2 * M) ^ 2 * Real.exp (-γ * M)) =
          9 * (2 * M) ^ 2 / n + 6 * (2 * M) ^ 3 * n * Real.exp (-γ * M / 2) +
          6 * (2 * M) ^ 3 * Real.exp (-γ * (C * Real.log (Real.log n))) +
          4 * n * (2 * M) ^ 4 * Real.exp (-γ * M) := by ring
      rw [hring]
      linarith
    calc ((2 * m : ℕ) : ℝ) * ∑ a ∈ Finset.Icc g m, _
        ≤ ((2 * m : ℕ) : ℝ) * ((2 * M) * (B * q ^ (2 * m))) :=
          mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
      _ ≤ ((2 * M) ^ 2 * B) * q ^ (2 * m) := htot
      _ ≤ (1 / 2 : ℝ) * q ^ (2 * m) := mul_le_mul_of_nonneg_right h4B (le_of_lt hqL_pos)
  linarith

theorem ramanujan_log_girth_erdos_gyarfas {d : ℕ} {c : ℝ} (hd : 3 ≤ d) (hc : 0 < c) :
    ∃ N₀ : ℕ,
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {g : ℕ},
        N₀ ≤ Fintype.card V →
        IsConnectedDRegularExpander G d (2 * Real.sqrt ((d : ℝ) - 1)) →
        HasGirthAtLeast G g →
        c * Real.log (Fintype.card V : ℝ) ≤ (g : ℝ) →
        HasPow2Cycle G := by
  have hΛ_hi : 2 * Real.sqrt ((d : ℝ) - 1) < (d : ℝ) := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsq : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 < (d : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    nlinarith [Real.sqrt_nonneg ((d : ℝ) - 1)]
  obtain ⟨N₁, C, hC_pos, hmain⟩ := spectral_expander_loglog_girth_erdos_gyarfas hd (le_refl _) hΛ_hi
  have hdom : ∀ᶠ n : ℕ in Filter.atTop, C * Real.log (Real.log (n : ℝ)) ≤ c * Real.log (n : ℝ) := by
    have hlog_inf : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hratio : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
    have hcomp := (hratio.comp hlog_inf).eventually (gt_mem_nhds (div_pos hc hC_pos))
    filter_upwards [hlog_inf.eventually (Filter.eventually_gt_atTop 0), hcomp] with n hpos hlt
    have h1 : Real.log (Real.log (n : ℝ)) < (c / C) * Real.log (n : ℝ) := (div_lt_iff₀ hpos).mp hlt
    have h2 : C * Real.log (Real.log (n : ℝ)) < C * ((c / C) * Real.log (n : ℝ)) :=
      mul_lt_mul_of_pos_left h1 hC_pos
    have h3 : C * ((c / C) * Real.log (n : ℝ)) = c * Real.log (n : ℝ) := by field_simp [ne_of_gt hC_pos]
    linarith
  rw [Filter.eventually_atTop] at hdom
  obtain ⟨N₂, hN₂⟩ := hdom
  refine ⟨max N₁ N₂, ?_⟩
  intro V _ _ G _ g hn hexp hgirth hg_ge
  have h1 : N₁ ≤ Fintype.card V := le_trans (le_max_left _ _) hn
  have h2 : N₂ ≤ Fintype.card V := le_trans (le_max_right _ _) hn
  exact hmain G h1 hexp hgirth (le_trans (hN₂ (Fintype.card V) h2) hg_ge)

end MasterClosure

end E64Wave10Agent5
