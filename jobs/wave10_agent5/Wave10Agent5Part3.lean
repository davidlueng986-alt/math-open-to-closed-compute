import Wave10Agent5Part2

/-!
# Wave 10 Agent 5 (Part 3) — Spectral Decomposition, Connected Extreme-Eigenvector Rigidity & Complex-Root Bounds
-/

open scoped BigOperators Matrix
open Matrix Polynomial

namespace E64Wave10Agent5

section SpectralEngine

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma hermitian_aeval_eq_conj_diagonal {A : Matrix V V ℝ} (hA : A.IsHermitian) (P : Polynomial ℝ) :
    Polynomial.aeval A P =
      (hA.eigenvectorUnitary : Matrix V V ℝ) *
        Matrix.diagonal (fun i => P.eval (hA.eigenvalues i)) *
        star (hA.eigenvectorUnitary : Matrix V V ℝ) := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * star U := by
    simpa [U, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
  induction P using Polynomial.induction_on' with
  | h_add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, ihp, ihq]
    have hdiag : Matrix.diagonal (fun i => p.eval (hA.eigenvalues i) + q.eval (hA.eigenvalues i)) =
        Matrix.diagonal (fun i => p.eval (hA.eigenvalues i)) +
        Matrix.diagonal (fun i => q.eval (hA.eigenvalues i)) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul]
  | h_monomial n a =>
    simp only [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one]
    have hpow : ∀ k : ℕ, A ^ k = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * star U := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero]
        have : Matrix.diagonal (fun _ : V => (1 : ℝ)) = 1 := Matrix.diagonal_one
        rw [this, Matrix.mul_one, hU1]
      | succ k ihk =>
        rw [pow_succ, ihk, hspec]
        calc U * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * star U *
              (U * Matrix.diagonal hA.eigenvalues * star U)
            = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * (star U * U) *
              Matrix.diagonal hA.eigenvalues * star U := by simp only [Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun i => hA.eigenvalues i ^ k) * Matrix.diagonal hA.eigenvalues) *
              star U := by rw [hU2, Matrix.mul_one, Matrix.mul_assoc]
          _ = U * Matrix.diagonal (fun i => hA.eigenvalues i ^ (k + 1)) * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i; rw [pow_succ]
    rw [hpow n, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.diagonal_smul]
    simp [Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul]

/-- Vertex-wise diagonal spectral expansion `(aeval A P) v v = ∑ i, P(λ_i) * (U v i)^2`. -/
theorem hermitian_aeval_diag_eq_sum {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (P : Polynomial ℝ) (v : V) :
    (Polynomial.aeval A P) v v =
      ∑ i : V, P.eval (hA.eigenvalues i) * ((hA.eigenvectorUnitary : Matrix V V ℝ) v i) ^ 2 := by
  rw [hermitian_aeval_eq_conj_diagonal hA P]
  simp only [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.star_apply, star_trivial]
  apply Finset.sum_congr rfl
  intro i _; ring

/-- Trace spectral expansion `tr(aeval A P) = ∑ i, P(λ_i)`. -/
theorem hermitian_aeval_trace_eq_sum {A : Matrix V V ℝ} (hA : A.IsHermitian) (P : Polynomial ℝ) :
    (Polynomial.aeval A P).trace = ∑ i : V, P.eval (hA.eigenvalues i) := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  rw [hermitian_aeval_eq_conj_diagonal hA P]
  calc (U * Matrix.diagonal (fun i => P.eval (hA.eigenvalues i)) * star U).trace
      = (star U * (U * Matrix.diagonal (fun i => P.eval (hA.eigenvalues i)))).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((star U * U) * Matrix.diagonal (fun i => P.eval (hA.eigenvalues i))).trace := by
        rw [Matrix.mul_assoc]
    _ = (Matrix.diagonal (fun i => P.eval (hA.eigenvalues i))).trace := by
        rw [hU2, Matrix.one_mul]
    _ = ∑ i : V, P.eval (hA.eigenvalues i) := Matrix.trace_diagonal _

lemma hermitian_unitary_row_sq_sum {A : Matrix V V ℝ} (hA : A.IsHermitian) (v : V) :
    ∑ i : V, ((hA.eigenvectorUnitary : Matrix V V ℝ) v i) ^ 2 = 1 := by
  have h := hermitian_aeval_diag_eq_sum hA 1 v
  simpa using h.symm

lemma hermitian_unitary_col_eigenvector {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    A *ᵥ (fun v => (hA.eigenvectorUnitary : Matrix V V ℝ) v i) =
      hA.eigenvalues i • (fun v => (hA.eigenvectorUnitary : Matrix V V ℝ) v i) := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have hspec : A * U = U * Matrix.diagonal hA.eigenvalues := by
    have hs : A = U * Matrix.diagonal hA.eigenvalues * star U := by
      simpa [U, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
    calc A * U = U * Matrix.diagonal hA.eigenvalues * (star U * U) := by
          rw [hs, Matrix.mul_assoc]
      _ = U * Matrix.diagonal hA.eigenvalues := by rw [hU2, Matrix.mul_one]
  ext v
  have hvi := congrFun (congrFun hspec v) i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.mul_diagonal, Pi.smul_apply,
    smul_eq_mul, mul_comm] using hvi

lemma hermitian_unitary_col_dot {A : Matrix V V ℝ} (hA : A.IsHermitian) (i j : V) :
    ∑ v : V, ((hA.eigenvectorUnitary : Matrix V V ℝ) v i) *
      ((hA.eigenvectorUnitary : Matrix V V ℝ) v j) = if i = j then 1 else 0 := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  have h := congrFun (congrFun hU2 i) j
  simpa [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h

theorem connected_d_regular_extreme_eigenvector_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected)
    (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d)
    {x : V → ℝ} {s : ℝ} (hs : s = (d : ℝ) ∨ s = -(d : ℝ))
    (heig : adjMatrix G *ᵥ x = s • x) :
    (∀ u v : V, (x u) ^ 2 = (x v) ^ 2) ∧
    (∀ u w : V, G.Adj u w → x w = if s = (d : ℝ) then x u else -x u) := by
  have hne : Nonempty V := hconn.nonempty
  obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image Finset.univ (fun v => |x v|) Finset.univ_nonempty
  have hstep : ∀ u w : V, |x u| = |x v₀| → G.Adj u w → |x w| = |x v₀| := by
    intro u w hu hadj
    have hrow := congrFun heig u
    simp only [Matrix.mulVec, dotProduct, adjMatrix, of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul] at hrow
    have habs_s : |s| = (d : ℝ) := by
      rcases hs with rfl | rfl <;> simp [abs_of_nonneg (Nat.cast_nonneg d)]
    have hsum_abs : (d : ℝ) * |x v₀| ≤ ∑ y ∈ Finset.univ.filter (G.Adj u), |x y| := by
      calc (d : ℝ) * |x v₀| = |s * x u| := by rw [abs_mul, habs_s, hu]
        _ = |∑ y ∈ Finset.univ.filter (G.Adj u), x y| := by rw [← hrow]
        _ ≤ ∑ y ∈ Finset.univ.filter (G.Adj u), |x y| := Finset.abs_sum_le_sum_abs _ _
    have hconst : ∑ _y ∈ Finset.univ.filter (G.Adj u), |x v₀| = (d : ℝ) * |x v₀| := by
      rw [Finset.sum_const, hreg u, nsmul_eq_mul]
    have hsum_eq : ∑ y ∈ Finset.univ.filter (G.Adj u), (|x v₀| - |x y|) = 0 := by
      rw [Finset.sum_sub_distrib, hconst]; linarith
    have hnonneg : ∀ y ∈ Finset.univ.filter (G.Adj u), 0 ≤ |x v₀| - |x y| :=
      fun y _ => sub_nonneg.mpr (hv₀_max y (Finset.mem_univ y))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq w
      (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
    linarith
  have hwalk : ∀ {a b : V}, G.Walk a b → |x a| = |x v₀| → |x b| = |x v₀| := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun ha => ih (hstep _ _ ha h)
  have hall : ∀ v : V, |x v| = |x v₀| := fun v => by
    obtain ⟨p⟩ := hconn v₀ v
    exact hwalk p rfl
  refine ⟨fun u v => by rw [← sq_abs (x u), ← sq_abs (x v), hall u, hall v], ?_⟩
  intro u w hadj
  have hrow := congrFun heig u
  simp only [Matrix.mulVec, dotProduct, adjMatrix, of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul] at hrow
  have hconst_u : ∀ y : V, |x y| = |x u| := fun y => (hall y).trans (hall u).symm
  rcases hs with rfl | rfl
  · simp only [ite_true]
    by_cases hxu : 0 ≤ x u
    · have hle : ∀ y ∈ Finset.univ.filter (G.Adj u), 0 ≤ x u - x y := by
        intro y _
        have := le_abs_self (x y); rw [hconst_u y, abs_of_nonneg hxu] at this; linarith
      have hsum : ∑ y ∈ Finset.univ.filter (G.Adj u), (x u - x y) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hreg u, nsmul_eq_mul]; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum w
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
      linarith
    · push Not at hxu
      have hle : ∀ y ∈ Finset.univ.filter (G.Adj u), 0 ≤ x y - x u := by
        intro y _
        have := neg_le_abs (x y); rw [hconst_u y, abs_of_neg hxu] at this; linarith
      have hsum : ∑ y ∈ Finset.univ.filter (G.Adj u), (x y - x u) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hreg u, nsmul_eq_mul]; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum w
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
      linarith
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    simp only [show -(d : ℝ) ≠ (d : ℝ) by linarith, ↓reduceIte]
    by_cases hxu : 0 ≤ x u
    · have hle : ∀ y ∈ Finset.univ.filter (G.Adj u), 0 ≤ x y + x u := by
        intro y _
        have := neg_le_abs (x y); rw [hconst_u y, abs_of_nonneg hxu] at this; linarith
      have hsum : ∑ y ∈ Finset.univ.filter (G.Adj u), (x y + x u) = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hreg u, nsmul_eq_mul]; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum w
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
      linarith
    · push Not at hxu
      have hle : ∀ y ∈ Finset.univ.filter (G.Adj u), 0 ≤ -x u - x y := by
        intro y _
        have := le_abs_self (x y); rw [hconst_u y, abs_of_neg hxu] at this; linarith
      have hsum : ∑ y ∈ Finset.univ.filter (G.Adj u), (-x u - x y) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hreg u, nsmul_eq_mul]; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum w
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
      linarith

theorem connected_d_regular_extreme_eigenvalue_info (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hconn : G.Connected)
    (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d) :
    let hA := adjMatrix_isHermitian G
    (∃ i₀ : V, hA.eigenvalues i₀ = (d : ℝ)) ∧
    (∀ i j : V, (hA.eigenvalues i = (d : ℝ) ∨ hA.eigenvalues i = -(d : ℝ)) →
      hA.eigenvalues i = hA.eigenvalues j → i = j) ∧
    (∀ i v : V, (hA.eigenvalues i = (d : ℝ) ∨ hA.eigenvalues i = -(d : ℝ)) →
      ((hA.eigenvectorUnitary : Matrix V V ℝ) v i) ^ 2 = 1 / (Fintype.card V : ℝ)) := by
  intro hA
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hne : Nonempty V := hconn.nonempty
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq_const : ∀ i v : V, (hA.eigenvalues i = (d : ℝ) ∨ hA.eigenvalues i = -(d : ℝ)) →
      (U v i) ^ 2 = 1 / (Fintype.card V : ℝ) := by
    intro i v hi
    have hconst := (connected_d_regular_extreme_eigenvector_edge G hd hconn hreg hi
      (hermitian_unitary_col_eigenvector hA i)).1
    have hsum := hermitian_unitary_col_dot hA i i
    simp only [ite_true, ← sq] at hsum
    have hsum' : ∑ w : V, (U w i) ^ 2 = (Fintype.card V : ℝ) * (U v i) ^ 2 := by
      calc ∑ w : V, (U w i) ^ 2 = ∑ _w : V, (U v i) ^ 2 :=
            Finset.sum_congr rfl fun w _ => hconst w v
        _ = (Fintype.card V : ℝ) * (U v i) ^ 2 := by simp
    rw [hsum'] at hsum
    field_simp [ne_of_gt hn_pos]
    linarith
  refine ⟨?_, ?_, hsq_const⟩
  · have hone_eig : adjMatrix G *ᵥ (fun _ : V => (1 : ℝ)) = (d : ℝ) • (fun _ : V => (1 : ℝ)) := by
      ext u
      simp only [Matrix.mulVec, dotProduct, adjMatrix, of_apply, mul_one, Pi.smul_apply,
        smul_eq_mul, Finset.sum_boole, hreg u]
    let w : V → ℝ := star U *ᵥ (fun _ : V => (1 : ℝ))
    have hw_ne : ∃ i₀ : V, w i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
      have h1 : (fun _ : V => (1 : ℝ)) = 0 := by
        calc (fun _ : V => (1 : ℝ)) = (1 : Matrix V V ℝ) *ᵥ (fun _ : V => (1 : ℝ)) := (Matrix.one_mulVec _).symm
          _ = (U * star U) *ᵥ (fun _ : V => (1 : ℝ)) := by rw [hU1]
          _ = U *ᵥ w := (Matrix.mulVec_mulVec _ _ _).symm
          _ = U *ᵥ 0 := by congr 1; funext i; exact hall i
          _ = 0 := Matrix.mulVec_zero _
      obtain ⟨v₀⟩ := hne
      have := congrFun h1 v₀
      norm_num at this
    obtain ⟨i₀, hi₀⟩ := hw_ne
    refine ⟨i₀, ?_⟩
    have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
    have hspec : star U * adjMatrix G = Matrix.diagonal hA.eigenvalues * star U := by
      have hs : adjMatrix G = U * Matrix.diagonal hA.eigenvalues * star U := by
        simpa [U, RCLike.ofReal_real_eq_id] using hA.spectral_theorem
      calc star U * adjMatrix G = (star U * U) * Matrix.diagonal hA.eigenvalues * star U := by
            rw [hs]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal hA.eigenvalues * star U := by rw [hU2, Matrix.one_mul]
    have hmul : (Matrix.diagonal hA.eigenvalues * star U) *ᵥ (fun _ : V => (1 : ℝ)) =
        (d : ℝ) • w := by
      rw [← hspec, Matrix.mulVec_mulVec, hone_eig, Matrix.mulVec_smul]
    have hcomp := congrFun hmul i₀
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hcomp
    exact mul_right_cancel₀ hi₀ hcomp
  · intro i j hi hij
    by_contra hne_ij
    have hj : hA.eigenvalues j = (d : ℝ) ∨ hA.eigenvalues j = -(d : ℝ) := hij ▸ hi
    have hxi := (connected_d_regular_extreme_eigenvector_edge G hd hconn hreg hi
      (hermitian_unitary_col_eigenvector hA i)).2
    have hxj := (connected_d_regular_extreme_eigenvector_edge G hd hconn hreg hj
      (hermitian_unitary_col_eigenvector hA j)).2
    have hprod_edge : ∀ u w : V, G.Adj u w → U w i * U w j = U u i * U u j := by
      intro u w hadj
      rw [hxi u w hadj, hxj u w hadj, ← hij]
      split_ifs <;> ring
    have hprod_walk : ∀ {a b : V}, G.Walk a b → U b i * U b j = U a i * U a j := by
      intro a b p
      induction p with
      | nil => rfl
      | cons h _ ih => exact ih.trans (hprod_edge _ _ h)
    obtain ⟨v₀⟩ := hne
    have hprod_all : ∀ v : V, U v i * U v j = U v₀ i * U v₀ j := fun v => by
      obtain ⟨p⟩ := hconn v₀ v
      exact hprod_walk p
    have hdot := hermitian_unitary_col_dot hA i j
    simp only [hne_ij, ↓reduceIte] at hdot
    have hsum : ∑ v : V, U v i * U v j = (Fintype.card V : ℝ) * (U v₀ i * U v₀ j) := by
      calc ∑ v : V, U v i * U v j = ∑ _v : V, U v₀ i * U v₀ j :=
            Finset.sum_congr rfl fun v _ => hprod_all v
        _ = (Fintype.card V : ℝ) * (U v₀ i * U v₀ j) := by simp
    rw [hsum] at hdot
    have hzero : U v₀ i * U v₀ j = 0 := (mul_eq_zero.mp hdot).resolve_left (ne_of_gt hn_pos)
    have hsq_prod : (U v₀ i * U v₀ j) ^ 2 = (1 / (Fintype.card V : ℝ)) ^ 2 := by
      rw [mul_pow, hsq_const i v₀ hi, hsq_const j v₀ hj, sq]
    rw [hzero] at hsq_prod
    have hpos : (0 : ℝ) < (1 / (Fintype.card V : ℝ)) ^ 2 := by positivity
    linarith

lemma exists_complex_roots_bounded {q Λ x : ℝ} (hq : 0 < q) (hΛ : 2 * Real.sqrt q ≤ Λ)
    (hx : |x| ≤ Λ) :
    let ρ := (Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2
    ∃ α β : ℂ, α + β = (x : ℂ) ∧ α * β = (q : ℂ) ∧ ‖α‖ ≤ ρ ∧ ‖β‖ ≤ ρ := by
  intro ρ
  have hΛ_nonneg : 0 ≤ Λ := le_trans (by positivity) hΛ
  have hdiscΛ : 0 ≤ Λ ^ 2 - 4 * q := by
    have hsq : (2 * Real.sqrt q) ^ 2 ≤ Λ ^ 2 := sq_le_sq' (by linarith) hΛ
    have h4q : (2 * Real.sqrt q) ^ 2 = 4 * q := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hq)]; norm_num
    linarith
  have hρ_ge_sqrt : Real.sqrt q ≤ ρ := by
    dsimp only [ρ]
    have : 0 ≤ Real.sqrt (Λ ^ 2 - 4 * q) := Real.sqrt_nonneg _
    linarith
  by_cases hcase : x ^ 2 ≤ 4 * q
  · let y : ℝ := Real.sqrt (4 * q - x ^ 2) / 2
    let α : ℂ := ⟨x / 2, y⟩
    let β : ℂ := ⟨x / 2, -y⟩
    refine ⟨α, β, ?_, ?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [α, β]
    · apply Complex.ext
      · simp only [α, β, Complex.mul_re, Complex.ofReal_re]
        have hy2 : y ^ 2 = (4 * q - x ^ 2) / 4 := by
          dsimp only [y]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
        nlinarith [hy2]
      · simp [α, β, Complex.mul_im]
    · have hnorm : ‖α‖ = Real.sqrt q := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hy2 : y ^ 2 = (4 * q - x ^ 2) / 4 := by
          dsimp only [y]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
        have hsum : α.re * α.re + α.im * α.im = q := by
          simp only [α]; nlinarith [hy2]
        rw [hsum]
      linarith
    · have hnorm : ‖β‖ = Real.sqrt q := by
        rw [Complex.norm_def, Complex.normSq_apply]
        have hy2 : y ^ 2 = (4 * q - x ^ 2) / 4 := by
          dsimp only [y]; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num
        have hsum : β.re * β.re + β.im * β.im = q := by
          simp only [β]; nlinarith [hy2]
        rw [hsum]
      linarith
  · push Not at hcase
    let s : ℝ := Real.sqrt (x ^ 2 - 4 * q)
    let r1 : ℝ := (x + s) / 2
    let r2 : ℝ := (x - s) / 2
    refine ⟨(r1 : ℂ), (r2 : ℂ), ?_, ?_, ?_, ?_⟩
    · norm_cast; dsimp only [r1, r2]; ring
    · norm_cast; dsimp only [r1, r2]
      have hs2 : s ^ 2 = x ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
      nlinarith [hs2]
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have hs_le : s ≤ Real.sqrt (Λ ^ 2 - 4 * q) := by
        apply Real.sqrt_le_sqrt
        have hsq : x ^ 2 ≤ Λ ^ 2 := by rw [← sq_abs x]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
        linarith
      have h1 : |r1| ≤ (|x| + s) / 2 := by
        dsimp only [r1]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        have := abs_add_le x s
        rw [abs_of_nonneg hs0] at this
        linarith
      dsimp only [ρ]; linarith
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have hs_le : s ≤ Real.sqrt (Λ ^ 2 - 4 * q) := by
        apply Real.sqrt_le_sqrt
        have hsq : x ^ 2 ≤ Λ ^ 2 := by rw [← sq_abs x]; exact sq_le_sq' (by linarith [abs_nonneg x]) hx
        linarith
      have h2 : |r2| ≤ (|x| + s) / 2 := by
        dsimp only [r2]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        have := abs_sub x s
        rw [abs_of_nonneg hs0] at this
        linarith
      dsimp only [ρ]; linarith

theorem lucasPoly_complex_root_bound {q Λ x : ℝ} (hq : 1 ≤ q) (hΛ : 2 * Real.sqrt q ≤ Λ)
    (hx : |x| ≤ Λ) (k : ℕ) :
    |(lucasPoly q k).eval x| ≤ 2 * ((Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2) ^ k := by
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := exists_complex_roots_bounded (by linarith) hΛ hx
  have heval : ∀ n : ℕ, ((lucasPoly q n).eval x : ℂ) = α ^ n + β ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simp [lucasPoly]; norm_num
      | 1 => simpa [lucasPoly] using hsum.symm
      | n + 2 =>
        have h1 := ih (n + 1) (by omega)
        have h0 := ih n (by omega)
        simp only [lucasPoly, eval_sub, eval_mul, eval_X, eval_C, Complex.ofReal_sub,
          Complex.ofReal_mul, h1, h0, ← hsum, ← hprod]
        ring
  have hnorm : |(lucasPoly q k).eval x| = ‖((lucasPoly q k).eval x : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, heval k]
  calc ‖α ^ k + β ^ k‖ ≤ ‖α ^ k‖ + ‖β ^ k‖ := norm_add_le _ _
    _ = ‖α‖ ^ k + ‖β‖ ^ k := by rw [norm_pow, norm_pow]
    _ ≤ ((Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2) ^ k + ((Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2) ^ k := by
        gcongr
    _ = 2 * ((Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2) ^ k := by ring

theorem nbPoly_complex_root_bound {q Λ x : ℝ} (hq : 1 ≤ q) (hΛ : 2 * Real.sqrt q ≤ Λ)
    (hx : |x| ≤ Λ) {k : ℕ} (hk : 1 ≤ k) :
    |(nbPoly q k).eval x| ≤ 2 * (k : ℝ) * ((Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2) ^ k := by
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := exists_complex_roots_bounded (by linarith) hΛ hx
  let ρ := (Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2
  have hρ1 : 1 ≤ ρ := by
    have h1 : 1 ≤ Real.sqrt q := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hq
    have h2 : 0 ≤ Real.sqrt (Λ ^ 2 - 4 * q) := Real.sqrt_nonneg _
    dsimp only [ρ]; linarith
  let Q (n : ℕ) : ℂ := ∑ j ∈ Finset.range (n + 1), α ^ j * β ^ (n - j)
  have hQ_rec : ∀ n : ℕ, Q (n + 2) = (α + β) * Q (n + 1) - (α * β) * Q n := by
    intro n
    have h1 : α * Q (n + 1) = ∑ j ∈ Finset.range (n + 2), α ^ (j + 1) * β ^ (n + 1 - j) := by
      simp only [Q, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    have h2 : β * Q (n + 1) = ∑ j ∈ Finset.range (n + 2), α ^ j * β ^ (n + 2 - j) := by
      simp only [Q, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      have hj' : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 2 - j = (n + 1 - j) + 1 := by omega
      rw [hsub, pow_succ]; ring
    have h3 : (α * β) * Q n = ∑ j ∈ Finset.range (n + 1), α ^ (j + 1) * β ^ (n + 1 - j) := by
      simp only [Q, Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, pow_succ, pow_succ]; ring
    have hsplit : ∑ j ∈ Finset.range (n + 2), α ^ (j + 1) * β ^ (n + 1 - j) =
        (∑ j ∈ Finset.range (n + 1), α ^ (j + 1) * β ^ (n + 1 - j)) + α ^ (n + 2) := by
      rw [Finset.sum_range_succ]; simp
    have hQsplit : Q (n + 2) = (∑ j ∈ Finset.range (n + 2), α ^ j * β ^ (n + 2 - j)) + α ^ (n + 2) := by
      dsimp only [Q]; rw [Finset.sum_range_succ]; simp
    rw [add_mul, h1, h2, h3, hsplit, hQsplit]; ring
  have hnb_eq : ∀ n : ℕ, 2 ≤ n → ((nbPoly q n).eval x : ℂ) = Q n - Q (n - 2) := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => omega
      | 1 => omega
      | 2 =>
        simp only [nbPoly, eval_sub, eval_pow, eval_X, eval_C, Complex.ofReal_sub,
          Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one, Q]
        simp only [Nat.sub_self, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          pow_zero, pow_one, mul_one, one_mul, Nat.sub_zero, Nat.sub_self]
        rw [← hsum, ← hprod]; ring
      | 3 =>
        simp only [nbPoly, eval_sub, eval_mul, eval_pow, eval_X, eval_C, Complex.ofReal_sub,
          Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_one, Q]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
          pow_zero, pow_one, mul_one, one_mul]
        rw [← hsum, ← hprod]; ring
      | n + 4 =>
        have h1 := ih (n + 3) (by omega) (by omega)
        have h0 := ih (n + 2) (by omega) (by omega)
        simp only [nbPoly, eval_sub, eval_mul, eval_X, eval_C, Complex.ofReal_sub,
          Complex.ofReal_mul, h1, h0, ← hsum, ← hprod]
        have hr1 := hQ_rec (n + 2)
        have hr0 := hQ_rec n
        simp only [show n + 4 - 2 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
          show n + 2 - 2 = n by omega] at h1 h0 ⊢
        linear_combination -hr1 + hr0
  have hQ_bound : ∀ n : ℕ, ‖Q n‖ ≤ ((n + 1 : ℕ) : ℝ) * ρ ^ n := by
    intro n
    calc ‖Q n‖ ≤ ∑ j ∈ Finset.range (n + 1), ‖α ^ j * β ^ (n - j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), ρ ^ n := by
          apply Finset.sum_le_sum; intro j hj
          have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow]
          calc ‖α‖ ^ j * ‖β‖ ^ (n - j) ≤ ρ ^ j * ρ ^ (n - j) := by gcongr
            _ = ρ ^ (j + (n - j)) := (pow_add ρ j (n - j)).symm
            _ = ρ ^ n := by rw [Nat.add_sub_of_le hj']
      _ = ((n + 1 : ℕ) : ℝ) * ρ ^ n := by simp
  by_cases hk1 : k = 1
  · subst hk1
    simp only [nbPoly, eval_X, Nat.cast_one, mul_one, pow_one]
    have hρ_ge : Λ / 2 ≤ ρ := by dsimp only [ρ]; linarith [Real.sqrt_nonneg (Λ ^ 2 - 4 * q)]
    linarith
  · have hk2 : 2 ≤ k := by omega
    have hnorm : |(nbPoly q k).eval x| = ‖((nbPoly q k).eval x : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, hnb_eq k hk2]
    have hpow_le : ρ ^ (k - 2) ≤ ρ ^ k := pow_le_pow_right₀ hρ1 (by omega)
    calc ‖Q k - Q (k - 2)‖ ≤ ‖Q k‖ + ‖Q (k - 2)‖ := norm_sub_le _ _
      _ ≤ ((k + 1 : ℕ) : ℝ) * ρ ^ k + ((k - 2 + 1 : ℕ) : ℝ) * ρ ^ (k - 2) := by
          gcongr <;> [exact hQ_bound k; exact hQ_bound (k - 2)]
      _ ≤ ((k + 1 : ℕ) : ℝ) * ρ ^ k + ((k - 2 + 1 : ℕ) : ℝ) * ρ ^ k := by gcongr
      _ = 2 * (k : ℝ) * ρ ^ k := by
          have hsub : ((k - 2 + 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            have : k - 2 + 1 = k - 1 := by omega
            rw [this, Nat.cast_sub (by omega), Nat.cast_one]
          rw [hsub, Nat.cast_add, Nat.cast_one]; ring

theorem lucasPoly_eval_d (q : ℝ) : ∀ k : ℕ,
    (lucasPoly q k).eval (q + 1) = q ^ k + 1 ∧
    (lucasPoly q k).eval (-(q + 1)) = (-1) ^ k * (q ^ k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [lucasPoly]; norm_num
    | 1 => simp [lucasPoly]; ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      constructor
      · simp only [lucasPoly, eval_sub, eval_mul, eval_X, eval_C, h1.1, h0.1]; ring
      · simp only [lucasPoly, eval_sub, eval_mul, eval_X, eval_C, h1.2, h0.2]; ring

theorem nbPoly_eval_d (q : ℝ) : ∀ k : ℕ, 1 ≤ k →
    (nbPoly q k).eval (q + 1) = (q + 1) * q ^ (k - 1) ∧
    (nbPoly q k).eval (-(q + 1)) = (-1) ^ k * ((q + 1) * q ^ (k - 1)) := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => omega
    | 1 => simp [nbPoly]
    | 2 => simp [nbPoly]; constructor <;> ring
    | k + 3 =>
      have h1 := ih (k + 2) (by omega) (by omega)
      have h0 := ih (k + 1) (by omega) (by omega)
      simp only [nbPoly, eval_sub, eval_mul, eval_X, eval_C, h1.1, h0.1, h1.2, h0.2,
        show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
        show k + 1 - 1 = k by omega]
      constructor <;> ring

end SpectralEngine

end E64Wave10Agent5
