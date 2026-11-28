import Wave10Agent5Part1

/-!
# Wave 10 Agent 5 (Part 2) — Exact `d`-Regular NB Matrix Recurrence & 1-Step Tail-Stripping Identity
-/

open scoped BigOperators Matrix
open Matrix Polynomial

namespace E64Wave10Agent5

/-- Non-backtracking walk polynomials `p_k(x)` for `q = d - 1`. -/
noncomputable def nbPoly (q : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 - C (q + 1)
  | k + 3 => X * nbPoly q (k + 2) - C q * nbPoly q (k + 1)

/-- Lucas / Hashimoto trace polynomials `t_k(x)` for `q = d - 1`. -/
noncomputable def lucasPoly (q : ℝ) : ℕ → Polynomial ℝ
  | 0 => C 2
  | 1 => X
  | k + 2 => X * lucasPoly q (k + 1) - C q * lucasPoly q k

/-- Pure algebraic telescoping identity linking `lucasPoly` and `nbPoly` at even indices `2*m`. -/
theorem lucasPoly_add_eq_nbPoly_sub_sum (q : ℝ) : ∀ m : ℕ, 1 ≤ m →
    lucasPoly q (2 * m) + C (q - 1) =
      nbPoly q (2 * m) - C (q - 1) * ∑ j ∈ Finset.Icc 1 (m - 1), nbPoly q (2 * j) := by
  have hdiff : ∀ k : ℕ, lucasPoly q (k + 2) - lucasPoly q k =
      nbPoly q (k + 2) - C q * nbPoly q k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 => simp only [lucasPoly, nbPoly, map_add, map_one, map_ofNat]; ring
      | 1 => simp only [lucasPoly, nbPoly, map_add, map_one, map_ofNat]; ring
      | k + 2 =>
        have h1 := ih (k + 1) (by omega)
        have h0 := ih k (by omega)
        have hl3 : lucasPoly q (k + 4) = X * lucasPoly q (k + 3) - C q * lucasPoly q (k + 2) := rfl
        have hl2 : lucasPoly q (k + 2) = X * lucasPoly q (k + 1) - C q * lucasPoly q k := rfl
        have hp3 : nbPoly q (k + 4) = X * nbPoly q (k + 3) - C q * nbPoly q (k + 2) := rfl
        have hp2 : nbPoly q (k + 2) = X * nbPoly q (k + 1) - C q * nbPoly q k := by
          cases k with
          | zero => simp [nbPoly, map_add, map_one]; ring
          | succ k' => rfl
        linear_combination X * h1 - C q * h0 + hl3 - hl2 - hp3 + C q * hp2
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.mul_one, Nat.sub_self, Finset.Icc_eq_empty (by omega), Finset.sum_empty,
        mul_zero, sub_zero, lucasPoly, nbPoly, map_sub, map_add, map_one, map_ofNat]
      ring
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hstep := hdiff (2 * m)
      have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum : ∑ j ∈ Finset.Icc 1 m, nbPoly q (2 * j) =
          nbPoly q (2 * m) + ∑ j ∈ Finset.Icc 1 (m - 1), nbPoly q (2 * j) := by
        rw [hIcc, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      rw [hsum]
      have h2m : 2 * (m + 1) = 2 * m + 2 := by ring
      rw [h2m]
      have hCsub : C (q - 1) = C q - 1 := by simp [map_sub, map_one]
      linear_combination hih + hstep + hCsub * nbPoly q (2 * m)

section DRegularAlgebra

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Real adjacency matrix of `G`. -/
def adjMatrix : Matrix V V ℝ :=
  Matrix.of fun u v => if G.Adj u v then 1 else 0

/-- Real matrix of non-backtracking walk counts of length `k`. -/
noncomputable def nbMatrix (k : ℕ) : Matrix V V ℝ :=
  Matrix.of fun u v => (nbCount G k u v : ℝ)

lemma adjMatrix_isHermitian : (adjMatrix G).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, adjMatrix, of_apply, star_trivial]
  by_cases h : G.Adj v u
  · simp [h, G.symm h]
  · have h' : ¬ G.Adj u v := fun h1 => h (G.symm h1)
    simp [h, h']

lemma nbCount_zero (u v : V) : nbCount G 0 u v = if u = v then 1 else 0 := by
  classical
  by_cases huv : u = v
  · subst huv
    simp only [if_true, nbCount]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => u, rfl, rfl, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
    intro w; apply Subtype.ext; funext i
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi]; exact w.property.1
  · simp only [if_neg huv, nbCount]
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun w => huv (w.property.1.symm.trans w.property.2.1)⟩

lemma nbCount_one (u v : V) : nbCount G 1 u v = if G.Adj u v then 1 else 0 := by
  classical
  by_cases hadj : G.Adj u v
  · simp only [if_pos hadj, nbCount]
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨fun i => if i.val = 0 then u else v, rfl, rfl,
        fun i => by fin_cases i; simpa using hadj, fun i => i.elim0⟩, ?_⟩
    intro w; apply Subtype.ext; funext i; fin_cases i
    · exact w.property.1
    · exact w.property.2.1
  · simp only [if_neg hadj, nbCount]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun w => hadj ?_⟩
    have h := w.property.2.2.1 ⟨0, by omega⟩
    rw [show (⟨0, by omega⟩ : Fin 1).castSucc = 0 from rfl,
        show (⟨0, by omega⟩ : Fin 1).succ = Fin.last 1 from rfl,
        w.property.1, w.property.2.1] at h
    exact h

lemma nbCount_two {d : ℕ} (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d) (u v : V) :
    (nbCount G 2 u v : ℝ) = (adjMatrix G * adjMatrix G) u v - (if u = v then (d : ℝ) else 0) := by
  classical
  have hmul : (adjMatrix G * adjMatrix G) u v =
      ((Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj x v)).card : ℝ) := by
    simp only [Matrix.mul_apply, adjMatrix, of_apply, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_boole]
    congr 1; ext x; simp [and_comm]
  rw [hmul]
  by_cases huv : u = v
  · subst huv
    have hzero : nbCount G 2 u u = 0 := by
      rw [nbCount, Fintype.card_eq_zero_iff]
      refine ⟨fun w => w.property.2.2.2 ⟨0, by omega⟩ ?_⟩
      exact w.property.1.trans w.property.2.1.symm
    have hfilt : (Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj x u)).card = d := by
      have : Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj x u) = Finset.univ.filter (G.Adj u) := by
        ext x; simp [G.adj_comm]
      rw [this, hreg u]
    simp [hzero, hfilt]
  · simp only [if_neg huv, sub_zero]
    congr 1
    let e : NBWalk G 2 u v ≃ {x : V // G.Adj u x ∧ G.Adj x v} :=
      { toFun := fun w => ⟨w.val 1, by
          have h0 := w.property.2.2.1 ⟨0, by omega⟩
          have h1 := w.property.2.2.1 ⟨1, by omega⟩
          rw [show (⟨0, by omega⟩ : Fin 2).castSucc = 0 from rfl, w.property.1] at h0
          rw [show (⟨1, by omega⟩ : Fin 2).succ = Fin.last 2 from rfl, w.property.2.1] at h1
          exact ⟨h0, h1⟩⟩
        invFun := fun x => ⟨fun i => match i.val with | 0 => u | 1 => x.val | _ => v,
          rfl, rfl,
          fun i => by fin_cases i <;> [exact x.property.1; exact x.property.2],
          fun i => by fin_cases i; exact huv⟩
        left_inv := fun w => by
          apply Subtype.ext; funext i; fin_cases i
          · exact w.property.1.symm
          · rfl
          · exact w.property.2.1.symm
        right_inv := fun x => rfl }
    rw [nbCount, Fintype.card_congr e, Fintype.card_subtype]

lemma nbCount_succ_succ {d : ℕ} (hd : 1 ≤ d)
    (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d)
    (k : ℕ) (hk : 2 ≤ k) (u v : V) :
    ∑ x ∈ Finset.univ.filter (G.Adj u), nbCount G k x v =
      nbCount G (k + 1) u v + (d - 1) * nbCount G (k - 1) u v := by
  classical
  let S := (x : {x : V // G.Adj u x}) × NBWalk G k x.val v
  have hS_card : Fintype.card S = ∑ x ∈ Finset.univ.filter (G.Adj u), nbCount G k x v := by
    simp only [S, Fintype.card_sigma, nbCount]
    rw [← Finset.sum_subtype (Finset.univ.filter (G.Adj u)) (by simp)]
  rw [← hS_card]
  let isBad (p : S) : Prop := p.2.val ⟨1, by omega⟩ = u
  have hpart : Fintype.card S =
      Fintype.card {p : S // ¬ isBad p} + Fintype.card {p : S // isBad p} := by
    have := Fintype.card_subtype_add_card_subtype_compl isBad; omega
  rw [hpart]
  congr 1
  · let eGood : {p : S // ¬ isBad p} ≃ NBWalk G (k + 1) u v :=
      { toFun := fun ⟨⟨⟨x, hux⟩, w⟩, hnb⟩ =>
          ⟨fun i => if hi : i.val = 0 then u else w.val ⟨i.val - 1, by omega⟩, by
            refine ⟨by simp, by simp [w.property.2.1], ?_, ?_⟩
            · intro i
              by_cases hi0 : i.val = 0
              · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte, Nat.add_sub_cancel]
                have : w.val ⟨0, by omega⟩ = x := w.property.1
                rw [this]; exact hux
              · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
                  show ¬ (i.val + 1 = 0) by omega]
                have hstep := w.property.2.2.1 ⟨i.val - 1, by omega⟩
                have h1 : (⟨i.val - 1, by omega⟩ : Fin k).castSucc = ⟨i.val - 1, by omega⟩ := rfl
                have h2 : (⟨i.val - 1, by omega⟩ : Fin k).succ = ⟨i.val + 1 - 1, by omega⟩ :=
                  Fin.ext (by simp [Fin.val_succ]; omega)
                rw [h1, h2] at hstep; exact hstep
            · intro i
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte, show ¬ (0 + 2 = 0) by omega]
                exact Ne.symm hnb
              · simp only [hi0, ↓reduceDIte, show ¬ (i.val + 2 = 0) by omega]
                have hstep := w.property.2.2.2 ⟨i.val - 1, by omega⟩
                have h2 : (⟨i.val - 1 + 2, by omega⟩ : Fin (k + 1)) = ⟨i.val + 2 - 1, by omega⟩ :=
                  Fin.ext (by omega)
                rw [h2] at hstep; exact hstep⟩
        invFun := fun w =>
          ⟨⟨⟨w.val ⟨1, by omega⟩, by
              have h := w.property.2.2.1 ⟨0, by omega⟩
              simpa [w.property.1] using h⟩,
            ⟨fun i => w.val ⟨i.val + 1, by omega⟩,
              rfl,
              by simpa using w.property.2.1,
              fun i => by simpa using w.property.2.2.1 ⟨i.val + 1, by omega⟩,
              fun i => by simpa using w.property.2.2.2 ⟨i.val + 1, by omega⟩⟩⟩,
            by
              change w.val ⟨2, by omega⟩ ≠ u
              have h := w.property.2.2.2 ⟨0, by omega⟩
              rw [show (⟨0, by omega⟩ : Fin (k + 2)) = 0 from rfl, w.property.1] at h
              exact Ne.symm h⟩
        left_inv := fun ⟨⟨⟨x, hux⟩, w⟩, hnb⟩ => by
          apply Subtype.ext
          cases w with | mk wf wp =>
            have hx : wf 0 = x := wp.1
            subst hx
            refine Sigma.ext (Subtype.ext (by simp)) ?_
            simp only [heq_eq_eq]
            apply Subtype.ext; funext i; simp
        right_inv := fun w => by
          apply Subtype.ext; funext i
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte]
            have : i = 0 := Fin.ext hi0; rw [this, w.property.1]
          · simp only [hi0, ↓reduceDIte]
            congr 1; exact Fin.ext (by omega) }
    exact Fintype.card_congr eGood
  · let B := (w' : NBWalk G (k - 1) u v) × {x : V // G.Adj u x ∧ x ≠ w'.val ⟨1, by omega⟩}
    let eBad : {p : S // isBad p} ≃ B :=
      { toFun := fun ⟨⟨⟨x, hux⟩, w⟩, hbad⟩ =>
          ⟨⟨fun i => w.val ⟨i.val + 1, by omega⟩, by
              refine ⟨hbad, ?_, ?_, ?_⟩
              · have hlast : (⟨(Fin.last (k - 1)).val + 1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
                  Fin.ext (by simp [Fin.val_last]; omega)
                rw [hlast]; exact w.property.2.1
              · intro i
                have h := w.property.2.2.1 ⟨i.val + 1, by omega⟩
                have h1 : (⟨i.val + 1, by omega⟩ : Fin k).castSucc = ⟨i.castSucc.val + 1, by omega⟩ :=
                  Fin.ext (by simp [Fin.val_castSucc])
                have h2 : (⟨i.val + 1, by omega⟩ : Fin k).succ = ⟨i.succ.val + 1, by omega⟩ :=
                  Fin.ext (by simp [Fin.val_succ])
                rw [h1, h2] at h; exact h
              · intro i
                have h := w.property.2.2.2 ⟨i.val + 1, by omega⟩
                have h2 : (⟨i.val + 1 + 2, by omega⟩ : Fin (k + 1)) = ⟨i.val + 2 + 1, by omega⟩ :=
                  Fin.ext (by omega)
                rw [h2] at h; exact h⟩,
            ⟨x, hux, by
              have h := w.property.2.2.2 ⟨0, by omega⟩
              rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, w.property.1] at h
              exact h⟩⟩
        invFun := fun ⟨w', ⟨x, hux, hne⟩⟩ =>
          ⟨⟨⟨x, hux⟩,
            ⟨fun i => if hi : i.val = 0 then x else w'.val ⟨i.val - 1, by omega⟩, by
              refine ⟨by simp, ?_, ?_, ?_⟩
              · simp only [Fin.val_last, show ¬ (k = 0) by omega, ↓reduceDIte]
                have hlast : (⟨k - 1, by omega⟩ : Fin (k - 1 + 1)) = Fin.last (k - 1) :=
                  Fin.ext (by simp [Fin.val_last])
                rw [hlast]; exact w'.property.2.1
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte, Nat.add_sub_cancel]
                  have : w'.val ⟨0, by omega⟩ = u := w'.property.1
                  rw [this]; exact G.symm hux
                · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
                    show ¬ (i.val + 1 = 0) by omega]
                  have h := w'.property.2.2.1 ⟨i.val - 1, by omega⟩
                  have h1 : (⟨i.val - 1, by omega⟩ : Fin (k - 1)).castSucc = ⟨i.val - 1, by omega⟩ := rfl
                  have h2 : (⟨i.val - 1, by omega⟩ : Fin (k - 1)).succ = ⟨i.val + 1 - 1, by omega⟩ :=
                    Fin.ext (by simp [Fin.val_succ]; omega)
                  rw [h1, h2] at h; exact h
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [hi0, ↓reduceDIte, show ¬ (0 + 2 = 0) by omega]
                  exact hne
                · simp only [hi0, ↓reduceDIte, show ¬ (i.val + 2 = 0) by omega]
                  have h := w'.property.2.2.2 ⟨i.val - 1, by omega⟩
                  have h2 : (⟨i.val - 1 + 2, by omega⟩ : Fin (k - 1 + 1)) = ⟨i.val + 2 - 1, by omega⟩ :=
                    Fin.ext (by omega)
                  rw [h2] at h; exact h⟩⟩,
            by simp [isBad, w'.property.1]⟩
        left_inv := fun ⟨⟨⟨x, hux⟩, w⟩, hbad⟩ => by
          apply Subtype.ext; apply Sigma.ext rfl
          simp only [heq_eq_eq]
          apply Subtype.ext; funext i
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte]
            have : i = 0 := Fin.ext hi0; rw [this, w.property.1]
          · simp only [hi0, ↓reduceDIte]
            congr 1; exact Fin.ext (by omega)
        right_inv := fun ⟨w', ⟨x, hux, hne⟩⟩ => by
          apply Sigma.ext
          · apply Subtype.ext; funext i; simp
          · simp }
    rw [Fintype.card_congr eBad]
    simp only [B, Fintype.card_sigma, nbCount]
    have hfiber : ∀ w' : NBWalk G (k - 1) u v,
        Fintype.card {x : V // G.Adj u x ∧ x ≠ w'.val ⟨1, by omega⟩} = d - 1 := by
      intro w'
      rw [Fintype.card_subtype]
      have hadj1 : G.Adj u (w'.val ⟨1, by omega⟩) := by
        have h := w'.property.2.2.1 ⟨0, by omega⟩
        simpa [w'.property.1] using h
      have herase : Finset.univ.filter (fun x => G.Adj u x ∧ x ≠ w'.val ⟨1, by omega⟩) =
          (Finset.univ.filter (G.Adj u)).erase (w'.val ⟨1, by omega⟩) := by
        ext x; simp [and_comm]
      rw [herase, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj1⟩), hreg u]
    simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

theorem nbMatrix_eq_aeval_nbPoly {d : ℕ} (hd : 1 ≤ d)
    (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d) :
    ∀ k : ℕ, nbMatrix G k = Polynomial.aeval (adjMatrix G) (nbPoly ((d : ℝ) - 1) k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => ext u v; simp [nbMatrix, nbPoly, nbCount_zero, Matrix.one_apply]
    | 1 => ext u v; simp [nbMatrix, nbPoly, nbCount_one, adjMatrix]
    | 2 =>
      ext u v
      simp only [nbMatrix, nbPoly, of_apply, map_sub, map_pow, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [sq, nbCount_two G hreg u v]
      have : ((d : ℝ) - 1) + 1 = (d : ℝ) := by ring
      rw [this]
    | k + 3 =>
      have hk2 : 2 ≤ k + 2 := by omega
      have hrec := nbCount_succ_succ G hd hreg (k + 2) hk2
      have ih2 := ih (k + 2) (by omega)
      have ih1 := ih (k + 1) (by omega)
      ext u v
      simp only [nbPoly, map_sub, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        Matrix.sub_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
      rw [← ih2, ← ih1]
      have hmul_lhs : (adjMatrix G * nbMatrix G (k + 2)) u v =
          ((∑ x ∈ Finset.univ.filter (G.Adj u), nbCount G (k + 2) x v : ℕ) : ℝ) := by
        simp only [Matrix.mul_apply, adjMatrix, nbMatrix, of_apply, ite_mul, one_mul, zero_mul,
          Nat.cast_sum, Finset.sum_filter]
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]
      have hrec_real : ((∑ x ∈ Finset.univ.filter (G.Adj u), nbCount G (k + 2) x v : ℕ) : ℝ) =
          (nbCount G (k + 3) u v : ℝ) + ((d : ℝ) - 1) * (nbCount G (k + 1) u v : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) (hrec u v)
        simpa [Nat.cast_add, Nat.cast_mul, hcast] using this
      simp only [nbMatrix, of_apply] at hmul_lhs ⊢
      linarith

theorem d_regular_one_step_tail_strip {d : ℕ} (hd : 3 ≤ d)
    (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d)
    (L : ℕ) (hL : 4 ≤ L) :
    (∑ v : V, nbCount G L v v) + (if h : 3 ≤ L - 2 then taillessCount G (L - 2) h else 0) =
      taillessCount G L (by omega) + (d - 1) * (∑ v : V, nbCount G (L - 2) v v) := by
  classical
  let Closed (k : ℕ) := (v : V) × NBWalk G k v v
  have hClosed_card : ∀ k, Fintype.card (Closed k) = ∑ v : V, nbCount G k v v := by
    intro k; simp [Closed, Fintype.card_sigma, nbCount]
  rw [← hClosed_card L, ← hClosed_card (L - 2)]
  let isTailed (p : Closed L) : Prop := p.2.val ⟨1, by omega⟩ = p.2.val ⟨L - 1, by omega⟩
  have hpartL : Fintype.card (Closed L) =
      Fintype.card {p : Closed L // ¬ isTailed p} + Fintype.card {p : Closed L // isTailed p} := by
    have := Fintype.card_subtype_add_card_subtype_compl isTailed; omega
  have htailless_equiv : ∀ (M : ℕ) (hM : 3 ≤ M),
      Fintype.card {p : Closed M // p.2.val ⟨1, by omega⟩ ≠ p.2.val ⟨M - 1, by omega⟩} =
        taillessCount G M hM := by
    intro M hM
    let eT : {p : Closed M // p.2.val ⟨1, by omega⟩ ≠ p.2.val ⟨M - 1, by omega⟩} ≃
        TaillessNBClosedWalk G M hM :=
      { toFun := fun ⟨⟨v, w⟩, hnt⟩ =>
          ⟨fun i => w.val ⟨i.val, by omega⟩, by
            refine ⟨?_, ?_⟩
            · intro i
              by_cases hlast : i.val + 1 < M
              · rw [Nat.mod_eq_of_lt hlast]; exact w.property.2.2.1 i
              · have heq : i.val + 1 = M := by omega
                rw [heq, Nat.mod_self]
                have h := w.property.2.2.1 i
                have hlast' : w.val i.succ = w.val ⟨0, by omega⟩ := by
                  have h1 : i.succ = Fin.last M := Fin.ext (by simp [Fin.val_succ, Fin.val_last, heq])
                  rw [h1, w.property.2.1, w.property.1]
                simpa [hlast'] using h
            · intro i
              by_cases h2 : i.val + 2 < M
              · rw [Nat.mod_eq_of_lt h2]; exact w.property.2.2.2 ⟨i.val, by omega⟩
              · by_cases h1 : i.val + 1 = M - 1
                · have hmod : (i.val + 2) % M = 0 := by
                    have : i.val + 2 = M := by omega
                    rw [this, Nat.mod_self]
                  rw [hmod]
                  have h := w.property.2.2.2 ⟨M - 2, by omega⟩
                  have hi_eq : i.val = M - 2 := by omega
                  have hlast' : w.val ⟨M, by omega⟩ = w.val ⟨0, by omega⟩ := by
                    have hMlast : (⟨M, by omega⟩ : Fin (M + 1)) = Fin.last M :=
                      Fin.ext (by simp [Fin.val_last])
                    rw [hMlast]; exact w.property.2.1.trans w.property.1.symm
                  have h2M : (⟨M - 2 + 2, by omega⟩ : Fin (M + 1)) = ⟨M, by omega⟩ := Fin.ext (by omega)
                  rw [h2M, hlast'] at h
                  have hi_fin : (⟨i.val, by omega⟩ : Fin (M + 1)) = ⟨M - 2, by omega⟩ := Fin.ext hi_eq
                  rw [hi_fin]; exact h
                · have hi_eq : i.val = M - 1 := by omega
                  have hmod : (i.val + 2) % M = 1 := by
                    have : i.val + 2 = M + 1 := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  rw [hmod]
                  exact Ne.symm (by simpa [hi_eq] using hnt)⟩
        invFun := fun w =>
          ⟨⟨w.val ⟨0, by omega⟩,
            ⟨fun i => if hi : i.val < M then w.val ⟨i.val, hi⟩ else w.val ⟨0, by omega⟩, by
              refine ⟨by simp, by simp, ?_, ?_⟩
              · intro i
                by_cases hlast : i.val + 1 < M
                · simp only [Fin.val_castSucc, Fin.val_succ, i.isLt, hlast, ↓reduceDIte]
                  have h := w.property.1 i; rwa [Nat.mod_eq_of_lt hlast] at h
                · have heq : i.val + 1 = M := by omega
                  simp only [Fin.val_castSucc, Fin.val_succ, i.isLt,
                    show ¬ (i.val + 1 < M) by omega, ↓reduceDIte]
                  have h := w.property.1 i; rwa [heq, Nat.mod_self] at h
              · intro i
                by_cases h2 : i.val + 2 < M
                · simp only [show i.val < M by omega, h2, ↓reduceDIte]
                  have h := w.property.2 ⟨i.val, by omega⟩; rwa [Nat.mod_eq_of_lt h2] at h
                · have heq : i.val + 2 = M := by omega
                  simp only [show i.val < M by omega,
                    show ¬ (i.val + 2 < M) by omega, ↓reduceDIte]
                  have h := w.property.2 ⟨i.val, by omega⟩; rwa [heq, Nat.mod_self] at h⟩⟩,
            by
              simp only [show (1 : ℕ) < M by omega, show M - 1 < M by omega, ↓reduceDIte]
              have h := w.property.2 ⟨M - 1, by omega⟩
              have hmod : (M - 1 + 2) % M = 1 := by
                have : M - 1 + 2 = M + 1 := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hmod] at h; exact Ne.symm h⟩
        left_inv := fun ⟨⟨v, w⟩, hnt⟩ => by
          apply Subtype.ext; apply Sigma.ext w.property.1
          simp only [heq_eq_eq]
          apply Subtype.ext; funext i
          by_cases hi : i.val < M
          · simp [hi]
          · have heq : i = Fin.last M := Fin.ext (by simp [Fin.val_last]; omega)
            simp [hi, heq, w.property.1, w.property.2.1]
        right_inv := fun w => by
          apply Subtype.ext; funext i; simp [i.isLt] }
    exact Fintype.card_congr eT
  have htailless_eq : Fintype.card {p : Closed L // ¬ isTailed p} = taillessCount G L (by omega) :=
    htailless_equiv L (by omega)
  let TailedFiber (p' : Closed (L - 2)) :=
    {v : V // G.Adj p'.1 v ∧ v ≠ p'.2.val ⟨1, by omega⟩ ∧ v ≠ p'.2.val ⟨L - 3, by omega⟩}
  have htailed_eq : Fintype.card {p : Closed L // isTailed p} =
      ∑ p' : Closed (L - 2), Fintype.card (TailedFiber p') := by
    let eStrip : {p : Closed L // isTailed p} ≃ (p' : Closed (L - 2)) × TailedFiber p' :=
      { toFun := fun ⟨⟨v, w⟩, ht⟩ =>
          let u := w.val ⟨1, by omega⟩
          ⟨⟨u, ⟨fun i => w.val ⟨i.val + 1, by omega⟩, by
              refine ⟨rfl, ?_, ?_, ?_⟩
              · have h1 : (⟨(Fin.last (L - 2)).val + 1, by omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ :=
                  Fin.ext (by simp [Fin.val_last]; omega)
                rw [h1]; exact ht.symm
              · intro i
                have h := w.property.2.2.1 ⟨i.val + 1, by omega⟩
                have h1 : (⟨i.val + 1, by omega⟩ : Fin L).castSucc = ⟨i.castSucc.val + 1, by omega⟩ :=
                  Fin.ext (by simp [Fin.val_castSucc])
                have h2 : (⟨i.val + 1, by omega⟩ : Fin L).succ = ⟨i.succ.val + 1, by omega⟩ :=
                  Fin.ext (by simp [Fin.val_succ])
                rw [h1, h2] at h; exact h
              · intro i
                have h := w.property.2.2.2 ⟨i.val + 1, by omega⟩
                have h2 : (⟨i.val + 1 + 2, by omega⟩ : Fin (L + 1)) = ⟨i.val + 2 + 1, by omega⟩ :=
                  Fin.ext (by omega)
                rw [h2] at h; exact h⟩⟩,
            ⟨v,
              by
                have h := w.property.2.2.1 ⟨0, by omega⟩
                rw [show (⟨0, by omega⟩ : Fin L).castSucc = 0 from rfl, w.property.1] at h
                exact G.symm h,
              by
                have h := w.property.2.2.2 ⟨0, by omega⟩
                rw [show (⟨0, by omega⟩ : Fin (L + 1)) = 0 from rfl, w.property.1] at h
                exact h,
              by
                have h := w.property.2.2.2 ⟨L - 2, by omega⟩
                have hlast : (⟨L - 2 + 2, by omega⟩ : Fin (L + 1)) = Fin.last L :=
                  Fin.ext (by simp [Fin.val_last]; omega)
                have hprev : (⟨L - 2, by omega⟩ : Fin (L + 1)) = ⟨L - 3 + 1, by omega⟩ :=
                  Fin.ext (by omega)
                rw [hlast, w.property.2.1, hprev] at h
                exact Ne.symm h⟩⟩
        invFun := fun ⟨⟨u, w'⟩, ⟨v, huv, hne1, hne2⟩⟩ =>
          ⟨⟨v, ⟨fun i => if hi0 : i.val = 0 then v else if hiL : i.val = L then v
                  else w'.val ⟨i.val - 1, by omega⟩, by
              refine ⟨by simp, by simp [show L ≠ 0 by omega], ?_, ?_⟩
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
                    show ¬ (0 + 1 = 0) by omega, show ¬ (0 + 1 = L) by omega]
                  have : w'.val ⟨0, by omega⟩ = u := w'.property.1
                  rw [this]; exact G.symm huv
                · by_cases hiL : i.val + 1 = L
                  · simp only [Fin.val_castSucc, Fin.val_succ, hi0, hiL, ↓reduceDIte,
                      show ¬ (i.val = L) by omega, show ¬ (L = 0) by omega]
                    have hlast : (⟨i.val - 1, by omega⟩ : Fin (L - 2 + 1)) = Fin.last (L - 2) :=
                      Fin.ext (by simp [Fin.val_last]; omega)
                    rw [hlast, w'.property.2.1]; exact huv
                  · simp only [Fin.val_castSucc, Fin.val_succ, hi0, hiL, ↓reduceDIte,
                      show ¬ (i.val = L) by omega, show ¬ (i.val + 1 = 0) by omega]
                    have h := w'.property.2.2.1 ⟨i.val - 1, by omega⟩
                    have h1 : (⟨i.val - 1, by omega⟩ : Fin (L - 2)).castSucc = ⟨i.val - 1, by omega⟩ := rfl
                    have h2 : (⟨i.val - 1, by omega⟩ : Fin (L - 2)).succ = ⟨i.val + 1 - 1, by omega⟩ :=
                      Fin.ext (by simp [Fin.val_succ]; omega)
                    rw [h1, h2] at h; exact h
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [hi0, ↓reduceDIte, show ¬ (0 + 2 = 0) by omega, show ¬ (0 + 2 = L) by omega]
                  exact hne1
                · by_cases hiL : i.val + 2 = L
                  · simp only [hi0, hiL, ↓reduceDIte, show ¬ (i.val = L) by omega, show ¬ (L = 0) by omega]
                    have h1 : (⟨i.val - 1, by omega⟩ : Fin (L - 2 + 1)) = ⟨L - 3, by omega⟩ :=
                      Fin.ext (by omega)
                    rw [h1]; exact Ne.symm hne2
                  · simp only [hi0, hiL, ↓reduceDIte, show ¬ (i.val = L) by omega, show ¬ (i.val + 2 = 0) by omega]
                    have h := w'.property.2.2.2 ⟨i.val - 1, by omega⟩
                    have h2 : (⟨i.val - 1 + 2, by omega⟩ : Fin (L - 2 + 1)) = ⟨i.val + 2 - 1, by omega⟩ :=
                      Fin.ext (by omega)
                    rw [h2] at h; exact h⟩⟩,
            by
              simp only [isTailed, show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = L) by omega,
                show ¬ (L - 1 = 0) by omega, show ¬ (L - 1 = L) by omega, ↓reduceDIte]
              have h0 : w'.val ⟨0, by omega⟩ = u := w'.property.1
              have hlast : (⟨L - 1 - 1, by omega⟩ : Fin (L - 2 + 1)) = Fin.last (L - 2) :=
                Fin.ext (by simp [Fin.val_last]; omega)
              rw [hlast, w'.property.2.1]; exact h0⟩
        left_inv := fun ⟨⟨v, w⟩, ht⟩ => by
          apply Subtype.ext; apply Sigma.ext rfl
          simp only [heq_eq_eq]
          apply Subtype.ext; funext i
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte]
            have : i = 0 := Fin.ext hi0; rw [this, w.property.1]
          · by_cases hiL : i.val = L
            · simp only [hi0, hiL, ↓reduceDIte]
              have : i = Fin.last L := Fin.ext (by simp [Fin.val_last, hiL]); rw [this, w.property.2.1]
            · simp only [hi0, hiL, ↓reduceDIte]
              congr 1; exact Fin.ext (by omega)
        right_inv := fun ⟨⟨u, w'⟩, ⟨v, huv, hne1, hne2⟩⟩ => by
          apply Sigma.ext
          · apply Sigma.ext
            · simp [show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = L) by omega, w'.property.1]
            · simp only [heq_eq_eq]
              apply Subtype.ext; funext i
              simp [show ¬ (i.val + 1 = 0) by omega, show ¬ (i.val + 1 = L) by omega]
          · simp }
    rw [Fintype.card_congr eStrip, Fintype.card_sigma]
  have hfiber_card : ∀ p' : Closed (L - 2),
      Fintype.card (TailedFiber p') + (if p'.2.val ⟨1, by omega⟩ ≠ p'.2.val ⟨L - 3, by omega⟩ then 1 else 0) =
        d - 1 := by
    intro ⟨u, w'⟩
    rw [Fintype.card_subtype]
    have ha1 : G.Adj u (w'.val ⟨1, by omega⟩) := by
      have h := w'.property.2.2.1 ⟨0, by omega⟩; simpa [w'.property.1] using h
    have ha2 : G.Adj u (w'.val ⟨L - 3, by omega⟩) := by
      have h := w'.property.2.2.1 ⟨L - 3, by omega⟩
      have hlast : (⟨L - 3, by omega⟩ : Fin (L - 2)).succ = Fin.last (L - 2) :=
        Fin.ext (by simp [Fin.val_succ, Fin.val_last]; omega)
      rw [hlast, w'.property.2.1] at h; exact G.symm h
    by_cases hne : w'.val ⟨1, by omega⟩ ≠ w'.val ⟨L - 3, by omega⟩
    · simp only [if_pos hne]
      have hset : Finset.univ.filter (fun v => G.Adj u v ∧ v ≠ w'.val ⟨1, by omega⟩ ∧ v ≠ w'.val ⟨L - 3, by omega⟩) =
          ((Finset.univ.filter (G.Adj u)).erase (w'.val ⟨1, by omega⟩)).erase (w'.val ⟨L - 3, by omega⟩) := by
        ext v; simp [and_assoc, and_comm, and_left_comm]
      rw [hset, Finset.card_erase_of_mem, Finset.card_erase_of_mem, hreg u]
      · omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩
      · exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩⟩
    · push_neg at hne
      simp only [if_neg (not_not.mpr hne), add_zero]
      have hset : Finset.univ.filter (fun v => G.Adj u v ∧ v ≠ w'.val ⟨1, by omega⟩ ∧ v ≠ w'.val ⟨L - 3, by omega⟩) =
          (Finset.univ.filter (G.Adj u)).erase (w'.val ⟨1, by omega⟩) := by
        ext v; simp [hne, and_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩), hreg u]
  have hsum_fiber :
      (∑ p' : Closed (L - 2), Fintype.card (TailedFiber p')) +
        (if h : 3 ≤ L - 2 then taillessCount G (L - 2) h else 0) =
      (d - 1) * Fintype.card (Closed (L - 2)) := by
    have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun p' _ => hfiber_card p')
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at hsum
    have hsecond : ∑ p' : Closed (L - 2),
        (if p'.2.val ⟨1, by omega⟩ ≠ p'.2.val ⟨L - 3, by omega⟩ then 1 else 0) =
        if h : 3 ≤ L - 2 then taillessCount G (L - 2) h else 0 := by
      by_cases h3 : 3 ≤ L - 2
      · simp only [dif_pos h3]
        have hsum_card : ∑ p' : Closed (L - 2),
            (if p'.2.val ⟨1, by omega⟩ ≠ p'.2.val ⟨L - 3, by omega⟩ then 1 else 0) =
            Fintype.card {p' : Closed (L - 2) // p'.2.val ⟨1, by omega⟩ ≠ p'.2.val ⟨(L - 2) - 1, by omega⟩} := by
          rw [Fintype.card_subtype, Finset.sum_boole]
          congr 1; ext p'; simp [show L - 3 = (L - 2) - 1 by omega]
        rw [hsum_card]
        exact htailless_equiv (L - 2) h3
      · simp only [dif_neg h3]
        have h13 : L - 3 = 1 := by omega
        apply Finset.sum_eq_zero; intro p' _; simp [h13]
    rw [← hsecond]
    exact hsum
  omega

theorem d_regular_tailless_trace_eq_lucas_poly {d : ℕ} (hd : 3 ≤ d)
    (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d) :
    ∀ m : ℕ, (hm : 2 ≤ m) →
      (taillessCount G (2 * m) (by omega) : ℝ) =
        (Polynomial.aeval (adjMatrix G) (lucasPoly ((d : ℝ) - 1) (2 * m))).trace +
          ((d : ℝ) - 2) * (Fintype.card V : ℝ) := by
  have htrace_sum : ∀ m : ℕ, (hm : 2 ≤ m) →
      (taillessCount G (2 * m) (by omega) : ℝ) =
        (nbMatrix G (2 * m)).trace -
          ((d : ℝ) - 2) * ∑ j ∈ Finset.Icc 1 (m - 1), (nbMatrix G (2 * j)).trace := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      have hstrip := d_regular_one_step_tail_strip G hd hreg (2 * (m + 1)) (by omega)
      have htr : ∀ k, ((∑ v : V, nbCount G k v v : ℕ) : ℝ) = (nbMatrix G k).trace := by
        intro k; simp [Matrix.trace, Matrix.diag, nbMatrix]
      have h2m_sub : 2 * (m + 1) - 2 = 2 * m := by omega
      have hstrip_real := congrArg (Nat.cast (R := ℝ)) hstrip
      simp only [Nat.cast_add, Nat.cast_mul, htr, h2m_sub] at hstrip_real
      have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hd1] at hstrip_real
      by_cases hm1 : m = 1
      · subst hm1
        have htr2 : (nbMatrix G 2).trace = 0 := by
          simp only [Matrix.trace, Matrix.diag, nbMatrix, of_apply]
          apply Finset.sum_eq_zero; intro v _
          have h0 : nbCount G 2 v v = 0 := by
            rw [nbCount, Fintype.card_eq_zero_iff]
            exact ⟨fun w => w.property.2.2.2 ⟨0, by omega⟩ (w.property.1.trans w.property.2.1.symm)⟩
          simp [h0]
        simp only [show ¬ (3 ≤ 2 * 1) by omega, ↓reduceDIte, Nat.cast_zero, add_zero, htr2,
          mul_zero, Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton] at hstrip_real ⊢
        linarith
      · have hm2 : 2 ≤ m := by omega
        have hih := ih hm2
        simp only [show 3 ≤ 2 * m by omega, ↓reduceDIte] at hstrip_real
        have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsum : ∑ j ∈ Finset.Icc 1 m, (nbMatrix G (2 * j)).trace =
            (nbMatrix G (2 * m)).trace + ∑ j ∈ Finset.Icc 1 (m - 1), (nbMatrix G (2 * j)).trace := by
          rw [hIcc, Finset.sum_insert (by simp)]
        simp only [Nat.add_sub_cancel]
        rw [hsum]
        linarith
  intro m hm
  rw [htrace_sum m hm]
  have hpoly := lucasPoly_add_eq_nbPoly_sub_sum ((d : ℝ) - 1) m (by omega)
  have haeval := congrArg (fun P => (Polynomial.aeval (adjMatrix G) P).trace) hpoly
  simp only [map_add, map_sub, map_mul, map_sum, aeval_C, Algebra.algebraMap_eq_smul_one,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_sum,
    smul_eq_mul] at haeval
  have hnb : ∀ k, (nbMatrix G k).trace = (Polynomial.aeval (adjMatrix G) (nbPoly ((d : ℝ) - 1) k)).trace := by
    intro k; rw [nbMatrix_eq_aeval_nbPoly G (by omega) hreg k]
  simp only [hnb]
  have hq : ((d : ℝ) - 1) - 1 = (d : ℝ) - 2 := by ring
  rw [hq] at haeval
  linarith

end DRegularAlgebra

end E64Wave10Agent5
