import Wave10Agent5Part1

/-!
# Wave 10 Agent 5 (Part 2) — Adjacency Matrix, NB/Lucas Polynomials & Exact d-Regular Algebra
-/

open scoped BigOperators Matrix
open Matrix Polynomial

namespace E64Wave10Agent5

/-! ## Section 2: Exact `d`-Regular NB Matrix Recurrence & 1-Step Tail-Stripping Identity -/

/-- Non-backtracking walk polynomials `p_k(x)` for `q = d - 1`:
`p_0 = 1`, `p_1 = X`, `p_2 = X^2 - (q + 1)`, `p_{k+3} = X p_{k+2} - q p_{k+1}`. -/
noncomputable def nbPoly (q : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => X
  | 2 => X ^ 2 - C (q + 1)
  | k + 3 => X * nbPoly q (k + 2) - C q * nbPoly q (k + 1)

/-- Lucas / Hashimoto trace polynomials `t_k(x)` for `q = d - 1`:
`t_0 = 2`, `t_1 = X`, `t_{k+2} = X t_{k+1} - q t_k`. -/
noncomputable def lucasPoly (q : ℝ) : ℕ → Polynomial ℝ
  | 0 => C 2
  | 1 => X
  | k + 2 => X * lucasPoly q (k + 1) - C q * lucasPoly q k

/-- Pure algebraic telescoping identity linking `lucasPoly` and `nbPoly` at even indices `2*m`:
`t_{2m}(x) + (q - 1) = p_{2m}(x) - (q - 1) * ∑_{j=1}^{m-1} p_{2j}(x)`. -/
theorem lucasPoly_add_eq_nbPoly_sub_sum (q : ℝ) : ∀ m : ℕ, 1 ≤ m →
    lucasPoly q (2 * m) + C (q - 1) =
      nbPoly q (2 * m) - C (q - 1) * ∑ j ∈ Finset.Icc 1 (m - 1), nbPoly q (2 * j) := by
  have hdiff : ∀ k : ℕ, 1 ≤ k → lucasPoly q (k + 2) - lucasPoly q k =
      nbPoly q (k + 2) - C q * nbPoly q k := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => omega
      | 1 =>
        simp only [lucasPoly, nbPoly, map_add, map_one, map_ofNat]
        ring
      | 2 =>
        simp only [lucasPoly, nbPoly, map_add, map_one, map_ofNat]
        ring
      | k + 3 =>
        have h1 := ih (k + 2) (by omega) (by omega)
        have h0 := ih (k + 1) (by omega) (by omega)
        have hl3 : lucasPoly q (k + 5) = X * lucasPoly q (k + 4) - C q * lucasPoly q (k + 3) := rfl
        have hl2 : lucasPoly q (k + 3) = X * lucasPoly q (k + 2) - C q * lucasPoly q (k + 1) := rfl
        have hp3 : nbPoly q (k + 5) = X * nbPoly q (k + 4) - C q * nbPoly q (k + 3) := rfl
        have hp2 : nbPoly q (k + 3) = X * nbPoly q (k + 2) - C q * nbPoly q (k + 1) := rfl
        linear_combination X * h1 - C q * h0 + hl3 - hl2 - hp3 + C q * hp2
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      have hIcc0 : Finset.Icc 1 (0 + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [hIcc0, Finset.sum_empty, mul_zero, sub_zero, lucasPoly, nbPoly,
        map_sub, map_add, map_one, map_ofNat]
      ring
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      have hstep := hdiff (2 * m) (by omega)
      have hIcc : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by simp; omega
      have hsum : ∑ j ∈ Finset.Icc 1 m, nbPoly q (2 * j) =
          nbPoly q (2 * m) + ∑ j ∈ Finset.Icc 1 (m - 1), nbPoly q (2 * j) := by
        rw [hIcc, Finset.sum_insert hnotmem]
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

omit [Fintype V] [DecidableEq V] in
lemma adjMatrix_isHermitian : (adjMatrix G).IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, adjMatrix, of_apply, star_trivial]
  by_cases h : G.Adj v u
  · simp [h, h.symm]
  · have h' : ¬ G.Adj u v := fun h1 => h h1.symm
    simp [h, h']

lemma nbCount_zero (u v : V) : nbCount G 0 u v = if u = v then 1 else 0 := by
  classical
  by_cases huv : u = v
  · subst huv
    simp only [ite_true, nbCount]
    refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ => u, rfl, rfl, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
    intro w
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi]; exact w.property.1
  · simp only [huv, ↓reduceIte, nbCount]
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun w => huv (w.property.1.symm.trans w.property.2.1)⟩

lemma nbCount_one (u v : V) : nbCount G 1 u v = if G.Adj u v then 1 else 0 := by
  classical
  by_cases hadj : G.Adj u v
  · simp only [hadj, ↓reduceIte, nbCount]
    refine Fintype.card_eq_one_iff.mpr
      ⟨⟨fun i => if i.val = 0 then u else v, rfl, rfl,
        fun i => by fin_cases i; simpa using hadj, fun i => i.elim0⟩, ?_⟩
    intro w
    apply Subtype.ext
    funext i
    fin_cases i
    · exact w.property.1
    · exact w.property.2.1
  · simp only [hadj, ↓reduceIte, nbCount]
    rw [Fintype.card_eq_zero_iff]
    refine ⟨fun w => hadj ?_⟩
    have h := w.property.2.2.1 ⟨0, by omega⟩
    rw [show (⟨0, by omega⟩ : Fin 1).castSucc = 0 from rfl,
        show (⟨0, by omega⟩ : Fin 1).succ = Fin.last 1 from rfl,
        w.property.1, w.property.2.1] at h
    exact h

/-- **THEOREM 3A (`nbCount_two`)**: In any `d`-regular graph,
`nbCount G 2 u v = (A^2)_{u,v} - (if u = v then d else 0)`. -/
lemma nbCount_two {d : ℕ} (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d) (u v : V) :
    (nbCount G 2 u v : ℝ) = (adjMatrix G * adjMatrix G) u v - (if u = v then (d : ℝ) else 0) := by
  classical
  have hmul : (adjMatrix G * adjMatrix G) u v =
      ((Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj x v)).card : ℝ) := by
    simp only [Matrix.mul_apply, adjMatrix, of_apply]
    have hterm : ∀ x : V, (if G.Adj u x then (1 : ℝ) else 0) * (if G.Adj x v then 1 else 0) =
        if G.Adj u x ∧ G.Adj x v then 1 else 0 := by
      intro x; by_cases h1 : G.Adj u x <;> by_cases h2 : G.Adj x v <;> simp [h1, h2]
    simp_rw [hterm, Finset.sum_boole]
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
  · simp only [huv, ↓reduceIte, sub_zero]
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

/-- **THEOREM 3B (`nbCount_succ_succ`)**: Exact NB walk recurrence for `k ≥ 2` in any `d`-regular graph. -/
lemma nbCount_succ_succ {d : ℕ} (hd : 1 ≤ d)
    (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d)
    (k : ℕ) (hk : 2 ≤ k) (u v : V) :
    ∑ x ∈ Finset.univ.filter (G.Adj u), nbCount G k x v =
      nbCount G (k + 1) u v + (d - 1) * nbCount G (k - 1) u v := by
  classical
  let S := (x : {x : V // G.Adj u x}) × NBWalk G k x.val v
  have hS_card : Fintype.card S = ∑ x ∈ Finset.univ.filter (G.Adj u), nbCount G k x v := by
    simp only [S, Fintype.card_sigma, nbCount]
    rw [← Finset.sum_attach (Finset.univ.filter (G.Adj u))]
    exact Fintype.sum_equiv
      { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  rw [← hS_card]
  let isBad (p : S) : Prop := p.2.val ⟨1, by omega⟩ = u
  have hpart : Fintype.card S =
      Fintype.card {p : S // ¬ isBad p} + Fintype.card {p : S // isBad p} := by
    let ePart : S ≃ {p : S // ¬ isBad p} ⊕ {p : S // isBad p} :=
      { toFun := fun p => if h : isBad p then Sum.inr ⟨p, h⟩ else Sum.inl ⟨p, h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun p => by by_cases h : isBad p <;> simp [h]
        right_inv := fun s => by rcases s with ⟨p, h⟩ | ⟨p, h⟩ <;> simp [h] }
    rw [Fintype.card_congr ePart, Fintype.card_sum]
  rw [hpart]
  congr 1
  · let eGood : {p : S // ¬ isBad p} ≃ NBWalk G (k + 1) u v :=
      { toFun := fun ⟨⟨⟨x, hux⟩, w⟩, hnb⟩ =>
          ⟨fun i => if hi : i.val = 0 then u else w.val ⟨i.val - 1, by omega⟩, by
            refine ⟨by simp, ?_, ?_, ?_⟩
            · simp only [Fin.val_last, show ¬ (k + 1 = 0) by omega, ↓reduceDIte, Nat.add_sub_cancel]
              exact w.property.2.1
            · intro i
              by_cases hi0 : i.val = 0
              · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte, Nat.add_sub_cancel]
                have : w.val ⟨0, by omega⟩ = x := w.property.1
                rw [this]; exact hux
              · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
                  show ¬ (i.val + 1 = 0) by omega]
                have hstep := w.property.2.2.1 ⟨i.val - 1, by omega⟩
                have hcs : (⟨i.val - 1, by omega⟩ : Fin (k + 1)) = (⟨i.val - 1, by omega⟩ : Fin k).castSucc := rfl
                have hsc : (⟨i.val + 1 - 1, by omega⟩ : Fin (k + 1)) = (⟨i.val - 1, by omega⟩ : Fin k).succ :=
                  Fin.ext (by dsimp; omega)
                rw [hcs, hsc]; exact hstep
            · intro i
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte, show ¬ (0 + 2 = 0) by omega]
                exact Ne.symm hnb
              · simp only [hi0, ↓reduceDIte, show ¬ (i.val + 2 = 0) by omega]
                have hstep := w.property.2.2.2 ⟨i.val - 1, by omega⟩
                have h1 : (⟨i.val - 1, by omega⟩ : Fin (k + 1)) = ⟨(⟨i.val - 1, by omega⟩ : Fin (k - 1)).val, by omega⟩ := rfl
                have h2 : (⟨i.val + 2 - 1, by omega⟩ : Fin (k + 1)) = ⟨(i.val - 1) + 2, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [h1, h2]; exact hstep⟩
        invFun := fun w =>
          ⟨⟨⟨w.val ⟨1, by omega⟩, by
              have h := w.property.2.2.1 ⟨0, by omega⟩
              simpa [w.property.1] using h⟩,
            ⟨fun i => w.val ⟨i.val + 1, by omega⟩,
              rfl,
              by convert w.property.2.1 using 1; exact congrArg w.val (Fin.ext (by simp)),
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
            refine (Subtype.heq_iff_coe_eq (fun _ => by simp)).mpr ?_
            funext i; simp
        right_inv := fun w => by
          apply Subtype.ext; funext i
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte]
            have : i = 0 := Fin.ext hi0; rw [this, w.property.1]
          · simp only [hi0, ↓reduceDIte]
            exact congrArg w.val (Fin.ext (by dsimp; omega)) }
    exact Fintype.card_congr eGood
  · let B := (w' : NBWalk G (k - 1) u v) × {x : V // G.Adj u x ∧ x ≠ w'.val ⟨1, by omega⟩}
    let eBad : {p : S // isBad p} ≃ B :=
      { toFun := fun ⟨⟨⟨x, hux⟩, w⟩, hbad⟩ =>
          ⟨⟨fun i => w.val ⟨i.val + 1, by omega⟩, by
              refine ⟨hbad, by convert w.property.2.1 using 1; exact congrArg w.val (Fin.ext (by simp; omega)), ?_, ?_⟩
              · intro i
                exact w.property.2.2.1 ⟨i.val + 1, by omega⟩
              · intro i
                exact w.property.2.2.2 ⟨i.val + 1, by omega⟩⟩,
            ⟨x, hux, by
              have h := w.property.2.2.2 ⟨0, by omega⟩
              rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, w.property.1] at h
              exact h⟩⟩
        invFun := fun ⟨w', ⟨x, hux, hne⟩⟩ =>
          ⟨⟨⟨x, hux⟩,
            ⟨fun i => if hi : i.val = 0 then x else w'.val ⟨i.val - 1, by omega⟩, by
              refine ⟨by simp, ?_, ?_, ?_⟩
              · simp only [Fin.val_last, show ¬ (k = 0) by omega, ↓reduceDIte]
                have hlast : (⟨k - 1, by omega⟩ : Fin (k - 1 + 1)) = Fin.last (k - 1) := rfl
                rw [hlast]; exact w'.property.2.1
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte, Nat.add_sub_cancel]
                  have : w'.val ⟨0, by omega⟩ = u := w'.property.1
                  rw [this]; exact hux.symm
                · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
                    show ¬ (i.val + 1 = 0) by omega]
                  have h := w'.property.2.2.1 ⟨i.val - 1, by omega⟩
                  have hcs : (⟨i.val - 1, by omega⟩ : Fin (k - 1 + 1)) = (⟨i.val - 1, by omega⟩ : Fin (k - 1)).castSucc := rfl
                  have hsc : (⟨i.val + 1 - 1, by omega⟩ : Fin (k - 1 + 1)) = (⟨i.val - 1, by omega⟩ : Fin (k - 1)).succ :=
                    Fin.ext (by dsimp; omega)
                  rw [hcs, hsc]; exact h
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [hi0, ↓reduceDIte, show ¬ (0 + 2 = 0) by omega]
                  exact hne
                · simp only [hi0, ↓reduceDIte, show ¬ (i.val + 2 = 0) by omega]
                  have h := w'.property.2.2.2 ⟨i.val - 1, by omega⟩
                  have h1 : (⟨i.val - 1, by omega⟩ : Fin (k - 1 + 1)) = ⟨(⟨i.val - 1, by omega⟩ : Fin (k - 1 - 1)).val, by omega⟩ := rfl
                  have h2 : (⟨i.val + 2 - 1, by omega⟩ : Fin (k - 1 + 1)) = ⟨(i.val - 1) + 2, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [h1, h2]; exact h⟩⟩,
            by simp [isBad, w'.property.1]⟩
        left_inv := fun ⟨⟨⟨x, hux⟩, w⟩, hbad⟩ => by
          apply Subtype.ext; dsimp only; refine Sigma.ext rfl ?_
          simp only [heq_eq_eq]
          apply Subtype.ext; funext i
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte]
            have : i = 0 := Fin.ext hi0; rw [this, w.property.1]
          · simp only [hi0, ↓reduceDIte]
            exact congrArg w.val (Fin.ext (by dsimp; omega))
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

/-- **THEOREM 4 (`nbMatrix_eq_aeval_nbPoly`)**: In any `d`-regular graph (`d ≥ 1`),
`nbMatrix G k = Polynomial.aeval (adjMatrix G) (nbPoly (d - 1) k)` for ALL `k : ℕ`. -/
theorem nbMatrix_eq_aeval_nbPoly {d : ℕ} (hd : 1 ≤ d)
    (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d) :
    ∀ k : ℕ, nbMatrix G k = Polynomial.aeval (adjMatrix G) (nbPoly ((d : ℝ) - 1) k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      ext u v
      simp [nbMatrix, nbPoly, nbCount_zero, Matrix.one_apply]
    | 1 =>
      ext u v
      simp [nbMatrix, nbPoly, nbCount_one, adjMatrix]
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
      have hC : Polynomial.aeval (adjMatrix G) (C ((d : ℝ) - 1)) =
          ((d : ℝ) - 1) • (1 : Matrix V V ℝ) := by
        rw [aeval_C, Algebra.algebraMap_eq_smul_one]
      have haeval_step : Polynomial.aeval (adjMatrix G) (nbPoly ((d : ℝ) - 1) (k + 3)) =
          adjMatrix G * nbMatrix G (k + 2) - ((d : ℝ) - 1) • nbMatrix G (k + 1) := by
        change Polynomial.aeval (adjMatrix G) (X * nbPoly ((d : ℝ) - 1) (k + 2) -
            C ((d : ℝ) - 1) * nbPoly ((d : ℝ) - 1) (k + 1)) = _
        rw [map_sub, map_mul, map_mul, aeval_X, hC, ← ih2, ← ih1, Matrix.smul_mul, Matrix.one_mul]
      rw [haeval_step]
      ext u v
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have hmul_lhs : (adjMatrix G * nbMatrix G (k + 2)) u v =
          ((∑ x ∈ Finset.univ.filter (G.Adj u), nbCount G (k + 2) x v : ℕ) : ℝ) := by
        simp only [Matrix.mul_apply, adjMatrix, nbMatrix, of_apply, ite_mul, one_mul, zero_mul,
          Nat.cast_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd, Nat.cast_one]
      have hrec_real : ((∑ x ∈ Finset.univ.filter (G.Adj u), nbCount G (k + 2) x v : ℕ) : ℝ) =
          (nbCount G (k + 3) u v : ℝ) + ((d : ℝ) - 1) * (nbCount G (k + 1) u v : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) (hrec u v)
        simpa [Nat.cast_add, Nat.cast_mul, hcast] using this
      simp only [nbMatrix, of_apply] at hmul_lhs ⊢
      linarith

/-- **THEOREM 6 (`d_regular_one_step_tail_strip`)**: Exact 1-step tail-stripping bijection in any
`d`-regular graph (`d ≥ 3`) for any `L ≥ 4`:
`W_L + T_{L-2} = T_L + (d - 1) * W_{L-2}`. -/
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
    let ePart : Closed L ≃ {p : Closed L // ¬ isTailed p} ⊕ {p : Closed L // isTailed p} :=
      { toFun := fun p => if h : isTailed p then Sum.inr ⟨p, h⟩ else Sum.inl ⟨p, h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun p => by by_cases h : isTailed p <;> simp [h]
        right_inv := fun s => by rcases s with ⟨p, h⟩ | ⟨p, h⟩ <;> simp [h] }
    rw [Fintype.card_congr ePart, Fintype.card_sum]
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
              dsimp only
              by_cases hlast : i.val + 1 < M
              · have hidx : (⟨(i.val + 1) % M, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ : Fin (M + 1)) = i.succ :=
                  Fin.ext (by simp [Nat.mod_eq_of_lt hlast])
                rw [hidx]; exact w.property.2.2.1 i
              · have heq : i.val + 1 = M := by omega
                have hidx : (⟨(i.val + 1) % M, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ : Fin (M + 1)) = ⟨0, by omega⟩ :=
                  Fin.ext (by simp [heq])
                rw [hidx]
                have h := w.property.2.2.1 i
                have hlast' : w.val i.succ = w.val ⟨0, by omega⟩ := by
                  have h1 : i.succ = Fin.last M := Fin.ext (by simp only [Fin.val_succ, Fin.val_last, heq])
                  have h0 : (⟨0, by omega⟩ : Fin (M + 1)) = 0 := rfl
                  rw [h1, h0, w.property.2.1, w.property.1]
                rw [hlast'] at h
                exact h
            · intro i
              dsimp only
              by_cases h2 : i.val + 2 < M
              · have hidx : (⟨(i.val + 2) % M, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ : Fin (M + 1)) = ⟨i.val + 2, by omega⟩ :=
                  Fin.ext (by simp [Nat.mod_eq_of_lt h2])
                rw [hidx]; exact w.property.2.2.2 ⟨i.val, by omega⟩
              · by_cases h1 : i.val + 1 = M - 1
                · have hmod : (i.val + 2) % M = 0 := by
                    have : i.val + 2 = M := by omega
                    rw [this, Nat.mod_self]
                  have hidx : (⟨(i.val + 2) % M, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ : Fin (M + 1)) = ⟨0, by omega⟩ := Fin.ext hmod
                  rw [hidx]
                  have h := w.property.2.2.2 ⟨M - 2, by omega⟩
                  have h1' : (⟨i.val, by omega⟩ : Fin (M + 1)) = ⟨(⟨M - 2, by omega⟩ : Fin (M - 1)).val, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  have h2' : (⟨(⟨M - 2, by omega⟩ : Fin (M - 1)).val + 2, by omega⟩ : Fin (M + 1)) = Fin.last M :=
                    Fin.ext (by dsimp; omega)
                  have h0' : (⟨0, by omega⟩ : Fin (M + 1)) = 0 := rfl
                  rw [h2', w.property.2.1] at h
                  have h' : w.val ⟨(⟨M - 2, by omega⟩ : Fin (M - 1)).val, by omega⟩ ≠ w.val 0 := by
                    rw [w.property.1]; exact h
                  rw [h1', h0']; exact h'
                · have hi_eq : i.val = M - 1 := by omega
                  have hmod : (i.val + 2) % M = 1 := by
                    have : i.val + 2 = M + 1 := by omega
                    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
                  have hidx : (⟨(i.val + 2) % M, Nat.lt_succ_of_lt (Nat.mod_lt _ (by omega))⟩ : Fin (M + 1)) = ⟨1, by omega⟩ := Fin.ext hmod
                  rw [hidx]
                  exact Ne.symm (by simpa [hi_eq] using hnt)⟩
        invFun := fun w =>
          ⟨⟨w.val ⟨0, by omega⟩,
            ⟨fun i => if hi : i.val < M then w.val ⟨i.val, hi⟩ else w.val ⟨0, by omega⟩, by
              refine ⟨by simp [show 0 < M by omega], by simp, ?_, ?_⟩
              · intro i
                by_cases hlast : i.val + 1 < M
                · simp only [Fin.val_castSucc, Fin.val_succ, i.isLt, hlast, ↓reduceDIte]
                  have h := w.property.1 i
                  have hidx : (⟨(i.val + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨i.val + 1, hlast⟩ :=
                    Fin.ext (Nat.mod_eq_of_lt hlast)
                  rwa [hidx] at h
                · have heq : i.val + 1 = M := by omega
                  simp only [Fin.val_castSucc, Fin.val_succ, i.isLt,
                    show ¬ (i.val + 1 < M) by omega, ↓reduceDIte]
                  have h := w.property.1 i
                  have hidx : (⟨(i.val + 1) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨0, by omega⟩ :=
                    Fin.ext (by simp [heq])
                  rwa [hidx] at h
              · intro i
                by_cases h2 : i.val + 2 < M
                · simp only [show i.val < M by omega, h2, ↓reduceDIte]
                  have h := w.property.2 ⟨i.val, by omega⟩
                  have hidx : (⟨(i.val + 2) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨i.val + 2, h2⟩ :=
                    Fin.ext (Nat.mod_eq_of_lt h2)
                  rwa [hidx] at h
                · have heq : i.val + 2 = M := by omega
                  simp only [show i.val < M by omega,
                    show ¬ (i.val + 2 < M) by omega, ↓reduceDIte]
                  have h := w.property.2 ⟨i.val, by omega⟩
                  have hidx : (⟨(i.val + 2) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨0, by omega⟩ :=
                    Fin.ext (by simp [heq])
                  rwa [hidx] at h⟩⟩,
            by
              simp only [show (1 : ℕ) < M by omega, show M - 1 < M by omega, ↓reduceDIte]
              have h := w.property.2 ⟨M - 1, by omega⟩
              have hmod : (M - 1 + 2) % M = 1 := by
                have : M - 1 + 2 = M + 1 := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              have hidx : (⟨(M - 1 + 2) % M, Nat.mod_lt _ (by omega)⟩ : Fin M) = ⟨1, by omega⟩ :=
                Fin.ext hmod
              rw [hidx] at h; exact Ne.symm h⟩
        left_inv := fun ⟨⟨v, w⟩, hnt⟩ => by
          apply Subtype.ext; dsimp only; apply Sigma.ext w.property.1
          refine (Subtype.heq_iff_coe_eq (fun _ => by simp [w.property.1])).mpr ?_
          funext i
          by_cases hi : i.val < M
          · simp [hi]
          · have heq : i = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
            simp [heq, w.property.1, w.property.2.1]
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
              · change w.val ⟨L - 2 + 1, by omega⟩ = u
                have h1 : L - 2 + 1 = L - 1 := by omega
                simpa [h1, u] using ht.symm
              · intro i
                exact w.property.2.2.1 ⟨i.val + 1, by omega⟩
              · intro i
                exact w.property.2.2.2 ⟨i.val + 1, by omega⟩⟩⟩,
            ⟨v,
              by
                have h := w.property.2.2.1 ⟨0, by omega⟩
                rw [show (⟨0, by omega⟩ : Fin L).castSucc = 0 from rfl, w.property.1] at h
                exact h.symm,
              by
                have h := w.property.2.2.2 ⟨0, by omega⟩
                rw [show (⟨0, by omega⟩ : Fin (L + 1)) = 0 from rfl, w.property.1] at h
                exact h,
              by
                have h := w.property.2.2.2 ⟨L - 2, by omega⟩
                have hlast : w.val ⟨L - 2 + 2, by omega⟩ = v := by
                  have : (⟨L - 2 + 2, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
                  rw [this, w.property.2.1]
                rw [hlast] at h
                dsimp only
                have hidx : (⟨(L - 3) + 1, by omega⟩ : Fin (L + 1)) = ⟨L - 2, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx]; exact Ne.symm h⟩⟩
        invFun := fun ⟨⟨u, w'⟩, ⟨v, huv, hne1, hne2⟩⟩ =>
          ⟨⟨v, ⟨fun i => if hi0 : i.val = 0 then v else if hiL : i.val = L then v
                  else w'.val ⟨i.val - 1, by omega⟩, by
              refine ⟨by simp, by simp [show L ≠ 0 by omega], ?_, ?_⟩
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceDIte,
                    show ¬ (0 + 1 = 0) by omega, show ¬ (0 + 1 = L) by omega]
                  have : w'.val ⟨0, by omega⟩ = u := w'.property.1
                  rw [this]; exact huv.symm
                · by_cases hiL : i.val + 1 = L
                  · simp only [Fin.val_castSucc, Fin.val_succ, hi0, hiL, ↓reduceDIte,
                      show ¬ (i.val = L) by omega, show ¬ (L = 0) by omega]
                    have : w'.val ⟨i.val - 1, by omega⟩ = u := by
                      convert w'.property.2.1 using 1; exact congrArg w'.val (Fin.ext (by simp; omega))
                    rw [this]; exact huv
                  · simp only [Fin.val_castSucc, Fin.val_succ, hi0, hiL, ↓reduceDIte,
                      show ¬ (i.val = L) by omega, show ¬ (i.val + 1 = 0) by omega]
                    have h := w'.property.2.2.1 ⟨i.val - 1, by omega⟩
                    have hcs : (⟨i.val - 1, by omega⟩ : Fin (L - 2 + 1)) = (⟨i.val - 1, by omega⟩ : Fin (L - 2)).castSucc := rfl
                    have hsc : (⟨i.val + 1 - 1, by omega⟩ : Fin (L - 2 + 1)) = (⟨i.val - 1, by omega⟩ : Fin (L - 2)).succ :=
                      Fin.ext (by dsimp; omega)
                    rw [hcs, hsc]; exact h
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [hi0, ↓reduceDIte, show ¬ (0 + 2 = 0) by omega, show ¬ (0 + 2 = L) by omega]
                  exact hne1
                · by_cases hiL : i.val + 2 = L
                  · simp only [hi0, hiL, ↓reduceDIte, show ¬ (i.val = L) by omega, show ¬ (L = 0) by omega]
                    have hidx : (⟨i.val - 1, by omega⟩ : Fin (L - 2 + 1)) = ⟨L - 3, by omega⟩ := Fin.ext (by dsimp; omega)
                    rw [hidx]; exact Ne.symm hne2
                  · simp only [hi0, hiL, ↓reduceDIte, show ¬ (i.val = L) by omega, show ¬ (i.val + 2 = 0) by omega]
                    have h := w'.property.2.2.2 ⟨i.val - 1, by omega⟩
                    have h1 : (⟨i.val - 1, by omega⟩ : Fin (L - 2 + 1)) = ⟨(⟨i.val - 1, by omega⟩ : Fin (L - 2 - 1)).val, by omega⟩ := rfl
                    have h2 : (⟨i.val + 2 - 1, by omega⟩ : Fin (L - 2 + 1)) = ⟨(i.val - 1) + 2, by omega⟩ :=
                      Fin.ext (by dsimp; omega)
                    rw [h1, h2]; exact h⟩⟩,
            by
              simp only [isTailed, show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = L) by omega,
                show ¬ (L - 1 = 0) by omega, show ¬ (L - 1 = L) by omega, ↓reduceDIte]
              have h0 : w'.val ⟨0, by omega⟩ = u := w'.property.1
              have hL' : w'.val ⟨L - 1 - 1, by omega⟩ = u := by
                convert w'.property.2.1 using 1; exact congrArg w'.val (Fin.ext (by simp; omega))
              exact h0.trans hL'.symm⟩
        left_inv := fun ⟨⟨v, w⟩, ht⟩ => by
          apply Subtype.ext; dsimp only; refine Sigma.ext rfl ?_
          simp only [heq_eq_eq]
          apply Subtype.ext; funext i
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte]
            have : i = 0 := Fin.ext hi0; rw [this, w.property.1]
          · by_cases hiL : i.val = L
            · have : i = Fin.last L := Fin.ext (by simp only [Fin.val_last, hiL])
              rw [this, w.property.2.1]
              simp only [Fin.val_last, show ¬ (L = 0) by omega, ↓reduceDIte]
            · simp only [hi0, hiL, ↓reduceDIte]
              exact congrArg w.val (Fin.ext (by dsimp; omega))
        right_inv := fun ⟨⟨u, w'⟩, ⟨v, huv, hne1, hne2⟩⟩ => by
          refine Sigma.ext ?_ ?_
          · apply Sigma.ext
            · simp [show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = L) by omega, w'.property.1]
            · refine (Subtype.heq_iff_coe_eq (fun _ => by
                simp [show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = L) by omega, w'.property.1])).mpr ?_
              funext i
              simp [show ¬ (i.val + 1 = L) by omega]
          · refine (Subtype.heq_iff_coe_eq ?_).mpr rfl
            intro x
            have h1 : (⟨if hi0 : (1 : ℕ) = 0 then v else if hiL : (1 : ℕ) = L then v else w'.val ⟨1 - 1, by omega⟩,
                ⟨fun i => if hi0 : i.val + 1 = 0 then v else if hiL : i.val + 1 = L then v else w'.val ⟨i.val + 1 - 1, by omega⟩, _⟩⟩ : Closed (L - 2)) = ⟨u, w'⟩ := by
              apply Sigma.ext
              · simp [show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = L) by omega, w'.property.1]
              · refine (Subtype.heq_iff_coe_eq (fun _ => by
                  simp [show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = L) by omega, w'.property.1])).mpr ?_
                funext i
                simp [show ¬ (i.val + 1 = L) by omega]
            simp only [TailedFiber, h1] }
    rw [Fintype.card_congr eStrip, Fintype.card_sigma]
  have hfiber_card : ∀ p' : Closed (L - 2),
      Fintype.card (TailedFiber p') + (if p'.2.val ⟨1, by omega⟩ ≠ p'.2.val ⟨L - 3, by omega⟩ then 1 else 0) =
        d - 1 := by
    intro ⟨u, w'⟩
    dsimp only [TailedFiber]
    rw [Fintype.card_subtype]
    have ha1 : G.Adj u (w'.val ⟨1, by omega⟩) := by
      have h := w'.property.2.2.1 ⟨0, by omega⟩; simpa [w'.property.1] using h
    have ha2 : G.Adj u (w'.val ⟨L - 3, by omega⟩) := by
      have h := w'.property.2.2.1 ⟨L - 3, by omega⟩
      have hlast : w'.val (⟨L - 3, by omega⟩ : Fin (L - 2)).succ = u := by
        convert w'.property.2.1 using 1; exact congrArg w'.val (Fin.ext (by simp; omega))
      rw [hlast] at h; exact h.symm
    by_cases hne : w'.val ⟨1, by omega⟩ ≠ w'.val ⟨L - 3, by omega⟩
    · have hne_ite : (if w'.val ⟨1, by omega⟩ ≠ w'.val ⟨L - 3, by omega⟩ then 1 else 0) = 1 := by simp [hne]
      rw [hne_ite]
      have hset : Finset.univ.filter (fun v => G.Adj u v ∧ v ≠ w'.val ⟨1, by omega⟩ ∧ v ≠ w'.val ⟨L - 3, by omega⟩) =
          ((Finset.univ.filter (G.Adj u)).erase (w'.val ⟨1, by omega⟩)).erase (w'.val ⟨L - 3, by omega⟩) := by
        ext v; simp [and_assoc, and_comm]
      rw [hset, Finset.card_erase_of_mem, Finset.card_erase_of_mem, hreg u]
      · omega
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩
      · exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩⟩
    · push Not at hne
      have hne_ite : (if w'.val ⟨1, by omega⟩ ≠ w'.val ⟨L - 3, by omega⟩ then 1 else 0) = 0 := by
        simp [hne]
      rw [hne_ite, add_zero]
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
      · simp only [h3, ↓reduceDIte]
        have hsum_card : ∑ p' : Closed (L - 2),
            (if p'.2.val ⟨1, by omega⟩ ≠ p'.2.val ⟨L - 3, by omega⟩ then 1 else 0) =
            Fintype.card {p' : Closed (L - 2) // p'.2.val ⟨1, by omega⟩ ≠ p'.2.val ⟨(L - 2) - 1, by omega⟩} := by
          rw [Fintype.card_subtype, Finset.sum_boole]
          have hsub : L - 3 = L - 2 - 1 := by omega
          simp only [hsub, Nat.cast_id]
        rw [hsum_card]
        exact htailless_equiv (L - 2) h3
      · simp only [h3, ↓reduceDIte]
        have h13 : L - 3 = 1 := by omega
        apply Finset.sum_eq_zero; intro p' _; simp [h13]
    rw [← hsecond]
    exact hsum
  omega

/-- **THEOREM 7 (`d_regular_tailless_trace_eq_lucas_poly`)**:
For EVERY `d`-regular finite simple graph (`d ≥ 3`) and EVERY even `L = 2 * m` (`m ≥ 2`):
`(taillessCount G (2 * m) _ : ℝ) = (Polynomial.aeval (adjMatrix G) (lucasPoly (d - 1) (2 * m))).trace + (d - 2) * n`. -/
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
          rw [hIcc, Finset.sum_insert (by simp; omega)]
        simp only [Nat.add_sub_cancel]
        rw [hsum]
        linarith
  intro m hm
  rw [htrace_sum m hm]
  have hpoly := lucasPoly_add_eq_nbPoly_sub_sum ((d : ℝ) - 1) m (by omega)
  have hq : ((d : ℝ) - 1) - 1 = (d : ℝ) - 2 := by ring
  rw [hq] at hpoly
  have hC : Polynomial.aeval (adjMatrix G) (C ((d : ℝ) - 2)) =
      ((d : ℝ) - 2) • (1 : Matrix V V ℝ) := by
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
  have haeval_mat :
      Polynomial.aeval (adjMatrix G) (lucasPoly ((d : ℝ) - 1) (2 * m)) +
        ((d : ℝ) - 2) • (1 : Matrix V V ℝ) =
      Polynomial.aeval (adjMatrix G) (nbPoly ((d : ℝ) - 1) (2 * m)) -
        ((d : ℝ) - 2) • ∑ j ∈ Finset.Icc 1 (m - 1),
          Polynomial.aeval (adjMatrix G) (nbPoly ((d : ℝ) - 1) (2 * j)) := by
    have h := congrArg (Polynomial.aeval (adjMatrix G)) hpoly
    have hsub := map_sub (Polynomial.aeval (adjMatrix G)) (nbPoly ((d : ℝ) - 1) (2 * m))
      (C ((d : ℝ) - 2) * ∑ j ∈ Finset.Icc 1 (m - 1), nbPoly ((d : ℝ) - 1) (2 * j))
    rw [map_add, hsub, map_mul, map_sum, hC, Matrix.smul_mul, Matrix.one_mul] at h
    exact h
  have haeval := congrArg Matrix.trace haeval_mat
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Matrix.trace_sum, smul_eq_mul] at haeval
  have hnb : ∀ k, (nbMatrix G k).trace = (Polynomial.aeval (adjMatrix G) (nbPoly ((d : ℝ) - 1) k)).trace := by
    intro k; rw [nbMatrix_eq_aeval_nbPoly G (by omega) hreg k]
  simp only [hnb]
  linarith

end DRegularAlgebra

end E64Wave10Agent5
