import Wave13Agent5C7Rigidity

/-!
# Wave 13 Agent 5 (`wave13_agent5`), Part 2: Exact 2× Tightening of `D_16` & Unbounded-`n` Clustered Girth-7 Closure

Builds directly on `Wave13Agent5C7Rigidity.lean` (Theorems 1–7) and `Wave12Agent4NB16Floor.lean`:
8.  `nonSimpleTaillessCount16_le_144_W7_of_girth7_noC8`: `D_16 ≤ 144 * W_7` (`= 2016 * N_7`) at `g ≥ 7, N_8 = 0`.
9.  `nonSimpleTaillessCount16_le_128_W7_of_girth7_noC8_noC16`: **2× Tightening** `D_16 ≤ 128 * W_7` (`= 1792 * N_7`) at `g ≥ 7, N_8 = N_16 = 0`.
10. `nonSimpleTaillessCount16_le_1024n_of_girth7_noC8_noC16`: Global linear ceiling `D_16 ≤ 1024 * n`.
11. `cubic_girth7_le_44_hasPower`: **Unconditional closed `g ≥ 7` closure up to `n ≤ 44`**.
12. `unbounded_n_girth7_cluster_or_C7_dichotomy_tight`: **2× sharpened unbounded-`n` cluster dichotomy** (`|S_i| ≤ 84, h ≤ 1/20` ⇒ `HasPower G ∨ 5*n ≤ 128*W_7`).
13. `unbounded_n_girth7_cluster_le_40_or_dense_C7`: **Dense-`C_7` unbounded-`n` cluster dichotomy** (`|S_i| ≤ 40, h ≤ 1/20` ⇒ `HasPower G ∨ 585*n ≤ 128*W_7`).
-/

set_option maxHeartbeats 1600000

namespace E64Wave13Agent5
open SimpleGraph Erdos64Closure E64NonBacktrackingGirth E64Wave5Agent6 E64Wave11Agent4 E64Wave12Agent4 Matrix
open scoped Sym2

section RotHelpers

variable {V : Type*}

private theorem rot1_length_local {G : SimpleGraph V} (x : (v : V) × G.Walk v v) :
    (rot1 x).2.length = x.2.length := by
  rcases x with ⟨v, p⟩
  cases p with
  | nil => rfl
  | cons _ _ => simp [rot1]

private theorem rot1_iterate_length_local {G : SimpleGraph V} (k : ℕ) (x : (v : V) × G.Walk v v) :
    ((rot1 (G := G))^[k] x).2.length = x.2.length := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, rot1_length_local]

private theorem rot1_injective_local {G : SimpleGraph V} : Function.Injective (rot1 (G := G)) := by
  rintro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ heq
  cases p₁ with
  | nil =>
      cases p₂ with
      | nil => simpa [rot1] using heq
      | cons _ _ =>
          have hl := congrArg (fun z : (v : V) × G.Walk v v => z.2.length) heq
          simp [rot1] at hl
  | cons _ r₁ =>
      cases p₂ with
      | nil =>
          have hl := congrArg (fun z : (v : V) × G.Walk v v => z.2.length) heq
          simp [rot1] at hl
      | cons _ r₂ =>
          simp only [rot1, Sigma.mk.inj_iff] at heq
          rcases heq with ⟨rfl, hwalk⟩
          have hrev := congrArg Walk.reverse (eq_of_heq hwalk)
          simp only [Walk.reverse_append, Walk.reverse_cons, Walk.reverse_nil, Walk.nil_append,
            Walk.cons_append, Walk.cons.injEq] at hrev
          rcases hrev with ⟨rfl, hrev_eq⟩
          have hr_eq : r₁ = r₂ := by
            have := congrArg Walk.reverse (eq_of_heq hrev_eq); simpa using this
          subst hr_eq; rfl

private theorem rot1_iterate_append_local {G : SimpleGraph V} :
    ∀ {u x : V} (a : G.Walk u x) (b : G.Walk x u),
      (rot1 (G := G))^[a.length] ⟨u, a.append b⟩ = ⟨x, b.append a⟩
  | _, _, .nil, b => by simp
  | _, _, .cons h rest, b => by
      simp only [Walk.length_cons, Walk.cons_append]
      rw [Function.iterate_succ_apply]
      have h1 : rot1 ⟨_, Walk.cons h (rest.append b)⟩ =
          ⟨_, rest.append (b.append (Walk.cons h Walk.nil))⟩ := by
        simp only [rot1]; congr 1; rw [Walk.append_assoc]
      rw [h1, rot1_iterate_append_local rest (b.append (Walk.cons h Walk.nil))]
      congr 1; rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]

private theorem rot1_iterate_self_local {G : SimpleGraph V} {v : V} (p : G.Walk v v) :
    (rot1 (G := G))^[p.length] ⟨v, p⟩ = ⟨v, p⟩ := by
  simpa using rot1_iterate_append_local p .nil

private theorem rot1_cnb_local {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hcyc : IsCyclicallyNonBacktracking p) :
    IsCyclicallyNonBacktracking (rot1 ⟨v, p⟩).2 := by
  cases p with
  | nil => exact hcyc
  | cons h rest =>
      simp only [rot1, IsCyclicallyNonBacktracking] at hcyc ⊢
      have h1 : IsNonBacktracking (rest.append (Walk.cons h rest)) :=
        isNonBacktracking_of_append_right (p := .cons h .nil) (q := rest.append (.cons h rest)) hcyc
      have h2 : IsNonBacktracking ((Walk.cons h rest).append (Walk.cons h Walk.nil)) := by
        have heq : (Walk.cons h rest).append (Walk.cons h rest) =
            ((Walk.cons h rest).append (Walk.cons h Walk.nil)).append rest := by
          rw [Walk.cons_append, Walk.cons_append, Walk.cons_append, ← Walk.append_assoc]; rfl
        exact isNonBacktracking_of_append_left (heq ▸ hcyc)
      have h3 : (rest.append (Walk.cons h Walk.nil)).append (rest.append (Walk.cons h Walk.nil)) =
          rest.append ((Walk.cons h rest).append (Walk.cons h Walk.nil)) := by
        simp [← Walk.append_assoc, Walk.cons_append]
      rw [h3]
      cases rest with
      | nil => simpa using h2
      | cons h₂ rest₂ =>
          have hne := rev_snd_ne_snd_of_nb_append_local (.cons h₂ rest₂) (.cons h (.cons h₂ rest₂)) h1 (by simp) (by simp)
          exact isNonBacktracking_append_of_ne_local (.cons h₂ rest₂)
            ((Walk.cons h (.cons h₂ rest₂)).append (.cons h .nil))
            (isNonBacktracking_of_append_left h1) h2 (by simp) (by simp)
            (by simpa [Walk.cons_append] using hne)

private theorem rot1_iterate_cnb_local {G : SimpleGraph V} (k : ℕ) {v : V} {p : G.Walk v v}
    (hcyc : IsCyclicallyNonBacktracking p) :
    IsCyclicallyNonBacktracking ((rot1 (G := G))^[k] ⟨v, p⟩).2 := by
  induction k generalizing v p with
  | zero => exact hcyc
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (rot1_cnb_local hcyc)

end RotHelpers

section TightD16AndUnboundedDichotomy

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem cubic_cycle_ext_neighbor_card_local (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) {w : V} (c : G.Walk w w) (hc : c.IsCycle) :
    (((G.neighborFinset w).erase c.snd).erase c.reverse.snd).card = 1 := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hsnd_mem : c.snd ∈ G.neighborFinset w := by
    cases c with
    | nil => simp at h3
    | cons h₁ _ => simp only [Walk.snd_cons]; exact (G.mem_neighborFinset w _).mpr h₁
  have hrev_mem : c.reverse.snd ∈ G.neighborFinset w := by
    cases hrv : c.reverse with
    | nil => have hl := congrArg Walk.length hrv; rw [Walk.length_reverse, Walk.length_nil] at hl; omega
    | cons h₁ _ => simp only [Walk.snd_cons]; exact (G.mem_neighborFinset w _).mpr h₁
  have hne : c.snd ≠ c.reverse.snd := by
    intro heq
    cases c with
    | nil => simp at h3
    | cons h₁ rest =>
        rename_i v₁
        cases hrv : rest.reverse with
        | nil => have hl := congrArg Walk.length hrv; rw [Walk.length_reverse, Walk.length_nil] at hl; simp at h3; omega
        | cons ha rrev =>
            rename_i u
            have h1 : (Walk.cons h₁ rest).reverse.snd = u := by
              rw [Walk.reverse_cons, hrv]; simp [Walk.cons_append]
            rw [h1, Walk.snd_cons] at heq
            subst v₁
            have hlast : s(w, u) ∈ rest.edges := by
              have hm : s(w, u) ∈ rest.reverse.edges := by rw [hrv]; simp
              rwa [Walk.edges_reverse, List.mem_reverse] at hm
            have hnd := hc.isTrail.edges_nodup
            simp only [Walk.edges_cons, List.nodup_cons] at hnd
            exact hnd.1 (by simpa [Sym2.eq_swap] using hlast)
  have hmem2 : c.reverse.snd ∈ (G.neighborFinset w).erase c.snd :=
    Finset.mem_erase.mpr ⟨Ne.symm hne, hrev_mem⟩
  rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hsnd_mem,
      G.card_neighborFinset_eq_degree, hreg w]

/-- Helper: If `c ++ q` is CNB with `c` a `C_7`, `q` of length `9` exiting `c` on `z`, then
`q.reverse.snd = z ∨ q.reverse.snd = c.reverse.snd`. -/
private theorem q_rev_snd_eq_ext_or_rev (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) {w : V} (c q : G.Walk w w)
    (hcyc : IsCyclicallyNonBacktracking (c.append q)) (hc : c.IsCycle)
    (hq_len : 1 ≤ q.length) (hqsnd : q.snd ≠ c.snd) (hqrev : q.snd ≠ c.reverse.snd) :
    q.reverse.snd = q.snd ∨ q.reverse.snd = c.reverse.snd := by
  have hq_adj : G.Adj w q.reverse.snd := by
    cases hrv : q.reverse with
    | nil => have hl := congrArg Walk.length hrv; rw [Walk.length_reverse, Walk.length_nil] at hl; omega
    | cons ha _ => simp only [Walk.snd_cons]; exact ha
  have hne_csnd : q.reverse.snd ≠ c.snd := by
    have hnb_qc : IsNonBacktracking (q.append c) := by
      have heq : (c.append q).append (c.append q) = c.append ((q.append c).append q) := by
        simp [Walk.append_assoc]
      have hcyc' : IsNonBacktracking ((c.append q).append (c.append q)) := hcyc
      rw [heq] at hcyc'
      exact isNonBacktracking_of_append_left (isNonBacktracking_of_append_right hcyc')
    exact rev_snd_ne_snd_of_nb_append_local q c hnb_qc hq_len (by have := hc.three_le_length; omega)
  by_contra hnot
  push Not at hnot
  have hmem1 : q.reverse.snd ∈ ((G.neighborFinset w).erase c.snd).erase c.reverse.snd :=
    Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hne_csnd, (G.mem_neighborFinset w _).mpr hq_adj⟩⟩
  have hmem2 : q.snd ∈ ((G.neighborFinset w).erase c.snd).erase c.reverse.snd := by
    have hq_adj2 : G.Adj w q.snd := by
      cases q with | nil => simp at hq_len | cons ha _ => simp only [Walk.snd_cons]; exact ha
    exact Finset.mem_erase.mpr ⟨hqrev, Finset.mem_erase.mpr ⟨hqsnd, (G.mem_neighborFinset w _).mpr hq_adj2⟩⟩
  have hcard1 := cubic_cycle_ext_neighbor_card_local G hreg c hc
  rw [Finset.card_eq_one] at hcard1
  obtain ⟨z0, hz0⟩ := hcard1
  rw [hz0, Finset.mem_singleton] at hmem1 hmem2
  exact hnot.1 (hmem1.trans hmem2.symm)

omit [Fintype V] in
/-- Helper: Branch D impossibility — in a `{C_3..C_6, C_8}`-free graph, a `C_7` and a `C_9`
cannot share a 4-edge path ending at `w` while diverging at `w`. -/
private theorem no_C7_C9_share_four_edges (G : SimpleGraph V) (hg : GirthAtLeast G 7)
    (hno8 : NoCycleLen G 8) {w u₄ : V} (c_rem : G.Walk w u₄) (q_rem : G.Walk w u₄)
    (hc_len : c_rem.length = 3) (hq_len : q_rem.length = 5)
    (hc_nb : IsNonBacktracking c_rem) (hq_nb : IsNonBacktracking q_rem)
    (hsnd_ne : q_rem.snd ≠ c_rem.snd) : False := by
  suffices ∀ (s : ℕ) {x : V} (a b : G.Walk w x),
      a.length + b.length = s → s ≤ 8 → Even s →
      1 ≤ a.length → 1 ≤ b.length →
      IsNonBacktracking a → IsNonBacktracking b → a.snd ≠ b.snd → False from
    this 8 q_rem c_rem (by omega) (by omega) ⟨4, rfl⟩ (by omega) (by omega) hq_nb hc_nb hsnd_ne
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro x a b hsum hs hev ha hb hnba hnbb hsne
      by_cases hrev_eq : a.reverse.snd = b.reverse.snd
      · cases ha' : a.reverse with
        | nil => have hl := congrArg Walk.length ha'; rw [Walk.length_reverse, Walk.length_nil] at hl; omega
        | cons ea ra =>
            cases hb' : b.reverse with
            | nil => have hl := congrArg Walk.length hb'; rw [Walk.length_reverse, Walk.length_nil] at hl; omega
            | cons eb rb =>
                rw [ha', hb', Walk.snd_cons, Walk.snd_cons] at hrev_eq
                subst hrev_eq
                have hra_len : ra.length + 1 = a.length := by
                  have := congrArg Walk.length ha'; simp at this; omega
                have hrb_len : rb.length + 1 = b.length := by
                  have := congrArg Walk.length hb'; simp at this; omega
                have hra_pos : 1 ≤ ra.length := by
                  by_contra h0
                  have hra0 : ra.length = 0 := by omega
                  cases ra with
                  | cons _ _ => simp at hra0
                  | nil =>
                      have ha_eq : a = Walk.cons ea.symm .nil := by
                        have := congrArg Walk.reverse ha'; simpa using this
                      cases hrb : rb with
                      | nil =>
                          have hb_eq : b = Walk.cons eb.symm .nil := by
                            have := congrArg Walk.reverse hb'; rw [hrb] at this; simpa using this
                          rw [ha_eq, hb_eq] at hsne; exact hsne rfl
                      | cons _ _ =>
                          have hb_eq : b = rb.reverse.append (.cons eb.symm .nil) := by
                            have := congrArg Walk.reverse hb'; simpa using this
                          have hnb_rb : IsNonBacktracking rb.reverse :=
                            isNonBacktracking_of_append_left (hb_eq ▸ hnbb)
                          have hrb_pos' : 1 ≤ rb.reverse.length := by rw [Walk.length_reverse, hrb]; simp
                          have hge := girth_le_length_of_nonBacktracking_closed hg _ rb.reverse rfl
                            hrb_pos' hnb_rb
                          rw [Walk.length_reverse] at hge; omega
                have hrb_pos : 1 ≤ rb.length := by
                  by_contra h0
                  have hrb0 : rb.length = 0 := by omega
                  cases rb with
                  | cons _ _ => simp at hrb0
                  | nil =>
                      have hb_eq : b = Walk.cons eb.symm .nil := by
                        have := congrArg Walk.reverse hb'; simpa using this
                      have ha_eq : a = ra.reverse.append (.cons ea.symm .nil) := by
                        have := congrArg Walk.reverse ha'; simpa using this
                      have hnb_ra : IsNonBacktracking ra.reverse :=
                        isNonBacktracking_of_append_left (ha_eq ▸ hnba)
                      have hge := girth_le_length_of_nonBacktracking_closed hg _ ra.reverse rfl
                        (by simpa using hra_pos) hnb_ra
                      rw [Walk.length_reverse] at hge; omega
                have ha_eq : a = ra.reverse.append (.cons ea.symm .nil) := by
                  have := congrArg Walk.reverse ha'; simpa using this
                have hb_eq : b = rb.reverse.append (.cons eb.symm .nil) := by
                  have := congrArg Walk.reverse hb'; simpa using this
                have ha_snd : ra.reverse.snd = a.snd := by
                  rw [ha_eq]
                  cases hrr : ra.reverse with
                  | nil => have hl := congrArg Walk.length hrr; rw [Walk.length_reverse, Walk.length_nil] at hl; omega
                  | cons _ _ => simp [Walk.cons_append]
                have hb_snd : rb.reverse.snd = b.snd := by
                  rw [hb_eq]
                  cases hrr : rb.reverse with
                  | nil => have hl := congrArg Walk.length hrr; rw [Walk.length_reverse, Walk.length_nil] at hl; omega
                  | cons _ _ => simp [Walk.cons_append]
                rcases hev with ⟨k, hk⟩
                exact ih (ra.reverse.length + rb.reverse.length) (by simp; omega)
                  ra.reverse rb.reverse rfl (by simp; omega) ⟨k - 1, by simp; omega⟩
                  (by simpa using hra_pos) (by simpa using hrb_pos)
                  (isNonBacktracking_of_append_left (ha_eq ▸ hnba))
                  (isNonBacktracking_of_append_left (hb_eq ▸ hnbb))
                  (by rw [ha_snd, hb_snd]; exact hsne)
      · let c : G.Walk w w := a.append b.reverse
        have hnb_c : IsNonBacktracking c :=
          isNonBacktracking_append_of_ne_local a b.reverse hnba (isNonBacktracking_reverse_local hnbb)
            ha (by simpa using hb) hrev_eq
        have hrev_c : c.reverse.snd = b.snd := by
          have h1 : c.reverse = b.append a.reverse := by simp [c, Walk.reverse_append]
          rw [h1]
          cases b with | nil => simp at hb | cons _ _ => simp [Walk.cons_append]
        have hc_snd : c.snd = a.snd := by
          dsimp only [c]
          cases a with | nil => simp at ha | cons _ _ => simp [Walk.cons_append]
        have hcyc_c : IsCyclicallyNonBacktracking c :=
          isNonBacktracking_append_of_ne_local c c hnb_c hnb_c (by simp [c]; omega) (by simp [c]; omega)
            (by rw [hrev_c, hc_snd]; exact Ne.symm hsne)
        have hc_len : c.length = s := by simp [c, hsum]
        have hge := girth_le_length_of_nonBacktracking_closed hg _ c rfl (by omega) hnb_c
        have h8 : c.length = 8 := by rcases hev with ⟨k, hk⟩; omega
        have hc_cyc : c.IsCycle :=
          tailless_nonBacktracking_lt_two_girth_isCycle hg c hcyc_c (by omega) (by omega)
        exact hno8 w c hc_cyc h8

/-- Core Case 1 + Case 2 unified bound on `nonSimpleTaillessCount G 16` at `g ≥ 7, N_8 = 0`,
parameterized by `bA` (Branch A cap: `4` in general, `3` when `NoCycleLen G 16`). -/
private theorem nonSimpleTaillessCount16_le_of_branchA_cap (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hg : GirthAtLeast G 7) (hno8 : NoCycleLen G 8)
    (bA : ℕ)
    (hbA : ∀ (z u₁_ext w u₁ : V), G.Adj z w → G.Adj u₁_ext u₁ →
      (((G.neighborFinset z).erase w ×ˢ (G.neighborFinset u₁_ext).erase u₁).filter fun ab =>
        ∃ q : G.Walk ab.1 ab.2, q ∈ nbWalks G 4 ab.1 ab.2 ∧ z ∉ q.support ∧ u₁_ext ∉ q.support).card ≤ bA) :
    nonSimpleTaillessCount G 16 ≤ (80 + 16 * bA) * simpleCycleWalkCount G 7 := by
  classical
  let S : Finset ((v : V) × G.Walk v v) :=
    (Finset.univ : Finset V).sigma fun v =>
      (nbWalks G 16 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ ¬ p.IsCycle
  have hScard : S.card = nonSimpleTaillessCount G 16 := by
    simp only [S, nonSimpleTaillessCount, Finset.card_sigma]
  let CycSet7 : Finset ((w : V) × G.Walk w w) :=
    (Finset.univ : Finset V).sigma fun w =>
      (nbWalks G 7 w w).filter fun c => IsCyclicallyNonBacktracking c ∧ c.IsCycle
  have hCyc7_card : CycSet7.card = simpleCycleWalkCount G 7 := by
    simp only [CycSet7, simpleCycleWalkCount, Finset.card_sigma]
  let ExtNb (cw : (w : V) × G.Walk w w) : Finset V :=
    ((G.neighborFinset cw.1).erase cw.2.snd).erase cw.2.reverse.snd
  let P1 (x : (v : V) × G.Walk v v) : Prop :=
    ∃ (k : ℕ), k < 16 ∧
      let y := (rot1 (G := G))^[k] x
      ∃ (c q : G.Walk y.1 y.1),
        y.2 = c.append q ∧ c.IsCycle ∧ c.length = 7 ∧
        1 ≤ q.length ∧ q.snd ≠ c.snd ∧ q.snd ≠ c.reverse.snd ∧ q.reverse.snd = q.snd
  let P2 (x : (v : V) × G.Walk v v) : Prop :=
    ∃ (k : ℕ), k < 16 ∧
      let y := (rot1 (G := G))^[k] x
      ∃ (c q : G.Walk y.1 y.1),
        y.2 = c.append q ∧ c.IsCycle ∧ c.length = 7 ∧
        1 ≤ q.length ∧ q.snd ≠ c.snd ∧ q.snd ≠ c.reverse.snd ∧ q.reverse.snd = c.reverse.snd
  let S1 := S.filter P1
  let S2 := S.filter P2
  have h5 : GirthAtLeast G 5 := fun w c hc => le_trans (by decide) (hg w c hc)
  have hcov : S ⊆ S1 ∪ S2 := by
    intro x hx
    have hx' := hx
    simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
      nbWalks, mem_finsetWalkLength_iff] at hx'
    obtain ⟨k, hk, c, q, hsp, hc_cyc, hc_vals, hq_pos, hqsnd, hqrev⟩ :=
      nonSimple_cnb16_exists_exit_cycle h5 hno8 x.2 hx'.2.1 hx'.1.1 hx'.2.2
    have h7 : c.length = 7 := by
      have hge7 := hg _ c hc_cyc
      rcases hc_vals with h | h | h <;> omega
    have hcyc_y : IsCyclicallyNonBacktracking (c.append q) :=
      hsp ▸ rot1_iterate_cnb_local k hx'.2.1
    rcases q_rev_snd_eq_ext_or_rev G hreg c q hcyc_y hc_cyc hq_pos hqsnd hqrev with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, k, hk, c, q, hsp, hc_cyc, h7, hq_pos, hqsnd, hqrev, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, k, hk, c, q, hsp, hc_cyc, h7, hq_pos, hqsnd, hqrev, h2⟩)
  have hmem_Cyc7 : ∀ {w : V} (c : G.Walk w w), c.IsCycle → c.length = 7 →
      (⟨w, c⟩ : (w : V) × G.Walk w w) ∈ CycSet7 := by
    intro w c hc hl
    have hnb_c : IsNonBacktracking c := isNonBacktracking_of_isTrail_local c hc.isTrail
    have hne : c.reverse.snd ≠ c.snd := by
      have h1 := cubic_cycle_ext_neighbor_card_local G hreg c hc
      intro heq
      have hmem : c.snd ∈ G.neighborFinset w := by
        cases c with | nil => simp at hl | cons h₁ _ => simp only [Walk.snd_cons]; exact (G.mem_neighborFinset w _).mpr h₁
      rw [heq, Finset.erase_idem, Finset.card_erase_of_mem hmem,
          G.card_neighborFinset_eq_degree, hreg w] at h1
      omega
    have hcyc_c : IsCyclicallyNonBacktracking c :=
      isNonBacktracking_append_of_ne_local c c hnb_c hnb_c (by omega) (by omega) hne
    simp [CycSet7, nbWalks, mem_finsetWalkLength_iff, hl, hnb_c, hcyc_c, hc]
  have hS1_le : S1.card ≤ 32 * simpleCycleWalkCount G 7 := by
    let T1 :=
      (Finset.univ : Finset (Fin 16)).sigma fun _ =>
        CycSet7.sigma fun cw =>
          (ExtNb cw).sigma fun z =>
            ((G.neighborFinset z).erase cw.1).sigma fun z₁ =>
              nbStartAvoid G 1 z₁ z
    have hT1_le : T1.card ≤ 64 * simpleCycleWalkCount G 7 := by
      rw [Finset.card_sigma]
      have hk : ∀ _k : Fin 16,
          (CycSet7.sigma fun cw => (ExtNb cw).sigma fun z =>
            ((G.neighborFinset z).erase cw.1).sigma fun z₁ => nbStartAvoid G 1 z₁ z).card ≤
          4 * CycSet7.card := by
        intro _
        rw [Finset.card_sigma]
        calc (∑ cw ∈ CycSet7, ((ExtNb cw).sigma fun z =>
                ((G.neighborFinset z).erase cw.1).sigma fun z₁ => nbStartAvoid G 1 z₁ z).card)
            ≤ ∑ _cw ∈ CycSet7, 4 := by
              refine Finset.sum_le_sum fun cw hcw => ?_
              have hcyc_cw : cw.2.IsCycle := by
                simp only [CycSet7, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter] at hcw
                exact hcw.2.2
              have hExt1 := cubic_cycle_ext_neighbor_card_local G hreg cw.2 hcyc_cw
              rw [Finset.card_sigma]
              calc (∑ z ∈ ExtNb cw, (((G.neighborFinset z).erase cw.1).sigma fun z₁ => nbStartAvoid G 1 z₁ z).card)
                  ≤ ∑ _z ∈ ExtNb cw, 4 := by
                    refine Finset.sum_le_sum fun z hz => ?_
                    have hzw : G.Adj z cw.1 :=
                      ((G.mem_neighborFinset cw.1 z).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).symm
                    rw [Finset.card_sigma]
                    calc (∑ z₁ ∈ (G.neighborFinset z).erase cw.1, (nbStartAvoid G 1 z₁ z).card)
                        ≤ ∑ _z₁ ∈ (G.neighborFinset z).erase cw.1, 2 := by
                          refine Finset.sum_le_sum fun z₁ hz₁ => ?_
                          have hz1z : G.Adj z₁ z :=
                            ((G.mem_neighborFinset z z₁).mp (Finset.mem_erase.mp hz₁).2).symm
                          simpa using nbStartAvoid_card_le G hreg 1 z₁ z hz1z
                      _ = ((G.neighborFinset z).erase cw.1).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
                      _ = 4 := by
                          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset z cw.1).mpr hzw),
                              G.card_neighborFinset_eq_degree, hreg z]
                _ = (ExtNb cw).card * 4 := by rw [Finset.sum_const, smul_eq_mul]
                _ = 4 := by rw [hExt1, one_mul]
          _ = 4 * CycSet7.card := by simp [Finset.sum_const, mul_comm]
      calc (∑ k : Fin 16, _) ≤ ∑ _k : Fin 16, 4 * CycSet7.card := Finset.sum_le_sum fun k _ => hk k
        _ = 64 * simpleCycleWalkCount G 7 := by simp [Finset.sum_const, hCyc7_card]; ring
    have hex1 : ∀ x ∈ S1, ∃ (k : Fin 16) (w z : V) (c : G.Walk w w) (c' : G.Walk z z)
        (hwz : G.Adj w z),
        ⟨w, c⟩ ∈ CycSet7 ∧ z ∈ ExtNb ⟨w, c⟩ ∧
        ⟨z, c'⟩ ∈ CycSet7 ∧ w ∈ ExtNb ⟨z, c'⟩ ∧
        (rot1 (G := G))^[k.1] x = ⟨w, c.append (Walk.cons hwz (c'.append (.cons hwz.symm .nil)))⟩ := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hxP := (Finset.mem_filter.mp hx).2
      simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
        nbWalks, mem_finsetWalkLength_iff] at hxS
      obtain ⟨k, hk, c, q, hsp, hc_cyc, hc_len, hq_pos, hqsnd, hqrev, hqend⟩ := hxP
      have hq_len : q.length = 9 := by
        have hl := rot1_iterate_length_local k x
        rw [hxS.1.1, hsp, Walk.length_append, hc_len] at hl; omega
      cases q with
      | nil => simp at hq_pos
      | cons hwz qrest =>
          rename_i z
          simp only [Walk.snd_cons] at hqsnd hqrev hqend
          obtain ⟨z', c', last, hqsplit, hc'_len⟩ := walk_split_at_local G 7 qrest (by simp at hq_len; omega)
          have hlast_len : last.length = 1 := by
            have := congrArg Walk.length hqsplit; rw [Walk.length_append] at this; simp at hq_len; omega
          cases last with
          | nil => simp at hlast_len
          | cons hlast rnil =>
              cases rnil with
              | cons _ _ => simp at hlast_len
              | nil =>
                  have hz'_eq : z' = z := by
                    have hr : (Walk.cons hwz qrest).reverse.snd = z' := by
                      rw [hqsplit, Walk.reverse_cons, Walk.reverse_append]
                      simp [Walk.cons_append]
                    rw [← hr]; exact hqend
                  subst z'
                  have hnb_y : IsNonBacktracking ((rot1 (G := G))^[k] x).2 :=
                    isNonBacktracking_of_append_left (rot1_iterate_cnb_local k hxS.2.1)
                  have hnb_q : IsNonBacktracking (Walk.cons hwz qrest) :=
                    isNonBacktracking_of_append_right (hsp ▸ hnb_y)
                  have hnb_qrest : IsNonBacktracking qrest :=
                    isNonBacktracking_of_append_right (p := .cons hwz .nil) (q := qrest) hnb_q
                  have hnb_c' : IsNonBacktracking c' :=
                    isNonBacktracking_of_append_left (hqsplit ▸ hnb_qrest)
                  have hc'_snd : c'.snd ≠ ((rot1 (G := G))^[k] x).1 := by
                    have h1 := rev_snd_ne_snd_of_nb_append_local (.cons hwz .nil) qrest hnb_q (by simp) (by simp at hq_len; omega)
                    have h2 : qrest.snd = c'.snd := by
                      rw [hqsplit]; cases c' with | nil => simp at hc'_len | cons _ _ => simp [Walk.cons_append]
                    rw [← h2]; exact Ne.symm (by simpa using h1)
                  have hc'_rev : c'.reverse.snd ≠ ((rot1 (G := G))^[k] x).1 := by
                    exact rev_snd_ne_snd_of_nb_append_local c' (.cons hlast .nil) (hqsplit ▸ hnb_qrest)
                      (by omega) (by simp)
                  have hc'_nd : c'.support.tail.Nodup := by
                    by_contra hnd
                    obtain ⟨u, w₁, w₂, w₃, hceq, _, hw₂⟩ := exists_split_of_not_nodup_support_tail_local c' hnd
                    have hnb2 : IsNonBacktracking w₂ :=
                      isNonBacktracking_of_append_left (isNonBacktracking_of_append_right (hceq ▸ hnb_c'))
                    have hl2 : w₂.length < 7 := by
                      have := congrArg Walk.length hceq; simp only [Walk.length_append] at this; omega
                    have hge := girth_le_length_of_nonBacktracking_closed hg _ w₂ rfl hw₂ hnb2
                    omega
                  have hc'_cyc : c'.IsCycle := isCycle_of_nb_nodup_tail_local c' hnb_c' (by omega) hc'_nd
                  have hmem_c : (⟨_, c⟩ : (v : V) × G.Walk v v) ∈ CycSet7 := hmem_Cyc7 c hc_cyc hc_len
                  have hmem_c' : (⟨z, c'⟩ : (v : V) × G.Walk v v) ∈ CycSet7 := hmem_Cyc7 c' hc'_cyc hc'_len
                  have hz_ext : z ∈ ExtNb ⟨_, c⟩ := by
                    simp only [ExtNb, Finset.mem_erase, G.mem_neighborFinset]
                    exact ⟨hqrev, hqsnd, hwz⟩
                  have hw_ext : ((rot1 (G := G))^[k] x).1 ∈ ExtNb ⟨z, c'⟩ := by
                    simp only [ExtNb, Finset.mem_erase, G.mem_neighborFinset]
                    exact ⟨Ne.symm hc'_rev, Ne.symm hc'_snd, hwz.symm⟩
                  have hrot_eq : (rot1 (G := G))^[k] x =
                      ⟨_, c.append (Walk.cons hwz (c'.append (.cons hwz.symm .nil)))⟩ :=
                    Sigma.ext rfl (heq_of_eq (by rw [hsp, hqsplit]))
                  exact ⟨⟨k, hk⟩, _, z, c, c', hwz, hmem_c, hz_ext, hmem_c', hw_ext, hrot_eq⟩
    choose fk fw fz fc fc' fhwz fhc_m fhz_m fhc'_m fhw_m fhrot using hex1
    have h2 : 2 * S1.card ≤ T1.card := by
      have hcard_prod : (S1 ×ˢ (Finset.univ : Finset (Fin 2))).card = 2 * S1.card := by
        rw [Finset.card_product]; simp [mul_comm]
      rw [← hcard_prod]
      have hex_pair2 : ∀ p, ∀ hp : p ∈ S1 ×ˢ (Finset.univ : Finset (Fin 2)),
          ∃ y ∈ T1,
            y.1.1 = (if p.2 = 0 then (fk p.1 (Finset.mem_product.mp hp).1).1
                     else ((fk p.1 (Finset.mem_product.mp hp).1).1 + 8) % 16) ∧
            ∃ (hw : ((rot1 (G := G))^[y.1.1] p.1).1 = y.2.1.1)
              (hwz : G.Adj y.2.1.1 y.2.2.1)
              (hz1 : G.Adj y.2.2.1 y.2.2.2.1)
              (hz2 : V) (hz2_mem : hz2 ∈ ((G.neighborFinset y.2.2.1).erase y.2.1.1).erase y.2.2.2.1)
              (qt : G.Walk y.2.2.2.2.1 hz2),
              qt ∈ nbWalks G 4 y.2.2.2.2.1 hz2 ∧
              ((rot1 (G := G))^[y.1.1] p.1).2 =
                hw ▸ (y.2.1.2.append (Walk.cons hwz
                  ((Walk.cons hz1 (y.2.2.2.2.2.append (qt.append (.cons ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz2_mem).2).2).symm .nil)))).append
                    (.cons hwz.symm .nil)))) := by
        have unpack : ∀ (x : (v : V) × G.Walk v v) (k : Fin 16) (w z : V)
            (c : G.Walk w w) (c' : G.Walk z z) (hwz : G.Adj w z),
            ⟨w, c⟩ ∈ CycSet7 → z ∈ ExtNb ⟨w, c⟩ → ⟨z, c'⟩ ∈ CycSet7 → w ∈ ExtNb ⟨z, c'⟩ →
            (rot1 (G := G))^[k.1] x = ⟨w, c.append (Walk.cons hwz (c'.append (.cons hwz.symm .nil)))⟩ →
            ∃ y ∈ T1,
              y.1.1 = k.1 ∧
              ∃ (hw : ((rot1 (G := G))^[y.1.1] x).1 = y.2.1.1)
                (hwz' : G.Adj y.2.1.1 y.2.2.1)
                (hz1 : G.Adj y.2.2.1 y.2.2.2.1)
                (hz2 : V) (hz2_mem : hz2 ∈ ((G.neighborFinset y.2.2.1).erase y.2.1.1).erase y.2.2.2.1)
                (qt : G.Walk y.2.2.2.2.1 hz2),
                qt ∈ nbWalks G 4 y.2.2.2.2.1 hz2 ∧
                ((rot1 (G := G))^[y.1.1] x).2 =
                  hw ▸ (y.2.1.2.append (Walk.cons hwz'
                    ((Walk.cons hz1 (y.2.2.2.2.2.append (qt.append (.cons ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz2_mem).2).2).symm .nil)))).append
                      (.cons hwz'.symm .nil)))) := by
          intro x k w z c c' hwz hc_m hz_m hc'_m hw_m hrot
          have hc'_info := hc'_m
          simp only [CycSet7, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
            nbWalks, mem_finsetWalkLength_iff] at hc'_info
          cases c' with
          | nil => simp at hc'_info
          | cons hz1 r1 =>
              rename_i z₁
              obtain ⟨u, qmid, r2, hr1_eq, hqmid_len⟩ := walk_split_at_local G 1 r1 (by simp at hc'_info; omega)
              obtain ⟨z₂, qt, last, hr2_eq, hqt_len⟩ := walk_split_at_local G 4 r2 (by
                have := congrArg Walk.length hr1_eq; rw [Walk.length_append] at this; simp at hc'_info; omega)
              have hlast_len : last.length = 1 := by
                have h1 := congrArg Walk.length hr1_eq
                have h2 := congrArg Walk.length hr2_eq
                rw [Walk.length_append] at h1 h2; simp at hc'_info; omega
              cases last with
              | nil => simp at hlast_len
              | cons hlast rnil =>
                  cases rnil with
                  | cons _ _ => simp at hlast_len
                  | nil =>
                      have hnb_r1 : IsNonBacktracking r1 :=
                        isNonBacktracking_of_append_right (p := .cons hz1 .nil) (q := r1) hc'_info.1.2
                      have hnb_qmid : IsNonBacktracking qmid :=
                        isNonBacktracking_of_append_left (hr1_eq ▸ hnb_r1)
                      have hnb_r2 : IsNonBacktracking r2 :=
                        isNonBacktracking_of_append_right (hr1_eq ▸ hnb_r1)
                      have hnb_qt : IsNonBacktracking qt :=
                        isNonBacktracking_of_append_left (hr2_eq ▸ hnb_r2)
                      have hz1_ne_w : z₁ ≠ w := by
                        simp only [ExtNb, Finset.mem_erase, Walk.snd_cons] at hw_m
                        exact Ne.symm hw_m.2.1
                      have hz2_eq_rev : z₂ = (Walk.cons hz1 r1).reverse.snd := by
                        rw [hr1_eq, hr2_eq, Walk.reverse_cons, Walk.reverse_append, Walk.reverse_append]
                        simp [Walk.cons_append]
                      have hz2_ne_w : z₂ ≠ w := by
                        simp only [ExtNb, Finset.mem_erase] at hw_m
                        rw [hz2_eq_rev]; exact Ne.symm hw_m.1
                      have hz2_ne_z1 : z₂ ≠ z₁ := by
                        rw [hz2_eq_rev]
                        simpa [Walk.snd_cons] using rev_snd_ne_snd_of_nb_append_local (.cons hz1 r1) (.cons hz1 r1) hc'_info.2.1
                          (by simp) (by simp)
                      have hz1_mem : z₁ ∈ (G.neighborFinset z).erase w :=
                        Finset.mem_erase.mpr ⟨hz1_ne_w, (G.mem_neighborFinset z z₁).mpr hz1⟩
                      have hz2_mem : z₂ ∈ ((G.neighborFinset z).erase w).erase z₁ :=
                        Finset.mem_erase.mpr ⟨hz2_ne_z1, Finset.mem_erase.mpr ⟨hz2_ne_w, (G.mem_neighborFinset z z₂).mpr hlast.symm⟩⟩
                      have hqmid_mem : (⟨u, qmid⟩ : (u : V) × G.Walk z₁ u) ∈ nbStartAvoid G 1 z₁ z := by
                        simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
                          true_and, nbWalks, mem_finsetWalkLength_iff]
                        refine ⟨⟨hqmid_len, hnb_qmid⟩, Or.inr ?_⟩
                        cases qmid with
                        | nil => simp at hqmid_len
                        | cons _ _ =>
                            rw [hr1_eq, Walk.cons_append] at hc'_info
                            simpa [Walk.snd_cons] using Ne.symm hc'_info.1.2.1
                      let y : (k : Fin 16) × (cw : (w : V) × G.Walk w w) × (z : V) × (z₁ : V) × ((u : V) × G.Walk z₁ u) :=
                        ⟨k, ⟨⟨w, c⟩, ⟨z, ⟨z₁, ⟨u, qmid⟩⟩⟩⟩⟩
                      have hy_mem : y ∈ T1 := by
                        simp only [y, T1, Finset.mem_sigma, Finset.mem_univ, true_and]
                        exact ⟨hc_m, hz_m, hz1_mem, hqmid_mem⟩
                      refine ⟨y, hy_mem, rfl, ?_⟩
                      rcases hrx : (rot1 (G := G))^[k.1] x with ⟨vx, px⟩
                      rw [hrx] at hrot
                      simp only [Sigma.mk.inj_iff] at hrot
                      rcases hrot with ⟨rfl, hpx⟩
                      refine ⟨rfl, hwz, hz1, z₂, hz2_mem, qt,
                        by simp [nbWalks, mem_finsetWalkLength_iff, hqt_len, hnb_qt], ?_⟩
                      have hpx' := eq_of_heq hpx
                      simp only [y]
                      rw [hpx', hr1_eq, hr2_eq]
        rintro ⟨x, b⟩ hp
        have hx : x ∈ S1 := (Finset.mem_product.mp hp).1
        fin_cases b
        · simp only [Fin.zero_eta, ↓reduceIte]
          exact unpack x (fk x hx) (fw x hx) (fz x hx) (fc x hx) (fc' x hx) (fhwz x hx)
            (fhc_m x hx) (fhz_m x hx) (fhc'_m x hx) (fhw_m x hx) (fhrot x hx)
        · have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [Fin.mk_one, h10, ↓reduceIte]
          let k2 : Fin 16 := ⟨((fk x hx).1 + 8) % 16, Nat.mod_lt _ (by decide)⟩
          have hxS := (Finset.mem_filter.mp hx).1
          simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
            nbWalks, mem_finsetWalkLength_iff] at hxS
          have hrot_mod : (rot1 (G := G))^[k2.1] x = (rot1 (G := G))^[((fk x hx).1 + 8)] x := by
            have hdiv : (fk x hx).1 + 8 = k2.1 + 16 * (((fk x hx).1 + 8) / 16) := (Nat.mod_add_div _ 16).symm
            have h16 : (rot1 (G := G))^[16] x = x := by
              rw [← hxS.1.1]; exact rot1_iterate_self_local x.2
            have hmul : ∀ t : ℕ, (rot1 (G := G))^[16 * t] x = x := by
              intro t
              induction t with
              | zero => simp
              | succ t iht =>
                  rw [Nat.mul_succ, Function.iterate_add_apply, h16, iht]
            conv_rhs => rw [hdiv, Function.iterate_add_apply, hmul]
          have hc_len : (fc x hx).length = 7 := by
            have hm := fhc_m x hx
            simp only [CycSet7, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
              nbWalks, mem_finsetWalkLength_iff] at hm
            exact hm.1.1
          have hrot2 : (rot1 (G := G))^[k2.1] x =
              ⟨fz x hx, (fc' x hx).append (Walk.cons (fhwz x hx).symm ((fc x hx).append (.cons (fhwz x hx) .nil)))⟩ := by
            rw [hrot_mod, add_comm, Function.iterate_add_apply, fhrot x hx]
            have ha_len : ((fc x hx).append (.cons (fhwz x hx) .nil)).length = 8 := by simp [hc_len]
            have hsplit : (fc x hx).append (Walk.cons (fhwz x hx) ((fc' x hx).append (.cons (fhwz x hx).symm .nil))) =
                ((fc x hx).append (.cons (fhwz x hx) .nil)).append ((fc' x hx).append (.cons (fhwz x hx).symm .nil)) := by
              simp [← Walk.append_assoc, Walk.cons_append]
            rw [hsplit, ← ha_len, rot1_iterate_append_local]
            congr 1; simp [← Walk.append_assoc, Walk.cons_append]
          exact unpack x k2 (fz x hx) (fw x hx) (fc' x hx) (fc x hx) (fhwz x hx).symm
            (fhc'_m x hx) (fhw_m x hx) (fhc_m x hx) (fhz_m x hx) hrot2
      choose f2 hf2_mem hf2_k hf2_rec using hex_pair2
      by_cases hne : (S1 ×ˢ (Finset.univ : Finset (Fin 2))).Nonempty
      · obtain ⟨p0, hp0⟩ := hne
        refine Finset.card_le_card_of_injOn
          (fun p => if hp : p ∈ S1 ×ˢ (Finset.univ : Finset (Fin 2)) then f2 p hp else f2 p0 hp0)
          (fun p hp => by
            simp only [Finset.mem_coe] at hp ⊢
            simp only [hp, ↓reduceDIte]
            exact hf2_mem p hp)
          (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        simp only [Finset.mem_coe] at hp₁ hp₂
        simp only [hp₁, hp₂, ↓reduceDIte] at heq
        obtain ⟨hw1, hwz1, hz1_1, hz2_1, hz2_m1, qt1, hqt1, heq1⟩ := hf2_rec p₁ hp₁
        obtain ⟨hw2, hwz2, hz1_2, hz2_2, hz2_m2, qt2, hqt2, heq2⟩ := hf2_rec p₂ hp₂
        have hx_eq : p₁.1 = p₂.1 := by
          have hrot_eq : (rot1 (G := G))^[((f2 p₁ hp₁).1 : ℕ)] p₁.1 =
              (rot1 (G := G))^[((f2 p₁ hp₁).1 : ℕ)] p₂.1 := by
            have hy1_mem := hf2_mem p₁ hp₁
            have hsame := heq
            generalize f2 p₁ hp₁ = y₁ at hy1_mem hw1 hwz1 hz1_1 hz2_1 hz2_m1 qt1 hqt1 heq1 hsame
            generalize f2 p₂ hp₂ = y₂ at hw2 hwz2 hz1_2 hz2_2 hz2_m2 qt2 hqt2 heq2 hsame
            subst hsame
            have hz2_eq : hz2_1 = hz2_2 := by
              have hcard1 : (((G.neighborFinset y₁.2.2.1).erase y₁.2.1.1).erase y₁.2.2.2.1).card = 1 := by
                have hne_zw : y₁.2.2.2.1 ≠ y₁.2.1.1 := by
                  exact (Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hy1_mem).2).2).2).1).1
                have hm1 : y₁.2.1.1 ∈ G.neighborFinset y₁.2.2.1 := (G.mem_neighborFinset _ _).mpr hwz1.symm
                have hm2 : y₁.2.2.2.1 ∈ (G.neighborFinset y₁.2.2.1).erase y₁.2.1.1 :=
                  Finset.mem_erase.mpr ⟨hne_zw, (G.mem_neighborFinset _ _).mpr hz1_1⟩
                rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
                    G.card_neighborFinset_eq_degree, hreg]
              rw [Finset.card_eq_one] at hcard1
              obtain ⟨a0, ha0⟩ := hcard1
              rw [ha0, Finset.mem_singleton] at hz2_m1 hz2_m2
              exact hz2_m1.trans hz2_m2.symm
            subst hz2_eq
            have hqt_eq : qt1 = qt2 := by
              have hcard := nbWalks_four_card_le_one_of_girth7_noC8 hg hno8 y₁.2.2.2.2.1 hz2_1
              rw [Finset.card_le_one] at hcard
              exact hcard qt1 hqt1 qt2 hqt2
            subst hqt_eq
            generalize (rot1 (G := G))^[y₁.1.1] p₁.1 = r₁ at hw1 heq1
            generalize (rot1 (G := G))^[y₁.1.1] p₂.1 = r₂ at hw2 heq2
            rcases r₁ with ⟨v₁, w₁⟩; rcases r₂ with ⟨v₂, w₂⟩
            dsimp only at hw1 hw2 heq1 heq2
            subst hw1; subst hw2
            exact congrArg (Sigma.mk y₁.2.1.1) (heq1.trans heq2.symm)
          exact (rot1_injective_local.iterate (f2 p₁ hp₁).1.1) hrot_eq
        have hb_eq : p₁.2 = p₂.2 := by
          have hk1 := hf2_k p₁ hp₁
          have hk2 := hf2_k p₂ hp₂
          have hkeq : (f2 p₁ hp₁).1.1 = (f2 p₂ hp₂).1.1 := by rw [heq]
          rw [hk1, hk2] at hkeq
          rcases p₁ with ⟨x₁, b₁⟩; rcases p₂ with ⟨x₂, b₂⟩
          simp only at hx_eq hkeq ⊢
          subst hx_eq
          have hlt := (fk x₁ (Finset.mem_product.mp hp₁).1).2
          fin_cases b₁ <;> fin_cases b₂
          · rfl
          · have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte] at hkeq
            omega
          · have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [Fin.zero_eta, Fin.mk_one, h10, ↓reduceIte] at hkeq
            omega
          · rfl
        exact Prod.ext hx_eq hb_eq
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    omega
  have hS2_le : S2.card ≤ (48 + 16 * bA) * simpleCycleWalkCount G 7 := by
    have hsplit4 : ∀ {w : V} (c : G.Walk w w), c.length = 7 →
        ∃ (u₁ u₂ u₃ u₄ : V) (h1 : G.Adj w u₁) (h2 : G.Adj u₁ u₂) (h3 : G.Adj u₂ u₃) (h4 : G.Adj u₃ u₄)
          (c_rem : G.Walk u₄ w),
          c.reverse = Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 c_rem))) ∧ c_rem.length = 3 := by
      intro w c hlen
      have hrl : c.reverse.length = 7 := by simpa using hlen
      cases hr : c.reverse with
      | nil => simp [hr] at hrl
      | cons h1 r1 =>
          cases r1 with
          | nil => simp [hr] at hrl
          | cons h2 r2 =>
              cases r2 with
              | nil => simp [hr] at hrl
              | cons h3 r3 =>
                  cases r3 with
                  | nil => simp [hr] at hrl
                  | cons h4 c_rem =>
                      exact ⟨_, _, _, _, h1, h2, h3, h4, c_rem, rfl, by simp [hr] at hrl; omega⟩
    let PA (x : (v : V) × G.Walk v v) : Prop :=
      ∃ (k : ℕ), k < 16 ∧
        let y := (rot1 (G := G))^[k] x
        ∃ (c q : G.Walk y.1 y.1) (z u₁ u₁e z_i v_j : V)
          (hwz : G.Adj y.1 z) (hzi : G.Adj z z_i) (hvj : G.Adj v_j u₁e) (hu1e : G.Adj u₁e u₁) (hu1 : G.Adj u₁ y.1)
          (qt : G.Walk z_i v_j),
          y.2 = c.append q ∧ ⟨y.1, c⟩ ∈ CycSet7 ∧ z ∈ ExtNb ⟨y.1, c⟩ ∧
          u₁ = c.reverse.snd ∧
          u₁e ∈ ((G.neighborFinset u₁).erase y.1).erase (c.reverse.getVert 2) ∧
          z_i ∈ (G.neighborFinset z).erase y.1 ∧
          v_j ∈ (G.neighborFinset u₁e).erase u₁ ∧
          qt ∈ nbWalks G 4 z_i v_j ∧ z ∉ qt.support ∧ u₁e ∉ qt.support ∧
          q = Walk.cons hwz (Walk.cons hzi (qt.append (Walk.cons hvj (Walk.cons hu1e (.cons hu1 .nil)))))
    let PB (x : (v : V) × G.Walk v v) : Prop :=
      ∃ (k : ℕ), k < 16 ∧
        let y := (rot1 (G := G))^[k] x
        ∃ (c q : G.Walk y.1 y.1) (z u₁ u₂ u₂e z_i : V)
          (hwz : G.Adj y.1 z) (hzi : G.Adj z z_i) (hu2e : G.Adj u₂e u₂) (hu2 : G.Adj u₂ u₁) (hu1 : G.Adj u₁ y.1)
          (qt : G.Walk z_i u₂e),
          y.2 = c.append q ∧ ⟨y.1, c⟩ ∈ CycSet7 ∧ z ∈ ExtNb ⟨y.1, c⟩ ∧
          u₁ = c.reverse.snd ∧ u₂ = c.reverse.getVert 2 ∧
          u₂e ∈ ((G.neighborFinset u₂).erase u₁).erase (c.reverse.getVert 3) ∧
          z_i ∈ (G.neighborFinset z).erase y.1 ∧
          qt ∈ nbWalks G 4 z_i u₂e ∧
          q = Walk.cons hwz (Walk.cons hzi (qt.append (Walk.cons hu2e (Walk.cons hu2 (.cons hu1 .nil)))))
    let PC (x : (v : V) × G.Walk v v) : Prop :=
      ∃ (k : ℕ), k < 16 ∧
        let y := (rot1 (G := G))^[k] x
        ∃ (c q : G.Walk y.1 y.1) (z u₁ u₂ u₃ u₃e : V)
          (hwz : G.Adj y.1 z) (hu3e : G.Adj u₃e u₃) (hu3 : G.Adj u₃ u₂) (hu2 : G.Adj u₂ u₁) (hu1 : G.Adj u₁ y.1)
          (qt : G.Walk z u₃e),
          y.2 = c.append q ∧ ⟨y.1, c⟩ ∈ CycSet7 ∧ z ∈ ExtNb ⟨y.1, c⟩ ∧
          u₁ = c.reverse.snd ∧ u₂ = c.reverse.getVert 2 ∧ u₃ = c.reverse.getVert 3 ∧
          u₃e ∈ ((G.neighborFinset u₃).erase u₂).erase (c.reverse.getVert 4) ∧
          qt ∈ nbWalks G 4 z u₃e ∧
          q = Walk.cons hwz (qt.append (Walk.cons hu3e (Walk.cons hu3 (Walk.cons hu2 (.cons hu1 .nil)))))
    let SA := S2.filter PA
    let SB := S2.filter PB
    let SC := S2.filter PC
    have hS2_cov : S2 ⊆ SA ∪ SB ∪ SC := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hxP := (Finset.mem_filter.mp hx).2
      simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
        nbWalks, mem_finsetWalkLength_iff] at hxS
      obtain ⟨k, hk, c, q, hsp, hc_cyc, hc_len, hq_pos, hqsnd, hqrev, hqend⟩ := hxP
      have hq_len : q.length = 9 := by
        have hl := rot1_iterate_length_local k x
        rw [hxS.1.1, hsp, Walk.length_append, hc_len] at hl; omega
      have hnb_y : IsNonBacktracking ((rot1 (G := G))^[k] x).2 :=
        isNonBacktracking_of_append_left (rot1_iterate_cnb_local k hxS.2.1)
      have hnb_q : IsNonBacktracking q := isNonBacktracking_of_append_right (hsp ▸ hnb_y)
      have hcyc_q : IsCyclicallyNonBacktracking q :=
        isNonBacktracking_append_of_ne_local q q hnb_q hnb_q (by omega) (by omega)
          (by rw [hqend]; exact Ne.symm hqrev)
      have hq_cyc : q.IsCycle :=
        tailless_nonBacktracking_lt_two_girth_isCycle hg q hcyc_q (by omega) (by omega)
      have hmem_c : (⟨_, c⟩ : (v : V) × G.Walk v v) ∈ CycSet7 := hmem_Cyc7 c hc_cyc hc_len
      have hz_ext : q.snd ∈ ExtNb ⟨_, c⟩ := by
        have hadj : G.Adj ((rot1 (G := G))^[k] x).1 q.snd := by
          cases q with | nil => simp at hq_pos | cons h _ => simp only [Walk.snd_cons]; exact h
        simp only [ExtNb, Finset.mem_erase, G.mem_neighborFinset]
        exact ⟨hqrev, hqsnd, hadj⟩
      obtain ⟨u₁, u₂, u₃, u₄, hc1, hc2, hc3, hc4, c_rem, hcrev, hcrem_len⟩ := hsplit4 c hc_len
      have hu1_eq : u₁ = c.reverse.snd := by rw [hcrev]; rfl
      have hu2_eq : u₂ = c.reverse.getVert 2 := by rw [hcrev]; rfl
      have hu3_eq : u₃ = c.reverse.getVert 3 := by rw [hcrev]; rfl
      have hu4_eq : u₄ = c.reverse.getVert 4 := by rw [hcrev]; simp [Walk.getVert]
      have hqrl : q.reverse.length = 9 := by simpa using hq_len
      cases hqr : q.reverse with
      | nil => simp [hqr] at hqrl
      | cons hq1 qr1 =>
          rename_i v₁
          have hv1_eq : v₁ = u₁ := by
            have : q.reverse.snd = v₁ := by rw [hqr]; simp
            rw [← this, hqend, hu1_eq]
          subst v₁
          cases qr1 with
          | nil => simp [hqr] at hqrl
          | cons hq2 qr2 =>
              rename_i v₂
              have hqrev_nb : IsNonBacktracking q.reverse := isNonBacktracking_reverse_local hnb_q
              rw [hqr] at hqrev_nb
              by_cases hv2 : v₂ = u₂
              · subst v₂
                cases qr2 with
                | nil => simp [hqr] at hqrl
                | cons hq3 qr3 =>
                    rename_i v₃
                    by_cases hv3 : v₃ = u₃
                    · subst v₃
                      cases qr3 with
                      | nil => simp [hqr] at hqrl
                      | cons hq4 q_rem =>
                          rename_i v₄
                          by_cases hv4 : v₄ = u₄
                          · subst v₄
                            exfalso
                            have hcrev_nb : IsNonBacktracking c.reverse :=
                              isNonBacktracking_reverse_local (isNonBacktracking_of_isTrail_local c hc_cyc.isTrail)
                            rw [hcrev] at hcrev_nb
                            have hcrem_nb : IsNonBacktracking c_rem.reverse :=
                              isNonBacktracking_reverse_local (isNonBacktracking_of_append_right
                                (p := Walk.cons hc1 (Walk.cons hc2 (Walk.cons hc3 (Walk.cons hc4 .nil)))) (q := c_rem)
                                (by simpa [Walk.cons_append] using hcrev_nb))
                            have hqrem_nb : IsNonBacktracking q_rem.reverse :=
                              isNonBacktracking_reverse_local (isNonBacktracking_of_append_right
                                (p := Walk.cons hq1 (Walk.cons hq2 (Walk.cons hq3 (Walk.cons hq4 .nil)))) (q := q_rem)
                                (by simpa [Walk.cons_append] using hqrev_nb))
                            have hcsnd : c_rem.reverse.snd = c.snd := by
                              have h1 : c = c_rem.reverse.append (Walk.cons hc4.symm (Walk.cons hc3.symm (Walk.cons hc2.symm (.cons hc1.symm .nil)))) := by
                                have := congrArg Walk.reverse hcrev
                                simpa [Walk.reverse_cons, ← Walk.append_assoc, Walk.cons_append] using this
                              rw [h1]
                              cases hrr : c_rem.reverse with
                              | nil => have hl := congrArg Walk.length hrr; rw [Walk.length_reverse, Walk.length_nil] at hl; omega
                              | cons _ _ => simp [Walk.cons_append]
                            have hqsnd' : q_rem.reverse.snd = q.snd := by
                              have h1 : q = q_rem.reverse.append (Walk.cons hq4.symm (Walk.cons hq3.symm (Walk.cons hq2.symm (.cons hq1.symm .nil)))) := by
                                have := congrArg Walk.reverse hqr
                                simpa [Walk.reverse_cons, ← Walk.append_assoc, Walk.cons_append] using this
                              rw [h1]
                              cases hrr : q_rem.reverse with
                              | nil => have hl := congrArg Walk.length hrr; rw [Walk.length_reverse, Walk.length_nil] at hl; simp [hqr] at hqrl; omega
                              | cons _ _ => simp [Walk.cons_append]
                            exact no_C7_C9_share_four_edges G hg hno8 c_rem.reverse q_rem.reverse
                              (by simpa using hcrem_len) (by simp [hqr] at hqrl; simp; omega)
                              hcrem_nb hqrem_nb (by rw [hqsnd', hcsnd]; exact hqsnd)
                          · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, k, hk, ?_⟩)
                            have hqr_rev : q = q_rem.reverse.append (Walk.cons hq4.symm (Walk.cons hq3.symm (Walk.cons hq2.symm (.cons hq1.symm .nil)))) := by
                              have := congrArg Walk.reverse hqr
                              simpa [Walk.reverse_cons, ← Walk.append_assoc, Walk.cons_append] using this
                            cases hqrr : q_rem.reverse with
                            | nil => have hl := congrArg Walk.length hqrr; rw [Walk.length_reverse, Walk.length_nil] at hl; simp [hqr] at hqrl; omega
                            | cons hwz qt =>
                                rename_i z
                                have hz_eq : z = q.snd := by rw [hqr_rev, hqrr, Walk.cons_append, Walk.snd_cons]
                                have hz_ext' : z ∈ ExtNb ⟨_, c⟩ := hz_eq.symm ▸ hz_ext
                                have hqt_len : qt.length = 4 := by
                                  have hl := congrArg Walk.length hqrr; simp [Walk.length_reverse] at hl; simp [hqr] at hqrl; omega
                                have hqrem_nb0 : IsNonBacktracking q_rem :=
                                  isNonBacktracking_of_append_right
                                    (p := Walk.cons hq1 (Walk.cons hq2 (Walk.cons hq3 (Walk.cons hq4 .nil)))) (q := q_rem)
                                    (by simpa [Walk.cons_append] using hqrev_nb)
                                have hnb_qrr : IsNonBacktracking (Walk.cons hwz qt) :=
                                  hqrr ▸ isNonBacktracking_reverse_local hqrem_nb0
                                have hqt_nb : IsNonBacktracking qt :=
                                  isNonBacktracking_of_append_right (p := .cons hwz .nil) (q := qt) hnb_qrr
                                have hv4_mem : v₄ ∈ ((G.neighborFinset u₃).erase u₂).erase (c.reverse.getVert 4) := by
                                  rw [← hu4_eq]
                                  exact Finset.mem_erase.mpr ⟨hv4, Finset.mem_erase.mpr ⟨Ne.symm hqrev_nb.2.2.1,
                                    (G.mem_neighborFinset u₃ v₄).mpr hq4⟩⟩
                                exact ⟨c, q, z, u₁, u₂, u₃, v₄, hwz, hq4.symm, hq3.symm, hq2.symm, hq1.symm, qt,
                                  hsp, hmem_c, hz_ext', hu1_eq, hu2_eq, hu3_eq, hv4_mem,
                                  by simp [nbWalks, mem_finsetWalkLength_iff, hqt_len, hqt_nb],
                                  by rw [hqr_rev, hqrr, Walk.cons_append]⟩
                    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, k, hk, ?_⟩))
                      have hqr_rev : q = qr3.reverse.append (Walk.cons hq3.symm (Walk.cons hq2.symm (.cons hq1.symm .nil))) := by
                        have := congrArg Walk.reverse hqr
                        simpa [Walk.reverse_cons, ← Walk.append_assoc, Walk.cons_append] using this
                      cases hqrr : qr3.reverse with
                      | nil => have hl := congrArg Walk.length hqrr; rw [Walk.length_reverse, Walk.length_nil] at hl; simp [hqr] at hqrl; omega
                      | cons hwz rmid =>
                          rename_i z
                          have hz_eq : z = q.snd := by rw [hqr_rev, hqrr, Walk.cons_append, Walk.snd_cons]
                          have hz_ext' : z ∈ ExtNb ⟨_, c⟩ := hz_eq.symm ▸ hz_ext
                          cases rmid with
                          | nil => have hl := congrArg Walk.length hqrr; simp [Walk.length_reverse] at hl; simp [hqr] at hqrl; omega
                          | cons hzi qt =>
                              rename_i z_i
                              have hqt_len : qt.length = 4 := by
                                have hl := congrArg Walk.length hqrr; simp [Walk.length_reverse] at hl; simp [hqr] at hqrl; omega
                              have hqr3_nb0 : IsNonBacktracking qr3 :=
                                isNonBacktracking_of_append_right
                                  (p := Walk.cons hq1 (Walk.cons hq2 (Walk.cons hq3 .nil))) (q := qr3)
                                  (by simpa [Walk.cons_append] using hqrev_nb)
                              have hnb_qr3 : IsNonBacktracking (Walk.cons hwz (Walk.cons hzi qt)) :=
                                hqrr ▸ isNonBacktracking_reverse_local hqr3_nb0
                              have hqt_nb : IsNonBacktracking qt :=
                                isNonBacktracking_of_append_right (p := .cons hwz (.cons hzi .nil)) (q := qt) hnb_qr3
                              have hzi_mem : z_i ∈ (G.neighborFinset z).erase ((rot1 (G := G))^[k] x).1 :=
                                Finset.mem_erase.mpr ⟨Ne.symm hnb_qr3.1, (G.mem_neighborFinset z z_i).mpr hzi⟩
                              have hv3_mem : v₃ ∈ ((G.neighborFinset u₂).erase u₁).erase (c.reverse.getVert 3) := by
                                rw [← hu3_eq]
                                exact Finset.mem_erase.mpr ⟨hv3, Finset.mem_erase.mpr ⟨Ne.symm hqrev_nb.2.1,
                                  (G.mem_neighborFinset u₂ v₃).mpr hq3⟩⟩
                              exact ⟨c, q, z, u₁, u₂, v₃, z_i, hwz, hzi, hq3.symm, hq2.symm, hq1.symm, qt,
                                hsp, hmem_c, hz_ext', hu1_eq, hu2_eq, hv3_mem, hzi_mem,
                                by simp [nbWalks, mem_finsetWalkLength_iff, hqt_len, hqt_nb],
                                by rw [hqr_rev, hqrr, Walk.cons_append, Walk.cons_append]⟩
              · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, k, hk, ?_⟩))
                cases qr2 with
                | nil => simp [hqr] at hqrl
                | cons hq3 qr3 =>
                    rename_i v_j
                    have hqr_rev : q = qr3.reverse.append (Walk.cons hq3.symm (Walk.cons hq2.symm (.cons hq1.symm .nil))) := by
                      have := congrArg Walk.reverse hqr
                      simpa [Walk.reverse_cons, ← Walk.append_assoc, Walk.cons_append] using this
                    cases hqrr : qr3.reverse with
                    | nil => have hl := congrArg Walk.length hqrr; rw [Walk.length_reverse, Walk.length_nil] at hl; simp [hqr] at hqrl; omega
                    | cons hwz rmid =>
                        rename_i z
                        have hz_eq : z = q.snd := by rw [hqr_rev, hqrr, Walk.cons_append, Walk.snd_cons]
                        have hz_ext' : z ∈ ExtNb ⟨_, c⟩ := hz_eq.symm ▸ hz_ext
                        cases rmid with
                        | nil => have hl := congrArg Walk.length hqrr; simp [Walk.length_reverse] at hl; simp [hqr] at hqrl; omega
                        | cons hzi qt =>
                            rename_i z_i
                            have hqt_len : qt.length = 4 := by
                              have hl := congrArg Walk.length hqrr; simp [Walk.length_reverse] at hl; simp [hqr] at hqrl; omega
                            have hqr3_nb0 : IsNonBacktracking qr3 :=
                              isNonBacktracking_of_append_right
                                (p := Walk.cons hq1 (Walk.cons hq2 (Walk.cons hq3 .nil))) (q := qr3)
                                (by simpa [Walk.cons_append] using hqrev_nb)
                            have hnb_qr3 : IsNonBacktracking (Walk.cons hwz (Walk.cons hzi qt)) :=
                              hqrr ▸ isNonBacktracking_reverse_local hqr3_nb0
                            have hqt_nb : IsNonBacktracking qt :=
                              isNonBacktracking_of_append_right (p := .cons hwz (.cons hzi .nil)) (q := qt) hnb_qr3
                            have hzi_mem : z_i ∈ (G.neighborFinset z).erase ((rot1 (G := G))^[k] x).1 :=
                              Finset.mem_erase.mpr ⟨Ne.symm hnb_qr3.1, (G.mem_neighborFinset z z_i).mpr hzi⟩
                            have hvj_mem : v_j ∈ (G.neighborFinset v₂).erase u₁ :=
                              Finset.mem_erase.mpr ⟨Ne.symm hqrev_nb.2.1, (G.mem_neighborFinset v₂ v_j).mpr hq3⟩
                            have hv2_mem : v₂ ∈ ((G.neighborFinset u₁).erase ((rot1 (G := G))^[k] x).1).erase (c.reverse.getVert 2) := by
                              rw [← hu2_eq]
                              exact Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨Ne.symm hqrev_nb.1,
                                (G.mem_neighborFinset u₁ v₂).mpr hq2⟩⟩
                            have hq_eq_full : q = Walk.cons hwz (Walk.cons hzi (qt.append (Walk.cons hq3.symm (Walk.cons hq2.symm (.cons hq1.symm .nil))))) := by
                              rw [hqr_rev, hqrr, Walk.cons_append, Walk.cons_append]
                            have hnd_q := hq_cyc.support_nodup
                            rw [hq_eq_full] at hnd_q
                            simp only [Walk.support_cons, List.tail_cons, List.nodup_cons, Walk.support_append] at hnd_q
                            have hz_not_qt : z ∉ qt.support := fun hm =>
                              hnd_q.1 (List.mem_append_left _ hm)
                            have hv2_not_qt : v₂ ∉ qt.support := fun hm => by
                              have hnd2 := hnd_q.2
                              rw [List.nodup_append] at hnd2
                              have hv2_in_tail : v₂ ∈ (Walk.cons hq3.symm (Walk.cons hq2.symm (.cons hq1.symm .nil))).support.tail := by
                                simp [Walk.support_cons]
                              exact hnd2.2.2 v₂ hm v₂ hv2_in_tail rfl
                            exact ⟨c, q, z, u₁, v₂, z_i, v_j, hwz, hzi, hq3.symm, hq2.symm, hq1.symm, qt,
                              hsp, hmem_c, hz_ext', hu1_eq, hv2_mem, hzi_mem, hvj_mem,
                              by simp [nbWalks, mem_finsetWalkLength_iff, hqt_len, hqt_nb],
                              hz_not_qt, hv2_not_qt, hq_eq_full⟩
    have hcard_erase2 : ∀ (a b d : V), G.Adj a b → G.Adj a d → b ≠ d →
        (((G.neighborFinset a).erase b).erase d).card = 1 := by
      intro a b d hab had hne
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, (G.mem_neighborFinset a d).mpr had⟩),
          Finset.card_erase_of_mem ((G.mem_neighborFinset a b).mpr hab),
          G.card_neighborFinset_eq_degree, hreg a]
    have hSA_le : SA.card ≤ 16 * bA * simpleCycleWalkCount G 7 := by
      let TA :=
        (Finset.univ : Finset (Fin 16)).sigma fun _ =>
          CycSet7.sigma fun cw =>
            (ExtNb cw).sigma fun z =>
              (((G.neighborFinset cw.2.reverse.snd).erase cw.1).erase (cw.2.reverse.getVert 2)).sigma fun u₁e =>
                ((G.neighborFinset z).erase cw.1 ×ˢ (G.neighborFinset u₁e).erase cw.2.reverse.snd).filter fun ab =>
                  ∃ qt : G.Walk ab.1 ab.2, qt ∈ nbWalks G 4 ab.1 ab.2 ∧ z ∉ qt.support ∧ u₁e ∉ qt.support
      have hTA_le : TA.card ≤ 16 * bA * simpleCycleWalkCount G 7 := by
        rw [Finset.card_sigma]
        have hk : ∀ _k : Fin 16,
            (CycSet7.sigma fun cw => (ExtNb cw).sigma fun z =>
              (((G.neighborFinset cw.2.reverse.snd).erase cw.1).erase (cw.2.reverse.getVert 2)).sigma fun u₁e =>
                ((G.neighborFinset z).erase cw.1 ×ˢ (G.neighborFinset u₁e).erase cw.2.reverse.snd).filter fun ab =>
                  ∃ qt : G.Walk ab.1 ab.2, qt ∈ nbWalks G 4 ab.1 ab.2 ∧ z ∉ qt.support ∧ u₁e ∉ qt.support).card ≤
            bA * CycSet7.card := by
          intro _
          rw [Finset.card_sigma]
          calc _ ≤ ∑ _cw ∈ CycSet7, bA := by
                refine Finset.sum_le_sum fun cw hcw => ?_
                have hcw' := hcw
                simp only [CycSet7, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
                  nbWalks, mem_finsetWalkLength_iff] at hcw'
                have hExt1 := cubic_cycle_ext_neighbor_card_local G hreg cw.2 hcw'.2.2
                obtain ⟨u₁, u₂, _, _, hc1, hc2, _, _, _, hcrev, _⟩ := hsplit4 cw.2 hcw'.1.1
                have hu1 : cw.2.reverse.snd = u₁ := by rw [hcrev]; rfl
                have hu2 : cw.2.reverse.getVert 2 = u₂ := by rw [hcrev]; rfl
                have hne12 : cw.1 ≠ u₂ := by
                  have hnb_rev := isNonBacktracking_reverse_local hcw'.1.2
                  rw [hcrev] at hnb_rev; exact hnb_rev.1
                have hU1e : (((G.neighborFinset cw.2.reverse.snd).erase cw.1).erase (cw.2.reverse.getVert 2)).card = 1 := by
                  rw [hu1, hu2]
                  exact hcard_erase2 u₁ cw.1 u₂ hc1.symm hc2 hne12
                rw [Finset.card_sigma]
                calc _ ≤ ∑ _z ∈ ExtNb cw, bA := by
                      refine Finset.sum_le_sum fun z hz => ?_
                      have hzw : G.Adj z cw.1 :=
                        ((G.mem_neighborFinset cw.1 z).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).symm
                      rw [Finset.card_sigma]
                      calc _ ≤ ∑ _u₁e ∈ (((G.neighborFinset cw.2.reverse.snd).erase cw.1).erase (cw.2.reverse.getVert 2)), bA := by
                            refine Finset.sum_le_sum fun u₁e hu₁e => ?_
                            have hu1e_adj : G.Adj u₁e cw.2.reverse.snd :=
                              ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hu₁e).2).2).symm
                            exact hbA z u₁e cw.1 cw.2.reverse.snd hzw hu1e_adj
                        _ = 1 * bA := by rw [Finset.sum_const, smul_eq_mul, hU1e]
                        _ = bA := one_mul _
                  _ = 1 * bA := by rw [Finset.sum_const, smul_eq_mul, hExt1]
                  _ = bA := one_mul _
            _ = bA * CycSet7.card := by simp [Finset.sum_const, mul_comm]
        calc _ ≤ ∑ _k : Fin 16, bA * CycSet7.card := Finset.sum_le_sum fun k _ => hk k
          _ = 16 * bA * simpleCycleWalkCount G 7 := by simp [Finset.sum_const, hCyc7_card]; ring
      have hinjA : SA.card ≤ TA.card := by
        have hexA : ∀ x ∈ SA, ∃ y ∈ TA,
            ∃ (hw : ((rot1 (G := G))^[y.1.1] x).1 = y.2.1.1)
              (hwz : G.Adj y.2.1.1 y.2.2.1)
              (hzi : G.Adj y.2.2.1 y.2.2.2.2.1)
              (hvj : G.Adj y.2.2.2.2.2 y.2.2.2.1)
              (hu1e : G.Adj y.2.2.2.1 y.2.1.2.reverse.snd)
              (hu1 : G.Adj y.2.1.2.reverse.snd y.2.1.1)
              (qt : G.Walk y.2.2.2.2.1 y.2.2.2.2.2),
              qt ∈ nbWalks G 4 y.2.2.2.2.1 y.2.2.2.2.2 ∧
              ((rot1 (G := G))^[y.1.1] x).2 =
                hw ▸ (y.2.1.2.append (Walk.cons hwz (Walk.cons hzi
                  (qt.append (Walk.cons hvj (Walk.cons hu1e (.cons hu1 .nil))))))) := by
          intro x hx
          obtain ⟨k, hk, c, q, z, u₁, u₁e, z_i, v_j, hwz, hzi, hvj, hu1e, hu1, qt,
            hsp, hc_m, hz_m, hu1_eq, hu1e_m, hzi_m, hvj_m, hqt_m, hz_not, hu1e_not, hq_eq⟩ :=
            (Finset.mem_filter.mp hx).2
          subst hu1_eq
          let y : (k : Fin 16) × (cw : (w : V) × G.Walk w w) × (z : V) × (u₁e : V) × (V × V) :=
            ⟨⟨k, hk⟩, ⟨⟨_, c⟩, ⟨z, ⟨u₁e, (z_i, v_j)⟩⟩⟩⟩
          have hy_m : y ∈ TA := by
            simp only [y, TA, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_product]
            exact ⟨hc_m, hz_m, hu1e_m, ⟨hzi_m, hvj_m⟩, qt, hqt_m, hz_not, hu1e_not⟩
          exact ⟨y, hy_m, rfl, hwz, hzi, hvj, hu1e, hu1, qt, hqt_m, by rw [hsp, hq_eq]⟩
        choose fA hfA_m hfA_r using hexA
        by_cases hne : SA.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ SA then fA x hx else fA x0 hx0)
            (fun x hx => by simp only [Finset.mem_coe] at hx ⊢; simp only [hx, ↓reduceDIte]; exact hfA_m x hx)
            (fun x₁ hx₁ x₂ hx₂ heq => ?_)
          simp only [Finset.mem_coe] at hx₁ hx₂
          simp only [hx₁, hx₂, ↓reduceDIte] at heq
          obtain ⟨hw1, hwz1, hzi1, hvj1, hu1e1, hu1_1, qt1, hqt1, heq1⟩ := hfA_r x₁ hx₁
          obtain ⟨hw2, hwz2, hzi2, hvj2, hu1e2, hu1_2, qt2, hqt2, heq2⟩ := hfA_r x₂ hx₂
          have hrot_eq : (rot1 (G := G))^[((fA x₁ hx₁).1 : ℕ)] x₁ =
              (rot1 (G := G))^[((fA x₁ hx₁).1 : ℕ)] x₂ := by
            have hsame := heq
            generalize fA x₁ hx₁ = y₁ at hw1 hwz1 hzi1 hvj1 hu1e1 hu1_1 qt1 hqt1 heq1 hsame
            generalize fA x₂ hx₂ = y₂ at hw2 hwz2 hzi2 hvj2 hu1e2 hu1_2 qt2 hqt2 heq2 hsame
            subst hsame
            have hqt_eq : qt1 = qt2 := by
              have hcard := nbWalks_four_card_le_one_of_girth7_noC8 hg hno8 y₁.2.2.2.2.1 y₁.2.2.2.2.2
              rw [Finset.card_le_one] at hcard; exact hcard qt1 hqt1 qt2 hqt2
            subst hqt_eq
            generalize (rot1 (G := G))^[y₁.1.1] x₁ = r₁ at hw1 heq1
            generalize (rot1 (G := G))^[y₁.1.1] x₂ = r₂ at hw2 heq2
            rcases r₁ with ⟨v₁, w₁⟩; rcases r₂ with ⟨v₂, w₂⟩
            dsimp only at hw1 hw2 heq1 heq2
            subst hw1; subst hw2
            exact congrArg (Sigma.mk y₁.2.1.1) (heq1.trans heq2.symm)
          exact (rot1_injective_local.iterate (fA x₁ hx₁).1.1) hrot_eq
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      exact le_trans hinjA hTA_le
    have hSB_le : SB.card ≤ 32 * simpleCycleWalkCount G 7 := by
      let TB :=
        (Finset.univ : Finset (Fin 16)).sigma fun _ =>
          CycSet7.sigma fun cw =>
            (ExtNb cw).sigma fun z =>
              (((G.neighborFinset (cw.2.reverse.getVert 2)).erase cw.2.reverse.snd).erase (cw.2.reverse.getVert 3)).sigma fun _ =>
                (G.neighborFinset z).erase cw.1
      have hTB_le : TB.card ≤ 32 * simpleCycleWalkCount G 7 := by
        rw [Finset.card_sigma]
        have hk : ∀ _k : Fin 16,
            (CycSet7.sigma fun cw => (ExtNb cw).sigma fun z =>
              (((G.neighborFinset (cw.2.reverse.getVert 2)).erase cw.2.reverse.snd).erase (cw.2.reverse.getVert 3)).sigma fun _ =>
                (G.neighborFinset z).erase cw.1).card ≤ 2 * CycSet7.card := by
          intro _
          rw [Finset.card_sigma]
          calc _ ≤ ∑ _cw ∈ CycSet7, 2 := by
                refine Finset.sum_le_sum fun cw hcw => ?_
                have hcw' := hcw
                simp only [CycSet7, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
                  nbWalks, mem_finsetWalkLength_iff] at hcw'
                have hExt1 := cubic_cycle_ext_neighbor_card_local G hreg cw.2 hcw'.2.2
                obtain ⟨u₁, u₂, u₃, _, _, hc2, hc3, _, _, hcrev, _⟩ := hsplit4 cw.2 hcw'.1.1
                have hu1 : cw.2.reverse.snd = u₁ := by rw [hcrev]; rfl
                have hu2 : cw.2.reverse.getVert 2 = u₂ := by rw [hcrev]; rfl
                have hu3 : cw.2.reverse.getVert 3 = u₃ := by rw [hcrev]; rfl
                have hne13 : u₁ ≠ u₃ := by
                  have hnb_rev := isNonBacktracking_reverse_local hcw'.1.2
                  rw [hcrev] at hnb_rev; exact hnb_rev.2.1
                have hU2e : (((G.neighborFinset (cw.2.reverse.getVert 2)).erase cw.2.reverse.snd).erase (cw.2.reverse.getVert 3)).card = 1 := by
                  rw [hu1, hu2, hu3]; exact hcard_erase2 u₂ u₁ u₃ hc2.symm hc3 hne13
                rw [Finset.card_sigma]
                calc _ ≤ ∑ _z ∈ ExtNb cw, 2 := by
                      refine Finset.sum_le_sum fun z hz => ?_
                      have hzw : G.Adj z cw.1 :=
                        ((G.mem_neighborFinset cw.1 z).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).symm
                      rw [Finset.card_sigma, Finset.sum_const, smul_eq_mul, hU2e, one_mul,
                          Finset.card_erase_of_mem ((G.mem_neighborFinset z cw.1).mpr hzw),
                          G.card_neighborFinset_eq_degree, hreg z]
                  _ = 2 := by rw [Finset.sum_const, smul_eq_mul, hExt1, one_mul]
            _ = 2 * CycSet7.card := by simp [Finset.sum_const, mul_comm]
        calc _ ≤ ∑ _k : Fin 16, 2 * CycSet7.card := Finset.sum_le_sum fun k _ => hk k
          _ = 32 * simpleCycleWalkCount G 7 := by simp [Finset.sum_const, hCyc7_card]; ring
      have hinjB : SB.card ≤ TB.card := by
        have hexB : ∀ x ∈ SB, ∃ y ∈ TB,
            ∃ (hw : ((rot1 (G := G))^[y.1.1] x).1 = y.2.1.1)
              (hwz : G.Adj y.2.1.1 y.2.2.1)
              (hzi : G.Adj y.2.2.1 y.2.2.2.2)
              (hu2e : G.Adj y.2.2.2.1 (y.2.1.2.reverse.getVert 2))
              (hu2 : G.Adj (y.2.1.2.reverse.getVert 2) y.2.1.2.reverse.snd)
              (hu1 : G.Adj y.2.1.2.reverse.snd y.2.1.1)
              (qt : G.Walk y.2.2.2.2 y.2.2.2.1),
              qt ∈ nbWalks G 4 y.2.2.2.2 y.2.2.2.1 ∧
              ((rot1 (G := G))^[y.1.1] x).2 =
                hw ▸ (y.2.1.2.append (Walk.cons hwz (Walk.cons hzi
                  (qt.append (Walk.cons hu2e (Walk.cons hu2 (.cons hu1 .nil))))))) := by
          intro x hx
          obtain ⟨k, hk, c, q, z, u₁, u₂, u₂e, z_i, hwz, hzi, hu2e, hu2, hu1, qt,
            hsp, hc_m, hz_m, hu1_eq, hu2_eq, hu2e_m, hzi_m, hqt_m, hq_eq⟩ :=
            (Finset.mem_filter.mp hx).2
          subst hu1_eq; subst hu2_eq
          let y : (k : Fin 16) × (cw : (w : V) × G.Walk w w) × (z : V) × (u₂e : V) × V :=
            ⟨⟨k, hk⟩, ⟨⟨_, c⟩, ⟨z, ⟨u₂e, z_i⟩⟩⟩⟩
          have hy_m : y ∈ TB := by
            simp only [y, TB, Finset.mem_sigma, Finset.mem_univ, true_and]
            exact ⟨hc_m, hz_m, hu2e_m, hzi_m⟩
          exact ⟨y, hy_m, rfl, hwz, hzi, hu2e, hu2, hu1, qt, hqt_m, by rw [hsp, hq_eq]⟩
        choose fB hfB_m hfB_r using hexB
        by_cases hne : SB.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ SB then fB x hx else fB x0 hx0)
            (fun x hx => by simp only [Finset.mem_coe] at hx ⊢; simp only [hx, ↓reduceDIte]; exact hfB_m x hx)
            (fun x₁ hx₁ x₂ hx₂ heq => ?_)
          simp only [Finset.mem_coe] at hx₁ hx₂
          simp only [hx₁, hx₂, ↓reduceDIte] at heq
          obtain ⟨hw1, hwz1, hzi1, hu2e1, hu2_1, hu1_1, qt1, hqt1, heq1⟩ := hfB_r x₁ hx₁
          obtain ⟨hw2, hwz2, hzi2, hu2e2, hu2_2, hu1_2, qt2, hqt2, heq2⟩ := hfB_r x₂ hx₂
          have hrot_eq : (rot1 (G := G))^[((fB x₁ hx₁).1 : ℕ)] x₁ =
              (rot1 (G := G))^[((fB x₁ hx₁).1 : ℕ)] x₂ := by
            have hsame := heq
            generalize fB x₁ hx₁ = y₁ at hw1 hwz1 hzi1 hu2e1 hu2_1 hu1_1 qt1 hqt1 heq1 hsame
            generalize fB x₂ hx₂ = y₂ at hw2 hwz2 hzi2 hu2e2 hu2_2 hu1_2 qt2 hqt2 heq2 hsame
            subst hsame
            have hqt_eq : qt1 = qt2 := by
              have hcard := nbWalks_four_card_le_one_of_girth7_noC8 hg hno8 y₁.2.2.2.2 y₁.2.2.2.1
              rw [Finset.card_le_one] at hcard; exact hcard qt1 hqt1 qt2 hqt2
            subst hqt_eq
            generalize (rot1 (G := G))^[y₁.1.1] x₁ = r₁ at hw1 heq1
            generalize (rot1 (G := G))^[y₁.1.1] x₂ = r₂ at hw2 heq2
            rcases r₁ with ⟨v₁, w₁⟩; rcases r₂ with ⟨v₂, w₂⟩
            dsimp only at hw1 hw2 heq1 heq2
            subst hw1; subst hw2
            exact congrArg (Sigma.mk y₁.2.1.1) (heq1.trans heq2.symm)
          exact (rot1_injective_local.iterate (fB x₁ hx₁).1.1) hrot_eq
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      exact le_trans hinjB hTB_le
    have hSC_le : SC.card ≤ 16 * simpleCycleWalkCount G 7 := by
      let TC :=
        (Finset.univ : Finset (Fin 16)).sigma fun _ =>
          CycSet7.sigma fun cw =>
            (ExtNb cw).sigma fun _ =>
              ((G.neighborFinset (cw.2.reverse.getVert 3)).erase (cw.2.reverse.getVert 2)).erase (cw.2.reverse.getVert 4)
      have hTC_le : TC.card ≤ 16 * simpleCycleWalkCount G 7 := by
        rw [Finset.card_sigma]
        have hk : ∀ _k : Fin 16,
            (CycSet7.sigma fun cw => (ExtNb cw).sigma fun _ =>
              ((G.neighborFinset (cw.2.reverse.getVert 3)).erase (cw.2.reverse.getVert 2)).erase (cw.2.reverse.getVert 4)).card ≤
            CycSet7.card := by
          intro _
          rw [Finset.card_sigma]
          calc _ ≤ ∑ _cw ∈ CycSet7, 1 := by
                refine Finset.sum_le_sum fun cw hcw => ?_
                have hcw' := hcw
                simp only [CycSet7, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter,
                  nbWalks, mem_finsetWalkLength_iff] at hcw'
                have hExt1 := cubic_cycle_ext_neighbor_card_local G hreg cw.2 hcw'.2.2
                obtain ⟨_, u₂, u₃, u₄, _, _, hc3, hc4, _, hcrev, _⟩ := hsplit4 cw.2 hcw'.1.1
                have hu2 : cw.2.reverse.getVert 2 = u₂ := by rw [hcrev]; rfl
                have hu3 : cw.2.reverse.getVert 3 = u₃ := by rw [hcrev]; rfl
                have hu4 : cw.2.reverse.getVert 4 = u₄ := by rw [hcrev]; simp [Walk.getVert]
                have hne24 : u₂ ≠ u₄ := by
                  have hnb_rev := isNonBacktracking_reverse_local hcw'.1.2
                  rw [hcrev] at hnb_rev; exact hnb_rev.2.2.1
                have hU3e : (((G.neighborFinset (cw.2.reverse.getVert 3)).erase (cw.2.reverse.getVert 2)).erase (cw.2.reverse.getVert 4)).card = 1 := by
                  rw [hu2, hu3, hu4]; exact hcard_erase2 u₃ u₂ u₄ hc3.symm hc4 hne24
                rw [Finset.card_sigma, Finset.sum_const, smul_eq_mul, hExt1, hU3e]
            _ = CycSet7.card := by simp
        calc _ ≤ ∑ _k : Fin 16, CycSet7.card := Finset.sum_le_sum fun k _ => hk k
          _ = 16 * simpleCycleWalkCount G 7 := by simp [Finset.sum_const, hCyc7_card]
      have hinjC : SC.card ≤ TC.card := by
        have hexC : ∀ x ∈ SC, ∃ y ∈ TC,
            ∃ (hw : ((rot1 (G := G))^[y.1.1] x).1 = y.2.1.1)
              (hwz : G.Adj y.2.1.1 y.2.2.1)
              (hu3e : G.Adj y.2.2.2 (y.2.1.2.reverse.getVert 3))
              (hu3 : G.Adj (y.2.1.2.reverse.getVert 3) (y.2.1.2.reverse.getVert 2))
              (hu2 : G.Adj (y.2.1.2.reverse.getVert 2) y.2.1.2.reverse.snd)
              (hu1 : G.Adj y.2.1.2.reverse.snd y.2.1.1)
              (qt : G.Walk y.2.2.1 y.2.2.2),
              qt ∈ nbWalks G 4 y.2.2.1 y.2.2.2 ∧
              ((rot1 (G := G))^[y.1.1] x).2 =
                hw ▸ (y.2.1.2.append (Walk.cons hwz
                  (qt.append (Walk.cons hu3e (Walk.cons hu3 (Walk.cons hu2 (.cons hu1 .nil))))))) := by
          intro x hx
          obtain ⟨k, hk, c, q, z, u₁, u₂, u₃, u₃e, hwz, hu3e, hu3, hu2, hu1, qt,
            hsp, hc_m, hz_m, hu1_eq, hu2_eq, hu3_eq, hu3e_m, hqt_m, hq_eq⟩ :=
            (Finset.mem_filter.mp hx).2
          subst hu1_eq; subst hu2_eq; subst hu3_eq
          let y : (k : Fin 16) × (cw : (w : V) × G.Walk w w) × (z : V) × V :=
            ⟨⟨k, hk⟩, ⟨⟨_, c⟩, ⟨z, u₃e⟩⟩⟩
          have hy_m : y ∈ TC := by
            simp only [y, TC, Finset.mem_sigma, Finset.mem_univ, true_and]
            exact ⟨hc_m, hz_m, hu3e_m⟩
          exact ⟨y, hy_m, rfl, hwz, hu3e, hu3, hu2, hu1, qt, hqt_m, by rw [hsp, hq_eq]⟩
        choose fC hfC_m hfC_r using hexC
        by_cases hne : SC.Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ SC then fC x hx else fC x0 hx0)
            (fun x hx => by simp only [Finset.mem_coe] at hx ⊢; simp only [hx, ↓reduceDIte]; exact hfC_m x hx)
            (fun x₁ hx₁ x₂ hx₂ heq => ?_)
          simp only [Finset.mem_coe] at hx₁ hx₂
          simp only [hx₁, hx₂, ↓reduceDIte] at heq
          obtain ⟨hw1, hwz1, hu3e1, hu3_1, hu2_1, hu1_1, qt1, hqt1, heq1⟩ := hfC_r x₁ hx₁
          obtain ⟨hw2, hwz2, hu3e2, hu3_2, hu2_2, hu1_2, qt2, hqt2, heq2⟩ := hfC_r x₂ hx₂
          have hrot_eq : (rot1 (G := G))^[((fC x₁ hx₁).1 : ℕ)] x₁ =
              (rot1 (G := G))^[((fC x₁ hx₁).1 : ℕ)] x₂ := by
            have hsame := heq
            generalize fC x₁ hx₁ = y₁ at hw1 hwz1 hu3e1 hu3_1 hu2_1 hu1_1 qt1 hqt1 heq1 hsame
            generalize fC x₂ hx₂ = y₂ at hw2 hwz2 hu3e2 hu3_2 hu2_2 hu1_2 qt2 hqt2 heq2 hsame
            subst hsame
            have hqt_eq : qt1 = qt2 := by
              have hcard := nbWalks_four_card_le_one_of_girth7_noC8 hg hno8 y₁.2.2.1 y₁.2.2.2
              rw [Finset.card_le_one] at hcard; exact hcard qt1 hqt1 qt2 hqt2
            subst hqt_eq
            generalize (rot1 (G := G))^[y₁.1.1] x₁ = r₁ at hw1 heq1
            generalize (rot1 (G := G))^[y₁.1.1] x₂ = r₂ at hw2 heq2
            rcases r₁ with ⟨v₁, w₁⟩; rcases r₂ with ⟨v₂, w₂⟩
            dsimp only at hw1 hw2 heq1 heq2
            subst hw1; subst hw2
            exact congrArg (Sigma.mk y₁.2.1.1) (heq1.trans heq2.symm)
          exact (rot1_injective_local.iterate (fC x₁ hx₁).1.1) hrot_eq
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      exact le_trans hinjC hTC_le
    have hS2_sum : S2.card ≤ SA.card + SB.card + SC.card := by
      calc S2.card ≤ (SA ∪ SB ∪ SC).card := Finset.card_le_card hS2_cov
        _ ≤ (SA ∪ SB).card + SC.card := Finset.card_union_le _ _
        _ ≤ SA.card + SB.card + SC.card := by linarith [Finset.card_union_le SA SB]
    calc S2.card ≤ SA.card + SB.card + SC.card := hS2_sum
      _ ≤ 16 * bA * simpleCycleWalkCount G 7 + 32 * simpleCycleWalkCount G 7 + 16 * simpleCycleWalkCount G 7 := by
          omega
      _ = (48 + 16 * bA) * simpleCycleWalkCount G 7 := by ring
  have hS_sum : S.card ≤ S1.card + S2.card :=
    le_trans (Finset.card_le_card hcov) (Finset.card_union_le S1 S2)
  calc nonSimpleTaillessCount G 16 = S.card := hScard.symm
    _ ≤ S1.card + S2.card := hS_sum
    _ ≤ 32 * simpleCycleWalkCount G 7 + (48 + 16 * bA) * simpleCycleWalkCount G 7 := by omega
    _ = (80 + 16 * bA) * simpleCycleWalkCount G 7 := by ring

/-- **Theorem 8 (`nonSimpleTaillessCount16_le_144_W7_of_girth7_noC8`)**:
In ANY `{C_3..C_6, C_8}`-free cubic graph (even without assuming `N_16 = 0`),
`nonSimpleTaillessCount G 16 ≤ 144 * simpleCycleWalkCount G 7` (`= 2016 * N_7`),
sharpening Wave 12 Agent 4's `256 * W_7`. -/
theorem nonSimpleTaillessCount16_le_144_W7_of_girth7_noC8 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hg : GirthAtLeast G 7) (hno8 : NoCycleLen G 8) :
    nonSimpleTaillessCount G 16 ≤ 144 * simpleCycleWalkCount G 7 := by
  have h := nonSimpleTaillessCount16_le_of_branchA_cap G hreg hg hno8 4 (fun z u₁_ext w u₁ hzw hu1 => by
    calc _ ≤ ((G.neighborFinset z).erase w ×ˢ (G.neighborFinset u₁_ext).erase u₁).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = ((G.neighborFinset z).erase w).card * ((G.neighborFinset u₁_ext).erase u₁).card :=
          Finset.card_product _ _
      _ = 4 := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset z w).mpr hzw),
              Finset.card_erase_of_mem ((G.mem_neighborFinset u₁_ext u₁).mpr hu1),
              G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hreg z, hreg u₁_ext])
  simpa using h

/-- **Theorem 9 (`nonSimpleTaillessCount16_le_128_W7_of_girth7_noC8_noC16`)**:
**Exact 2× Tightening of `D_16`**: In ANY `{C_3..C_6, C_8, C_16}`-free cubic graph,
`nonSimpleTaillessCount G 16 ≤ 128 * simpleCycleWalkCount G 7` (`= 1792 * N_7`),
cutting Wave 12 Agent 4's `256 * W_7` (`3584 * N_7`) in HALF! -/
theorem nonSimpleTaillessCount16_le_128_W7_of_girth7_noC8_noC16 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hg : GirthAtLeast G 7)
    (hno8 : NoCycleLen G 8) (hno16 : NoCycleLen G 16) :
    nonSimpleTaillessCount G 16 ≤ 128 * simpleCycleWalkCount G 7 := by
  have h := nonSimpleTaillessCount16_le_of_branchA_cap G hreg hg hno8 3 (fun z u₁_ext w u₁ hzw hu1 => by
    let U2 := (G.neighborFinset z).erase w
    let V2 := (G.neighborFinset u₁_ext).erase u₁
    have hU2 : U2.card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset z w).mpr hzw),
          G.card_neighborFinset_eq_degree, hreg z]
    have hV2 : V2.card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u₁_ext u₁).mpr hu1),
          G.card_neighborFinset_eq_degree, hreg u₁_ext]
    let P := (U2 ×ˢ V2).filter fun ab =>
      ∃ q : G.Walk ab.1 ab.2, q ∈ nbWalks G 4 ab.1 ab.2 ∧ z ∉ q.support ∧ u₁_ext ∉ q.support
    have h4 : (U2 ×ˢ V2).card = 4 := by rw [Finset.card_product, hU2, hV2]
    have hsub : P ⊆ U2 ×ˢ V2 := Finset.filter_subset _ _
    have hle4 : P.card ≤ 4 := h4 ▸ Finset.card_le_card hsub
    change P.card ≤ 3
    by_contra hgt3
    have hP_eq : P = U2 ×ˢ V2 := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨a₁, a₂, ha_ne, hU2_eq⟩ := finset_card_two_iff_local hU2
    obtain ⟨b₁, b₂, hb_ne, hV2_eq⟩ := finset_card_two_iff_local hV2
    have hget : ∀ a ∈ U2, ∀ b ∈ V2,
        ∃ q : G.Walk a b, q.length = 4 ∧ IsNonBacktracking q ∧ z ∉ q.support ∧ u₁_ext ∉ q.support := by
      intro a ha b hb
      have hm : (a, b) ∈ P := by rw [hP_eq]; exact Finset.mem_product.mpr ⟨ha, hb⟩
      have hm' := Finset.mem_filter.mp hm
      obtain ⟨_, q, hq_m, hz_n, hu_n⟩ := hm'
      simp only [nbWalks, Finset.mem_filter, mem_finsetWalkLength_iff] at hq_m
      exact ⟨q, hq_m.1, hq_m.2, hz_n, hu_n⟩
    have ha1_m : a₁ ∈ U2 := by rw [hU2_eq]; simp
    have ha2_m : a₂ ∈ U2 := by rw [hU2_eq]; simp
    have hb1_m : b₁ ∈ V2 := by rw [hV2_eq]; simp
    have hb2_m : b₂ ∈ V2 := by rw [hV2_eq]; simp
    obtain ⟨p₁₁, hl₁₁, hn₁₁, hz₁₁, hu₁₁⟩ := hget a₁ ha1_m b₁ hb1_m
    obtain ⟨p₁₂, hl₁₂, hn₁₂, hz₁₂, hu₁₂⟩ := hget a₁ ha1_m b₂ hb2_m
    obtain ⟨p₂₁, hl₂₁, hn₂₁, hz₂₁, hu₂₁⟩ := hget a₂ ha2_m b₁ hb1_m
    obtain ⟨p₂₂, hl₂₂, hn₂₂, hz₂₂, hu₂₂⟩ := hget a₂ ha2_m b₂ hb2_m
    obtain ⟨c, hc_cyc, hc_len⟩ := exists_C16_of_four_len4_nbWalks hg hno8
      ((G.mem_neighborFinset z a₁).mp (Finset.mem_erase.mp ha1_m).2)
      ((G.mem_neighborFinset z a₂).mp (Finset.mem_erase.mp ha2_m).2) ha_ne
      ((G.mem_neighborFinset u₁_ext b₁).mp (Finset.mem_erase.mp hb1_m).2)
      ((G.mem_neighborFinset u₁_ext b₂).mp (Finset.mem_erase.mp hb2_m).2) hb_ne
      p₁₁ p₁₂ p₂₁ p₂₂ hl₁₁ hl₁₂ hl₂₁ hl₂₂ hn₁₁ hn₁₂ hn₂₁ hn₂₂
      hz₁₁ hz₁₂ hz₂₁ hz₂₂ hu₁₁ hu₁₂ hu₂₁ hu₂₂
    exact hno16 a₁ c hc_cyc hc_len)
  simpa using h

/-- **Theorem 10 (`nonSimpleTaillessCount16_le_1024n_of_girth7_noC8_noC16`)**:
Global linear ceiling on `D_16`: In any `{C_3..C_6, C_8, C_16}`-free cubic graph on `n` vertices,
`nonSimpleTaillessCount G 16 ≤ 1024 * n`. -/
theorem nonSimpleTaillessCount16_le_1024n_of_girth7_noC8_noC16 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hg : GirthAtLeast G 7)
    (hno8 : NoCycleLen G 8) (hno16 : NoCycleLen G 16) :
    nonSimpleTaillessCount G 16 ≤ 1024 * Fintype.card V := by
  have h1 := nonSimpleTaillessCount16_le_128_W7_of_girth7_noC8_noC16 G hreg hg hno8 hno16
  have h2 := simpleCycleWalkCount7_le_8n_of_girth7_noC8_noC16 hreg hg hno8 hno16
  omega

private theorem hasPower_of_simpleCycleWalkCount16_pos_local (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpos : 0 < simpleCycleWalkCount G 16) : HasPower G := by
  classical
  unfold simpleCycleWalkCount at hpos
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
  obtain ⟨p, hmem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hv)
  simp only [nbWalks, Finset.mem_filter, mem_finsetWalkLength_iff] at hmem
  exact ⟨4, v, p, by decide, hmem.2.2, by simpa using hmem.1.1⟩

/-- **Theorem 11 (`cubic_girth7_le_44_hasPower`)**:
**UNCONDITIONAL CLOSED `g ≥ 7` CLOSURE UP TO `n ≤ 44`**:
Every cubic graph `G` of girth `g ≥ 7` on `0 < n ≤ 44` vertices unconditionally satisfies
`HasPower G` (contains a simple `C_8` or `C_16`). -/
theorem cubic_girth7_le_44_hasPower (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V) (hn44 : Fintype.card V ≤ 44)
    (hg : GirthAtLeast G 7) : HasPower G := by
  by_contra hnp
  have hno8 : NoCycleLen G 8 := fun v c hc hlen => hnp ⟨3, v, c, by decide, hc, hlen⟩
  have hno16 : NoCycleLen G 16 := fun v c hc hlen => hnp ⟨4, v, c, by decide, hc, hlen⟩
  have hW16 : simpleCycleWalkCount G 16 = 0 := by
    by_contra hne0
    exact hnp (hasPower_of_simpleCycleWalkCount16_pos_local G (Nat.pos_of_ne_zero hne0))
  have h5 : GirthAtLeast G 5 := fun w c hc => le_trans (by decide) (hg w c hc)
  have hzero : taillessCount G (2 * 4) = 0 := taillessCount_eight_eq_zero_of_girth5_noC8 G h5 hno8
  have hsharp := taillessCount_double_sharp G (d := 3) (by decide) hreg hn (m := 4) (by decide) hzero
  have h1 : (2 * (2 * 4) : ℕ) = 16 := rfl
  rw [h1] at hsharp
  have hdec : taillessCount G 16 = nonSimpleTaillessCount G 16 := by
    have := taillessCount_eq_simple_add_nonSimple G 16; omega
  have hD : nonSimpleTaillessCount G 16 ≤ 1024 * Fintype.card V :=
    nonSimpleTaillessCount16_le_1024n_of_girth7_noC8_noC16 G hreg hg hno8 hno16
  have hD_q : (taillessCount G 16 : ℚ) ≤ 1024 * (Fintype.card V : ℚ) := by
    rw [hdec]; exact_mod_cast hD
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr hn
  have hn44_q : (Fintype.card V : ℚ) ≤ 44 := by exact_mod_cast hn44
  norm_num at hsharp
  nlinarith

/-- Helper: General parametric unbounded-`n` cluster lower bound on `taillessCount G 16`
for clusters of size `≤ M` and `h(S_i) ≤ 1/20`. -/
private theorem unbounded_n_cluster_tailless16_ge_param {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V)
    (hg : GirthAtLeast G 5) (hno8 : NoCycleLen G 8)
    (M c : ℕ) (hM : 0 < M)
    (hconst : ((511 + c : ℕ) : ℚ) * (M : ℚ) ^ 2 ≤
      (M : ℚ) * ((1029 : ℚ) / 5) ^ 2 + ((M : ℚ) + (1029 : ℚ) / 5) ^ 2)
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty)
    (hcover : ∑ i : ι, (S i).card = Fintype.card V)
    (hsize : ∀ i : ι, (S i).card ≤ M)
    (hexp : ∀ i : ι, 20 * edgeCut G (S i) ≤ (S i).card) :
    c * Fintype.card V ≤ taillessCount G 16 := by
  have hq_lb : ∀ i : ι, (1029 : ℚ) / 5 ≤ clusterRayleighLB G 3 8 (S i) := by
    intro i
    unfold clusterRayleighLB
    have hpos : (0 : ℚ) < ((S i).card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne i))
    have hratio : (edgeCut G (S i) : ℚ) / ((S i).card : ℚ) ≤ 1 / 20 := by
      rw [div_le_iff₀ hpos]
      have hcast : (20 : ℚ) * (edgeCut G (S i) : ℚ) ≤ ((S i).card : ℚ) := by exact_mod_cast hexp i
      linarith
    norm_num; linarith
  have hzero : taillessCount G (2 * 4) = 0 := taillessCount_eight_eq_zero_of_girth5_noC8 G hg hno8
  have htr8 : Matrix.trace (chebMat G 3 8) = -(Fintype.card V : ℚ) := by
    have h := taillessCount_eq_chebMat_trace G (d := 3) (by decide) hreg 4 (by decide)
    rw [hzero, Nat.cast_zero] at h; norm_num at h; linarith
  have hbes := symm_disjoint_clusters_sq_trace_sharp (chebMat G 3 8) (chebMat_symm G 3 8) hn S hdisj hne
  rw [htr8] at hbes
  have hsq_ge : ∑ i : ι, (clusterRayleighLB G 3 8 (S i)) ^ 2 ≤
      ∑ i : ι, (clusterQuad (chebMat G 3 8) (S i)) ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      have hle := clusterRayleighLB_le_clusterQuad G (d := 3) (by decide) hreg (L := 8) (by decide) (hne i)
      have hi := hq_lb i; nlinarith
  have hlin_ge : ∑ i : ι, clusterRayleighLB G 3 8 (S i) ≤
      ∑ i : ι, clusterQuad (chebMat G 3 8) (S i) :=
    Finset.sum_le_sum fun i _ =>
      clusterRayleighLB_le_clusterQuad G (d := 3) (by decide) hreg (L := 8) (by decide) (hne i)
  have hsum_nn : 0 ≤ ∑ i : ι, clusterRayleighLB G 3 8 (S i) :=
    Finset.sum_nonneg fun i _ => le_trans (by norm_num) (hq_lb i)
  have hdiag_ge :
      ((Fintype.card V : ℚ) + ∑ i : ι, clusterRayleighLB G 3 8 (S i)) ^ 2 ≤
      (-(Fintype.card V : ℚ) - ∑ i : ι, clusterQuad (chebMat G 3 8) (S i)) ^ 2 := by
    have h1 : (-(Fintype.card V : ℚ) - ∑ i : ι, clusterQuad (chebMat G 3 8) (S i)) ^ 2 =
        ((Fintype.card V : ℚ) + ∑ i : ι, clusterQuad (chebMat G 3 8) (S i)) ^ 2 := by ring
    rw [h1]
    have hn_nn : (0 : ℚ) ≤ (Fintype.card V : ℚ) := Nat.cast_nonneg _
    nlinarith
  have hsum_card : (∑ i : ι, ((S i).card : ℚ)) = (Fintype.card V : ℚ) := by exact_mod_cast hcover
  have hrc : (Fintype.card V : ℚ) ≤ (M : ℚ) * (Fintype.card ι : ℚ) := by
    calc (Fintype.card V : ℚ) = ∑ i : ι, ((S i).card : ℚ) := hsum_card.symm
      _ ≤ ∑ _i : ι, (M : ℚ) := Finset.sum_le_sum fun i _ => by exact_mod_cast hsize i
      _ = (M : ℚ) * (Fintype.card ι : ℚ) := by simp [Finset.sum_const, mul_comm]
  have hsum_sq : (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5) ^ 2 ≤
      ∑ i : ι, (clusterRayleighLB G 3 8 (S i)) ^ 2 := by
    calc (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5) ^ 2
        = ∑ _i : ι, ((1029 : ℚ) / 5) ^ 2 := by simp [Finset.sum_const]
      _ ≤ ∑ i : ι, (clusterRayleighLB G 3 8 (S i)) ^ 2 :=
          Finset.sum_le_sum fun i _ => by have hi := hq_lb i; nlinarith
  have hsum_lin : (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5) ≤
      ∑ i : ι, clusterRayleighLB G 3 8 (S i) := by
    calc (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5)
        = ∑ _i : ι, ((1029 : ℚ) / 5) := by simp [Finset.sum_const]
      _ ≤ ∑ i : ι, clusterRayleighLB G 3 8 (S i) := Finset.sum_le_sum fun i _ => hq_lb i
  have htr_id := taillessCount_eq_chebMat_trace G (d := 3) (by decide) hreg 8 (by decide)
  rw [chebMat_double G 3 8, Matrix.trace_sub, Matrix.trace_smul] at htr_id
  simp only [Matrix.trace_one, smul_eq_mul] at htr_id
  norm_num at htr_id
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr hn
  have hM_pos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hι_pos : (0 : ℚ) < (Fintype.card ι : ℚ) := by nlinarith
  have hkey : ((511 + c : ℕ) : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤
      (Fintype.card V : ℚ) * ((Fintype.card ι : ℚ) * ((1029 : ℚ) / 5) ^ 2) +
        ((Fintype.card V : ℚ) + (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5)) ^ 2 := by
    have h1 : (Fintype.card V : ℚ) / (M : ℚ) ≤ (Fintype.card ι : ℚ) := by
      rw [div_le_iff₀ hM_pos]; linarith
    have h2 : ((511 + c : ℕ) : ℚ) * (Fintype.card V : ℚ) ^ 2 ≤
        (Fintype.card V : ℚ) * (((Fintype.card V : ℚ) / (M : ℚ)) * ((1029 : ℚ) / 5) ^ 2) +
          ((Fintype.card V : ℚ) + ((Fintype.card V : ℚ) / (M : ℚ)) * ((1029 : ℚ) / 5)) ^ 2 := by
      have hmul_c := mul_le_mul_of_nonneg_left hconst (sq_nonneg ((Fintype.card V : ℚ) / (M : ℚ)))
      have hL : ((Fintype.card V : ℚ) / (M : ℚ)) ^ 2 * (((511 + c : ℕ) : ℚ) * (M : ℚ) ^ 2) =
          ((511 + c : ℕ) : ℚ) * (Fintype.card V : ℚ) ^ 2 := by field_simp
      have hR : ((Fintype.card V : ℚ) / (M : ℚ)) ^ 2 *
            ((M : ℚ) * ((1029 : ℚ) / 5) ^ 2 + ((M : ℚ) + (1029 : ℚ) / 5) ^ 2) =
          (Fintype.card V : ℚ) * (((Fintype.card V : ℚ) / (M : ℚ)) * ((1029 : ℚ) / 5) ^ 2) +
            ((Fintype.card V : ℚ) + ((Fintype.card V : ℚ) / (M : ℚ)) * ((1029 : ℚ) / 5)) ^ 2 := by
        field_simp
      rw [hL, hR] at hmul_c
      exact hmul_c
    have hdiv_nn : 0 ≤ (Fintype.card V : ℚ) / (M : ℚ) := div_nonneg hn_pos.le hM_pos.le
    nlinarith
  have hmul : (Fintype.card V : ℚ) * ((c : ℚ) * (Fintype.card V : ℚ)) ≤
      (Fintype.card V : ℚ) * (taillessCount G 16 : ℚ) := by
    have heq : (Fintype.card V : ℚ) * (taillessCount G 16 : ℚ) =
        (Fintype.card V : ℚ) * Matrix.trace (chebMat G 3 8 * chebMat G 3 8) -
          511 * (Fintype.card V : ℚ) ^ 2 := by
      rw [htr_id]; ring
    rw [heq]
    push_cast at hkey
    nlinarith
  have hqc : (c : ℚ) * (Fintype.card V : ℚ) ≤ (taillessCount G 16 : ℚ) :=
    le_of_mul_le_mul_left hmul hn_pos
  exact_mod_cast hqc

/-- **Theorem 12 (`unbounded_n_girth7_cluster_or_C7_dichotomy_tight`)**:
**2× SHARPENED UNBOUNDED-`n` GIRTH-7 CLUSTER DICHOTOMY**:
Every cubic graph `G` of girth `g ≥ 7` and ARBITRARY UNBOUNDED ORDER `n` partitioned into
disjoint clusters of size `≤ 84` and `h(S_i) ≤ 1/20` EITHER satisfies `HasPower G`, OR
satisfies `5 * n ≤ 128 * simpleCycleWalkCount G 7` (`N_7 ≥ (5/1792) * n`, DOUBLING
Wave 12 Agent 4's `5 * n ≤ 256 * W_7`!). -/
theorem unbounded_n_girth7_cluster_or_C7_dichotomy_tight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V)
    (hg : GirthAtLeast G 7)
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty)
    (hcover : ∑ i : ι, (S i).card = Fintype.card V)
    (hsize : ∀ i : ι, (S i).card ≤ 84)
    (hexp : ∀ i : ι, 20 * edgeCut G (S i) ≤ (S i).card) :
    HasPower G ∨ 5 * Fintype.card V ≤ 128 * simpleCycleWalkCount G 7 := by
  by_cases hp : HasPower G
  · exact Or.inl hp
  · right
    have hno8 : NoCycleLen G 8 := fun v c hc hlen => hp ⟨3, v, c, by decide, hc, hlen⟩
    have hno16 : NoCycleLen G 16 := fun v c hc hlen => hp ⟨4, v, c, by decide, hc, hlen⟩
    have hW16 : simpleCycleWalkCount G 16 = 0 := by
      by_contra hne0
      exact hp (hasPower_of_simpleCycleWalkCount16_pos_local G (Nat.pos_of_ne_zero hne0))
    have h5 : GirthAtLeast G 5 := fun w c hc => le_trans (by decide) (hg w c hc)
    have hge := unbounded_n_cluster_tailless16_ge_param G hreg hn h5 hno8 84 5 (by decide)
      (by norm_num) S hdisj hne hcover hsize hexp
    have hdec := taillessCount_eq_simple_add_nonSimple G 16
    have hns := nonSimpleTaillessCount16_le_128_W7_of_girth7_noC8_noC16 G hreg hg hno8 hno16
    omega

/-- **Theorem 13 (`unbounded_n_girth7_cluster_le_40_or_dense_C7`)**:
**DENSE-`C_7` UNBOUNDED-`n` CLUSTER DICHOTOMY AT `|S_i| ≤ 40`**:
Every cubic graph `G` of girth `g ≥ 7` and ARBITRARY UNBOUNDED ORDER `n` partitioned into
disjoint clusters of size `≤ 40` and `h(S_i) ≤ 1/20` EITHER satisfies `HasPower G`, OR
satisfies `585 * n ≤ 128 * simpleCycleWalkCount G 7` (`N_7 ≥ (585/1792) * n ≈ 0.3265 * n`,
over 57% of the sharp ceiling `N_7 ≤ (4/7) * n`). -/
theorem unbounded_n_girth7_cluster_le_40_or_dense_C7 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V)
    (hg : GirthAtLeast G 7)
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty)
    (hcover : ∑ i : ι, (S i).card = Fintype.card V)
    (hsize : ∀ i : ι, (S i).card ≤ 40)
    (hexp : ∀ i : ι, 20 * edgeCut G (S i) ≤ (S i).card) :
    HasPower G ∨ 585 * Fintype.card V ≤ 128 * simpleCycleWalkCount G 7 := by
  by_cases hp : HasPower G
  · exact Or.inl hp
  · right
    have hno8 : NoCycleLen G 8 := fun v c hc hlen => hp ⟨3, v, c, by decide, hc, hlen⟩
    have hno16 : NoCycleLen G 16 := fun v c hc hlen => hp ⟨4, v, c, by decide, hc, hlen⟩
    have hW16 : simpleCycleWalkCount G 16 = 0 := by
      by_contra hne0
      exact hp (hasPower_of_simpleCycleWalkCount16_pos_local G (Nat.pos_of_ne_zero hne0))
    have h5 : GirthAtLeast G 5 := fun w c hc => le_trans (by decide) (hg w c hc)
    have hge := unbounded_n_cluster_tailless16_ge_param G hreg hn h5 hno8 40 585 (by decide)
      (by norm_num) S hdisj hne hcover hsize hexp
    have hdec := taillessCount_eq_simple_add_nonSimple G 16
    have hns := nonSimpleTaillessCount16_le_128_W7_of_girth7_noC8_noC16 G hreg hg hno8 hno16
    omega

end TightD16AndUnboundedDichotomy


#print axioms nonSimpleTaillessCount16_le_144_W7_of_girth7_noC8
#print axioms nonSimpleTaillessCount16_le_128_W7_of_girth7_noC8_noC16
#print axioms nonSimpleTaillessCount16_le_1024n_of_girth7_noC8_noC16
#print axioms cubic_girth7_le_44_hasPower
#print axioms unbounded_n_girth7_cluster_or_C7_dichotomy_tight
#print axioms unbounded_n_girth7_cluster_le_40_or_dense_C7

end E64Wave13Agent5
