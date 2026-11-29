import Wave12Agent4NB16Floor

/-!
# Wave 13 Agent 5 (`wave13_agent5`), Part 1: Exact `C_7` Rigidity, 4-Ball Floor,
# and Unconditional Unbounded-`n` Single-Cluster Closure (`|S| ≤ 37`, `h(S) ≤ 1/20`)

Builds directly on `Wave12Agent4NB16Floor.lean` (commit `d6dc2233f1f7716adad55853c451129fce07cc2b`):
1. `exists_C16_of_four_len4_nbWalks`: Core 4-path `C_16` obstruction in `{C_3..C_6, C_8}`-free graphs.
2. `cubic_girth7_noC8_noC16_edge_C7_le_three`: Every directed edge lies in `≤ 3` oriented `C_7`'s.
3. `cubic_girth7_noC8_noC16_vertex_C7_le_eight_oriented`: Every vertex lies in `≤ 8` oriented (`≤ 4` unoriented) `C_7`'s.
4. `simpleCycleWalkCount7_le_8n_of_girth7_noC8_noC16`: Global `W_7 ≤ 8 * n` (`N_7 ≤ (4/7) * n`).
5. `cubic_girth7_noC8_noC16_ball4_card_ge_38`: Every 4-ball has `|B_4(v)| ≥ 38`.
6. `unbounded_n_girth7_single_cluster_moore_hasPower`: Any `g ≥ 7` cubic graph (arbitrary unbounded `n`)
   containing a cluster `S` with `|S| ≤ 37` and `15 * edgeCut G S < |S|` satisfies `HasPower G`.
7. `unbounded_n_girth7_single_cluster_le_37_hasPower`: Corollary for `|S| ≤ 37` and `h(S) ≤ 1/20`.
-/

namespace E64Wave13Agent5
open SimpleGraph Erdos64Closure E64NonBacktrackingGirth E64Wave5Agent6 E64Wave11Agent4 E64Wave12Agent4 Matrix
open scoped Sym2

section LocalWalkHelpers

variable {V : Type*} {G : SimpleGraph V}

theorem isNonBacktracking_append_single_local :
    ∀ {a b c : V} (p : G.Walk a b) (h : G.Adj b c),
      IsNonBacktracking p → 1 ≤ p.length → c ≠ p.reverse.snd →
      IsNonBacktracking (p.append (Walk.cons h Walk.nil))
  | _, _, _, .nil, _, _, hplen, _ => by simp at hplen
  | _, _, _, .cons hp₁ .nil, h, _, _, hne => by
      simp only [Walk.cons_append, Walk.nil_append, IsNonBacktracking, Walk.reverse_cons,
        Walk.reverse_nil, Walk.nil_append, Walk.snd_cons] at hne ⊢
      exact ⟨Ne.symm hne, trivial⟩
  | _, _, _, .cons hp₁ (.cons hp₂ prest₂), h, hp, _, hne => by
      simp only [Walk.cons_append, IsNonBacktracking] at hp ⊢
      have hrev : (Walk.cons hp₁ (Walk.cons hp₂ prest₂)).reverse.snd =
          (Walk.cons hp₂ prest₂).reverse.snd := by
        simp only [Walk.reverse_cons]
        cases hrv : (Walk.cons hp₂ prest₂).reverse with
        | nil => have := congrArg Walk.length hrv; simp at this
        | cons _ _ => simp [Walk.cons_append]
      exact ⟨hp.1, isNonBacktracking_append_single_local (.cons hp₂ prest₂) h hp.2 (by simp)
        (by simpa [hrev] using hne)⟩

theorem isNonBacktracking_reverse_local :
    ∀ {u v : V} {p : G.Walk u v}, IsNonBacktracking p → IsNonBacktracking p.reverse
  | _, _, .nil, _ => trivial
  | _, _, .cons _ .nil, _ => trivial
  | _, _, .cons h₁ (.cons h₂ rest), hnb => by
      have hrest : IsNonBacktracking (Walk.cons h₂ rest).reverse :=
        isNonBacktracking_reverse_local hnb.2
      rw [Walk.reverse_cons]
      refine isNonBacktracking_append_single_local (Walk.cons h₂ rest).reverse h₁.symm hrest
        (by simp) ?_
      rw [Walk.reverse_reverse, Walk.snd_cons]
      exact hnb.1

theorem isNonBacktracking_append_of_ne_local :
    ∀ {a b c : V} (p : G.Walk a b) (q : G.Walk b c),
      IsNonBacktracking p → IsNonBacktracking q →
      1 ≤ p.length → 1 ≤ q.length → p.reverse.snd ≠ q.snd →
      IsNonBacktracking (p.append q)
  | _, _, _, .nil, _, _, _, hp, _, _ => by simp at hp
  | _, _, _, .cons h₁ .nil, .nil, _, _, _, hq, _ => by simp at hq
  | _, _, _, .cons h₁ .nil, .cons h₂ rest, _, hq, _, _, hne => by
      simp only [Walk.cons_append, Walk.nil_append, IsNonBacktracking, Walk.reverse_cons,
        Walk.reverse_nil, Walk.nil_append, Walk.snd_cons] at hne ⊢
      exact ⟨hne, hq⟩
  | _, _, _, .cons h₁ (.cons h₂ prest), q, hp, hq, _, hqlen, hne => by
      simp only [Walk.cons_append, IsNonBacktracking] at hp ⊢
      have hrev : (Walk.cons h₁ (Walk.cons h₂ prest)).reverse.snd =
          (Walk.cons h₂ prest).reverse.snd := by
        simp only [Walk.reverse_cons]
        cases hrv : (Walk.cons h₂ prest).reverse with
        | nil => have := congrArg Walk.length hrv; simp at this
        | cons _ _ => simp [Walk.cons_append]
      exact ⟨hp.1, isNonBacktracking_append_of_ne_local (.cons h₂ prest) q hp.2 hq (by simp) hqlen
        (by simpa [hrev] using hne)⟩

theorem rev_snd_ne_snd_of_nb_append_local :
    ∀ {a b c : V} (q : G.Walk a b) (r : G.Walk b c),
      IsNonBacktracking (q.append r) → 1 ≤ q.length → 1 ≤ r.length → q.reverse.snd ≠ r.snd
  | _, _, _, .nil, _, _, hql, _ => by simp at hql
  | _, _, _, .cons _ .nil, .nil, _, _, hrl => by simp at hrl
  | _, _, _, .cons _ .nil, .cons _ _, hqr, _, _ => by
      simp only [Walk.cons_append, Walk.nil_append, IsNonBacktracking, Walk.reverse_cons,
        Walk.reverse_nil, Walk.snd_cons] at hqr ⊢
      exact hqr.1
  | _, _, _, .cons ha (.cons hb qrest₂), r, hqr, _, hrl => by
      simp only [Walk.cons_append, IsNonBacktracking] at hqr
      have hrev : (Walk.cons ha (Walk.cons hb qrest₂)).reverse.snd =
          (Walk.cons hb qrest₂).reverse.snd := by
        simp only [Walk.reverse_cons]
        cases hrv : (Walk.cons hb qrest₂).reverse with
        | nil => have := congrArg Walk.length hrv; simp at this
        | cons _ _ => simp [Walk.cons_append]
      rw [hrev]
      exact rev_snd_ne_snd_of_nb_append_local (.cons hb qrest₂) r hqr.2 (by simp) hrl

theorem isNonBacktracking_of_isTrail_local :
    ∀ {a b : V} (w : G.Walk a b), w.IsTrail → IsNonBacktracking w
  | _, _, .nil, _ => trivial
  | _, _, .cons _ .nil, _ => trivial
  | _, _, .cons _ (.cons h₂ r₂), hw => by
      simp only [IsNonBacktracking]
      have hnd := hw.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnd
      refine ⟨?_, isNonBacktracking_of_isTrail_local (.cons h₂ r₂) ⟨hnd.2⟩⟩
      intro heq
      subst heq
      exact hnd.1 (by simp [Sym2.eq_swap])

private theorem mem_support_of_mem_edges_aux :
    ∀ {u v : V} {w : G.Walk u v} {a b : V},
      s(a, b) ∈ w.edges → a ∈ w.support ∧ b ∈ w.support
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons _ rest, a, b, h => by
      simp only [Walk.edges_cons, List.mem_cons] at h
      rcases h with heq | hmem
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ (Walk.start_mem_support rest)⟩
        · exact ⟨List.mem_cons_of_mem _ (Walk.start_mem_support rest), Walk.start_mem_support _⟩
      · obtain ⟨ha, hb⟩ := mem_support_of_mem_edges_aux hmem
        exact ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb⟩

private theorem closed_nodup_support_eq_nil_aux {v : V} (w : G.Walk v v)
    (hnd : w.support.Nodup) : w = .nil := by
  cases w with
  | nil => rfl
  | cons _ rest =>
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact absurd (Walk.end_mem_support rest) hnd.1

theorem isCycle_of_nb_nodup_tail_local {v : V} (p : G.Walk v v)
    (hnb : IsNonBacktracking p) (hlen : 1 ≤ p.length) (hnd : p.support.tail.Nodup) :
    p.IsCycle := by
  cases p with
  | nil => simp at hlen
  | cons (v := v') h rest =>
      have hrest_nd : rest.support.Nodup := by simpa [Walk.support_cons] using hnd
      have hrest_path : rest.IsPath := Walk.IsPath.mk' hrest_nd
      have hnotmem : s(v, v') ∉ rest.edges := by
        intro hmem
        cases rest with
        | nil => simp at hmem
        | cons h₂ rest₂ =>
            simp only [Walk.edges_cons, List.mem_cons] at hmem
            simp only [Walk.support_cons, List.nodup_cons] at hrest_nd
            rcases hmem with heq | hmem₂
            · rw [Sym2.eq_iff] at heq
              rcases heq with ⟨hvc, _⟩ | ⟨rfl, _⟩
              · exact G.ne_of_adj h hvc
              · have hnil := closed_nodup_support_eq_nil_aux rest₂ hrest_nd.2
                subst hnil
                exact hnb.1 rfl
            · obtain ⟨_, hc⟩ := mem_support_of_mem_edges_aux hmem₂
              exact hrest_nd.1 hc
      have htrail : (Walk.cons h rest).IsTrail := by
        refine ⟨?_⟩
        simp only [Walk.edges_cons, List.nodup_cons]
        exact ⟨hnotmem, hrest_path.isTrail.edges_nodup⟩
      exact ⟨⟨htrail, by simp⟩, hnd⟩

theorem exists_append_of_mem_support_local :
    ∀ {u v : V} (w : G.Walk u v) {x : V},
      x ∈ w.support → ∃ (w₁ : G.Walk u x) (w₂ : G.Walk x v), w = w₁.append w₂
  | _, _, .nil, _, hx => by
      simp only [Walk.support_nil, List.mem_singleton] at hx
      subst hx; exact ⟨.nil, .nil, rfl⟩
  | _, _, .cons h rest, x, hx => by
      simp only [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨.nil, .cons h rest, rfl⟩
      · obtain ⟨w₁, w₂, heq⟩ := exists_append_of_mem_support_local rest hmem
        exact ⟨.cons h w₁, w₂, by rw [Walk.cons_append, ← heq]⟩

private theorem exists_append_of_mem_support_tail_aux :
    ∀ {u v : V} (w : G.Walk u v) {x : V},
      x ∈ w.support.tail →
      ∃ (w₁ : G.Walk u x) (w₂ : G.Walk x v), w = w₁.append w₂ ∧ 1 ≤ w₁.length
  | _, _, .nil, _, hx => by simp at hx
  | _, _, .cons h rest, x, hx => by
      simp only [Walk.support_cons, List.tail_cons] at hx
      obtain ⟨w₁, w₂, heq⟩ := exists_append_of_mem_support_local rest hx
      exact ⟨.cons h w₁, w₂, by rw [Walk.cons_append, ← heq], by simp⟩

theorem exists_split_of_not_nodup_support_tail_local :
    ∀ {u v : V} (w : G.Walk u v), ¬ w.support.tail.Nodup →
      ∃ (x : V) (w₁ : G.Walk u x) (w₂ : G.Walk x x) (w₃ : G.Walk x v),
        w = w₁.append (w₂.append w₃) ∧ 1 ≤ w₁.length ∧ 1 ≤ w₂.length
  | _, _, .nil, hnd => by simp at hnd
  | _, _, .cons (v := c) h rest, hnd => by
      have hnd' : ¬ rest.support.Nodup := by simpa [Walk.support_cons] using hnd
      cases rest with
      | nil => simp at hnd'
      | cons h₂ rest₂ =>
          simp only [Walk.support_cons, List.nodup_cons, not_and_or, not_not] at hnd'
          rcases hnd' with hmem | hnd₂
          · have hmem' : c ∈ (Walk.cons h₂ rest₂).support.tail := by
              simpa [Walk.support_cons] using hmem
            obtain ⟨w₂, w₃, heq, hw₂⟩ := exists_append_of_mem_support_tail_aux (.cons h₂ rest₂) hmem'
            exact ⟨c, .cons h .nil, w₂, w₃, by simp [heq], by simp, hw₂⟩
          · have hnd₂' : ¬ (Walk.cons h₂ rest₂).support.tail.Nodup := by
              simpa [Walk.support_cons] using hnd₂
            obtain ⟨x, w₁, w₂, w₃, heq, _, hw₂⟩ :=
              exists_split_of_not_nodup_support_tail_local (.cons h₂ rest₂) hnd₂'
            exact ⟨x, .cons h w₁, w₂, w₃, by simp [heq], by simp, hw₂⟩

theorem support_nodup_of_nb_lt_girth_local {g : ℕ} (hg : GirthAtLeast G g)
    {u v : V} (p : G.Walk u v) (hnb : IsNonBacktracking p) (hlt : p.length < g) :
    p.support.Nodup := by
  by_contra hnd
  cases p with
  | nil => simp at hnd
  | cons h rest =>
      simp only [Walk.support_cons, List.nodup_cons, not_and_or, not_not] at hnd
      rcases hnd with hmem | hnd_rest
      · obtain ⟨w₁, w₂, heq⟩ := exists_append_of_mem_support_local rest hmem
        have hnb1 : IsNonBacktracking (Walk.cons h w₁) :=
          isNonBacktracking_of_append_left (p := .cons h w₁) (q := w₂)
            (by rw [Walk.cons_append, ← heq]; exact hnb)
        have hlen1 : (Walk.cons h w₁).length ≤ (Walk.cons h rest).length := by
          rw [heq, Walk.length_cons, Walk.length_cons, Walk.length_append]; omega
        have hge := girth_le_length_of_nonBacktracking_closed hg _ (.cons h w₁) rfl (by simp) hnb1
        omega
      · have hnd_tail : ¬ (Walk.cons h rest).support.tail.Nodup := by
          simpa [Walk.support_cons] using hnd_rest
        obtain ⟨x, w₁, w₂, w₃, heq, _, hw₂⟩ :=
          exists_split_of_not_nodup_support_tail_local (.cons h rest) hnd_tail
        have hnb2 : IsNonBacktracking w₂ :=
          isNonBacktracking_of_append_left (isNonBacktracking_of_append_right (heq ▸ hnb))
        have hlen2 : w₂.length ≤ (Walk.cons h rest).length := by
          rw [heq, Walk.length_append, Walk.length_append]; omega
        have hge := girth_le_length_of_nonBacktracking_closed hg _ w₂ rfl hw₂ hnb2
        omega

theorem walk_split_at_local (G : SimpleGraph V) :
    ∀ (m : ℕ) {a b : V} (w : G.Walk a b), m ≤ w.length →
      ∃ (x : V) (w₁ : G.Walk a x) (w₂ : G.Walk x b), w = w₁.append w₂ ∧ w₁.length = m
  | 0, a, _, w, _ => ⟨a, .nil, w, rfl, rfl⟩
  | m + 1, _, _, .nil, h => by simp at h
  | m + 1, _, _, .cons h rest, hle => by
      obtain ⟨x, w₁, w₂, heq, hl⟩ := walk_split_at_local G m rest (by simp at hle; omega)
      exact ⟨x, .cons h w₁, w₂, by rw [Walk.cons_append, ← heq], by simp [hl]⟩

theorem snd_mem_support_of_pos_local {u v : V} (p : G.Walk u v) (hp : 1 ≤ p.length) :
    p.snd ∈ p.support := by
  cases p with
  | nil => simp at hp
  | cons _ r => simp [Walk.start_mem_support]

theorem rev_snd_mem_support_of_pos_local {u v : V} (p : G.Walk u v) (hp : 1 ≤ p.length) :
    p.reverse.snd ∈ p.support := by
  rw [← List.mem_reverse, ← Walk.support_reverse]
  exact snd_mem_support_of_pos_local p.reverse (by simpa using hp)

theorem isNonBacktracking_cons_of_not_mem_local {u a b : V} (h : G.Adj u a) (p : G.Walk a b)
    (hnb : IsNonBacktracking p) (hu : u ∉ p.support) :
    IsNonBacktracking (Walk.cons h p) := by
  cases p with
  | nil => trivial
  | cons _ r₂ =>
      refine ⟨?_, hnb⟩
      intro heq
      subst heq
      exact hu (List.mem_cons_of_mem _ (Walk.start_mem_support r₂))

theorem finset_card_two_iff_local {α : Type*} [DecidableEq α] {s : Finset α} (h : s.card = 2) :
    ∃ a b : α, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have h1 : (s.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, h]
  rcases Finset.card_eq_one.mp h1 with ⟨b, hb⟩
  have hb_in : b ∈ s.erase a := by rw [hb]; exact Finset.mem_singleton_self b
  have hne : a ≠ b := (Finset.mem_erase.mp hb_in).1.symm
  have hb_s : b ∈ s := (Finset.mem_erase.mp hb_in).2
  refine ⟨a, b, hne, ?_⟩
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      have : x ∈ s.erase a := Finset.mem_erase.mpr ⟨hxa, hx⟩
      rw [hb, Finset.mem_singleton] at this
      exact this
  · rintro (rfl | rfl)
    · exact ha
    · exact hb_s

private theorem not_two_nbWalks_diff_end_sum_le_eight (hg : GirthAtLeast G 7) (hno8 : NoCycleLen G 8) :
    ∀ (s : ℕ) {x v v₁ v₂ : V} (b₁ : G.Walk x v₁) (b₂ : G.Walk x v₂),
      b₁.length + b₂.length = s → b₁.length ≤ 3 → b₂.length ≤ 3 →
      IsNonBacktracking b₁ → IsNonBacktracking b₂ →
      G.Adj v v₁ → G.Adj v v₂ → v₁ ≠ v₂ →
      v ∉ b₁.support → v ∉ b₂.support → False := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro x v v₁ v₂ b₁ b₂ hsum hb₁_le hb₂_le hnb₁ hnb₂ hv₁ hv₂ hne hvb₁ hvb₂
      cases b₁ with
      | nil =>
          cases b₂ with
          | nil => exact hne rfl
          | cons h₂ r₂ =>
              have hw : IsNonBacktracking (Walk.cons hv₁ (Walk.cons h₂ r₂)) :=
                isNonBacktracking_cons_of_not_mem_local hv₁ (.cons h₂ r₂) hnb₂ hvb₂
              have hcl : IsNonBacktracking ((Walk.cons hv₁ (Walk.cons h₂ r₂)).append (.cons hv₂.symm .nil)) := by
                refine isNonBacktracking_append_single_local _ hv₂.symm hw (by simp) ?_
                intro heq
                have hmem : v ∈ (Walk.cons h₂ r₂).support := by
                  have hrv : (Walk.cons hv₁ (Walk.cons h₂ r₂)).reverse.snd = (Walk.cons h₂ r₂).reverse.snd := by
                    simp only [Walk.reverse_cons]
                    cases hq : (Walk.cons h₂ r₂).reverse with
                    | nil => have := congrArg Walk.length hq; simp at this
                    | cons _ _ => simp [Walk.cons_append]
                  rw [hrv] at heq
                  rw [heq]
                  exact rev_snd_mem_support_of_pos_local (.cons h₂ r₂) (by simp)
                exact hvb₂ hmem
              have hge := girth_le_length_of_nonBacktracking_closed hg _ _ rfl (by simp) hcl
              simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hge
              simp only [Walk.length_cons] at hb₂_le
              omega
      | cons h₁ r₁ =>
          cases b₂ with
          | nil =>
              have hw : IsNonBacktracking (Walk.cons hv₂ (Walk.cons h₁ r₁)) :=
                isNonBacktracking_cons_of_not_mem_local hv₂ (.cons h₁ r₁) hnb₁ hvb₁
              have hcl : IsNonBacktracking ((Walk.cons hv₂ (Walk.cons h₁ r₁)).append (.cons hv₁.symm .nil)) := by
                refine isNonBacktracking_append_single_local _ hv₁.symm hw (by simp) ?_
                intro heq
                have hmem : v ∈ (Walk.cons h₁ r₁).support := by
                  have hrv : (Walk.cons hv₂ (Walk.cons h₁ r₁)).reverse.snd = (Walk.cons h₁ r₁).reverse.snd := by
                    simp only [Walk.reverse_cons]
                    cases hq : (Walk.cons h₁ r₁).reverse with
                    | nil => have := congrArg Walk.length hq; simp at this
                    | cons _ _ => simp [Walk.cons_append]
                  rw [hrv] at heq
                  rw [heq]
                  exact rev_snd_mem_support_of_pos_local (.cons h₁ r₁) (by simp)
                exact hvb₁ hmem
              have hge := girth_le_length_of_nonBacktracking_closed hg _ _ rfl (by simp) hcl
              simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hge
              simp only [Walk.length_cons] at hb₁_le
              omega
          | cons h₂ r₂ =>
              rename_i y₁ y₂
              by_cases hy : y₁ = y₂
              · subst hy
                have hnb₁' : IsNonBacktracking r₁ :=
                  isNonBacktracking_of_append_right (p := .cons h₁ .nil) (q := r₁) hnb₁
                have hnb₂' : IsNonBacktracking r₂ :=
                  isNonBacktracking_of_append_right (p := .cons h₂ .nil) (q := r₂) hnb₂
                have hvb₁' : v ∉ r₁.support := fun hm => hvb₁ (List.mem_cons_of_mem _ hm)
                have hvb₂' : v ∉ r₂.support := fun hm => hvb₂ (List.mem_cons_of_mem _ hm)
                exact ih (r₁.length + r₂.length) (by simp at hsum; omega) r₁ r₂ rfl
                  (by simp at hb₁_le; omega) (by simp at hb₂_le; omega)
                  hnb₁' hnb₂' hv₁ hv₂ hne hvb₁' hvb₂'
              · let q₁ : G.Walk x v := (Walk.cons h₁ r₁).append (.cons hv₁.symm .nil)
                let q₂ : G.Walk v x := Walk.cons hv₂ (Walk.cons h₂ r₂).reverse
                have hnb_q₁ : IsNonBacktracking q₁ := by
                  refine isNonBacktracking_append_single_local (.cons h₁ r₁) hv₁.symm hnb₁ (by simp) ?_
                  intro heq
                  exact hvb₁ (heq ▸ rev_snd_mem_support_of_pos_local (.cons h₁ r₁) (by simp))
                have hnb_q₂ : IsNonBacktracking q₂ := by
                  refine isNonBacktracking_cons_of_not_mem_local hv₂ (Walk.cons h₂ r₂).reverse
                    (isNonBacktracking_reverse_local hnb₂) ?_
                  rwa [Walk.support_reverse, List.mem_reverse]
                have hrev_q₁ : q₁.reverse.snd = v₁ := by
                  simp [q₁, Walk.reverse_append]
                have hq₂_snd : q₂.snd = v₂ := by simp [q₂]
                have hrev_q₂ : q₂.reverse.snd = y₂ := by
                  have h1 : q₂.reverse = (Walk.cons h₂ r₂).append (.cons hv₂.symm .nil) := by
                    simp [q₂, Walk.reverse_cons]
                  rw [h1, Walk.cons_append, Walk.snd_cons]
                let c : G.Walk x x := q₁.append q₂
                have hnb_c : IsNonBacktracking c :=
                  isNonBacktracking_append_of_ne_local q₁ q₂ hnb_q₁ hnb_q₂ (by simp [q₁]) (by simp [q₂])
                    (by rw [hrev_q₁, hq₂_snd]; exact hne)
                have hc_len : c.length = s + 2 := by
                  simp only [c, q₁, q₂, Walk.length_append, Walk.length_cons, Walk.length_nil,
                    Walk.length_reverse] at hsum ⊢
                  omega
                have hrev_c : c.reverse.snd = y₂ := by
                  have h1 : c.reverse = q₂.reverse.append q₁.reverse := Walk.reverse_append q₁ q₂
                  rw [h1]
                  cases hqr : q₂.reverse with
                  | nil => have := congrArg Walk.length hqr; simp [q₂] at this
                  | cons _ _ =>
                      rw [Walk.cons_append, Walk.snd_cons]
                      rw [hqr, Walk.snd_cons] at hrev_q₂
                      exact hrev_q₂
                have hc_snd : c.snd = y₁ := by
                  dsimp only [c, q₁]
                  simp [Walk.cons_append]
                have hcyc_c : IsCyclicallyNonBacktracking c :=
                  isNonBacktracking_append_of_ne_local c c hnb_c hnb_c (by omega) (by omega)
                    (by rw [hrev_c, hc_snd]; exact Ne.symm hy)
                have hge := girth_le_length_of_nonBacktracking_closed hg _ c rfl (by omega) hnb_c
                have hcyc : c.IsCycle :=
                  tailless_nonBacktracking_lt_two_girth_isCycle hg c hcyc_c (by omega) (by omega)
                have hne8 := hno8 x c hcyc
                omega

end LocalWalkHelpers

section CoreC16AndC7Rigidity

variable {V : Type*} {G : SimpleGraph V}

/-- **Theorem 1 (`exists_C16_of_four_len4_nbWalks`)**:
**Core 4-Path `C_16` Obstruction**: In any `{C_3..C_6, C_8}`-free graph (`GirthAtLeast G 7`,
`NoCycleLen G 8`), if `u₁ ≠ u₂` are neighbors of `u`, `v₁ ≠ v₂` are neighbors of `v`, and
all 4 pairs `(u_i, v_j)` are joined by length-4 non-backtracking walks avoiding `u` and `v`,
then their concatenation `p₁₁ ++ p₂₁.reverse ++ p₂₂ ++ p₁₂.reverse` is a simple `C_16`. -/
theorem exists_C16_of_four_len4_nbWalks (hg : GirthAtLeast G 7) (hno8 : NoCycleLen G 8)
    {u v u₁ u₂ v₁ v₂ : V}
    (hu₁ : G.Adj u u₁) (hu₂ : G.Adj u u₂) (hu_ne : u₁ ≠ u₂)
    (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) (hv_ne : v₁ ≠ v₂)
    (p₁₁ : G.Walk u₁ v₁) (p₁₂ : G.Walk u₁ v₂) (p₂₁ : G.Walk u₂ v₁) (p₂₂ : G.Walk u₂ v₂)
    (hl₁₁ : p₁₁.length = 4) (hl₁₂ : p₁₂.length = 4) (hl₂₁ : p₂₁.length = 4) (hl₂₂ : p₂₂.length = 4)
    (hn₁₁ : IsNonBacktracking p₁₁) (hn₁₂ : IsNonBacktracking p₁₂)
    (hn₂₁ : IsNonBacktracking p₂₁) (hn₂₂ : IsNonBacktracking p₂₂)
    (hu₁₁ : u ∉ p₁₁.support) (hu₁₂ : u ∉ p₁₂.support)
    (hu₂₁ : u ∉ p₂₁.support) (hu₂₂ : u ∉ p₂₂.support)
    (hv₁₁ : v ∉ p₁₁.support) (hv₁₂ : v ∉ p₁₂.support)
    (hv₂₁ : v ∉ p₂₁.support) (hv₂₂ : v ∉ p₂₂.support) :
    ∃ c : G.Walk u₁ u₁, c.IsCycle ∧ c.length = 16 := by
  have hsame : ∀ {w₁ w₂ a₁ a₂ : V} (q₁ : G.Walk w₁ a₁) (q₂ : G.Walk w₁ a₂),
      q₁.length = 4 → q₂.length = 4 → IsNonBacktracking q₁ → IsNonBacktracking q₂ →
      G.Adj w₂ a₁ → G.Adj w₂ a₂ → a₁ ≠ a₂ → w₂ ∉ q₁.support → w₂ ∉ q₂.support →
      ∀ x : V, x ∈ q₁.support → x ∈ q₂.support → x = w₁ := by
    intro w₁ w₂ a₁ a₂ q₁ q₂ hq₁ hq₂ hnb₁ hnb₂ ha₁ ha₂ hane hw₁ hw₂ x hx₁ hx₂
    by_contra hxw
    obtain ⟨s₁, t₁, heq₁⟩ := exists_append_of_mem_support_local q₁ hx₁
    obtain ⟨s₂, t₂, heq₂⟩ := exists_append_of_mem_support_local q₂ hx₂
    have hs₁_pos : 1 ≤ s₁.length := by
      cases s₁ with | nil => exact absurd rfl hxw | cons _ _ => simp
    have hs₂_pos : 1 ≤ s₂.length := by
      cases s₂ with | nil => exact absurd rfl hxw | cons _ _ => simp
    have hl1 : s₁.length + t₁.length = 4 := by rw [← Walk.length_append, ← heq₁]; exact hq₁
    have hl2 : s₂.length + t₂.length = 4 := by rw [← Walk.length_append, ← heq₂]; exact hq₂
    have htw₁ : w₂ ∉ t₁.support := fun hm => hw₁ (by
      rw [heq₁, Walk.support_append]
      cases t₁ with
      | nil => simp at hm; subst hm; exact List.mem_append_left _ (Walk.end_mem_support s₁)
      | cons _ _ =>
          simp only [Walk.support_cons, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact List.mem_append_left _ (Walk.end_mem_support s₁)
          · exact List.mem_append_right _ hm')
    have htw₂ : w₂ ∉ t₂.support := fun hm => hw₂ (by
      rw [heq₂, Walk.support_append]
      cases t₂ with
      | nil => simp at hm; subst hm; exact List.mem_append_left _ (Walk.end_mem_support s₂)
      | cons _ _ =>
          simp only [Walk.support_cons, List.mem_cons] at hm
          rcases hm with rfl | hm'
          · exact List.mem_append_left _ (Walk.end_mem_support s₂)
          · exact List.mem_append_right _ hm')
    exact not_two_nbWalks_diff_end_sum_le_eight hg hno8 (t₁.length + t₂.length) t₁ t₂ rfl
      (by omega) (by omega) (isNonBacktracking_of_append_right (heq₁ ▸ hnb₁))
      (isNonBacktracking_of_append_right (heq₂ ▸ hnb₂)) ha₁ ha₂ hane htw₁ htw₂
  have hopp : ∀ {a₁ a₂ b₁ b₂ : V} (q₁ : G.Walk a₁ b₁) (q₂ : G.Walk a₂ b₂),
      q₁.length = 4 → q₂.length = 4 → IsNonBacktracking q₁ → IsNonBacktracking q₂ →
      G.Adj u a₁ → G.Adj u a₂ → a₁ ≠ a₂ → G.Adj v b₁ → G.Adj v b₂ → b₁ ≠ b₂ →
      u ∉ q₁.support → u ∉ q₂.support → v ∉ q₁.support → v ∉ q₂.support →
      ∀ x : V, x ∈ q₁.support → x ∈ q₂.support → False := by
    intro a₁ a₂ b₁ b₂ q₁ q₂ hq₁ hq₂ hnb₁ hnb₂ ha₁ ha₂ hane hb₁ hb₂ hbne hu1 hu2 hv1 hv2 x hx₁ hx₂
    obtain ⟨s₁, t₁, heq₁⟩ := exists_append_of_mem_support_local q₁ hx₁
    obtain ⟨s₂, t₂, heq₂⟩ := exists_append_of_mem_support_local q₂ hx₂
    have hl1 : s₁.length + t₁.length = 4 := by rw [← Walk.length_append, ← heq₁]; exact hq₁
    have hl2 : s₂.length + t₂.length = 4 := by rw [← Walk.length_append, ← heq₂]; exact hq₂
    by_cases hsum : s₁.length + s₂.length ≤ 4
    · have hus₁ : u ∉ s₁.support := fun hm => hu1 (by rw [heq₁, Walk.support_append]; exact List.mem_append_left _ hm)
      have hus₂ : u ∉ s₂.support := fun hm => hu2 (by rw [heq₂, Walk.support_append]; exact List.mem_append_left _ hm)
      have w1_nb : IsNonBacktracking (Walk.cons ha₁ s₁) :=
        isNonBacktracking_cons_of_not_mem_local ha₁ s₁ (isNonBacktracking_of_append_left (heq₁ ▸ hnb₁)) hus₁
      have w2_nb : IsNonBacktracking (Walk.cons ha₂ s₂) :=
        isNonBacktracking_cons_of_not_mem_local ha₂ s₂ (isNonBacktracking_of_append_left (heq₂ ▸ hnb₂)) hus₂
      have heq_w := nbWalk_eq_of_len_add_lt_girth hg (s₁.length + 1 + (s₂.length + 1))
        (.cons ha₁ s₁) (.cons ha₂ s₂) (by simp) w1_nb w2_nb (by omega)
      have := congrArg Walk.snd heq_w
      simp at this
      exact hane this
    · have htsum : t₁.length + t₂.length ≤ 4 := by omega
      have hvt₁ : v ∉ t₁.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]
        intro hm; apply hv1; rw [heq₁, Walk.support_append]
        cases t₁ with
        | nil => simp at hm; subst hm; exact List.mem_append_left _ (Walk.end_mem_support s₁)
        | cons _ _ =>
            simp only [Walk.support_cons, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact List.mem_append_left _ (Walk.end_mem_support s₁)
            · exact List.mem_append_right _ hm'
      have hvt₂ : v ∉ t₂.reverse.support := by
        rw [Walk.support_reverse, List.mem_reverse]
        intro hm; apply hv2; rw [heq₂, Walk.support_append]
        cases t₂ with
        | nil => simp at hm; subst hm; exact List.mem_append_left _ (Walk.end_mem_support s₂)
        | cons _ _ =>
            simp only [Walk.support_cons, List.mem_cons] at hm
            rcases hm with rfl | hm'
            · exact List.mem_append_left _ (Walk.end_mem_support s₂)
            · exact List.mem_append_right _ hm'
      have w1_nb : IsNonBacktracking (Walk.cons hb₁ t₁.reverse) :=
        isNonBacktracking_cons_of_not_mem_local hb₁ t₁.reverse
          (isNonBacktracking_reverse_local (isNonBacktracking_of_append_right (heq₁ ▸ hnb₁))) hvt₁
      have w2_nb : IsNonBacktracking (Walk.cons hb₂ t₂.reverse) :=
        isNonBacktracking_cons_of_not_mem_local hb₂ t₂.reverse
          (isNonBacktracking_reverse_local (isNonBacktracking_of_append_right (heq₂ ▸ hnb₂))) hvt₂
      have heq_w := nbWalk_eq_of_len_add_lt_girth hg (t₁.length + 1 + (t₂.length + 1))
        (.cons hb₁ t₁.reverse) (.cons hb₂ t₂.reverse) (by simp) w1_nb w2_nb (by omega)
      have := congrArg Walk.snd heq_w
      simp at this
      exact hbne this
  have h11_12 := hsame p₁₁ p₁₂ hl₁₁ hl₁₂ hn₁₁ hn₁₂ hv₁ hv₂ hv_ne hv₁₁ hv₁₂
  have h21_22 := hsame p₂₁ p₂₂ hl₂₁ hl₂₂ hn₂₁ hn₂₂ hv₁ hv₂ hv_ne hv₂₁ hv₂₂
  have h11_21 : ∀ x : V, x ∈ p₁₁.support → x ∈ p₂₁.support → x = v₁ := fun x hx1 hx2 =>
    hsame p₁₁.reverse p₂₁.reverse (by simpa using hl₁₁) (by simpa using hl₂₁)
      (isNonBacktracking_reverse_local hn₁₁) (isNonBacktracking_reverse_local hn₂₁)
      hu₁ hu₂ hu_ne (by rwa [Walk.support_reverse, List.mem_reverse])
      (by rwa [Walk.support_reverse, List.mem_reverse]) x
      (by rwa [Walk.support_reverse, List.mem_reverse])
      (by rwa [Walk.support_reverse, List.mem_reverse])
  have h12_22 : ∀ x : V, x ∈ p₁₂.support → x ∈ p₂₂.support → x = v₂ := fun x hx1 hx2 =>
    hsame p₁₂.reverse p₂₂.reverse (by simpa using hl₁₂) (by simpa using hl₂₂)
      (isNonBacktracking_reverse_local hn₁₂) (isNonBacktracking_reverse_local hn₂₂)
      hu₁ hu₂ hu_ne (by rwa [Walk.support_reverse, List.mem_reverse])
      (by rwa [Walk.support_reverse, List.mem_reverse]) x
      (by rwa [Walk.support_reverse, List.mem_reverse])
      (by rwa [Walk.support_reverse, List.mem_reverse])
  have h11_22 := hopp p₁₁ p₂₂ hl₁₁ hl₂₂ hn₁₁ hn₂₂ hu₁ hu₂ hu_ne hv₁ hv₂ hv_ne hu₁₁ hu₂₂ hv₁₁ hv₂₂
  have h12_21 := hopp p₁₂ p₂₁ hl₁₂ hl₂₁ hn₁₂ hn₂₁ hu₁ hu₂ hu_ne hv₂ hv₁ hv_ne.symm hu₁₂ hu₂₁ hv₁₂ hv₂₁
  let qA : G.Walk u₁ u₂ := p₁₁.append p₂₁.reverse
  let qB : G.Walk u₂ u₁ := p₂₂.append p₁₂.reverse
  let c : G.Walk u₁ u₁ := qA.append qB
  have hnd11 : p₁₁.support.Nodup := support_nodup_of_nb_lt_girth_local hg p₁₁ hn₁₁ (by omega)
  have hnd21 : p₂₁.reverse.support.Nodup := by
    rw [Walk.support_reverse, List.nodup_reverse]
    exact support_nodup_of_nb_lt_girth_local hg p₂₁ hn₂₁ (by omega)
  have hnd22 : p₂₂.support.Nodup := support_nodup_of_nb_lt_girth_local hg p₂₂ hn₂₂ (by omega)
  have hnd12 : p₁₂.reverse.support.Nodup := by
    rw [Walk.support_reverse, List.nodup_reverse]
    exact support_nodup_of_nb_lt_girth_local hg p₁₂ hn₁₂ (by omega)
  have hstart_not_tail : ∀ {a b : V} (w : G.Walk a b), w.support.Nodup → a ∉ w.support.tail := by
    intro a b w hnd
    cases w with
    | nil => simp
    | cons _ _ =>
        simp only [Walk.support_cons, List.tail_cons, List.nodup_cons] at hnd ⊢
        exact hnd.1
  have hnb_qA : IsNonBacktracking qA := by
    refine isNonBacktracking_append_of_ne_local p₁₁ p₂₁.reverse hn₁₁ (isNonBacktracking_reverse_local hn₂₁)
      (by omega) (by simp [hl₂₁]) ?_
    intro heq
    have hx1 : p₁₁.reverse.snd ∈ p₁₁.support := rev_snd_mem_support_of_pos_local p₁₁ (by omega)
    have hx2 : p₁₁.reverse.snd ∈ p₂₁.support := by
      rw [heq]; exact rev_snd_mem_support_of_pos_local p₂₁ (by omega)
    have hv1_eq := h11_21 _ hx1 hx2
    cases hq : p₁₁.reverse with
    | nil => have := congrArg Walk.length hq; simp [hl₁₁] at this
    | cons hadj _ => rw [hq, Walk.snd_cons] at hv1_eq; exact G.ne_of_adj hadj hv1_eq.symm
  have hnb_qB : IsNonBacktracking qB := by
    refine isNonBacktracking_append_of_ne_local p₂₂ p₁₂.reverse hn₂₂ (isNonBacktracking_reverse_local hn₁₂)
      (by omega) (by simp [hl₁₂]) ?_
    intro heq
    have hx1 : p₂₂.reverse.snd ∈ p₂₂.support := rev_snd_mem_support_of_pos_local p₂₂ (by omega)
    have hx2 : p₂₂.reverse.snd ∈ p₁₂.support := by
      rw [heq]; exact rev_snd_mem_support_of_pos_local p₁₂ (by omega)
    have hv2_eq := h12_22 _ hx2 hx1
    cases hq : p₂₂.reverse with
    | nil => have := congrArg Walk.length hq; simp [hl₂₂] at this
    | cons hadj _ => rw [hq, Walk.snd_cons] at hv2_eq; exact G.ne_of_adj hadj hv2_eq.symm
  have hnb_c : IsNonBacktracking c := by
    refine isNonBacktracking_append_of_ne_local qA qB hnb_qA hnb_qB
      (by simp [qA, hl₁₁, hl₂₁]) (by simp [qB, hl₂₂, hl₁₂]) ?_
    have hrA : qA.reverse.snd = p₂₁.snd := by
      have h1 : qA.reverse = p₂₁.append p₁₁.reverse := by simp [qA, Walk.reverse_append]
      rw [h1]
      cases p₂₁ with | nil => simp at hl₂₁ | cons _ _ => simp [Walk.cons_append]
    have hsB : qB.snd = p₂₂.snd := by
      dsimp only [qB]
      cases p₂₂ with | nil => simp at hl₂₂ | cons _ _ => simp [Walk.cons_append]
    rw [hrA, hsB]
    intro heq
    have hx1 : p₂₁.snd ∈ p₂₁.support := snd_mem_support_of_pos_local p₂₁ (by omega)
    have hx2 : p₂₁.snd ∈ p₂₂.support := heq ▸ snd_mem_support_of_pos_local p₂₂ (by omega)
    have hu2_eq := h21_22 _ hx1 hx2
    cases p₂₁ with | nil => simp at hl₂₁ | cons hadj _ => rw [Walk.snd_cons] at hu2_eq; exact G.ne_of_adj hadj hu2_eq.symm
  have htail_append : ∀ {a b d : V} (w₁ : G.Walk a b) (w₂ : G.Walk b d),
      (w₁.append w₂).support.tail = w₁.support.tail ++ w₂.support.tail := by
    intro a b d w₁ w₂
    rw [Walk.support_append]
    cases w₁ with | nil => simp | cons _ _ => simp
  have hnd_tail : c.support.tail.Nodup := by
    dsimp only [c, qA, qB]
    rw [htail_append, htail_append, htail_append]
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨hnd11.tail, hnd21.tail, ?_⟩, ⟨hnd22.tail, hnd12.tail, ?_⟩, ?_⟩
    · rintro x hx1 _ hx2 rfl
      have h1 : x ∈ p₁₁.support := List.mem_of_mem_tail hx1
      have h2 : x ∈ p₂₁.support := by
        have := List.mem_of_mem_tail hx2; rwa [Walk.support_reverse, List.mem_reverse] at this
      have hv1_eq := h11_21 x h1 h2; subst hv1_eq
      exact hstart_not_tail p₂₁.reverse hnd21 hx2
    · rintro x hx1 _ hx2 rfl
      have h1 : x ∈ p₂₂.support := List.mem_of_mem_tail hx1
      have h2 : x ∈ p₁₂.support := by
        have := List.mem_of_mem_tail hx2; rwa [Walk.support_reverse, List.mem_reverse] at this
      have hv2_eq := h12_22 x h2 h1; subst hv2_eq
      exact hstart_not_tail p₁₂.reverse hnd12 hx2
    · rintro x hxA _ hxB rfl
      rw [List.mem_append] at hxA hxB
      rcases hxA with hx11 | hx21 <;> rcases hxB with hx22 | hx12
      · exact h11_22 x (List.mem_of_mem_tail hx11) (List.mem_of_mem_tail hx22)
      · have h1 : x ∈ p₁₁.support := List.mem_of_mem_tail hx11
        have h2 : x ∈ p₁₂.support := by
          have := List.mem_of_mem_tail hx12; rwa [Walk.support_reverse, List.mem_reverse] at this
        have hu1_eq := h11_12 x h1 h2; subst hu1_eq
        exact hstart_not_tail p₁₁ hnd11 hx11
      · have h1 : x ∈ p₂₁.support := by
          have := List.mem_of_mem_tail hx21; rwa [Walk.support_reverse, List.mem_reverse] at this
        have h2 : x ∈ p₂₂.support := List.mem_of_mem_tail hx22
        have hu2_eq := h21_22 x h1 h2; subst hu2_eq
        exact hstart_not_tail p₂₂ hnd22 hx22
      · have h1 : x ∈ p₂₁.support := by
          have := List.mem_of_mem_tail hx21; rwa [Walk.support_reverse, List.mem_reverse] at this
        have h2 : x ∈ p₁₂.support := by
          have := List.mem_of_mem_tail hx12; rwa [Walk.support_reverse, List.mem_reverse] at this
        exact h12_21 x h2 h1
  refine ⟨c, isCycle_of_nb_nodup_tail_local c hnb_c (by simp [c, qA, qB, hl₁₁, hl₂₁, hl₂₂, hl₁₂]) hnd_tail,
    by simp [c, qA, qB, hl₁₁, hl₂₁, hl₂₂, hl₁₂]⟩

/-- **Theorem 2 (`cubic_girth7_noC8_noC16_edge_C7_le_three`)**:
**Exact `C_7`-Edge Rigidity**: In any `{C_3..C_6, C_8, C_16}`-free cubic graph, for every
directed edge `(u, v)`, at most **3** oriented simple `C_7`'s start with `u -> v`. -/
open Classical in
theorem cubic_girth7_noC8_noC16_edge_C7_le_three [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hreg : ∀ x : V, G.degree x = 3) (hg : GirthAtLeast G 7)
    (hno8 : NoCycleLen G 8) (hno16 : NoCycleLen G 16)
    {u v : V} (huv : G.Adj u v) :
    (((nbWalks G 7 u u).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle ∧ p.snd = v)).card ≤ 3 := by
  let E := (nbWalks G 7 u u).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle ∧ p.snd = v
  let U2 := (G.neighborFinset u).erase v
  let V2 := (G.neighborFinset v).erase u
  have hU2_card : U2.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr huv),
        G.card_neighborFinset_eq_degree, hreg u]
  have hV2_card : V2.card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).mpr huv.symm),
        G.card_neighborFinset_eq_degree, hreg v]
  let PairSet := (U2 ×ˢ V2).filter fun ab =>
    ∃ q : G.Walk ab.1 ab.2, q ∈ nbWalks G 4 ab.1 ab.2 ∧ u ∉ q.support ∧ v ∉ q.support
  have hE_le : E.card ≤ PairSet.card := by
    have hex : ∀ p ∈ E, ∃ (ui vj : V), (ui, vj) ∈ PairSet ∧
        ∃ (hu1 : G.Adj u ui) (hv1 : G.Adj v vj) (q : G.Walk vj ui),
          q.reverse ∈ nbWalks G 4 ui vj ∧
          p = (Walk.cons huv (Walk.cons hv1 q)).append (.cons hu1.symm .nil) := by
      intro p hp
      simp only [E, Finset.mem_filter, nbWalks, mem_finsetWalkLength_iff] at hp
      obtain ⟨⟨hlen, hnb⟩, _, hcyc, hsnd⟩ := hp
      cases p with
      | nil => simp at hlen
      | cons (v := v') h1 r1 =>
          have hv' : v' = v := by simpa [Walk.snd_cons] using hsnd
          subst hv'
          cases r1 with
          | nil => simp at hlen
          | cons (v := vj) h2 r2 =>
              have hnd := hcyc.support_nodup
              obtain ⟨ui, q, last, hr2_eq, hq_len⟩ := walk_split_at_local G 4 r2 (by simp at hlen; omega)
              have hlast_len : last.length = 1 := by
                have := congrArg Walk.length hr2_eq; rw [Walk.length_append] at this; simp at hlen; omega
              cases last with
              | nil => simp at hlast_len
              | cons hlast rnil =>
                  cases rnil with
                  | cons _ _ => simp at hlast_len
                  | nil =>
                      have hp_eq : Walk.cons h1 (Walk.cons h2 r2) =
                          (Walk.cons h1 (Walk.cons h2 q)).append (.cons hlast .nil) := by
                        rw [hr2_eq, Walk.cons_append, Walk.cons_append]
                      have hnb_r1 : IsNonBacktracking (Walk.cons h2 r2) :=
                        isNonBacktracking_of_append_right (p := .cons h1 .nil) (q := .cons h2 r2) hnb
                      have hnb_r2 : IsNonBacktracking r2 :=
                        isNonBacktracking_of_append_right (p := .cons h2 .nil) (q := r2) hnb_r1
                      have hnb_q : IsNonBacktracking q :=
                        isNonBacktracking_of_append_left (hr2_eq ▸ hnb_r2)
                      have hnd_r1 : (Walk.cons h2 r2).support.Nodup := by
                        simpa [Walk.support_cons] using hnd
                      have hne_vj : vj ≠ u := by intro heq; subst heq; exact hnb.1 rfl
                      have hne_ui : ui ≠ v' := by
                        intro heq; subst heq
                        simp only [Walk.support_cons, List.nodup_cons] at hnd_r1
                        have hm : v' ∈ r2.support := by
                          rw [hr2_eq, Walk.support_append]
                          exact List.mem_append_left _ (Walk.end_mem_support q)
                        exact hnd_r1.1 hm
                      have hu_not_q : u ∉ q.support := by
                        intro hm
                        have hnd_r2 : r2.support.Nodup := by
                          simp only [Walk.support_cons, List.nodup_cons] at hnd_r1; exact hnd_r1.2
                        rw [hr2_eq, Walk.support_append] at hnd_r2
                        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
                          List.nodup_append, List.nodup_singleton, List.mem_singleton, true_and] at hnd_r2
                        exact hnd_r2.2 u hm u rfl rfl
                      have hv_not_q : v' ∉ q.support := by
                        intro hm
                        simp only [Walk.support_cons, List.nodup_cons] at hnd_r1
                        exact hnd_r1.1 (by rw [hr2_eq, Walk.support_append]; exact List.mem_append_left _ hm)
                      have hui_mem : ui ∈ U2 :=
                        Finset.mem_erase.mpr ⟨hne_ui, (G.mem_neighborFinset u ui).mpr hlast.symm⟩
                      have hvj_mem : vj ∈ V2 :=
                        Finset.mem_erase.mpr ⟨hne_vj, (G.mem_neighborFinset v' vj).mpr h2⟩
                      have hpair : (ui, vj) ∈ PairSet := by
                        simp only [PairSet, Finset.mem_filter, Finset.mem_product]
                        refine ⟨⟨hui_mem, hvj_mem⟩, q.reverse, ?_, ?_, ?_⟩
                        · simp [nbWalks, mem_finsetWalkLength_iff, hq_len, isNonBacktracking_reverse_local hnb_q]
                        · rwa [Walk.support_reverse, List.mem_reverse]
                        · rwa [Walk.support_reverse, List.mem_reverse]
                      exact ⟨ui, vj, hpair, hlast.symm, h2, q,
                        by simp [nbWalks, mem_finsetWalkLength_iff, hq_len, isNonBacktracking_reverse_local hnb_q],
                        hp_eq⟩
    choose f1 f2 hpair hrec using hex
    refine Finset.card_le_card_of_injOn
      (fun p => if hp : p ∈ E then (f1 p hp, f2 p hp) else (u, v))
      (fun p hp => by
        simp only [Finset.mem_coe] at hp ⊢
        simp only [hp, ↓reduceDIte]
        exact hpair p hp)
      (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    simp only [Finset.mem_coe] at hp₁ hp₂
    simp only [hp₁, hp₂, ↓reduceDIte, Prod.mk.injEq] at heq
    obtain ⟨hu1, hv1, q1, hq1_mem, hp1_eq⟩ := hrec p₁ hp₁
    obtain ⟨hu2, hv2, q2, hq2_mem, hp2_eq⟩ := hrec p₂ hp₂
    rcases heq with ⟨h1, h2⟩
    rw [hp1_eq, hp2_eq]
    generalize f1 p₁ hp₁ = a₁ at hu1 q1 hq1_mem h1
    generalize f1 p₂ hp₂ = a₂ at hu2 q2 hq2_mem h1
    generalize f2 p₁ hp₁ = b₁ at hv1 q1 hq1_mem h2
    generalize f2 p₂ hp₂ = b₂ at hv2 q2 hq2_mem h2
    subst h1; subst h2
    have hcard := nbWalks_four_card_le_one_of_girth7_noC8 hg hno8 a₁ b₁
    rw [Finset.card_le_one] at hcard
    have hr := hcard q1.reverse hq1_mem q2.reverse hq2_mem
    have hq_eq : q1 = q2 := by simpa using congrArg Walk.reverse hr
    subst hq_eq; rfl
  have hPair_le : PairSet.card ≤ 3 := by
    have h4 : (U2 ×ˢ V2).card = 4 := by rw [Finset.card_product, hU2_card, hV2_card]
    have hsub : PairSet ⊆ U2 ×ˢ V2 := Finset.filter_subset _ _
    have hle4 : PairSet.card ≤ 4 := h4 ▸ Finset.card_le_card hsub
    by_contra hgt3
    have hPair_eq : PairSet = U2 ×ˢ V2 := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨u₁, u₂, hu_ne, hU2_eq⟩ := finset_card_two_iff_local hU2_card
    obtain ⟨v₁, v₂, hv_ne, hV2_eq⟩ := finset_card_two_iff_local hV2_card
    have hget : ∀ a ∈ U2, ∀ b ∈ V2,
        ∃ q : G.Walk a b, q.length = 4 ∧ IsNonBacktracking q ∧ u ∉ q.support ∧ v ∉ q.support := by
      intro a ha b hb
      have hmem : (a, b) ∈ PairSet := by rw [hPair_eq]; exact Finset.mem_product.mpr ⟨ha, hb⟩
      simp only [PairSet, Finset.mem_filter, nbWalks, mem_finsetWalkLength_iff] at hmem
      obtain ⟨_, q, ⟨hl, hnb⟩, huq, hvq⟩ := hmem
      exact ⟨q, hl, hnb, huq, hvq⟩
    have hu₁_mem : u₁ ∈ U2 := by rw [hU2_eq]; simp
    have hu₂_mem : u₂ ∈ U2 := by rw [hU2_eq]; simp
    have hv₁_mem : v₁ ∈ V2 := by rw [hV2_eq]; simp
    have hv₂_mem : v₂ ∈ V2 := by rw [hV2_eq]; simp
    obtain ⟨p₁₁, hl₁₁, hn₁₁, hu₁₁, hv₁₁⟩ := hget u₁ hu₁_mem v₁ hv₁_mem
    obtain ⟨p₁₂, hl₁₂, hn₁₂, hu₁₂, hv₁₂⟩ := hget u₁ hu₁_mem v₂ hv₂_mem
    obtain ⟨p₂₁, hl₂₁, hn₂₁, hu₂₁, hv₂₁⟩ := hget u₂ hu₂_mem v₁ hv₁_mem
    obtain ⟨p₂₂, hl₂₂, hn₂₂, hu₂₂, hv₂₂⟩ := hget u₂ hu₂_mem v₂ hv₂_mem
    obtain ⟨c, hc_cyc, hc_len⟩ := exists_C16_of_four_len4_nbWalks hg hno8
      ((G.mem_neighborFinset u u₁).mp (Finset.mem_erase.mp hu₁_mem).2)
      ((G.mem_neighborFinset u u₂).mp (Finset.mem_erase.mp hu₂_mem).2) hu_ne
      ((G.mem_neighborFinset v v₁).mp (Finset.mem_erase.mp hv₁_mem).2)
      ((G.mem_neighborFinset v v₂).mp (Finset.mem_erase.mp hv₂_mem).2) hv_ne
      p₁₁ p₁₂ p₂₁ p₂₂ hl₁₁ hl₁₂ hl₂₁ hl₂₂ hn₁₁ hn₁₂ hn₂₁ hn₂₂
      hu₁₁ hu₁₂ hu₂₁ hu₂₂ hv₁₁ hv₁₂ hv₂₁ hv₂₂
    exact hno16 u₁ c hc_cyc hc_len
  exact le_trans hE_le hPair_le

private theorem even_card_of_invol_no_fixed {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (hmem : ∀ a ∈ s, f a ∈ s) (hinvol : ∀ a ∈ s, f (f a) = a)
    (hne : ∀ a ∈ s, f a ≠ a) : Even s.card := by
  classical
  suffices ∀ n : ℕ, ∀ t : Finset α, t.card = n →
      (∀ a ∈ t, f a ∈ t) → (∀ a ∈ t, f (f a) = a) → (∀ a ∈ t, f a ≠ a) → Even t.card from
    this s.card s rfl hmem hinvol hne
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro t hcard hm hi hne'
      by_cases hemp : t = ∅
      · subst hemp; simp
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let b := f a
        have hb : b ∈ t := hm a ha
        have hba : b ≠ a := hne' a ha
        let t' := (t.erase a).erase b
        have hb_mem : b ∈ t.erase a := Finset.mem_erase.mpr ⟨hba, hb⟩
        have hcard' : t'.card + 2 = t.card := by
          have h1 : t'.card + 1 = (t.erase a).card := Finset.card_erase_add_one hb_mem
          have h2 : (t.erase a).card + 1 = t.card := Finset.card_erase_add_one ha
          omega
        have hm' : ∀ x ∈ t', f x ∈ t' := by
          intro x hx
          have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
          have hx1 := (Finset.mem_erase.mp hx).2
          have hxa : x ≠ a := (Finset.mem_erase.mp hx1).1
          have hxt : x ∈ t := (Finset.mem_erase.mp hx1).2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hm x hxt⟩⟩
          · intro hfx; exact hxa (by rw [← hi x hxt, hfx, hi a ha])
          · intro hfx; exact hxb (by rw [← hi x hxt, hfx])
        have hi' : ∀ x ∈ t', f (f x) = x := fun x hx =>
          hi x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        have hne'' : ∀ x ∈ t', f x ≠ x := fun x hx =>
          hne' x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        have hev := ih t'.card (by omega) t' rfl hm' hi' hne''
        rcases hev with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩

/-- **Theorem 3 (`cubic_girth7_noC8_noC16_vertex_C7_le_eight_oriented`)**:
**Exact `C_7`-Vertex Rigidity**: In any `{C_3..C_6, C_8, C_16}`-free cubic graph, every
vertex `v` lies in at most **8** oriented rooted simple `C_7`'s (at most **4** unoriented `C_7`'s). -/
open Classical in
theorem cubic_girth7_noC8_noC16_vertex_C7_le_eight_oriented [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hreg : ∀ x : V, G.degree x = 3) (hg : GirthAtLeast G 7)
    (hno8 : NoCycleLen G 8) (hno16 : NoCycleLen G 16) (v : V) :
    ((nbWalks G 7 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle).card ≤ 8 := by
  let C7v := (nbWalks G 7 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle
  have hle9 : C7v.card ≤ 9 := by
    let T := (G.neighborFinset v).sigma fun w =>
      (nbWalks G 7 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle ∧ p.snd = w
    have hinj : C7v.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun p => ⟨p.snd, p⟩) (fun p hp => ?_) (fun p₁ _ p₂ _ heq => ?_)
      · simp only [C7v, Finset.mem_coe, Finset.mem_filter, nbWalks, mem_finsetWalkLength_iff] at hp
        have hsnd_mem : p.snd ∈ G.neighborFinset v := by
          cases p with
          | nil => simp at hp
          | cons h₁ _ => simp only [Walk.snd_cons]; exact (G.mem_neighborFinset v _).mpr h₁
        exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hsnd_mem, by
          simp [nbWalks, mem_finsetWalkLength_iff, hp.1.1, hp.1.2, hp.2.1, hp.2.2]⟩)
      · simp only [Sigma.mk.inj_iff] at heq
        exact eq_of_heq heq.2
    have hT : T.card ≤ 9 := by
      rw [Finset.card_sigma]
      have hw : ∀ w ∈ G.neighborFinset v,
          ((nbWalks G 7 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle ∧ p.snd = w).card ≤ 3 :=
        fun w hw => cubic_girth7_noC8_noC16_edge_C7_le_three hreg hg hno8 hno16
          ((G.mem_neighborFinset v w).mp hw)
      calc (∑ w ∈ G.neighborFinset v,
              ((nbWalks G 7 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle ∧ p.snd = w).card)
          ≤ ∑ _w ∈ G.neighborFinset v, 3 := Finset.sum_le_sum hw
        _ = (G.neighborFinset v).card * 3 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 9 := by rw [G.card_neighborFinset_eq_degree, hreg v]
    exact le_trans hinj hT
  have heven : Even C7v.card := by
    refine even_card_of_invol_no_fixed C7v Walk.reverse ?_ (fun p _ => Walk.reverse_reverse p) ?_
    · intro p hp
      simp only [C7v, Finset.mem_filter, nbWalks, mem_finsetWalkLength_iff] at hp ⊢
      refine ⟨⟨by simpa using hp.1.1, isNonBacktracking_reverse_local hp.1.2⟩, ?_, hp.2.2.reverse⟩
      have hrev_app : p.reverse.append p.reverse = (p.append p).reverse := by
        rw [Walk.reverse_append]
      rw [IsCyclicallyNonBacktracking, hrev_app]
      exact isNonBacktracking_reverse_local hp.2.1
    · intro p hp heq
      simp only [C7v, Finset.mem_filter, nbWalks, mem_finsetWalkLength_iff] at hp
      have hne : p.reverse.snd ≠ p.snd :=
        rev_snd_ne_snd_of_nb_append_local p p hp.2.1 (by omega) (by omega)
      exact hne (congrArg Walk.snd heq)
  rcases heven with ⟨k, hk⟩
  omega

/-- **Theorem 4 (`simpleCycleWalkCount7_le_8n_of_girth7_noC8_noC16`)**:
Global `C_7`-density ceiling: In any `{C_3..C_6, C_8, C_16}`-free cubic graph on `n` vertices,
`simpleCycleWalkCount G 7 ≤ 8 * n` (equivalently `N_7 ≤ (4/7) * n`). -/
theorem simpleCycleWalkCount7_le_8n_of_girth7_noC8_noC16 [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj]
    (hreg : ∀ x : V, G.degree x = 3) (hg : GirthAtLeast G 7)
    (hno8 : NoCycleLen G 8) (hno16 : NoCycleLen G 16) :
    simpleCycleWalkCount G 7 ≤ 8 * Fintype.card V := by
  classical
  unfold simpleCycleWalkCount
  calc (∑ v : V, ((nbWalks G 7 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle).card)
      ≤ ∑ _v : V, 8 := Finset.sum_le_sum fun v _ =>
        cubic_girth7_noC8_noC16_vertex_C7_le_eight_oriented hreg hg hno8 hno16 v
    _ = 8 * Fintype.card V := by simp [Finset.sum_const, mul_comm]

end CoreC16AndC7Rigidity

section Ball4AndSingleClusterClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact 4-ball around `v`: vertices reachable from `v` by a walk of length `≤ 4`. -/
noncomputable def ball4 (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun x => ∃ w : G.Walk v x, w.length ≤ 4

private theorem cubic_nbWalks_from_card (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x : V, G.degree x = 3) (v : V) :
    ∀ k : ℕ, 1 ≤ k → ((Finset.univ : Finset V).sigma fun u => nbWalks G k v u).card = 3 * 2 ^ (k - 1) := by
  intro k hk
  cases k with
  | zero => omega
  | succ m =>
      let LHS := (Finset.univ : Finset V).sigma fun u => nbWalks G (m + 1) v u
      let RHS := (G.neighborFinset v).sigma fun w => nbStartAvoid G m w v
      let toRHS : (u : V) × G.Walk v u → (w : V) × (u : V) × G.Walk w u
        | ⟨_, .nil⟩ => ⟨v, ⟨v, .nil⟩⟩
        | ⟨u, @Walk.cons _ _ _ w _ _ q⟩ => ⟨w, ⟨u, q⟩⟩
      have hcard_eq : LHS.card = RHS.card := by
        refine Finset.card_bij (fun x _ => toRHS x) (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun y hy => ?_)
        · rcases x with ⟨u, p⟩
          simp only [LHS, Finset.mem_sigma, Finset.mem_univ, true_and, nbWalks, Finset.mem_filter,
            mem_finsetWalkLength_iff] at hx
          cases p with
          | nil => simp at hx
          | cons (v := w) hvw q =>
              dsimp only [toRHS]
              refine Finset.mem_sigma.mpr ⟨(G.mem_neighborFinset v w).mpr hvw, ?_⟩
              simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
                true_and, nbWalks, mem_finsetWalkLength_iff]
              refine ⟨⟨by simpa using hx.1, ?_⟩, ?_⟩
              · cases q with | nil => trivial | cons _ _ => exact hx.2.2
              · cases q with
                | nil => left; simpa using hx.1.symm
                | cons _ _ => right; exact Ne.symm hx.2.1
        · rcases x₁ with ⟨u₁, p₁⟩; rcases x₂ with ⟨u₂, p₂⟩
          simp only [LHS, Finset.mem_sigma, Finset.mem_univ, true_and, nbWalks, Finset.mem_filter,
            mem_finsetWalkLength_iff] at hx₁ hx₂
          cases p₁ with
          | nil => simp at hx₁
          | cons h₁ q₁ =>
              cases p₂ with
              | nil => simp at hx₂
              | cons h₂ q₂ =>
                  simp only [toRHS, Sigma.mk.inj_iff] at heq
                  rcases heq with ⟨rfl, hq⟩
                  have hq' := eq_of_heq hq
                  simp only [Sigma.mk.inj_iff] at hq'
                  rcases hq' with ⟨rfl, hw⟩
                  have hw' := eq_of_heq hw
                  subst hw'; rfl
        · rcases y with ⟨w, ⟨u, q⟩⟩
          simp only [RHS, Finset.mem_sigma, nbStartAvoid, Finset.mem_filter, Finset.mem_univ,
            true_and, nbWalks, mem_finsetWalkLength_iff] at hy
          have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hy.1
          have hnb_c : IsNonBacktracking (Walk.cons hvw q) := by
            cases q with
            | nil => trivial
            | cons _ _ =>
                rcases hy.2.2 with h0 | hne
                · simp at hy; omega
                · exact ⟨Ne.symm hne, hy.2.1.2⟩
          refine ⟨⟨u, Walk.cons hvw q⟩, ?_, rfl⟩
          simp [LHS, nbWalks, mem_finsetWalkLength_iff, hy.2.1.1, hnb_c]
      have hstart_eq : ∀ (r : ℕ) (w avoid : V), G.Adj w avoid → (nbStartAvoid G r w avoid).card = 2 ^ r := by
        intro r
        induction r with
        | zero =>
            intro w avoid _
            have heq : nbStartAvoid G 0 w avoid = {⟨w, .nil⟩} := by
              ext ⟨u, p⟩
              simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
                true_and, nbWalks, mem_finsetWalkLength_iff, Finset.mem_singleton]
              constructor
              · rintro ⟨⟨hl, _⟩, _⟩
                cases p with | nil => rfl | cons _ _ => simp at hl
              · rintro rfl; simp [IsNonBacktracking]
            rw [heq, Finset.card_singleton]; rfl
        | succ r ih =>
            intro w avoid havoid
            let T := ((G.neighborFinset w).erase avoid).sigma fun z => nbStartAvoid G r z w
            let toT : (u : V) × G.Walk w u → (z : V) × (u : V) × G.Walk z u
              | ⟨_, .nil⟩ => ⟨avoid, ⟨avoid, .nil⟩⟩
              | ⟨u, @Walk.cons _ _ _ z _ _ q⟩ => ⟨z, ⟨u, q⟩⟩
            have hbij : (nbStartAvoid G (r + 1) w avoid).card = T.card := by
              refine Finset.card_bij (fun x _ => toT x) (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ heq => ?_) (fun y hy => ?_)
              · rcases x with ⟨u, p⟩
                simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
                  true_and, nbWalks, mem_finsetWalkLength_iff] at hx
                cases p with
                | nil => simp at hx
                | cons (v := z) hwz q =>
                    dsimp only [toT]
                    have hne : z ≠ avoid := by
                      rcases hx.2 with h0 | hne
                      · omega
                      · simpa [Walk.snd_cons] using hne
                    refine Finset.mem_sigma.mpr ⟨Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset w z).mpr hwz⟩, ?_⟩
                    simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
                      true_and, nbWalks, mem_finsetWalkLength_iff]
                    refine ⟨⟨by simpa using hx.1.1, ?_⟩, ?_⟩
                    · cases q with | nil => trivial | cons _ _ => exact hx.1.2.2
                    · cases q with
                      | nil => left; simpa using hx.1.1.symm
                      | cons _ _ => right; exact Ne.symm hx.1.2.1
              · rcases x₁ with ⟨u₁, p₁⟩; rcases x₂ with ⟨u₂, p₂⟩
                simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
                  true_and, nbWalks, mem_finsetWalkLength_iff] at hx₁ hx₂
                cases p₁ with
                | nil => simp at hx₁
                | cons h₁ q₁ =>
                    cases p₂ with
                    | nil => simp at hx₂
                    | cons h₂ q₂ =>
                        simp only [toT, Sigma.mk.inj_iff] at heq
                        rcases heq with ⟨rfl, hq⟩
                        have hq' := eq_of_heq hq
                        simp only [Sigma.mk.inj_iff] at hq'
                        rcases hq' with ⟨rfl, hw⟩
                        have hw' := eq_of_heq hw
                        subst hw'; rfl
              · rcases y with ⟨z, ⟨u, q⟩⟩
                simp only [T, Finset.mem_sigma, Finset.mem_erase, G.mem_neighborFinset, nbStartAvoid,
                  Finset.mem_filter, Finset.mem_univ, true_and, nbWalks, mem_finsetWalkLength_iff] at hy
                have hnb_c : IsNonBacktracking (Walk.cons hy.1.2 q) := by
                  cases q with
                  | nil => trivial
                  | cons _ _ =>
                      rcases hy.2.2 with h0 | hne
                      · simp at hy; omega
                      · exact ⟨Ne.symm hne, hy.2.1.2⟩
                refine ⟨⟨u, Walk.cons hy.1.2 q⟩, ?_, rfl⟩
                simp [nbStartAvoid, nbWalks, mem_finsetWalkLength_iff, hy.2.1.1, hnb_c, hy.1.1]
            rw [hbij, Finset.card_sigma]
            have hconst : ∀ z ∈ (G.neighborFinset w).erase avoid, (nbStartAvoid G r z w).card = 2 ^ r :=
              fun z hz => ih z w ((G.mem_neighborFinset w z).mp (Finset.mem_erase.mp hz).2).symm
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
                Finset.card_erase_of_mem ((G.mem_neighborFinset w avoid).mpr havoid),
                G.card_neighborFinset_eq_degree, hreg w]
            ring
      rw [hcard_eq, Finset.card_sigma]
      have hconst : ∀ w ∈ G.neighborFinset v, (nbStartAvoid G m w v).card = 2 ^ m :=
        fun w hw => hstart_eq m w v ((G.mem_neighborFinset v w).mp hw).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
          G.card_neighborFinset_eq_degree, hreg v]
      simp

/-- **Theorem 5 (`cubic_girth7_noC8_noC16_ball4_card_ge_38`)**:
**Exact 4-Ball Size Floor**: In any `{C_3..C_6, C_8, C_16}`-free cubic graph, every
4-ball `ball4 G v` has cardinality at least `38`. -/
theorem cubic_girth7_noC8_noC16_ball4_card_ge_38 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x : V, G.degree x = 3) (hg : GirthAtLeast G 7)
    (hno8 : NoCycleLen G 8) (hno16 : NoCycleLen G 16) (v : V) :
    38 ≤ (ball4 G v).card := by
  classical
  let L (k : ℕ) : Finset V := Finset.univ.filter fun u => (nbWalks G k v u).Nonempty
  have huniq : ∀ k ≤ 4, ∀ u : V, (nbWalks G k v u).card ≤ 1 := by
    intro k hk u
    by_cases h4 : k = 4
    · subst h4; exact nbWalks_four_card_le_one_of_girth7_noC8 hg hno8 v u
    · rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      simp only [nbWalks, Finset.mem_filter, mem_finsetWalkLength_iff] at hp₁ hp₂
      exact nbWalk_eq_of_len_add_lt_girth hg (k + k) p₁ p₂ (by omega) hp₁.2 hp₂.2 (by omega)
  have hL_card : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → (L k).card = 3 * 2 ^ (k - 1) := by
    intro k hk1 hk4
    have hsum := cubic_nbWalks_from_card G hreg v k hk1
    rw [Finset.card_sigma] at hsum
    have heq : (∑ u : V, (nbWalks G k v u).card) = (L k).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hne : (nbWalks G k v u).Nonempty
      · have hle := huniq k hk4 u
        have hpos := Finset.card_pos.mpr hne
        simp only [hne, ↓reduceIte]; omega
      · simp only [hne, ↓reduceIte]
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega
  have hL0 : L 0 = {v} := by
    ext u
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.Nonempty,
      nbWalks, mem_finsetWalkLength_iff]
    constructor
    · rintro ⟨p, hl, _⟩; cases p with | nil => rfl | cons _ _ => simp at hl
    · rintro rfl; exact ⟨.nil, rfl, trivial⟩
  have hdisj_lt : ∀ i j : ℕ, i < j → i + j < 7 → Disjoint (L i) (L j) := by
    intro i j hij hsum
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty,
      nbWalks, mem_finsetWalkLength_iff] at hui huj
    obtain ⟨p₁, hl₁, hnb₁⟩ := hui
    obtain ⟨p₂, hl₂, hnb₂⟩ := huj
    have heq := nbWalk_eq_of_len_add_lt_girth hg (i + j) p₁ p₂ (by omega) hnb₁ hnb₂ hsum
    have := congrArg Walk.length heq
    omega
  have hL43 : (L 4 ∩ L 3).card ≤ 8 := by
    let C7v := (nbWalks G 7 v v).filter fun p => IsCyclicallyNonBacktracking p ∧ p.IsCycle
    have hle_c7 : (L 4 ∩ L 3).card ≤ C7v.card := by
      have hex : ∀ u ∈ L 4 ∩ L 3, ∃ c ∈ C7v, ∃ (p₁ p₂ : G.Walk v u),
          p₁ ∈ nbWalks G 4 v u ∧ p₂ ∈ nbWalks G 3 v u ∧ c = p₁.append p₂.reverse := by
        intro u hu
        have hu1 : u ∈ L 4 := (Finset.mem_inter.mp hu).1
        have hu2 : u ∈ L 3 := (Finset.mem_inter.mp hu).2
        obtain ⟨p₁, hp₁⟩ := (Finset.mem_filter.mp hu1).2
        obtain ⟨p₂, hp₂⟩ := (Finset.mem_filter.mp hu2).2
        have hp₁' := hp₁; have hp₂' := hp₂
        simp only [nbWalks, Finset.mem_filter, mem_finsetWalkLength_iff] at hp₁' hp₂'
        have hsnd_ne : p₁.snd ≠ p₂.snd := by
          cases p₁ with
          | nil => simp at hp₁'
          | cons h₁ r₁ =>
              cases p₂ with
              | nil => simp at hp₂'
              | cons h₂ r₂ =>
                  intro heq; simp only [Walk.snd_cons] at heq; subst heq
                  have hr1 : IsNonBacktracking r₁ :=
                    isNonBacktracking_of_append_right (p := .cons h₁ .nil) (q := r₁) hp₁'.2
                  have hr2 : IsNonBacktracking r₂ :=
                    isNonBacktracking_of_append_right (p := .cons h₂ .nil) (q := r₂) hp₂'.2
                  have := nbWalk_eq_of_len_add_lt_girth hg 5 r₁ r₂ (by simp at hp₁' hp₂'; omega) hr1 hr2 (by omega)
                  have hl := congrArg Walk.length this; simp at hp₁' hp₂'; omega
        have hrev_ne : p₁.reverse.snd ≠ p₂.reverse.snd := by
          intro heq
          cases hq₁ : p₁.reverse with
          | nil => have := congrArg Walk.length hq₁; simp [hp₁'.1] at this
          | cons a₁ t₁ =>
              cases hq₂ : p₂.reverse with
              | nil => have := congrArg Walk.length hq₂; simp [hp₂'.1] at this
              | cons a₂ t₂ =>
                  rw [hq₁, hq₂, Walk.snd_cons, Walk.snd_cons] at heq; subst heq
                  have ht1 : IsNonBacktracking t₁ :=
                    isNonBacktracking_of_append_right (p := .cons a₁ .nil) (q := t₁)
                      (hq₁ ▸ isNonBacktracking_reverse_local hp₁'.2)
                  have ht2 : IsNonBacktracking t₂ :=
                    isNonBacktracking_of_append_right (p := .cons a₂ .nil) (q := t₂)
                      (hq₂ ▸ isNonBacktracking_reverse_local hp₂'.2)
                  have hl1 : t₁.length = 3 := by have := congrArg Walk.length hq₁; simp [hp₁'.1] at this; omega
                  have hl2 : t₂.length = 2 := by have := congrArg Walk.length hq₂; simp [hp₂'.1] at this; omega
                  have := nbWalk_eq_of_len_add_lt_girth hg 5 t₁ t₂ (by omega) ht1 ht2 (by omega)
                  have hl := congrArg Walk.length this; omega
        let c : G.Walk v v := p₁.append p₂.reverse
        have hnb_c : IsNonBacktracking c :=
          isNonBacktracking_append_of_ne_local p₁ p₂.reverse hp₁'.2 (isNonBacktracking_reverse_local hp₂'.2)
            (by omega) (by simp [hp₂'.1]) hrev_ne
        have hrev_c : c.reverse.snd = p₂.snd := by
          have h1 : c.reverse = p₂.append p₁.reverse := by simp [c, Walk.reverse_append]
          rw [h1]
          cases p₂ with | nil => simp at hp₂' | cons _ _ => simp [Walk.cons_append]
        have hc_snd : c.snd = p₁.snd := by
          dsimp only [c]
          cases p₁ with | nil => simp at hp₁' | cons _ _ => simp [Walk.cons_append]
        have hcyc_c : IsCyclicallyNonBacktracking c :=
          isNonBacktracking_append_of_ne_local c c hnb_c hnb_c (by simp [c, hp₁'.1, hp₂'.1])
            (by simp [c, hp₁'.1, hp₂'.1]) (by rw [hrev_c, hc_snd]; exact Ne.symm hsnd_ne)
        have hc_cyc : c.IsCycle :=
          tailless_nonBacktracking_lt_two_girth_isCycle hg c hcyc_c
            (by simp [c, hp₁'.1, hp₂'.1]) (by simp [c, hp₁'.1, hp₂'.1])
        exact ⟨c, by simp [C7v, nbWalks, mem_finsetWalkLength_iff, c, hp₁'.1, hp₂'.1, hnb_c, hcyc_c, hc_cyc],
          p₁, p₂, hp₁, hp₂, rfl⟩
      choose f hf_mem hf_rec using hex
      refine Finset.card_le_card_of_injOn (fun u => if hu : u ∈ L 4 ∩ L 3 then f u hu else .nil)
        (fun u hu => by
          simp only [Finset.mem_coe] at hu ⊢
          simp only [hu, ↓reduceDIte]
          exact hf_mem u hu)
        (fun u₁ hu₁ u₂ hu₂ heq => ?_)
      simp only [Finset.mem_coe] at hu₁ hu₂
      simp only [hu₁, hu₂, ↓reduceDIte] at heq
      obtain ⟨p₁, q₁, hp₁, _, h1⟩ := hf_rec u₁ hu₁
      obtain ⟨p₂, q₂, hp₂, _, h2⟩ := hf_rec u₂ hu₂
      rw [h1, h2] at heq
      have hgetv : ∀ {a b c : V} (w₁ : G.Walk a b) (w₂ : G.Walk b c),
          (w₁.append w₂).getVert w₁.length = b := by
        intro a b c w₁ w₂
        induction w₁ with
        | nil => simp
        | cons _ r ih => exact ih w₂
      simp only [nbWalks, Finset.mem_filter, mem_finsetWalkLength_iff] at hp₁ hp₂
      have hgv := congrArg (fun w : G.Walk v v => w.getVert 4) heq
      have hL1 : (p₁.append q₁.reverse).getVert 4 = u₁ := by rw [← hp₁.1]; exact hgetv p₁ q₁.reverse
      have hL2 : (p₂.append q₂.reverse).getVert 4 = u₂ := by rw [← hp₂.1]; exact hgetv p₂ q₂.reverse
      rw [hL1, hL2] at hgv
      exact hgv
    exact le_trans hle_c7 (cubic_girth7_noC8_noC16_vertex_C7_le_eight_oriented hreg hg hno8 hno16 v)
  let U := L 0 ∪ L 1 ∪ L 2 ∪ L 3 ∪ (L 4 \ L 3)
  have hsub : U ⊆ ball4 G v := by
    intro u hu
    simp only [U, Finset.mem_union, Finset.mem_sdiff, L, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.Nonempty, nbWalks, mem_finsetWalkLength_iff, ball4] at hu ⊢
    rcases hu with ((((⟨w, hl, _⟩ | ⟨w, hl, _⟩) | ⟨w, hl, _⟩) | ⟨w, hl, _⟩) | ⟨⟨w, hl, _⟩, _⟩)
    · exact ⟨w, by omega⟩
    · exact ⟨w, by omega⟩
    · exact ⟨w, by omega⟩
    · exact ⟨w, by omega⟩
    · exact ⟨w, by omega⟩
  have hcard_U : U.card = (L 0).card + (L 1).card + (L 2).card + (L 3).card + (L 4 \ L 3).card := by
    have hd01 : Disjoint (L 0) (L 1) := hdisj_lt 0 1 (by decide) (by decide)
    have hd01_2 : Disjoint (L 0 ∪ L 1) (L 2) :=
      Finset.disjoint_union_left.mpr ⟨hdisj_lt 0 2 (by decide) (by decide), hdisj_lt 1 2 (by decide) (by decide)⟩
    have hd012_3 : Disjoint (L 0 ∪ L 1 ∪ L 2) (L 3) :=
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨hdisj_lt 0 3 (by decide) (by decide), hdisj_lt 1 3 (by decide) (by decide)⟩,
        hdisj_lt 2 3 (by decide) (by decide)⟩
    have hd0123_4 : Disjoint (L 0 ∪ L 1 ∪ L 2 ∪ L 3) (L 4 \ L 3) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨⟨Disjoint.mono_right Finset.sdiff_subset (hdisj_lt 0 4 (by decide) (by decide)),
               Disjoint.mono_right Finset.sdiff_subset (hdisj_lt 1 4 (by decide) (by decide))⟩,
              Disjoint.mono_right Finset.sdiff_subset (hdisj_lt 2 4 (by decide) (by decide))⟩,
             Finset.disjoint_sdiff⟩
    dsimp only [U]
    rw [Finset.card_union_of_disjoint hd0123_4, Finset.card_union_of_disjoint hd012_3,
        Finset.card_union_of_disjoint hd01_2, Finset.card_union_of_disjoint hd01]
  have h0 : (L 0).card = 1 := by rw [hL0]; simp
  have h1 : (L 1).card = 3 := by simpa using hL_card 1 (by decide) (by decide)
  have h2 : (L 2).card = 6 := by simpa using hL_card 2 (by decide) (by decide)
  have h3 : (L 3).card = 12 := by simpa using hL_card 3 (by decide) (by decide)
  have h4 : (L 4).card = 24 := by simpa using hL_card 4 (by decide) (by decide)
  have h4sdiff : (L 4 \ L 3).card + (L 4 ∩ L 3).card = (L 4).card := by
    rw [Finset.card_sdiff_add_card_inter]
  have hle_ball : U.card ≤ (ball4 G v).card := Finset.card_le_card hsub
  omega

omit [Fintype V] in
private theorem exists_first_exit_of_walk (G : SimpleGraph V) (S : Finset V) :
    ∀ {v x : V} (w : G.Walk v x), v ∈ S → x ∉ S →
      ∃ (b y : V) (w₁ : G.Walk v b),
        b ∈ S ∧ y ∉ S ∧ G.Adj b y ∧ (∀ z ∈ w₁.support, z ∈ S) ∧ w₁.length + 1 ≤ w.length
  | _, _, .nil, hv, hx => absurd hv hx
  | v, _, .cons (v := u) h rest, hv, hx => by
      by_cases hu : u ∈ S
      · obtain ⟨b, y, w₁, hb, hy, hadj, hsupp, hlen⟩ := exists_first_exit_of_walk G S rest hu hx
        refine ⟨b, y, .cons h w₁, hb, hy, hadj, ?_, by simp; omega⟩
        intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hv
        · exact hsupp z hz'
      · exact ⟨v, u, .nil, hv, hu, h, by simp [hv], by simp⟩

/-- **Theorem 6 (`unbounded_n_girth7_single_cluster_moore_hasPower`)**:
**UNCONDITIONAL UNBOUNDED-`n` SINGLE-CLUSTER CLOSURE**:
In ANY cubic graph `G` of girth `g ≥ 7` and ARBITRARY UNBOUNDED ORDER `n`, if `G` contains
EVEN ONE nonempty vertex subset `S` with `|S| ≤ 37` and `15 * edgeCut G S < |S|`, then `G`
unconditionally satisfies `HasPower G` (contains a simple `C_8` or `C_16`). -/
theorem unbounded_n_girth7_single_cluster_moore_hasPower (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x : V, G.degree x = 3) (hg : GirthAtLeast G 7)
    (S : Finset V) (hsize : S.card ≤ 37) (hcut : 15 * edgeCut G S < S.card) :
    HasPower G := by
  classical
  by_contra hnp
  have hno8 : NoCycleLen G 8 := fun v c hc hlen => hnp ⟨3, v, c, by decide, hc, hlen⟩
  have hno16 : NoCycleLen G 16 := fun v c hc hlen => hnp ⟨4, v, c, by decide, hc, hlen⟩
  let CutEdges := (S ×ˢ (Finset.univ \ S)).filter fun e => G.Adj e.1 e.2
  let NearCut : Finset V :=
    CutEdges.biUnion fun e =>
      (Finset.range 4).biUnion fun m =>
        (nbStartAvoid G m e.1 e.2).image Sigma.fst
  have hNear_le : NearCut.card ≤ 15 * edgeCut G S := by
    calc NearCut.card
        ≤ ∑ e ∈ CutEdges, ((Finset.range 4).biUnion fun m => (nbStartAvoid G m e.1 e.2).image Sigma.fst).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ CutEdges, 15 := by
          refine Finset.sum_le_sum fun e he => ?_
          have hadj : G.Adj e.1 e.2 := (Finset.mem_filter.mp he).2
          calc ((Finset.range 4).biUnion fun m => (nbStartAvoid G m e.1 e.2).image Sigma.fst).card
              ≤ ∑ m ∈ Finset.range 4, ((nbStartAvoid G m e.1 e.2).image Sigma.fst).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ m ∈ Finset.range 4, (nbStartAvoid G m e.1 e.2).card :=
                Finset.sum_le_sum fun m _ => Finset.card_image_le
            _ ≤ ∑ m ∈ Finset.range 4, (3 - 1) ^ m :=
                Finset.sum_le_sum fun m _ => nbStartAvoid_card_le G hreg m e.1 e.2 hadj
            _ = 15 := by decide
      _ = 15 * edgeCut G S := by simp [Finset.sum_const, mul_comm, CutEdges, edgeCut]
  have hex_v : ∃ v ∈ S, v ∉ NearCut := by
    by_contra hall
    push Not at hall
    have hsub : S ⊆ NearCut := fun v hv => hall v hv
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v, hvS, hvNotNear⟩ := hex_v
  have hball_sub : ball4 G v ⊆ S := by
    intro x hx
    simp only [ball4, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨w, hlen⟩ := hx
    by_contra hxNotS
    obtain ⟨b, y, w₁, hbS, hyNotS, hby, hsupp, hlen₁⟩ := exists_first_exit_of_walk G S w hvS hxNotS
    let p : G.Walk b v := w₁.reverse.toPath
    have hp_len : p.length ≤ 3 := by
      have hnd_p : p.support.Nodup := w₁.reverse.toPath.2.support_nodup
      have hsub_fin : p.support.toFinset ⊆ w₁.reverse.support.toFinset := by
        intro z hz
        rw [List.mem_toFinset] at hz ⊢
        exact Walk.support_toPath_subset_support w₁.reverse hz
      have hcard_le : p.support.length ≤ w₁.reverse.support.length := by
        calc p.support.length = p.support.toFinset.card := (List.toFinset_card_of_nodup hnd_p).symm
          _ ≤ w₁.reverse.support.toFinset.card := Finset.card_le_card hsub_fin
          _ ≤ w₁.reverse.support.length := List.toFinset_card_le _
      rw [Walk.length_support, Walk.length_support, Walk.length_reverse] at hcard_le
      omega
    have hp_nb : IsNonBacktracking p := isNonBacktracking_of_isTrail_local p w₁.reverse.toPath.2.isTrail
    have hp_supp : ∀ z ∈ p.support, z ∈ S := fun z hz => by
      have h1 : z ∈ w₁.reverse.support := Walk.support_toPath_subset_support w₁.reverse hz
      rw [Walk.support_reverse, List.mem_reverse] at h1
      exact hsupp z h1
    have hp_avoid : p.length = 0 ∨ p.snd ≠ y := by
      by_cases h0 : p.length = 0
      · exact Or.inl h0
      · right
        intro heq
        have hyS : y ∈ S := hp_supp y (heq ▸ snd_mem_support_of_pos_local p (by omega))
        exact hyNotS hyS
    have hv_in : v ∈ NearCut := by
      simp only [NearCut, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      refine ⟨(b, y), ?_, p.length, by omega, ⟨v, p⟩, ?_, rfl⟩
      · simp [CutEdges, hbS, hyNotS, hby]
      · simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
          true_and, nbWalks, mem_finsetWalkLength_iff]
        exact ⟨hp_nb, hp_avoid⟩
    exact hvNotNear hv_in
  have hge38 := cubic_girth7_noC8_noC16_ball4_card_ge_38 G hreg hg hno8 hno16 v
  have hle37 := le_trans (Finset.card_le_card hball_sub) hsize
  omega

/-- **Theorem 7 (`unbounded_n_girth7_single_cluster_le_37_hasPower`)**:
**UNCONDITIONAL UNBOUNDED-`n` SINGLE-CLUSTER CLOSURE AT `h(S) ≤ 1/20`**:
Every cubic graph `G` of girth `g ≥ 7` and ARBITRARY UNBOUNDED ORDER `n` containing EVEN ONE
nonempty cluster `S` of size `|S| ≤ 37` and edge-expansion `20 * edgeCut G S ≤ |S|`
unconditionally satisfies `HasPower G`. -/
theorem unbounded_n_girth7_single_cluster_le_37_hasPower (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ x : V, G.degree x = 3) (hg : GirthAtLeast G 7)
    (S : Finset V) (hne : S.Nonempty) (hsize : S.card ≤ 37) (hexp : 20 * edgeCut G S ≤ S.card) :
    HasPower G := by
  have hpos : 0 < S.card := Finset.card_pos.mpr hne
  exact unbounded_n_girth7_single_cluster_moore_hasPower G hreg hg S hsize (by omega)

end Ball4AndSingleClusterClosure

#print axioms exists_C16_of_four_len4_nbWalks
#print axioms cubic_girth7_noC8_noC16_edge_C7_le_three
#print axioms cubic_girth7_noC8_noC16_vertex_C7_le_eight_oriented
#print axioms simpleCycleWalkCount7_le_8n_of_girth7_noC8_noC16
#print axioms cubic_girth7_noC8_noC16_ball4_card_ge_38
#print axioms unbounded_n_girth7_single_cluster_moore_hasPower
#print axioms unbounded_n_girth7_single_cluster_le_37_hasPower

end E64Wave13Agent5
