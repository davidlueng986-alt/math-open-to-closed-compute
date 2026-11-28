import Wave5Agent6ChebyshevGirth

/-!
# Wave 11 Agent 4 (`wave11_agent4`): Unbounded-n Constant-Girth Closure,
# Derived Cluster-Excess Theorem, Expander Dichotomy, & Multi-Layer BFS Layer-Excess

Directly resolves the Wave 8 Agent 9 scope-review gap (`REVIEW.md`, `GIRTH_SCOPE_CORRECTION.md`)
by proving on actual `SimpleGraph V` (with ZERO unproved matrix axioms, ZERO `hexcess`
assumptions, and ZERO upper bound on `n = Fintype.card V`):

1. **Exact Non-Backtracking Boundary Leakage Bound (`nbWalks_cross_card_le`)**:
   In any `d`-regular graph (`1 ≤ d`), for every `S : Finset V` and `L ≥ 1`,
   `∑ u ∈ S, ∑ v ∈ Sᶜ, (nbWalks G L u v).card ≤ L * (d - 1)^(L - 1) * edgeCut G S`.
2. **Derived Chebyshev Cluster Rayleigh Lower Bound (`chebMat_quad_ge_of_edgeCut`)**:
   Directly from `edgeCut G S` (zero spectral assumptions):
   `((d - 1)^L + 1) * |S| - L * (d - 1)^(L - 1) * edgeCut G S ≤ ∑ u ∈ S, ∑ v ∈ S, T_L(A)_{uv}`.
3. **Disjoint-Cluster Bessel + Cauchy-Schwarz Trace Bound (`symm_disjoint_clusters_sq_trace_sharp`)**:
   Pure rational sum-of-squares projection onto arbitrary pairwise disjoint clusters `S_1, ..., S_r`.
4. **Unbounded-n Constant-Girth Cluster Closure (`unbounded_n_cluster_girth_hasPower`,
   `cubic_girth9_unbounded_n_clustered_hasPower`, `cubic_girth17_unbounded_n_clustered_hasPower`)**:
   - At `g ≥ 9` (ANY `n → ∞`): any cubic graph partitioned into disjoint clusters of size `≤ 84`
     and edge-expansion `h(S_i) ≤ 1/20` unconditionally has a simple `C_16` (`HasPower G`).
   - At `g ≥ 17` (ANY `n → ∞`): any cubic graph partitioned into disjoint clusters of size `≤ 11797`
     and edge-expansion `h(S_i) ≤ 1/20` unconditionally has a simple `C_32` (`HasPower G`).
5. **Expander BFS Ball Growth & Explicit Unbounded-n Dichotomy (`expander_ball_growth`,
   `cubic_girth9_unbounded_n_dichotomy`, `cubic_girth17_unbounded_n_dichotomy`)**.
6. **Multi-Layer BFS Layer-Excess & Peak Collision Excess (`cubic_bfs_layer_excess_identity`,
   `cubic_bfs_peak_collision_excess`)** valid for all unbounded `n`.
-/

namespace E64Wave11Agent4
open SimpleGraph Erdos64Closure E64NonBacktrackingGirth E64Wave5Agent6 Matrix

section BoundaryLeakage

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact edge-cut size `|∂_E S| = |{(u, v) ∈ S × Sᶜ : G.Adj u v}|`. -/
def edgeCut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((S ×ˢ (Finset.univ \ S)).filter fun e => G.Adj e.1 e.2).card

/-- Non-backtracking walks of length `L` from `S` to `Sᶜ`. -/
def nbCross (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (nbWalks G L u v).card

/-- Non-backtracking walks of length `m` starting at `w` whose first step (when `m ≥ 1`)
is not `avoid`. -/
def nbStartAvoid (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) (w avoid : V) :
    Finset ((v : V) × G.Walk w v) :=
  ((Finset.univ : Finset V).sigma fun v => nbWalks G m w v).filter
    fun x => m = 0 ∨ x.2.snd ≠ avoid

/-- At most `(d - 1)^m` non-backtracking walks of length `m` start at `w` avoiding first step
`avoid` when `G.Adj w avoid` in a `d`-regular graph. -/
theorem nbStartAvoid_card_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : ∀ v : V, G.degree v = d) :
    ∀ (m : ℕ) (w avoid : V), G.Adj w avoid →
      (nbStartAvoid G m w avoid).card ≤ (d - 1) ^ m
  | 0, w, avoid, _ => by
      have hsub : nbStartAvoid G 0 w avoid ⊆ {⟨w, .nil⟩} := by
        intro x hx
        rcases x with ⟨v, p⟩
        simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
          true_and, nbWalks, mem_finsetWalkLength_iff] at hx
        cases p with
        | nil => simp
        | cons _ _ => simp at hx
      calc (nbStartAvoid G 0 w avoid).card
          ≤ ({⟨w, .nil⟩} : Finset ((v : V) × G.Walk w v)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ = (d - 1) ^ 0 := by simp
  | m + 1, w, avoid, havoid => by
      let T := ((G.neighborFinset w).erase avoid).sigma fun u => nbStartAvoid G m u w
      have hcard_inj : (nbStartAvoid G (m + 1) w avoid).card ≤ T.card := by
        refine Finset.card_le_card_of_injOn
          (fun x => match x with
            | ⟨_, .nil⟩ => ⟨avoid, ⟨avoid, .nil⟩⟩
            | ⟨v, .cons (v := u) _ q⟩ => ⟨u, ⟨v, q⟩⟩)
          (fun x hx => ?_)
          (fun x₁ hx₁ x₂ hx₂ heq => ?_)
        · rcases x with ⟨v, p⟩
          simp only [nbStartAvoid, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
            Finset.mem_univ, true_and, nbWalks, mem_finsetWalkLength_iff] at hx
          cases p with
          | nil => simp at hx
          | cons hwu q =>
              rename_i u
              dsimp only
              have hne : u ≠ avoid := by
                rcases hx.2 with h0 | hne
                · omega
                · simpa [Walk.snd_cons] using hne
              have hu_mem : u ∈ (G.neighborFinset w).erase avoid :=
                Finset.mem_erase.mpr ⟨hne, (G.mem_neighborFinset w u).mpr hwu⟩
              have hq_mem : ⟨v, q⟩ ∈ nbStartAvoid G m u w := by
                simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
                  true_and, nbWalks, mem_finsetWalkLength_iff]
                refine ⟨⟨by simpa using hx.1.1, ?_⟩, ?_⟩
                · cases q with
                  | nil => trivial
                  | cons _ _ => exact hx.1.2.2
                · cases q with
                  | nil => left; simpa using hx.1.1.symm
                  | cons _ _ => right; simpa [Walk.snd_cons] using Ne.symm hx.1.2.1
              exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hu_mem, hq_mem⟩)
        · rcases x₁ with ⟨v₁, p₁⟩
          rcases x₂ with ⟨v₂, p₂⟩
          simp only [nbStartAvoid, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
            Finset.mem_univ, true_and, nbWalks, mem_finsetWalkLength_iff] at hx₁ hx₂
          cases p₁ with
          | nil => simp at hx₁
          | cons _ q₁ =>
              cases p₂ with
              | nil => simp at hx₂
              | cons _ q₂ =>
                  simp only [Sigma.mk.inj_iff] at heq
                  rcases heq with ⟨rfl, hq⟩
                  have hq' := eq_of_heq hq
                  simp only [Sigma.mk.inj_iff] at hq'
                  rcases hq' with ⟨rfl, hwalk⟩
                  have hwalk' := eq_of_heq hwalk
                  subst hwalk'
                  rfl
      have hT : T.card ≤ (d - 1) ^ (m + 1) := by
        rw [Finset.card_sigma]
        have hle : ∀ u ∈ (G.neighborFinset w).erase avoid,
            (nbStartAvoid G m u w).card ≤ (d - 1) ^ m := by
          intro u hu
          have huw : G.Adj u w := ((G.mem_neighborFinset w u).mp (Finset.mem_erase.mp hu).2).symm
          exact nbStartAvoid_card_le G hreg m u w huw
        calc (∑ u ∈ (G.neighborFinset w).erase avoid, (nbStartAvoid G m u w).card)
            ≤ ∑ _u ∈ (G.neighborFinset w).erase avoid, (d - 1) ^ m := Finset.sum_le_sum hle
          _ = ((G.neighborFinset w).erase avoid).card * (d - 1) ^ m := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = (d - 1) * (d - 1) ^ m := by
              rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w avoid).mpr havoid),
                  G.card_neighborFinset_eq_degree, hreg w]
          _ = (d - 1) ^ (m + 1) := by rw [pow_succ']
      exact le_trans hcard_inj hT

/-- **Theorem 1 (`nbWalks_cross_card_le`)**:
In any `d`-regular graph, the total number of non-backtracking walks of length `L ≥ 1`
starting in `S` and ending in `Sᶜ` is at most `L * (d - 1)^(L - 1) * edgeCut G S`. -/
theorem nbWalks_cross_card_le (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : ∀ v : V, G.degree v = d) (S : Finset V) :
    ∀ L : ℕ, 1 ≤ L →
      nbCross G L S ≤ L * (d - 1) ^ (L - 1) * edgeCut G S := by
  intro L
  induction L with
  | zero => intro h; omega
  | succ L ih =>
      intro _
      cases L with
      | zero =>
          simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, mul_one, one_mul, nbCross, edgeCut]
          have h1 : ∀ u v : V, (nbWalks G 1 u v).card = if G.Adj u v then 1 else 0 := by
            intro u v
            have hm := congrFun (congrFun (nbMat_one G) u) v
            simp only [nbMat, adjMat, of_apply] at hm
            by_cases h : G.Adj u v
            · simp only [h, ↓reduceIte] at hm ⊢; exact_mod_cast hm
            · simp only [h, ↓reduceIte] at hm ⊢; exact_mod_cast hm
          have hsum : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (nbWalks G 1 u v).card) =
              ((S ×ˢ (Finset.univ \ S)).filter fun e => G.Adj e.1 e.2).card := by
            rw [Finset.card_filter, Finset.sum_product]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => h1 u v
          rw [hsum]
      | succ m =>
          set k := m + 1
          have hk : 1 ≤ k := by omega
          have ihk := ih hk
          let CrossSet (r : ℕ) := (S ×ˢ (Finset.univ \ S)).sigma fun e => nbWalks G r e.1 e.2
          have hCross_card : ∀ r, (CrossSet r).card = nbCross G r S := by
            intro r
            simp only [CrossSet, Finset.card_sigma, Finset.sum_product, nbCross]
          let OutFirst := (CrossSet (k + 1)).filter fun x => x.2.snd ∉ S
          let InFirst := (CrossSet (k + 1)).filter fun x => x.2.snd ∈ S
          have hpart : (CrossSet (k + 1)).card = OutFirst.card + InFirst.card := by
            simpa [OutFirst, InFirst] using
              (Finset.card_filter_add_card_filter_not (s := CrossSet (k + 1))
                (p := fun x => x.2.snd ∉ S)).symm
          -- Case 1: first step leaves `S`
          let CutEdges := (S ×ˢ (Finset.univ \ S)).filter fun e => G.Adj e.1 e.2
          let OutTarget := CutEdges.sigma fun e => nbStartAvoid G k e.2 e.1
          have hOut_le : OutFirst.card ≤ OutTarget.card := by
            refine Finset.card_le_card_of_injOn
              (fun x => match x with
                | ⟨⟨u, _⟩, .nil⟩ => ⟨⟨u, u⟩, ⟨u, .nil⟩⟩
                | ⟨⟨u, v⟩, .cons (v := w) _ q⟩ => ⟨⟨u, w⟩, ⟨v, q⟩⟩)
              (fun x hx => ?_)
              (fun x₁ hx₁ x₂ hx₂ heq => ?_)
            · rcases x with ⟨⟨u, v⟩, p⟩
              simp only [OutFirst, CrossSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
                Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, nbWalks,
                mem_finsetWalkLength_iff] at hx
              cases p with
              | nil => simp at hx
              | cons huw q =>
                  rename_i w
                  dsimp only
                  have hw_notS : w ∉ S := by simpa [Walk.snd_cons] using hx.2
                  have he_mem : (u, w) ∈ CutEdges := by
                    simp [CutEdges, hx.1.1.1, hw_notS, huw]
                  have hq_mem : ⟨v, q⟩ ∈ nbStartAvoid G k w u := by
                    simp only [nbStartAvoid, Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ,
                      true_and, nbWalks, mem_finsetWalkLength_iff]
                    refine ⟨⟨by simpa using hx.1.2.1, ?_⟩, ?_⟩
                    · cases q with
                      | nil => trivial
                      | cons _ _ => exact hx.1.2.2.2
                    · cases q with
                      | nil => left; simpa using hx.1.2.1.symm
                      | cons _ _ => right; simpa [Walk.snd_cons] using Ne.symm hx.1.2.2.1
                  exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨he_mem, hq_mem⟩)
            · rcases x₁ with ⟨⟨u₁, v₁⟩, p₁⟩
              rcases x₂ with ⟨⟨u₂, v₂⟩, p₂⟩
              simp only [OutFirst, CrossSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
                nbWalks, mem_finsetWalkLength_iff] at hx₁ hx₂
              cases p₁ with
              | nil => simp at hx₁
              | cons _ q₁ =>
                  cases p₂ with
                  | nil => simp at hx₂
                  | cons _ q₂ =>
                      simp only [Sigma.mk.inj_iff, Prod.mk.injEq] at heq
                      rcases heq with ⟨⟨rfl, rfl⟩, hq⟩
                      have hq' := eq_of_heq hq
                      simp only [Sigma.mk.inj_iff] at hq'
                      rcases hq' with ⟨rfl, hwalk⟩
                      have hwalk' := eq_of_heq hwalk
                      subst hwalk'
                      rfl
          have hOutTarget : OutTarget.card ≤ (d - 1) ^ k * edgeCut G S := by
            rw [Finset.card_sigma]
            have hle : ∀ e ∈ CutEdges, (nbStartAvoid G k e.2 e.1).card ≤ (d - 1) ^ k := by
              intro e he
              have hadj : G.Adj e.2 e.1 := (Finset.mem_filter.mp he).2.symm
              exact nbStartAvoid_card_le G hreg k e.2 e.1 hadj
            calc (∑ e ∈ CutEdges, (nbStartAvoid G k e.2 e.1).card)
                ≤ ∑ _e ∈ CutEdges, (d - 1) ^ k := Finset.sum_le_sum hle
              _ = CutEdges.card * (d - 1) ^ k := by rw [Finset.sum_const, smul_eq_mul]
              _ = (d - 1) ^ k * edgeCut G S := by rw [mul_comm]; rfl
          -- Case 2: first step stays in `S`
          let InTarget := (CrossSet k).sigma fun y => (G.neighborFinset y.1.1).erase y.2.snd
          have hIn_le : InFirst.card ≤ InTarget.card := by
            refine Finset.card_le_card_of_injOn
              (fun x => match x with
                | ⟨⟨u, _⟩, .nil⟩ => ⟨⟨⟨u, u⟩, .nil⟩, u⟩
                | ⟨⟨u, v⟩, .cons (v := w) _ q⟩ => ⟨⟨⟨w, v⟩, q⟩, u⟩)
              (fun x hx => ?_)
              (fun x₁ hx₁ x₂ hx₂ heq => ?_)
            · rcases x with ⟨⟨u, v⟩, p⟩
              simp only [InFirst, CrossSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
                Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and, nbWalks,
                mem_finsetWalkLength_iff] at hx
              cases p with
              | nil => simp at hx
              | cons huw q =>
                  rename_i w
                  dsimp only
                  have hw_S : w ∈ S := by simpa [Walk.snd_cons] using hx.2
                  have hq_len : q.length = k := by simpa using hx.1.2.1
                  have hq_nb : IsNonBacktracking q := by
                    cases q with
                    | nil => trivial
                    | cons _ _ => exact hx.1.2.2.2
                  have hu_ne : u ≠ q.snd := by
                    cases q with
                    | nil => simp at hq_len
                    | cons _ _ => simpa [Walk.snd_cons] using hx.1.2.2.1
                  have hy_mem : (⟨(w, v), q⟩ : (e : V × V) × G.Walk e.1 e.2) ∈ CrossSet k := by
                    simp [CrossSet, hw_S, hx.1.1.2, nbWalks, mem_finsetWalkLength_iff, hq_len, hq_nb]
                  have hu_mem : u ∈ (G.neighborFinset w).erase q.snd :=
                    Finset.mem_erase.mpr ⟨hu_ne, (G.mem_neighborFinset w u).mpr huw.symm⟩
                  exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hy_mem, hu_mem⟩)
            · rcases x₁ with ⟨⟨u₁, v₁⟩, p₁⟩
              rcases x₂ with ⟨⟨u₂, v₂⟩, p₂⟩
              simp only [InFirst, CrossSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_sigma,
                nbWalks, mem_finsetWalkLength_iff] at hx₁ hx₂
              cases p₁ with
              | nil => simp at hx₁
              | cons _ q₁ =>
                  cases p₂ with
                  | nil => simp at hx₂
                  | cons _ q₂ =>
                      dsimp only at heq
                      simp only [Sigma.mk.inj_iff] at heq
                      rcases heq with ⟨hy, hu⟩
                      have hu' : u₁ = u₂ := eq_of_heq hu
                      subst hu'
                      simp only [Sigma.mk.inj_iff, Prod.mk.injEq] at hy
                      rcases hy with ⟨⟨rfl, rfl⟩, hq⟩
                      have hq' := eq_of_heq hq
                      subst hq'
                      rfl
          have hInTarget : InTarget.card = (d - 1) * nbCross G k S := by
            rw [Finset.card_sigma]
            have hconst : ∀ y ∈ CrossSet k, ((G.neighborFinset y.1.1).erase y.2.snd).card = d - 1 := by
              intro y hy
              rcases y with ⟨⟨w, v⟩, q⟩
              simp only [CrossSet, Finset.mem_sigma, nbWalks, Finset.mem_filter,
                mem_finsetWalkLength_iff] at hy
              cases q with
              | nil => simp at hy
              | cons h₁ _ =>
                  simp only [Walk.snd_cons]
                  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset w _).mpr h₁),
                      G.card_neighborFinset_eq_degree, hreg w]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm, hCross_card]
          have hpow : (d - 1) * (d - 1) ^ (k - 1) = (d - 1) ^ k := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_rhs => rw [hk_eq, pow_succ']
          have hstep : nbCross G (k + 1) S ≤
              (d - 1) ^ k * edgeCut G S + (d - 1) * (k * (d - 1) ^ (k - 1) * edgeCut G S) := by
            rw [← hCross_card (k + 1), hpart]
            have h1 := le_trans hOut_le hOutTarget
            have h2 := le_trans hIn_le (le_of_eq hInTarget)
            have h3 := Nat.mul_le_mul_left (d - 1) ihk
            omega
          have hrhs : (d - 1) ^ k * edgeCut G S + (d - 1) * (k * (d - 1) ^ (k - 1) * edgeCut G S) =
              (k + 1) * (d - 1) ^ k * edgeCut G S := by
            calc (d - 1) ^ k * edgeCut G S + (d - 1) * (k * (d - 1) ^ (k - 1) * edgeCut G S)
                = (d - 1) ^ k * edgeCut G S + k * ((d - 1) * (d - 1) ^ (k - 1)) * edgeCut G S := by ring
              _ = (d - 1) ^ k * edgeCut G S + k * (d - 1) ^ k * edgeCut G S := by rw [hpow]
              _ = (k + 1) * (d - 1) ^ k * edgeCut G S := by ring
          have hsub : k + 1 - 1 = k := by omega
          rw [hsub]
          omega

/-- **Theorem 2 (`chebMat_quad_ge_of_edgeCut`)**:
Derived Chebyshev cluster quadratic form lower bound directly from the graph edge-cut `edgeCut G S`
with zero spectral or matrix-excess assumptions. -/
theorem chebMat_quad_ge_of_edgeCut (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (hreg : ∀ v : V, G.degree v = d) (S : Finset V) {L : ℕ} (hL : 1 ≤ L) :
    (((d - 1 : ℕ) : ℚ) ^ L + 1) * (S.card : ℚ) -
      (L : ℚ) * ((d - 1 : ℕ) : ℚ) ^ (L - 1) * (edgeCut G S : ℚ) ≤
    ∑ u ∈ S, ∑ v ∈ S, chebMat G d L u v := by
  have hrow := chebMat_mulVec_one G (by omega) hreg L
  have htot : ∑ u ∈ S, ∑ v : V, chebMat G d L u v =
      (((d - 1 : ℕ) : ℚ) ^ L + 1) * (S.card : ℚ) := by
    have hu : ∀ u : V, ∑ v : V, chebMat G d L u v = ((d - 1 : ℕ) : ℚ) ^ L + 1 := by
      intro u
      have := congrFun hrow u
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_one] using this
    simp [hu, Finset.sum_const]
    ring
  have hsplit : ∑ u ∈ S, ∑ v : V, chebMat G d L u v =
      (∑ u ∈ S, ∑ v ∈ S, chebMat G d L u v) +
        (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, chebMat G d L u v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hentry_le : ∀ u v : V, chebMat G d L u v ≤ nbMat G L u v := by
    intro u v
    have hce := chebMat_eq_nbMat_sub G hd hreg L hL
    rw [hce, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
    have hnn : 0 ≤ ((d - 2 : ℕ) : ℚ) * ∑ j ∈ Finset.Icc 1 (L / 2), nbMat G (L - 2 * j) u v := by
      refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => ?_)
      simp [nbMat, Nat.cast_nonneg]
    linarith
  have hcross_le : ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, chebMat G d L u v ≤
      (L : ℚ) * ((d - 1 : ℕ) : ℚ) ^ (L - 1) * (edgeCut G S : ℚ) := by
    calc ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, chebMat G d L u v
        ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, nbMat G L u v :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hentry_le u v
      _ = (nbCross G L S : ℚ) := by
          simp [nbCross, nbMat, Nat.cast_sum]
      _ ≤ (L : ℚ) * ((d - 1 : ℕ) : ℚ) ^ (L - 1) * (edgeCut G S : ℚ) := by
          exact_mod_cast nbWalks_cross_card_le G hreg S L hL
  linarith

end BoundaryLeakage

section ClusterBessel

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cluster Rayleigh quotient `(1_S^T M 1_S) / |S|`. -/
def clusterQuad (M : Matrix V V ℚ) (S : Finset V) : ℚ :=
  (∑ u ∈ S, ∑ v ∈ S, M u v) / (S.card : ℚ)

/-- Indicator block matrix `J_S` with `(J_S)_{uv} = 1` if `u, v ∈ S` else `0`. -/
def blockMat (S : Finset V) : Matrix V V ℚ :=
  Matrix.of fun u v => if u ∈ S ∧ v ∈ S then 1 else 0

omit [Fintype V] in
theorem blockMat_symm (S : Finset V) : (blockMat S)ᵀ = blockMat S := by
  ext u v
  simp [Matrix.transpose_apply, blockMat, and_comm]

theorem blockMat_trace (S : Finset V) : Matrix.trace (blockMat S) = (S.card : ℚ) := by
  simp only [Matrix.trace, Matrix.diag_apply, blockMat, Matrix.of_apply, and_self]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem blockMat_mul_self (S : Finset V) :
    blockMat S * blockMat S = (S.card : ℚ) • blockMat S := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.smul_apply, blockMat, Matrix.of_apply, smul_eq_mul]
  by_cases huv : u ∈ S ∧ v ∈ S
  · simp only [huv, ite_true, mul_one]
    have h1 : ∀ w : V, (if u ∈ S ∧ w ∈ S then (1 : ℚ) else 0) *
        (if w ∈ S ∧ v ∈ S then 1 else 0) = if w ∈ S then 1 else 0 := by
      intro w
      by_cases hw : w ∈ S <;> simp [huv.1, huv.2, hw]
    simp_rw [h1]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  · simp only [huv, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hw : w ∈ S <;> simp_all

theorem blockMat_mul_disjoint {S T : Finset V} (hdisj : Disjoint S T) :
    blockMat S * blockMat T = 0 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.zero_apply, blockMat, Matrix.of_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases hwS : w ∈ S
  · have hwT : w ∉ T := Finset.disjoint_left.mp hdisj hwS
    simp [hwT]
  · simp [hwS]

theorem trace_mul_blockMat (M : Matrix V V ℚ) (S : Finset V) :
    Matrix.trace (M * blockMat S) = ∑ u ∈ S, ∑ v ∈ S, M u v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, blockMat, Matrix.of_apply]
  calc ∑ u : V, ∑ v : V, M u v * (if v ∈ S ∧ u ∈ S then 1 else 0)
      = ∑ u : V, if u ∈ S then ∑ v : V, if v ∈ S then M u v else 0 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ S
        · simp only [hu, and_true, ↓reduceIte]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v ∈ S <;> simp [hv]
        · simp [hu]
    _ = ∑ u ∈ S, ∑ v ∈ S, M u v := by
        rw [← Finset.sum_filter]
        have hS : Finset.univ.filter (fun u => u ∈ S) = S := by ext u; simp
        rw [hS]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter, hS]

omit [DecidableEq V] in
private theorem trace_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix V V ℚ) :
    Matrix.trace (∑ i ∈ s, f i) = ∑ i ∈ s, Matrix.trace (f i) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sum_apply]
  exact Finset.sum_comm

/-- **Theorem 3 (`symm_disjoint_clusters_sq_trace_sharp`)**:
Generalized eigenvalue-free Bessel + Cauchy-Schwarz trace lower bound over `ℚ` for ANY
symmetric matrix `M` and ANY family of pairwise disjoint nonempty clusters `S : ι → Finset V`. -/
theorem symm_disjoint_clusters_sq_trace_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix V V ℚ) (hsym : Mᵀ = M) (hn : 0 < Fintype.card V)
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty) :
    (Fintype.card V : ℚ) * (∑ i : ι, (clusterQuad M (S i)) ^ 2) +
      (Matrix.trace M - ∑ i : ι, clusterQuad M (S i)) ^ 2 ≤
    (Fintype.card V : ℚ) * Matrix.trace (M * M) := by
  set n : ℚ := (Fintype.card V : ℚ)
  set D : Matrix V V ℚ := ∑ i : ι, (clusterQuad M (S i) / ((S i).card : ℚ)) • blockMat (S i)
  set R : Matrix V V ℚ := M - D
  have hcard_ne : ∀ i : ι, ((S i).card : ℚ) ≠ 0 := fun i =>
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hne i)).ne'
  have hDt : Dᵀ = D := by
    dsimp only [D]
    rw [Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.transpose_smul, blockMat_symm]
  have hRt : Rᵀ = R := by
    dsimp only [R]; rw [Matrix.transpose_sub, hsym, hDt]
  have htrD : Matrix.trace D = ∑ i : ι, clusterQuad M (S i) := by
    dsimp only [D]
    rw [trace_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.trace_smul, blockMat_trace, smul_eq_mul, div_mul_cancel₀ _ (hcard_ne i)]
  have htrMD : Matrix.trace (M * D) = ∑ i : ι, (clusterQuad M (S i)) ^ 2 := by
    dsimp only [D]
    rw [Finset.mul_sum, trace_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_mul_blockMat, smul_eq_mul]
    have hq : ∑ u ∈ S i, ∑ v ∈ S i, M u v = clusterQuad M (S i) * ((S i).card : ℚ) := by
      unfold clusterQuad
      rw [div_mul_cancel₀ _ (hcard_ne i)]
    have hne_i := hcard_ne i
    rw [hq]
    field_simp [hne_i]
  have htrDM : Matrix.trace (D * M) = ∑ i : ι, (clusterQuad M (S i)) ^ 2 := by
    rw [Matrix.trace_mul_comm, htrMD]
  have htrDD : Matrix.trace (D * D) = ∑ i : ι, (clusterQuad M (S i)) ^ 2 := by
    dsimp only [D]
    rw [Finset.sum_mul, trace_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, trace_finset_sum]
    rw [Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, Matrix.mul_smul, blockMat_mul_self, smul_smul, smul_smul,
          Matrix.trace_smul, blockMat_trace, smul_eq_mul]
      have hne_i := hcard_ne i
      field_simp [hne_i]
    · intro j _ hji
      rw [Matrix.smul_mul, Matrix.mul_smul, blockMat_mul_disjoint (hdisj i j hji.symm),
          smul_zero, smul_zero, Matrix.trace_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have htrRR_eq : Matrix.trace (R * R) = Matrix.trace (M * M) - ∑ i : ι, (clusterQuad M (S i)) ^ 2 := by
    have hRR : R * R = M * M - M * D - D * M + D * D := by
      dsimp only [R]; noncomm_ring
    rw [hRR, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htrMD, htrDM, htrDD]
    ring
  have htrRR_sum : Matrix.trace (R * R) = ∑ u : V, ∑ v : V, (R u v) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hvu : R v u = R u v := by
      have := congrFun (congrFun hRt u) v
      simpa [Matrix.transpose_apply] using this
    rw [hvu, sq]
  have hdiag : (∑ u : V, (R u u) ^ 2) ≤ ∑ u : V, ∑ v : V, (R u v) ^ 2 :=
    Finset.sum_le_sum fun u _ =>
      Finset.single_le_sum (fun v _ => sq_nonneg (R u v)) (Finset.mem_univ u)
  have hcs : (∑ u : V, R u u) ^ 2 ≤ ((Finset.univ : Finset V).card : ℚ) * ∑ u : V, (R u u) ^ 2 :=
    sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun u => R u u)
  have htrR : (∑ u : V, R u u) = Matrix.trace M - ∑ i : ι, clusterQuad M (S i) := by
    have h : Matrix.trace R = Matrix.trace M - Matrix.trace D := Matrix.trace_sub M D
    rw [htrD] at h
    exact h
  rw [htrR, Finset.card_univ] at hcs
  have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have hmul : n * (∑ u : V, (R u u) ^ 2) ≤ n * (∑ u : V, ∑ v : V, (R u v) ^ 2) :=
    mul_le_mul_of_nonneg_left hdiag hn_pos.le
  rw [← htrRR_sum, htrRR_eq] at hmul
  linarith

end ClusterBessel

section UnboundedGirthClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Derived cluster Rayleigh lower bound `q_lb(S) = ((d-1)^L + 1) - L*(d-1)^(L-1) * (edgeCut G S / |S|)`. -/
def clusterRayleighLB (G : SimpleGraph V) [DecidableRel G.Adj] (d L : ℕ) (S : Finset V) : ℚ :=
  (((d - 1 : ℕ) : ℚ) ^ L + 1) -
    (L : ℚ) * ((d - 1 : ℕ) : ℚ) ^ (L - 1) * ((edgeCut G S : ℚ) / (S.card : ℚ))

theorem clusterRayleighLB_le_clusterQuad (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hd : 2 ≤ d) (hreg : ∀ v : V, G.degree v = d) {L : ℕ} (hL : 1 ≤ L)
    {S : Finset V} (hne : S.Nonempty) :
    clusterRayleighLB G d L S ≤ clusterQuad (chebMat G d L) S := by
  have hpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hq := chebMat_quad_ge_of_edgeCut G hd hreg S hL
  unfold clusterRayleighLB clusterQuad
  rw [le_div_iff₀ hpos]
  have hmul :
      ((((d - 1 : ℕ) : ℚ) ^ L + 1) -
        (L : ℚ) * ((d - 1 : ℕ) : ℚ) ^ (L - 1) * ((edgeCut G S : ℚ) / (S.card : ℚ))) *
      (S.card : ℚ) =
      (((d - 1 : ℕ) : ℚ) ^ L + 1) * (S.card : ℚ) -
        (L : ℚ) * ((d - 1 : ℕ) : ℚ) ^ (L - 1) * (edgeCut G S : ℚ) := by
    field_simp [hpos.ne']
  rw [hmul]
  exact hq

/-- **Theorem 4 (`unbounded_n_cluster_girth_hasPower`)**:
For EVERY `d`-regular graph (`d ≥ 3`) of girth `g ≥ 2^k + 1` (`k ≥ 1`) and **ARBITRARY UNBOUNDED
ORDER `n`**, if `G` admits pairwise disjoint nonempty clusters `S : ι → Finset V` with nonnegative
derived Rayleigh lower bounds `q_i = clusterRayleighLB G d (2^k) (S i) ≥ 0` satisfying
`∑ i, q_i^2 > (2*(d-1)^(2^k) - (d-2)) * n`, then `G` unconditionally contains a simple `2^(k+1)`-cycle. -/
theorem unbounded_n_cluster_girth_hasPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ}
    (hd : 3 ≤ d) (hreg : ∀ v : V, G.degree v = d) (hn : 0 < Fintype.card V)
    (hk : 1 ≤ k) (hg : GirthAtLeast G (2 ^ k + 1))
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty)
    (hnn : ∀ i : ι, 0 ≤ clusterRayleighLB G d (2 ^ k) (S i))
    (hexcess :
      (2 * ((d - 1 : ℕ) : ℚ) ^ (2 ^ k) - ((d - 2 : ℕ) : ℚ)) * (Fintype.card V : ℚ) <
      ∑ i : ι, (clusterRayleighLB G d (2 ^ k) (S i)) ^ 2) :
    HasPower G := by
  set L := 2 ^ k
  have hL : 1 ≤ L := Nat.one_le_two_pow
  have htr_id := taillessCount_eq_chebMat_trace G (by omega) hreg L hL
  rw [chebMat_double G d L, Matrix.trace_sub, Matrix.trace_smul] at htr_id
  simp only [Matrix.trace_one, smul_eq_mul] at htr_id
  have hbes := symm_disjoint_clusters_sq_trace_sharp (chebMat G d L)
    (chebMat_symm G d L) hn S hdisj hne
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr hn
  have htr_sq_ge : ∑ i : ι, (clusterQuad (chebMat G d L) (S i)) ^ 2 ≤
      Matrix.trace (chebMat G d L * chebMat G d L) := by
    have hsq_nn : 0 ≤ (Matrix.trace (chebMat G d L) - ∑ i : ι, clusterQuad (chebMat G d L) (S i)) ^ 2 :=
      sq_nonneg _
    nlinarith
  have hsum_ge : ∑ i : ι, (clusterRayleighLB G d L (S i)) ^ 2 ≤
      ∑ i : ι, (clusterQuad (chebMat G d L) (S i)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hle := clusterRayleighLB_le_clusterQuad G (by omega) hreg hL (hne i)
    have h0 := hnn i
    nlinarith
  have hpos_q : (0 : ℚ) < (taillessCount G (2 * L) : ℚ) := by linarith
  have hpos : 0 < taillessCount G (2 * L) := by exact_mod_cast hpos_q
  obtain ⟨v, p, hcyc, hlen⟩ := exists_tailless_of_pos G hpos
  have hpow_eq : 2 * L = 2 ^ (k + 1) := by dsimp only [L]; ring
  rw [hpow_eq] at hlen
  have hpow_lt : 2 ^ (k + 1) < 2 * (2 ^ k + 1) := by rw [pow_succ']; omega
  exact hasPower_of_cyclicallyNonBacktracking_lt_two_girth hg (by omega : 2 ≤ k + 1)
    hpow_lt p hcyc hlen

/-- **Theorem 5 (`unbounded_n_cluster_girth_hasPower_sharp`)**:
Cauchy-Schwarz sharpened unbounded-`n` cluster closure for `k ≥ 2`, utilizing `taillessCount G (2^k) = 0`. -/
theorem unbounded_n_cluster_girth_hasPower_sharp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ}
    (hd : 3 ≤ d) (hreg : ∀ v : V, G.degree v = d) (hn : 0 < Fintype.card V)
    (hk : 2 ≤ k) (hg : GirthAtLeast G (2 ^ k + 1))
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty)
    (hnn : ∀ i : ι, 0 ≤ clusterRayleighLB G d (2 ^ k) (S i))
    (hexcess :
      (2 * ((d - 1 : ℕ) : ℚ) ^ (2 ^ k) - ((d - 2 : ℕ) : ℚ)) * (Fintype.card V : ℚ) ^ 2 <
      (Fintype.card V : ℚ) * (∑ i : ι, (clusterRayleighLB G d (2 ^ k) (S i)) ^ 2) +
        (((d - 2 : ℕ) : ℚ) * (Fintype.card V : ℚ) +
          ∑ i : ι, clusterRayleighLB G d (2 ^ k) (S i)) ^ 2) :
    HasPower G := by
  by_contra hnp
  set L := 2 ^ k
  have hL : 1 ≤ L := Nat.one_le_two_pow
  have hm_eq : L = 2 * 2 ^ (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    dsimp only [L]
    conv_lhs => rw [hk1, pow_succ]
    ring
  have hm_ge : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  have hzero : taillessCount G (2 * 2 ^ (k - 1)) = 0 := by
    by_contra hne0
    obtain ⟨v, p, hcyc, hlen⟩ := exists_tailless_of_pos G (Nat.pos_of_ne_zero hne0)
    rw [← hm_eq] at hlen
    exact no_cyclicallyNonBacktracking_in_girth_window_of_not_hasPower hg hnp hk
      (by omega : 2 ^ k < 2 * (2 ^ k + 1)) p hcyc hlen
  have htrL : Matrix.trace (chebMat G d L) = -(((d - 2 : ℕ) : ℚ) * (Fintype.card V : ℚ)) := by
    have h := taillessCount_eq_chebMat_trace G (by omega) hreg (2 ^ (k - 1)) hm_ge
    rw [hzero, Nat.cast_zero, ← hm_eq] at h
    linarith
  have hbes := symm_disjoint_clusters_sq_trace_sharp (chebMat G d L)
    (chebMat_symm G d L) hn S hdisj hne
  rw [htrL] at hbes
  have hsq_ge : ∑ i : ι, (clusterRayleighLB G d L (S i)) ^ 2 ≤
      ∑ i : ι, (clusterQuad (chebMat G d L) (S i)) ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hle := clusterRayleighLB_le_clusterQuad G (by omega) hreg hL (hne i)
    have h0 := hnn i
    nlinarith
  have hlin_ge : ∑ i : ι, clusterRayleighLB G d L (S i) ≤
      ∑ i : ι, clusterQuad (chebMat G d L) (S i) :=
    Finset.sum_le_sum fun i _ => clusterRayleighLB_le_clusterQuad G (by omega) hreg hL (hne i)
  have hsum_nn : 0 ≤ ∑ i : ι, clusterRayleighLB G d L (S i) :=
    Finset.sum_nonneg fun i _ => hnn i
  have hdiag_ge :
      (((d - 2 : ℕ) : ℚ) * (Fintype.card V : ℚ) + ∑ i : ι, clusterRayleighLB G d L (S i)) ^ 2 ≤
      (-(((d - 2 : ℕ) : ℚ) * (Fintype.card V : ℚ)) - ∑ i : ι, clusterQuad (chebMat G d L) (S i)) ^ 2 := by
    have h1 : (-(((d - 2 : ℕ) : ℚ) * (Fintype.card V : ℚ)) - ∑ i : ι, clusterQuad (chebMat G d L) (S i)) ^ 2 =
        (((d - 2 : ℕ) : ℚ) * (Fintype.card V : ℚ) + ∑ i : ι, clusterQuad (chebMat G d L) (S i)) ^ 2 := by ring
    rw [h1]
    have hdn : 0 ≤ ((d - 2 : ℕ) : ℚ) * (Fintype.card V : ℚ) :=
      mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr hn
  have htr_id := taillessCount_eq_chebMat_trace G (by omega) hreg L hL
  rw [chebMat_double G d L, Matrix.trace_sub, Matrix.trace_smul] at htr_id
  simp only [Matrix.trace_one, smul_eq_mul] at htr_id
  have hpos_mul : (0 : ℚ) < (Fintype.card V : ℚ) * (taillessCount G (2 * L) : ℚ) := by
    have hmul_eq : (Fintype.card V : ℚ) * (taillessCount G (2 * L) : ℚ) =
        (Fintype.card V : ℚ) * Matrix.trace (chebMat G d L * chebMat G d L) -
          (2 * ((d - 1 : ℕ) : ℚ) ^ L - ((d - 2 : ℕ) : ℚ)) * (Fintype.card V : ℚ) ^ 2 := by
      rw [htr_id]; ring
    rw [hmul_eq]
    nlinarith
  have hpos_q : (0 : ℚ) < (taillessCount G (2 * L) : ℚ) :=
    pos_of_mul_pos_right hpos_mul hn_pos.le
  have hpos : 0 < taillessCount G (2 * L) := by exact_mod_cast hpos_q
  obtain ⟨v, p, hcyc, hlen⟩ := exists_tailless_of_pos G hpos
  have hpow_eq : 2 * L = 2 ^ (k + 1) := by dsimp only [L]; ring
  rw [hpow_eq] at hlen
  have hpow_lt : 2 ^ (k + 1) < 2 * (2 ^ k + 1) := by rw [pow_succ']; omega
  exact hnp (hasPower_of_cyclicallyNonBacktracking_lt_two_girth hg (by omega : 2 ≤ k + 1)
    hpow_lt p hcyc hlen)

/-- **Corollary 1 (`cubic_girth9_unbounded_n_clustered_hasPower`)**:
**TRULY UNBOUNDED `n`** (NO upper bound on `Fintype.card V`!):
Every cubic graph of girth `g ≥ 9` and arbitrary order `n` whose vertex set is partitioned
into pairwise disjoint nonempty clusters `S_i` of size `|S_i| ≤ 84` and edge-expansion
`20 * edgeCut G (S_i) ≤ |S_i|` (`h(S_i) ≤ 0.05`) unconditionally contains a simple `C_16`. -/
theorem cubic_girth9_unbounded_n_clustered_hasPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V)
    (hg : GirthAtLeast G 9)
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty)
    (hcover : ∑ i : ι, (S i).card = Fintype.card V)
    (hsize : ∀ i : ι, (S i).card ≤ 84)
    (hexp : ∀ i : ι, 20 * edgeCut G (S i) ≤ (S i).card) :
    HasPower G := by
  have hq_lb : ∀ i : ι, (1029 : ℚ) / 5 ≤ clusterRayleighLB G 3 (2 ^ 3) (S i) := by
    intro i
    unfold clusterRayleighLB
    have hpos : (0 : ℚ) < ((S i).card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne i))
    have hratio : (edgeCut G (S i) : ℚ) / ((S i).card : ℚ) ≤ 1 / 20 := by
      rw [div_le_iff₀ hpos]
      have hcast : (20 : ℚ) * (edgeCut G (S i) : ℚ) ≤ ((S i).card : ℚ) := by
        exact_mod_cast hexp i
      linarith
    have h1 : ((3 - 1 : ℕ) : ℚ) ^ (2 ^ 3) = 256 := by norm_num
    have h2 : ((2 ^ 3 : ℕ) : ℚ) * ((3 - 1 : ℕ) : ℚ) ^ (2 ^ 3 - 1) = 1024 := by norm_num
    rw [h1, h2]
    linarith
  refine unbounded_n_cluster_girth_hasPower_sharp G (d := 3) (k := 3) (by decide)
    hreg hn (by decide) (by simpa using hg) S hdisj hne
    (fun i => le_trans (by norm_num) (hq_lb i)) ?_
  have h1 : ((3 - 1 : ℕ) : ℚ) ^ (2 ^ 3) = 256 := by norm_num
  have h2 : ((3 - 2 : ℕ) : ℚ) = 1 := by norm_num
  rw [h1, h2]
  have hsum_card : (∑ i : ι, ((S i).card : ℚ)) = (Fintype.card V : ℚ) := by
    exact_mod_cast hcover
  have hcard_le : ∀ i : ι, ((S i).card : ℚ) ≤ 84 := fun i => by exact_mod_cast hsize i
  have hrc : (Fintype.card V : ℚ) ≤ 84 * (Fintype.card ι : ℚ) := by
    calc (Fintype.card V : ℚ) = ∑ i : ι, ((S i).card : ℚ) := hsum_card.symm
      _ ≤ ∑ _i : ι, (84 : ℚ) := Finset.sum_le_sum fun i _ => hcard_le i
      _ = 84 * (Fintype.card ι : ℚ) := by simp [Finset.sum_const, mul_comm]
  have hsum_sq : (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5) ^ 2 ≤
      ∑ i : ι, (clusterRayleighLB G 3 (2 ^ 3) (S i)) ^ 2 := by
    calc (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5) ^ 2
        = ∑ _i : ι, ((1029 : ℚ) / 5) ^ 2 := by simp [Finset.sum_const]
      _ ≤ ∑ i : ι, (clusterRayleighLB G 3 (2 ^ 3) (S i)) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have hi := hq_lb i
            nlinarith
  have hsum_lin : (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5) ≤
      ∑ i : ι, clusterRayleighLB G 3 (2 ^ 3) (S i) := by
    calc (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5)
        = ∑ _i : ι, ((1029 : ℚ) / 5) := by simp [Finset.sum_const]
      _ ≤ ∑ i : ι, clusterRayleighLB G 3 (2 ^ 3) (S i) :=
          Finset.sum_le_sum fun i _ => hq_lb i
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr hn
  have hkey : (2 * 256 - 1 : ℚ) * (Fintype.card V : ℚ) ^ 2 <
      (Fintype.card V : ℚ) * ((Fintype.card ι : ℚ) * ((1029 : ℚ) / 5) ^ 2) +
        (1 * (Fintype.card V : ℚ) + (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5)) ^ 2 := by
    have hnr : 0 ≤ (Fintype.card V : ℚ) * (84 * (Fintype.card ι : ℚ) - (Fintype.card V : ℚ)) :=
      mul_nonneg hn_pos.le (sub_nonneg.mpr hrc)
    have hrr : 0 ≤ (84 * (Fintype.card ι : ℚ) + (Fintype.card V : ℚ)) *
        (84 * (Fintype.card ι : ℚ) - (Fintype.card V : ℚ)) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hrc)
    have hn2 : (0 : ℚ) < (Fintype.card V : ℚ) ^ 2 := by positivity
    nlinarith
  have h1_le : (Fintype.card V : ℚ) * ((Fintype.card ι : ℚ) * ((1029 : ℚ) / 5) ^ 2) ≤
      (Fintype.card V : ℚ) * ∑ i : ι, (clusterRayleighLB G 3 (2 ^ 3) (S i)) ^ 2 :=
    mul_le_mul_of_nonneg_left hsum_sq hn_pos.le
  have h2_le : (1 * (Fintype.card V : ℚ) + (Fintype.card ι : ℚ) * ((1029 : ℚ) / 5)) ^ 2 ≤
      (1 * (Fintype.card V : ℚ) + ∑ i : ι, clusterRayleighLB G 3 (2 ^ 3) (S i)) ^ 2 := by
    have hι_nn : (0 : ℚ) ≤ (Fintype.card ι : ℚ) := Nat.cast_nonneg _
    nlinarith
  exact lt_of_lt_of_le hkey (add_le_add h1_le h2_le)

/-- **Corollary 2 (`cubic_girth17_unbounded_n_clustered_hasPower`)**:
**TRULY UNBOUNDED `n`** (NO upper bound on `Fintype.card V`!):
Every cubic graph of girth `g ≥ 17` and arbitrary order `n` whose vertex set is partitioned
into pairwise disjoint nonempty clusters `S_i` of size `|S_i| ≤ 11797` and edge-expansion
`20 * edgeCut G (S_i) ≤ |S_i|` (`h(S_i) ≤ 0.05`, allowing up to 589 cut edges per cluster!)
unconditionally contains a simple `C_32`. -/
theorem cubic_girth17_unbounded_n_clustered_hasPower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V)
    (hg : GirthAtLeast G 17)
    (S : ι → Finset V)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i : ι, (S i).Nonempty)
    (hcover : ∑ i : ι, (S i).card = Fintype.card V)
    (hsize : ∀ i : ι, (S i).card ≤ 11797)
    (hexp : ∀ i : ι, 20 * edgeCut G (S i) ≤ (S i).card) :
    HasPower G := by
  have hq_lb : ∀ i : ι, (196613 : ℚ) / 5 ≤ clusterRayleighLB G 3 (2 ^ 4) (S i) := by
    intro i
    unfold clusterRayleighLB
    have hpos : (0 : ℚ) < ((S i).card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne i))
    have hratio : (edgeCut G (S i) : ℚ) / ((S i).card : ℚ) ≤ 1 / 20 := by
      rw [div_le_iff₀ hpos]
      have hcast : (20 : ℚ) * (edgeCut G (S i) : ℚ) ≤ ((S i).card : ℚ) := by
        exact_mod_cast hexp i
      linarith
    have h1 : ((3 - 1 : ℕ) : ℚ) ^ (2 ^ 4) = 65536 := by norm_num
    have h2 : ((2 ^ 4 : ℕ) : ℚ) * ((3 - 1 : ℕ) : ℚ) ^ (2 ^ 4 - 1) = 524288 := by norm_num
    rw [h1, h2]
    linarith
  refine unbounded_n_cluster_girth_hasPower G (d := 3) (k := 4) (by decide)
    hreg hn (by decide) (by simpa using hg) S hdisj hne
    (fun i => le_trans (by norm_num) (hq_lb i)) ?_
  have h1 : ((3 - 1 : ℕ) : ℚ) ^ (2 ^ 4) = 65536 := by norm_num
  have h2 : ((3 - 2 : ℕ) : ℚ) = 1 := by norm_num
  rw [h1, h2]
  have hsum_card : (∑ i : ι, ((S i).card : ℚ)) = (Fintype.card V : ℚ) := by
    exact_mod_cast hcover
  have hcard_le : ∀ i : ι, ((S i).card : ℚ) ≤ 11797 := fun i => by exact_mod_cast hsize i
  have hrc : (Fintype.card V : ℚ) ≤ 11797 * (Fintype.card ι : ℚ) := by
    calc (Fintype.card V : ℚ) = ∑ i : ι, ((S i).card : ℚ) := hsum_card.symm
      _ ≤ ∑ _i : ι, (11797 : ℚ) := Finset.sum_le_sum fun i _ => hcard_le i
      _ = 11797 * (Fintype.card ι : ℚ) := by simp [Finset.sum_const, mul_comm]
  have hsum_sq : (Fintype.card ι : ℚ) * ((196613 : ℚ) / 5) ^ 2 ≤
      ∑ i : ι, (clusterRayleighLB G 3 (2 ^ 4) (S i)) ^ 2 := by
    calc (Fintype.card ι : ℚ) * ((196613 : ℚ) / 5) ^ 2
        = ∑ _i : ι, ((196613 : ℚ) / 5) ^ 2 := by simp [Finset.sum_const]
      _ ≤ ∑ i : ι, (clusterRayleighLB G 3 (2 ^ 4) (S i)) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            have hi := hq_lb i
            nlinarith
  have hn_pos : (0 : ℚ) < (Fintype.card V : ℚ) := Nat.cast_pos.mpr hn
  have hι_pos : (0 : ℚ) < (Fintype.card ι : ℚ) := by linarith
  have hnum : (2 * 65536 - 1 : ℚ) * 11797 < ((196613 : ℚ) / 5) ^ 2 := by norm_num
  calc (2 * 65536 - 1 : ℚ) * (Fintype.card V : ℚ)
      ≤ (2 * 65536 - 1 : ℚ) * (11797 * (Fintype.card ι : ℚ)) :=
          mul_le_mul_of_nonneg_left hrc (by norm_num)
    _ = (Fintype.card ι : ℚ) * ((2 * 65536 - 1 : ℚ) * 11797) := by ring
    _ < (Fintype.card ι : ℚ) * ((196613 : ℚ) / 5) ^ 2 :=
          mul_lt_mul_of_pos_left hnum hι_pos
    _ ≤ ∑ i : ι, (clusterRayleighLB G 3 (2 ^ 4) (S i)) ^ 2 := hsum_sq

end UnboundedGirthClosure

section ExpanderDichotomyAndBFS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- 1-step BFS ball expansion `ballStep G S = S ∪ N(S)`. -/
def ballStep (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  S ∪ (Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v)

/-- **Theorem 6 (`expander_ball_growth`)**:
In any `d`-regular graph, if `S` satisfies edge-expansion `c * |S| ≤ edgeCut G S` (`c ≥ 0`),
then the 1-step BFS ball `ballStep G S` satisfies `d * |ballStep G S \ S| ≥ edgeCut G S`
and `(d + c) * |S| ≤ d * |ballStep G S|`. -/
theorem expander_ball_growth (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : ∀ v : V, G.degree v = d) (S : Finset V) {c : ℚ}
    (hexp : c * (S.card : ℚ) ≤ (edgeCut G S : ℚ)) :
    edgeCut G S ≤ d * (ballStep G S \ S).card ∧
    ((d : ℚ) + c) * (S.card : ℚ) ≤ (d : ℚ) * ((ballStep G S).card : ℚ) := by
  let CutEdges := (S ×ˢ (Finset.univ \ S)).filter fun e => G.Adj e.1 e.2
  let Target := (ballStep G S \ S).sigma fun v => G.neighborFinset v
  have hle : CutEdges.card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn
      (fun e => ⟨e.2, e.1⟩)
      (fun e he => ?_)
      (fun e₁ _ e₂ _ heq => ?_)
    · simp only [CutEdges, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        Finset.mem_sdiff, Finset.mem_univ, true_and] at he
      have hv_ball : e.2 ∈ ballStep G S \ S := by
        simp only [ballStep, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨Or.inr ⟨e.1, he.1.1, he.2⟩, he.1.2⟩
      exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hv_ball, (G.mem_neighborFinset e.2 e.1).mpr he.2.symm⟩)
    · simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨h2, h1⟩
      exact Prod.ext (eq_of_heq h1) h2
  have hT : Target.card = d * (ballStep G S \ S).card := by
    rw [Finset.card_sigma]
    have hconst : ∀ v ∈ ballStep G S \ S, (G.neighborFinset v).card = d := fun v _ => by
      rw [G.card_neighborFinset_eq_degree, hreg v]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcut_le : edgeCut G S ≤ d * (ballStep G S \ S).card := by
    exact hT ▸ hle
  have hcard_ball : S.card + (ballStep G S \ S).card = (ballStep G S).card := by
    rw [add_comm]
    exact Finset.card_sdiff_add_card_eq_card Finset.subset_union_left
  refine ⟨hcut_le, ?_⟩
  have hcut_q : (edgeCut G S : ℚ) ≤ (d : ℚ) * ((ballStep G S \ S).card : ℚ) := by
    exact_mod_cast hcut_le
  have hball_q : (S.card : ℚ) + ((ballStep G S \ S).card : ℚ) = ((ballStep G S).card : ℚ) := by
    exact_mod_cast hcard_ball
  nlinarith

/-- **Theorem 7 (`cubic_girth9_unbounded_n_dichotomy`)**:
Explicit unbounded-`n` dichotomy at girth `g ≥ 9`: every cubic graph of girth `g ≥ 9`
and arbitrary order `n` EITHER contains a simple `C_16` (`HasPower G`), OR every partition
of `V` into disjoint nonempty clusters of size `≤ 84` has at least one cluster with
edge-expansion strictly exceeding `0.05` (`|S_i| < 20 * edgeCut G (S_i)`). -/
theorem cubic_girth9_unbounded_n_dichotomy
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V)
    (hg : GirthAtLeast G 9) :
    HasPower G ∨
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V),
        (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
        (∀ i, (S i).Nonempty) →
        (∑ i, (S i).card = Fintype.card V) →
        (∀ i, (S i).card ≤ 84) →
        ∃ i, (S i).card < 20 * edgeCut G (S i) := by
  by_cases hp : HasPower G
  · exact Or.inl hp
  · refine Or.inr fun S hdisj hne hcover hsize => ?_
    by_contra hall
    push Not at hall
    exact hp (cubic_girth9_unbounded_n_clustered_hasPower G hreg hn hg S hdisj hne hcover hsize hall)

/-- **Theorem 8 (`cubic_girth17_unbounded_n_dichotomy`)**:
Explicit unbounded-`n` dichotomy at girth `g ≥ 17`: every cubic graph of girth `g ≥ 17`
and arbitrary order `n` EITHER contains a simple `C_32` (`HasPower G`), OR every partition
of `V` into disjoint nonempty clusters of size `≤ 11797` has at least one cluster with
edge-expansion strictly exceeding `0.05`. -/
theorem cubic_girth17_unbounded_n_dichotomy
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (hn : 0 < Fintype.card V)
    (hg : GirthAtLeast G 17) :
    HasPower G ∨
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V),
        (∀ i j, i ≠ j → Disjoint (S i) (S j)) →
        (∀ i, (S i).Nonempty) →
        (∑ i, (S i).card = Fintype.card V) →
        (∀ i, (S i).card ≤ 11797) →
        ∃ i, (S i).card < 20 * edgeCut G (S i) := by
  by_cases hp : HasPower G
  · exact Or.inl hp
  · refine Or.inr fun S hdisj hne hcover hsize => ?_
    by_contra hall
    push Not at hall
    exact hp (cubic_girth17_unbounded_n_clustered_hasPower G hreg hn hg S hdisj hne hcover hsize hall)

/-- Directed edges from `A` to `B` in `G`. -/
def dirEdgesBetween (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter fun e => G.Adj e.1 e.2).card

/-- **Theorem 9 (`cubic_bfs_layer_excess_identity`)**:
Route A — Unbounded-`n` Multi-Layer BFS Layer-Excess Identity.
In ANY cubic graph `G` of arbitrary order `n`, for ANY layer `r` of a BFS layering `L`
(where `L(r-1), L(r), L(r+1)` are pairwise disjoint and every neighbor of `u ∈ L(r)` lies
in `L(r-1) ∪ L(r) ∪ L(r+1)`):
  `3 * |L(r)| = e_back(r) + e_in_dir(r) + e_fwd(r)`. -/
theorem cubic_bfs_layer_excess_identity (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (L : ℕ → Finset V) (r : ℕ)
    (hd1 : Disjoint (L (r - 1)) (L r))
    (hd2 : Disjoint (L (r - 1)) (L (r + 1)))
    (hd3 : Disjoint (L r) (L (r + 1)))
    (hclosed : ∀ u ∈ L r, ∀ v : V, G.Adj u v → v ∈ L (r - 1) ∨ v ∈ L r ∨ v ∈ L (r + 1)) :
    3 * (L r).card =
      dirEdgesBetween G (L r) (L (r - 1)) +
      dirEdgesBetween G (L r) (L r) +
      dirEdgesBetween G (L r) (L (r + 1)) := by
  have hsum_deg : 3 * (L r).card = ∑ u ∈ L r, (G.neighborFinset u).card := by
    have hconst : ∀ u ∈ L r, (G.neighborFinset u).card = 3 := fun u _ => by
      rw [G.card_neighborFinset_eq_degree, hreg u]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdir : ∀ B : Finset V, dirEdgesBetween G (L r) B =
      ∑ u ∈ L r, ((G.neighborFinset u) ∩ B).card := by
    intro B
    unfold dirEdgesBetween
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
    have hfilt : B.filter (fun v => G.Adj u v) = G.neighborFinset u ∩ B := by
      ext v
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    rw [← hfilt, Finset.sum_filter]
  rw [hsum_deg, hdir (L (r - 1)), hdir (L r), hdir (L (r + 1)),
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hsub : G.neighborFinset u ⊆ L (r - 1) ∪ L r ∪ L (r + 1) := by
    intro v hv
    have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    simp only [Finset.mem_union]
    rcases hclosed u hu v hadj with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hunion : G.neighborFinset u =
      (G.neighborFinset u ∩ L (r - 1)) ∪ (G.neighborFinset u ∩ L r) ∪
        (G.neighborFinset u ∩ L (r + 1)) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · intro hv
      have := hsub hv
      simp only [Finset.mem_union] at this
      tauto
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hd_12 : Disjoint (G.neighborFinset u ∩ L (r - 1)) (G.neighborFinset u ∩ L r) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd1
  have hd_12_3 : Disjoint ((G.neighborFinset u ∩ L (r - 1)) ∪ (G.neighborFinset u ∩ L r))
      (G.neighborFinset u ∩ L (r + 1)) := by
    rw [Finset.disjoint_union_left]
    exact ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd2,
           Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hd3⟩
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hd_12_3, Finset.card_union_of_disjoint hd_12]

/-- **Theorem 10 (`cubic_bfs_peak_collision_excess`)**:
At ANY peak layer `r` (`|L(r+1)| ≤ |L(r)|`) of a cubic graph of arbitrary unbounded order `n`,
the two-step cycle-closing excess `(e_back(r) - |L(r)|) + e_in_dir(r) + (e_fwd(r) - |L(r+1)|)`
is at least `|L(r)|`. -/
theorem cubic_bfs_peak_collision_excess (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (L : ℕ → Finset V) (r : ℕ)
    (hd1 : Disjoint (L (r - 1)) (L r))
    (hd2 : Disjoint (L (r - 1)) (L (r + 1)))
    (hd3 : Disjoint (L r) (L (r + 1)))
    (hclosed : ∀ u ∈ L r, ∀ v : V, G.Adj u v → v ∈ L (r - 1) ∨ v ∈ L r ∨ v ∈ L (r + 1))
    (hback : (L r).card ≤ dirEdgesBetween G (L r) (L (r - 1)))
    (hfwd : (L (r + 1)).card ≤ dirEdgesBetween G (L r) (L (r + 1)))
    (hpeak : (L (r + 1)).card ≤ (L r).card) :
    (L r).card ≤
      (dirEdgesBetween G (L r) (L (r - 1)) - (L r).card) +
      dirEdgesBetween G (L r) (L r) +
      (dirEdgesBetween G (L r) (L (r + 1)) - (L (r + 1)).card) := by
  have hid := cubic_bfs_layer_excess_identity G hreg L r hd1 hd2 hd3 hclosed
  omega

end ExpanderDichotomyAndBFS

#print axioms nbStartAvoid_card_le
#print axioms nbWalks_cross_card_le
#print axioms chebMat_quad_ge_of_edgeCut
#print axioms symm_disjoint_clusters_sq_trace_sharp
#print axioms unbounded_n_cluster_girth_hasPower
#print axioms unbounded_n_cluster_girth_hasPower_sharp
#print axioms cubic_girth9_unbounded_n_clustered_hasPower
#print axioms cubic_girth17_unbounded_n_clustered_hasPower
#print axioms expander_ball_growth
#print axioms cubic_girth9_unbounded_n_dichotomy
#print axioms cubic_girth17_unbounded_n_dichotomy
#print axioms cubic_bfs_layer_excess_identity
#print axioms cubic_bfs_peak_collision_excess

end E64Wave11Agent4
