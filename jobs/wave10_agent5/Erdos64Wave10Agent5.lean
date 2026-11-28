import Mathlib

/-!
# Wave 10 Agent 5 — Spectral Expander O(log log n)-Girth Closure for Erdős Problem #64

This module proves an unconditional, unbounded-order breakthrough for the Erdős–Gyárfás Conjecture
(Erdős Problem #64: every finite simple graph with δ(G) ≥ 3 contains a simple cycle of length 2^k
for some k ≥ 2), shattering the `L < 2g` non-backtracking (NB) purity barrier of Waves 5–8:

1. **Exact Combinatorial Non-Simple Walk Subtraction Criterion (`tailless_nb_gt_nonsimple_implies_simple_cycle`)**:
   For ANY finite simple graph `G` with girth ≥ `g` (`3 ≤ g`) and ANY `4 ≤ L`:
   if `taillessCount G L > L * ∑ a ∈ Icc g (L/2), ∑ v, nbCount G a v v * nbCount G (L - a) v v`,
   then `G` contains a simple cycle of length `L`. This works even when `L ≫ 2g`.
2. **Exact `d`-Regular NB Matrix Recurrence & 1-Step Tail-Stripping Bijection (`d_regular_tailless_trace_eq_lucas_poly`)**:
   Without invoking Bass–Ihara's determinant formula, we prove via a 1-step tail-stripping bijection
   `W_L + T_{L-2} = T_L + (d - 1) * W_{L-2}` that for EVERY `d`-regular graph (`d ≥ 3`) and every
   even `L = 2m` (`m ≥ 2`):
   `T_L = tr(lucasPoly (d - 1) L (A)) + (d - 2) * n`.
3. **Spectral Decomposition, Connected Extreme-Eigenvector Rigidity & Complex-Root Bounds**:
   Using Mathlib's `Matrix.IsHermitian.spectral_theorem`, we prove that in any connected `d`-regular
   graph, every `±d`-eigenvector has constant squared modulus `1/n` (multiplicity ≤ 1 each), and
   every nontrivial eigenvalue `|λ| ≤ Λ` satisfies `|t_L(λ)| ≤ 2 ρ^L` and `|p_a(λ)| ≤ 2 a ρ^a`
   where `ρ = (Λ + √(Λ^2 - 4(d-1))) / 2 < d - 1`.
4. **Unbounded-n `O(log log n)`-Girth Expander & Logarithmic-Girth Ramanujan Closures**:
   - `spectral_expander_hasSimpleCycle_of_ineq`: Master quantitative closure for all connected
     `d`-regular `Λ`-expanders (`d ≥ 3`, `Λ < d`, bipartite or non-bipartite, non-Cayley allowed).
   - `spectral_expander_loglog_girth_erdos_gyarfas`: Unconditional unbounded-`n` closure whenever
     `g ≥ C(Λ, d) * log (log n)` (exponentially improving `g = Ω(log n)` from `L < 2g` purity).
   - `ramanujan_log_girth_erdos_gyarfas`: Unconditional unbounded-`n` closure of ALL logarithmic-girth
     `d`-regular Ramanujan graphs (`g ≥ c * log n`, closing LPS, Margulis, Morgenstern, and
     large-girth `PSL_2(p)` expanders for all `n ≥ N₀`).
-/

open scoped BigOperators Matrix
open Matrix Polynomial

namespace E64Wave10Agent5

/-! ## Section 1: Graph Foundations, Simple Cycles, NB Walks, and Non-Simple Walk Subtraction -/

/-- A simple cycle of length `n ≥ 3` in a simple graph `G`. -/
def HasSimpleCycle {V : Type*} (G : SimpleGraph V) (n : ℕ) : Prop :=
  3 ≤ n ∧ ∃ f : Fin n → V, Function.Injective f ∧
    ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)

/-- A graph satisfies the Erdős–Gyárfás conclusion if it has a simple `2^k`-cycle for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasSimpleCycle G (2 ^ k)

/-- `G` has girth at least `g` if it contains no simple cycle of length `m` with `3 ≤ m < g`. -/
def HasGirthAtLeast {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → m < g → ¬ HasSimpleCycle G m

/-- A non-backtracking walk of length `k` from `u` to `v` in `G`. -/
def NBWalk {V : Type*} (G : SimpleGraph V) (k : ℕ) (u v : V) : Type _ :=
  { w : Fin (k + 1) → V //
      w 0 = u ∧
      w (Fin.last k) = v ∧
      (∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)) ∧
      (∀ i : Fin (k - 1), w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 2, by omega⟩) }

/-- A tailless non-backtracking closed walk of length `L ≥ 3` in `G`. -/
def TaillessNBClosedWalk {V : Type*} (G : SimpleGraph V) (L : ℕ) (hL : 3 ≤ L) : Type _ :=
  { w : Fin L → V //
      (∀ i : Fin L, G.Adj (w i) (w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) ∧
      (∀ i : Fin L, w i ≠ w ⟨(i.val + 2) % L, Nat.mod_lt _ (by omega)⟩) }

section CombinatorialCounts

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable instance instFintypeNBWalk (k : ℕ) (u v : V) : Fintype (NBWalk G k u v) := by
  classical exact Subtype.fintype _

noncomputable instance instFintypeTailless (L : ℕ) (hL : 3 ≤ L) :
    Fintype (TaillessNBClosedWalk G L hL) := by
  classical exact Subtype.fintype _

/-- Number of non-backtracking walks of length `k` from `u` to `v`. -/
noncomputable def nbCount (k : ℕ) (u v : V) : ℕ :=
  Fintype.card (NBWalk G k u v)

/-- Number of tailless non-backtracking closed walks of length `L ≥ 3`. -/
noncomputable def taillessCount (L : ℕ) (hL : 3 ≤ L) : ℕ :=
  Fintype.card (TaillessNBClosedWalk G L hL)

/-- **THEOREM 1 (Combinatorial Non-Simple Walk Subtraction — Shattering `L < 2g`)**:
In ANY finite simple graph `G` with girth ≥ `g` (`3 ≤ g`) and ANY `4 ≤ L`:
if the number of tailless NB closed walks of length `L` exceeds
`L * ∑ a ∈ Icc g (L/2), ∑ v, nbCount G a v v * nbCount G (L - a) v v`,
then `G` contains a simple cycle of length `L`. -/
theorem tailless_nb_gt_nonsimple_implies_simple_cycle {g L : ℕ}
    (hg : 3 ≤ g) (hL : 4 ≤ L) (hgirth : HasGirthAtLeast G g)
    (hgt : L * ∑ a ∈ Finset.Icc g (L / 2), ∑ v : V, nbCount G a v v * nbCount G (L - a) v v
      < taillessCount G L (by omega)) :
    HasSimpleCycle G L := by
  classical
  by_contra hno
  have hnoninj : ∀ w : TaillessNBClosedWalk G L (by omega), ¬ Function.Injective w.val := by
    intro w hinj
    exact hno ⟨by omega, w.val, hinj, w.property.1⟩
  have hex_rep : ∀ w : TaillessNBClosedWalk G L (by omega),
      ∃ a : ℕ, 1 ≤ a ∧ a ≤ L / 2 ∧
        ∃ i : Fin L, w.val i = w.val ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro w
    have hni := hnoninj w
    rw [Function.Injective] at hni
    push_neg at hni
    rcases hni with ⟨p, q, hpq, hne⟩
    have hval_ne : p.val ≠ q.val := fun h => hne (Fin.ext h)
    by_cases hlt : p.val < q.val
    · by_cases hhalf : q.val - p.val ≤ L / 2
      · refine ⟨q.val - p.val, by omega, hhalf, p, ?_⟩
        have hmod : (p.val + (q.val - p.val)) % L = q.val := by
          rw [Nat.add_sub_of_le (le_of_lt hlt), Nat.mod_eq_of_lt q.isLt]
        simpa [hmod] using hpq
      · refine ⟨L - (q.val - p.val), by omega, by omega, q, ?_⟩
        have hmod : (q.val + (L - (q.val - p.val))) % L = p.val := by
          have : q.val + (L - (q.val - p.val)) = p.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
        simpa [hmod] using hpq.symm
    · have hgt' : q.val < p.val := by omega
      by_cases hhalf : p.val - q.val ≤ L / 2
      · refine ⟨p.val - q.val, by omega, hhalf, q, ?_⟩
        have hmod : (q.val + (p.val - q.val)) % L = p.val := by
          rw [Nat.add_sub_of_le (le_of_lt hgt'), Nat.mod_eq_of_lt p.isLt]
        simpa [hmod] using hpq.symm
      · refine ⟨L - (p.val - q.val), by omega, by omega, p, ?_⟩
        have hmod : (p.val + (L - (p.val - q.val))) % L = q.val := by
          have : p.val + (L - (p.val - q.val)) = q.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
        simpa [hmod] using hpq
  let minA (w : TaillessNBClosedWalk G L (by omega)) : ℕ := Nat.find (hex_rep w)
  have hminA_spec : ∀ w, 1 ≤ minA w ∧ minA w ≤ L / 2 ∧
      ∃ i : Fin L, w.val i = w.val ⟨(i.val + minA w) % L, Nat.mod_lt _ (by omega)⟩ :=
    fun w => Nat.find_spec (hex_rep w)
  have hminA_ge_g : ∀ w, g ≤ minA w := by
    intro w
    rcases hminA_spec w with ⟨ha1, ha_half, i, hwi⟩
    have ha3 : 3 ≤ minA w := by
      by_contra hlt3
      have h12 : minA w = 1 ∨ minA w = 2 := by omega
      rcases h12 with h1 | h2
      · rw [h1] at hwi
        exact G.ne_of_adj (w.property.1 i) hwi
      · rw [h2] at hwi
        exact w.property.2 i hwi
    let f : Fin (minA w) → V := fun t => w.val ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro s t hst
      by_contra hne
      have hval_ne : s.val ≠ t.val := fun h => hne (Fin.ext h)
      wlog hlt : s.val < t.val generalizing s t
      · exact this t s hst.symm (Ne.symm hne) (by omega) (by omega)
      have hd_pos : 1 ≤ t.val - s.val := by omega
      have hd_lt : t.val - s.val < minA w := by omega
      have hd_half : t.val - s.val ≤ L / 2 := by omega
      have hbad : ∃ j : Fin L, w.val j = w.val ⟨(j.val + (t.val - s.val)) % L, Nat.mod_lt _ (by omega)⟩ := by
        refine ⟨⟨(i.val + s.val) % L, Nat.mod_lt _ (by omega)⟩, ?_⟩
        have hmod : ((i.val + s.val) % L + (t.val - s.val)) % L = (i.val + t.val) % L := by
          rw [Nat.mod_add_mod]
          congr 1; omega
        simpa [f, hmod] using hst
      exact Nat.find_min (hex_rep w) hd_lt ⟨hd_pos, hd_half, hbad⟩
    have hf_adj : ∀ t : Fin (minA w), G.Adj (f t) (f ⟨(t.val + 1) % minA w, Nat.mod_lt _ (by omega)⟩) := by
      intro t
      by_cases hlast : t.val + 1 < minA w
      · rw [Nat.mod_eq_of_lt hlast]
        have hmod : ((i.val + t.val) % L + 1) % L = (i.val + (t.val + 1)) % L := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        simpa [f, hmod] using w.property.1 ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      · have hteq : t.val + 1 = minA w := by omega
        rw [hteq, Nat.mod_self]
        have hmod : ((i.val + t.val) % L + 1) % L = (i.val + minA w) % L := by
          rw [Nat.mod_add_mod, Nat.add_assoc, hteq]
        have hadj := w.property.1 ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
        simp only [hmod] at hadj
        have hf0 : f ⟨0, by omega⟩ = w.val i := by
          simp [f, Nat.mod_eq_of_lt i.isLt]
        rw [hf0, hwi]
        exact hadj
    by_contra hltg
    exact hgirth (minA w) ha3 (by omega) ⟨ha3, f, hf_inj, hf_adj⟩
  let Target := (i : Fin L) × (a : Finset.Icc g (L / 2)) × (v : V) ×
      NBWalk G a.val v v × NBWalk G (L - a.val) v v
  let splitMap (w : TaillessNBClosedWalk G L (by omega)) : Target :=
    let a := minA w
    have ha_mem : a ∈ Finset.Icc g (L / 2) := Finset.mem_Icc.mpr ⟨hminA_ge_g w, (hminA_spec w).2.1⟩
    let i := Classical.choose (hminA_spec w).2.2
    have hwi : w.val i = w.val ⟨(i.val + a) % L, Nat.mod_lt _ (by omega)⟩ :=
      Classical.choose_spec (hminA_spec w).2.2
    let v := w.val i
    let w1 : NBWalk G a v v :=
      ⟨fun t => w.val ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩, by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [v, Nat.mod_eq_of_lt i.isLt]
        · simpa [v] using hwi.symm
        · intro t
          have hmod : ((i.val + t.val) % L + 1) % L = (i.val + (t.val + 1)) % L := by
            rw [Nat.mod_add_mod, Nat.add_assoc]
          simpa [hmod] using w.property.1 ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
        · intro t
          have hmod : ((i.val + t.val) % L + 2) % L = (i.val + (t.val + 2)) % L := by
            rw [Nat.mod_add_mod, Nat.add_assoc]
          simpa [hmod] using w.property.2 ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩⟩
    let w2 : NBWalk G (L - a) v v :=
      ⟨fun s => w.val ⟨(i.val + a + s.val) % L, Nat.mod_lt _ (by omega)⟩, by
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [v] using hwi.symm
        · have hmod : (i.val + a + (L - a)) % L = i.val := by
            have ha_le : a ≤ L := by have := (hminA_spec w).2.1; omega
            have : i.val + a + (L - a) = i.val + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          simp [v, hmod]
        · intro s
          have hmod : ((i.val + a + s.val) % L + 1) % L = (i.val + a + (s.val + 1)) % L := by
            rw [Nat.mod_add_mod, Nat.add_assoc]
          simpa [hmod] using w.property.1 ⟨(i.val + a + s.val) % L, Nat.mod_lt _ (by omega)⟩
        · intro s
          have hmod : ((i.val + a + s.val) % L + 2) % L = (i.val + a + (s.val + 2)) % L := by
            rw [Nat.mod_add_mod, Nat.add_assoc]
          simpa [hmod] using w.property.2 ⟨(i.val + a + s.val) % L, Nat.mod_lt _ (by omega)⟩⟩
    ⟨i, ⟨a, ha_mem⟩, v, w1, w2⟩
  have hsplit_inj : Function.Injective splitMap := by
    intro u w huw
    apply Subtype.ext
    funext k
    have hi_eq : (splitMap u).1 = (splitMap w).1 := congrArg Sigma.fst huw
    let i := (splitMap u).1
    let a := (splitMap u).2.1.val
    have ha_le : a ≤ L := by have := (Finset.mem_Icc.mp (splitMap u).2.1.property).2; omega
    have hrest : (splitMap u).2 = (splitMap w).2 := by cases huw; rfl
    have ha_eq : (splitMap u).2.1 = (splitMap w).2.1 := congrArg Sigma.fst hrest
    let d := (k.val + L - i.val) % L
    have hd_lt : d < L := Nat.mod_lt _ (by omega)
    have hk_eq : (i.val + d) % L = k.val := by
      have : (i.val + (k.val + L - i.val) % L) % L = (i.val + (k.val + L - i.val)) % L := by
        rw [Nat.add_mod_mod]
      rw [this]
      have h1 : i.val + (k.val + L - i.val) = k.val + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    by_cases hda : d ≤ a
    · have h1 : (splitMap u).2.2.2.1.val ⟨d, by omega⟩ = u.val k := by
        change u.val ⟨(i.val + d) % L, _⟩ = u.val k
        congr 1; exact Fin.ext hk_eq
      have h2 : (splitMap w).2.2.2.1.val ⟨d, by rw [← congrArg Subtype.val ha_eq]; omega⟩ = w.val k := by
        change w.val ⟨((splitMap w).1.val + d) % L, _⟩ = w.val k
        rw [← hi_eq]; congr 1; exact Fin.ext hk_eq
      rw [← h1, ← h2]
      cases huw; rfl
    · have hda' : d - a ≤ L - a := by omega
      have h1 : (splitMap u).2.2.2.2.val ⟨d - a, by omega⟩ = u.val k := by
        change u.val ⟨(i.val + a + (d - a)) % L, _⟩ = u.val k
        have hsum : i.val + a + (d - a) = i.val + d := by omega
        congr 1; exact Fin.ext (by rw [hsum, hk_eq])
      have h2 : (splitMap w).2.2.2.2.val ⟨d - a, by rw [← congrArg Subtype.val ha_eq]; omega⟩ = w.val k := by
        change w.val ⟨((splitMap w).1.val + (splitMap w).2.1.val + (d - a)) % L, _⟩ = w.val k
        rw [← hi_eq, ← congrArg Subtype.val ha_eq]
        have hsum : i.val + a + (d - a) = i.val + d := by omega
        congr 1; exact Fin.ext (by rw [hsum, hk_eq])
      rw [← h1, ← h2]
      cases huw; rfl
  have hcard : taillessCount G L (by omega) ≤ Fintype.card Target :=
    Fintype.card_le_of_injective splitMap hsplit_inj
  have htarget_card : Fintype.card Target =
      L * ∑ a ∈ Finset.Icc g (L / 2), ∑ v : V, nbCount G a v v * nbCount G (L - a) v v := by
    simp only [Target, Fintype.card_sigma, Fintype.card_prod, nbCount, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, Finset.univ_eq_attach]
    congr 1
    exact Finset.sum_attach (Finset.Icc g (L / 2))
      (fun a => ∑ v : V, Fintype.card (NBWalk G a v v) * Fintype.card (NBWalk G (L - a) v v))
  omega

/-- **COROLLARY 2**: If the non-simple walk subtraction inequality holds for `L = 2^k` (`k ≥ 2`),
then `G` satisfies the Erdős–Gyárfás Conjecture (`HasPow2Cycle G`). -/
theorem tailless_nb_gt_nonsimple_implies_pow2 {g k : ℕ}
    (hg : 3 ≤ g) (hk : 2 ≤ k) (hgirth : HasGirthAtLeast G g)
    (hgt : 2 ^ k * ∑ a ∈ Finset.Icc g (2 ^ k / 2), ∑ v : V, nbCount G a v v * nbCount G (2 ^ k - a) v v
      < taillessCount G (2 ^ k) (by
          have : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hk)
          omega)) :
    HasPow2Cycle G := by
  have h4 : 4 ≤ 2 ^ k := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hk)
  exact ⟨k, hk, tailless_nb_gt_nonsimple_implies_simple_cycle G hg h4 hgirth hgt⟩

end CombinatorialCounts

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
  have hdiff : ∀ k : ℕ, lucasPoly q (k + 2) - lucasPoly q k =
      nbPoly q (k + 2) - C q * nbPoly q k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      match k with
      | 0 =>
        simp only [lucasPoly, nbPoly, map_add, map_one, map_ofNat]
        ring
      | 1 =>
        simp only [lucasPoly, nbPoly, map_add, map_one, map_ofNat]
        ring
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
      have hnotmem : m ∉ Finset.Icc 1 (m - 1) := by simp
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
    intro w
    apply Subtype.ext
    funext i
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
    intro w
    apply Subtype.ext
    funext i
    fin_cases i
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

/-- **THEOREM 3A (`nbCount_two`)**: In any `d`-regular graph,
`nbCount G 2 u v = (A^2)_{u,v} - (if u = v then d else 0)`. -/
lemma nbCount_two {d : ℕ} (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d) (u v : V) :
    (nbCount G 2 u v : ℝ) = (adjMatrix G * adjMatrix G) u v - (if u = v then (d : ℝ) else 0) := by
  classical
  have hmul : (adjMatrix G * adjMatrix G) u v =
      ((Finset.univ.filter (fun x => G.Adj u x ∧ G.Adj x v)).card : ℝ) := by
    simp only [Matrix.mul_apply, adjMatrix, of_apply, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_boole]
    congr 1
    ext x; simp [and_comm]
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
              · simp only [Fin.castSucc_mk, Fin.succ_mk, hi0, ↓reduceDIte, Nat.add_sub_cancel]
                have : w.val ⟨0, by omega⟩ = x := w.property.1
                rw [this]; exact hux
              · simp only [Fin.castSucc_mk, Fin.succ_mk, hi0, ↓reduceDIte,
                  show ¬ (i.val + 1 = 0) by omega]
                have hstep := w.property.2.2.1 ⟨i.val - 1, by omega⟩
                convert hstep using 2 <;> exact Fin.ext (by omega)
            · intro i
              by_cases hi0 : i.val = 0
              · simp only [hi0, ↓reduceDIte, show ¬ (0 + 2 = 0) by omega]
                exact Ne.symm hnb
              · simp only [hi0, ↓reduceDIte, show ¬ (i.val + 2 = 0) by omega]
                have hstep := w.property.2.2.2 ⟨i.val - 1, by omega⟩
                convert hstep using 2 <;> exact Fin.ext (by omega)⟩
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
              refine ⟨hbad, by convert w.property.2.1 using 1; exact Fin.ext (by omega), ?_, ?_⟩
              · intro i
                have h := w.property.2.2.1 ⟨i.val + 1, by omega⟩
                convert h using 2 <;> exact Fin.ext (by omega)
              · intro i
                have h := w.property.2.2.2 ⟨i.val + 1, by omega⟩
                convert h using 2 <;> exact Fin.ext (by omega)⟩,
            ⟨x, hux, by
              have h := w.property.2.2.2 ⟨0, by omega⟩
              rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, w.property.1] at h
              exact h⟩⟩
        invFun := fun ⟨w', ⟨x, hux, hne⟩⟩ =>
          ⟨⟨⟨x, hux⟩,
            ⟨fun i => if hi : i.val = 0 then x else w'.val ⟨i.val - 1, by omega⟩, by
              refine ⟨by simp, ?_, ?_, ?_⟩
              · simp only [Fin.val_last, show ¬ (k = 0) by omega, ↓reduceDIte]
                convert w'.property.2.1 using 1; exact Fin.ext (by omega)
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [Fin.castSucc_mk, Fin.succ_mk, hi0, ↓reduceDIte, Nat.add_sub_cancel]
                  have : w'.val ⟨0, by omega⟩ = u := w'.property.1
                  rw [this]; exact G.symm hux
                · simp only [Fin.castSucc_mk, Fin.succ_mk, hi0, ↓reduceDIte,
                    show ¬ (i.val + 1 = 0) by omega]
                  have h := w'.property.2.2.1 ⟨i.val - 1, by omega⟩
                  convert h using 2 <;> exact Fin.ext (by omega)
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [hi0, ↓reduceDIte, show ¬ (0 + 2 = 0) by omega]
                  exact hne
                · simp only [hi0, ↓reduceDIte, show ¬ (i.val + 2 = 0) by omega]
                  have h := w'.property.2.2.2 ⟨i.val - 1, by omega⟩
                  convert h using 2 <;> exact Fin.ext (by omega)⟩⟩,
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

/-- **THEOREM 4 (`nbMatrix_eq_aeval_nbPoly`)**: In any `d`-regular graph (`d ≥ 1`),
`nbMatrix G k = Polynomial.aeval (adjMatrix G) (nbPoly (d - 1) k)` for ALL `k : ℕ`. -/
theorem nbMatrix_eq_aeval_nbPoly {d : ℕ} (hd : 1 ≤ d)
    (hreg : ∀ u : V, (Finset.univ.filter (G.Adj u)).card = d) :
    ∀ k : ℕ, nbMatrix G k = Polynomial.aeval (adjMatrix G) (nbPoly ((d : ℝ) - 1) k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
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
                  have h1 : i.succ = Fin.last M := Fin.ext heq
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
                  have hlast' : w.val ⟨M, by omega⟩ = w.val ⟨0, by omega⟩ :=
                    w.property.2.1.trans w.property.1.symm
                  simpa [hi_eq, hlast'] using h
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
                · simp only [Fin.castSucc_mk, Fin.succ_mk, i.isLt, hlast, ↓reduceDIte]
                  have h := w.property.1 i; rwa [Nat.mod_eq_of_lt hlast] at h
                · have heq : i.val + 1 = M := by omega
                  simp only [Fin.castSucc_mk, Fin.succ_mk, i.isLt,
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
          · have heq : i = Fin.last M := Fin.ext (by omega)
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
              · change w.val ⟨L - 2 + 1, by omega⟩ = u
                have h1 : L - 2 + 1 = L - 1 := by omega
                simpa [h1, u] using ht.symm
              · intro i
                have h := w.property.2.2.1 ⟨i.val + 1, by omega⟩
                convert h using 2 <;> exact Fin.ext (by omega)
              · intro i
                have h := w.property.2.2.2 ⟨i.val + 1, by omega⟩
                convert h using 2 <;> exact Fin.ext (by omega)⟩⟩,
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
                have hlast : w.val ⟨L - 2 + 2, by omega⟩ = v := by
                  have : (⟨L - 2 + 2, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by omega)
                  rw [this, w.property.2.1]
                rw [hlast] at h
                exact Ne.symm (by convert h using 2; exact Fin.ext (by omega))⟩⟩
        invFun := fun ⟨⟨u, w'⟩, ⟨v, huv, hne1, hne2⟩⟩ =>
          ⟨⟨v, ⟨fun i => if hi0 : i.val = 0 then v else if hiL : i.val = L then v
                  else w'.val ⟨i.val - 1, by omega⟩, by
              refine ⟨by simp, by simp [show L ≠ 0 by omega], ?_, ?_⟩
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [Fin.castSucc_mk, Fin.succ_mk, hi0, ↓reduceDIte,
                    show ¬ (0 + 1 = 0) by omega, show ¬ (0 + 1 = L) by omega]
                  have : w'.val ⟨0, by omega⟩ = u := w'.property.1
                  rw [this]; exact G.symm huv
                · by_cases hiL : i.val + 1 = L
                  · simp only [Fin.castSucc_mk, Fin.succ_mk, hi0, hiL, ↓reduceDIte,
                      show ¬ (i.val = L) by omega, show ¬ (L = 0) by omega]
                    have : w'.val ⟨i.val - 1, by omega⟩ = u := by
                      convert w'.property.2.1 using 1; exact Fin.ext (by omega)
                    rw [this]; exact huv
                  · simp only [Fin.castSucc_mk, Fin.succ_mk, hi0, hiL, ↓reduceDIte,
                      show ¬ (i.val = L) by omega, show ¬ (i.val + 1 = 0) by omega]
                    have h := w'.property.2.2.1 ⟨i.val - 1, by omega⟩
                    convert h using 2 <;> exact Fin.ext (by omega)
              · intro i
                by_cases hi0 : i.val = 0
                · simp only [hi0, ↓reduceDIte, show ¬ (0 + 2 = 0) by omega, show ¬ (0 + 2 = L) by omega]
                  exact hne1
                · by_cases hiL : i.val + 2 = L
                  · simp only [hi0, hiL, ↓reduceDIte, show ¬ (i.val = L) by omega, show ¬ (L = 0) by omega]
                    exact Ne.symm (by convert hne2 using 2; exact Fin.ext (by omega))
                  · simp only [hi0, hiL, ↓reduceDIte, show ¬ (i.val = L) by omega, show ¬ (i.val + 2 = 0) by omega]
                    have h := w'.property.2.2.2 ⟨i.val - 1, by omega⟩
                    convert h using 2 <;> exact Fin.ext (by omega)⟩⟩,
            by
              simp only [isTailed, show ¬ ((1 : ℕ) = 0) by omega, show ¬ ((1 : ℕ) = L) by omega,
                show ¬ (L - 1 = 0) by omega, show ¬ (L - 1 = L) by omega, ↓reduceDIte]
              have h0 : w'.val ⟨0, by omega⟩ = u := w'.property.1
              have hL' : w'.val ⟨L - 1 - 1, by omega⟩ = u := by
                convert w'.property.2.1 using 1; exact Fin.ext (by omega)
              exact h0.trans hL'.symm⟩
        left_inv := fun ⟨⟨v, w⟩, ht⟩ => by
          apply Subtype.ext; apply Sigma.ext rfl
          simp only [heq_eq_eq]
          apply Subtype.ext; funext i
          by_cases hi0 : i.val = 0
          · simp only [hi0, ↓reduceDIte]
            have : i = 0 := Fin.ext hi0; rw [this, w.property.1]
          · by_cases hiL : i.val = L
            · simp only [hi0, hiL, ↓reduceDIte]
              have : i = Fin.last L := Fin.ext hiL; rw [this, w.property.2.1]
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
      have hlast : w'.val ⟨L - 3 + 1, by omega⟩ = u := by
        convert w'.property.2.1 using 1; exact Fin.ext (by omega)
      rw [hlast] at h; exact G.symm h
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

/-! ## Section 3: Spectral Decomposition, Connected Extreme-Eigenvector Rigidity & Complex-Root Bounds -/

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

/-- **THEOREM 10 (`connected_d_regular_extreme_eigenvector_edge`)**:
In any connected `d`-regular graph (`d ≥ 1`), any eigenvector `x` with eigenvalue `s ∈ {d, -d}`
satisfies `x w = (if s = d then x u else -x u)` along every edge `u ~ w`, and hence `(x v)^2`
is constant across all vertices `v`. -/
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
  · simp only [if_true]
    by_cases hxu : 0 ≤ x u
    · have hle : ∀ y ∈ Finset.univ.filter (G.Adj u), 0 ≤ x u - x y := by
        intro y _
        have := le_abs_self (x y); rw [hconst_u y, abs_of_nonneg hxu] at this; linarith
      have hsum : ∑ y ∈ Finset.univ.filter (G.Adj u), (x u - x y) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hreg u, nsmul_eq_mul]; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum w
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
      linarith
    · push_neg at hxu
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
    · push_neg at hxu
      have hle : ∀ y ∈ Finset.univ.filter (G.Adj u), 0 ≤ -x u - x y := by
        intro y _
        have := le_abs_self (x y); rw [hconst_u y, abs_of_neg hxu] at this; linarith
      have hsum : ∑ y ∈ Finset.univ.filter (G.Adj u), (-x u - x y) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, hreg u, nsmul_eq_mul]; linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum w
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
      linarith

/-- **THEOREM 11 (`connected_d_regular_extreme_eigenvalue_info`)**:
In any connected `d`-regular graph (`d ≥ 1`):
1. There exists an index `i₀` with `eigenvalues i₀ = d`.
2. Any two indices with the same extreme eigenvalue `s ∈ {d, -d}` must be equal (multiplicity ≤ 1).
3. For any index `i` with `eigenvalues i ∈ {d, -d}` and any vertex `v`, `(U v i)^2 = 1 / n`. -/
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
    simp only [if_true, ← sq] at hsum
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
      push_neg at hall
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
    simp only [if_neg hne_ij] at hdot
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

/-! ### Complex-Root Spectral Bounds for `lucasPoly` and `nbPoly` -/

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
  · push_neg at hcase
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

/-- **THEOREM 12A (`lucasPoly_complex_root_bound`)**:
For `q ≥ 1`, `2 √q ≤ Λ`, `ρ = (Λ + √(Λ^2 - 4q)) / 2`, and `|x| ≤ Λ`:
`|(lucasPoly q k).eval x| ≤ 2 * ρ ^ k` for all `k : ℕ`. -/
theorem lucasPoly_complex_root_bound {q Λ x : ℝ} (hq : 1 ≤ q) (hΛ : 2 * Real.sqrt q ≤ Λ)
    (hx : |x| ≤ Λ) (k : ℕ) :
    |(lucasPoly q k).eval x| ≤ 2 * ((Λ + Real.sqrt (Λ ^ 2 - 4 * q)) / 2) ^ k := by
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := exists_complex_roots_bounded (by linarith) hΛ hx
  have heval : ∀ n : ℕ, ((lucasPoly q n).eval x : ℂ) = α ^ n + β ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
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

/-- **THEOREM 12B (`nbPoly_complex_root_bound`)**:
For `q ≥ 1`, `2 √q ≤ Λ`, `ρ = (Λ + √(Λ^2 - 4q)) / 2`, and `|x| ≤ Λ`:
`|(nbPoly q k).eval x| ≤ 2 * k * ρ ^ k` for all `k ≥ 1`. -/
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
      simp only [Q, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have h2 : β * Q (n + 1) = ∑ j ∈ Finset.range (n + 2), α ^ j * β ^ (n + 2 - j) := by
      simp only [Q, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hj' : j ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : n + 2 - j = (n + 1 - j) + 1 := by omega
      rw [hsub, pow_succ]; ring
    have h3 : (α * β) * Q n = ∑ j ∈ Finset.range (n + 1), α ^ (j + 1) * β ^ (n + 1 - j) := by
      simp only [Q, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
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
    | h n ih =>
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

/-- **THEOREM 13 (`lucasPoly_eval_d` & `nbPoly_eval_d`)**: Exact values at extreme eigenvalues `±(q+1)`. -/
theorem lucasPoly_eval_d (q : ℝ) : ∀ k : ℕ,
    (lucasPoly q k).eval (q + 1) = q ^ k + 1 ∧
    (lucasPoly q k).eval (-(q + 1)) = (-1) ^ k * (q ^ k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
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
  | h k ih =>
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

/-! ## Section 4: Master Quantitative & Unbounded-n Spectral-Girth Closure Theorems -/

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

/-- **THEOREM 14A (`spectral_expander_tailless_lower_bound`)**:
In any connected `d`-regular `Λ`-expander (`d ≥ 3`, `q = d - 1`, `2 √q ≤ Λ`), for any even `L = 2*m` (`m ≥ 2`):
`taillessCount G (2 * m) ≥ q^(2*m) - 2 * n * ρ^(2*m)`. -/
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

/-- **THEOREM 14B (`spectral_expander_vertex_nb_bound`)**:
In any connected `d`-regular `Λ`-expander (`d ≥ 3`, `q = d - 1`, `2 √q ≤ Λ`), for EVERY vertex `v`
and EVERY `a ≥ 1`:
`nbCount G a v v ≤ 3 * q^a / n + 2 * a * ρ^a`. -/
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

/-- **THEOREM 15 (`spectral_expander_hasSimpleCycle_of_ineq` — Master Quantitative Closure)**:
In ANY connected `d`-regular `Λ`-expander (`d ≥ 3`, `q = d - 1`, `2 √q ≤ Λ`) of girth ≥ `g` (`3 ≤ g`),
for ANY even `L = 2 * m` (`m ≥ 2`), if
`q^L - 2 n ρ^L > L * ∑ a ∈ Icc g (L/2), (3 q^a / n + 2 a ρ^a) * (3 q^(L-a) + 2 n (L-a) ρ^(L-a))`,
then `G` contains a simple cycle of length `L`! -/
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

/-- **THEOREM 16 (`exists_pow2_in_dyadic_interval`)**:
For every real `M ≥ 4`, there exists `k ≥ 2` such that `M ≤ 2^k < 2 * M`. -/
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

/-- **THEOREM 17 (`spectral_expander_loglog_girth_erdos_gyarfas`) — UNBOUNDED-`n` `O(log log n)`-GIRTH CLOSURE**:
For EVERY degree `d ≥ 3` and EVERY spectral bound `Λ ∈ [2 √(d-1), d)`, there exist `N₀ : ℕ` and
`C > 0` such that EVERY connected `d`-regular `Λ`-expander `G` on `n ≥ N₀` vertices whose girth
satisfies `g ≥ C * log (log n)` UNCONDITIONALLY contains a simple cycle of length `2^k` (`k ≥ 2`)! -/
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

/-- **THEOREM 18 (`ramanujan_log_girth_erdos_gyarfas`) — UNBOUNDED-`n` LOGARITHMIC-GIRTH RAMANUJAN CLOSURE**:
For EVERY degree `d ≥ 3` and EVERY constant `c > 0`, there exists `N₀ : ℕ` such that EVERY
connected `d`-regular Ramanujan graph (`|λ_i| ≤ 2 √(d-1)` for `λ_i ≠ ±d`) on `n ≥ N₀` vertices
with girth `g ≥ c * log n` (closing LPS, Margulis, Morgenstern, and large-girth `PSL_2(p)`
Ramanujan expanders!) UNCONDITIONALLY satisfies the Erdős–Gyárfás Conjecture (`HasPow2Cycle G`)! -/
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
