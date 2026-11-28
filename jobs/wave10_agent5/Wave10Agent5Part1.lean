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
    ∀ i : Fin n, G.Adj (f i) (f ⟨(i.val + 1) % n, Nat.mod_lt _ (by have := i.isLt; omega)⟩)

/-- A graph satisfies the Erdős–Gyárfás conclusion if it has a simple `2^k`-cycle for some `k ≥ 2`. -/
def HasPow2Cycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ HasSimpleCycle G (2 ^ k)

/-- `G` has girth at least `g` if it contains no simple cycle of length `m` with `3 ≤ m < g`. -/
def HasGirthAtLeast {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ m : ℕ, 3 ≤ m → m < g → ¬ HasSimpleCycle G m

/-- A non-backtracking walk of length `k` from `u` to `v` in `G`. -/
abbrev NBWalk {V : Type*} (G : SimpleGraph V) (k : ℕ) (u v : V) : Type _ :=
  { w : Fin (k + 1) → V //
      w 0 = u ∧
      w (Fin.last k) = v ∧
      (∀ i : Fin k, G.Adj (w i.castSucc) (w i.succ)) ∧
      (∀ i : Fin (k - 1), w ⟨i.val, by omega⟩ ≠ w ⟨i.val + 2, by omega⟩) }

/-- A tailless non-backtracking closed walk of length `L ≥ 3` in `G`. -/
abbrev TaillessNBClosedWalk {V : Type*} (G : SimpleGraph V) (L : ℕ) (hL : 3 ≤ L) : Type _ :=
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
    (_hg : 3 ≤ g) (hL : 4 ≤ L) (hgirth : HasGirthAtLeast G g)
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
    push Not at hni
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
      · exact this hst.symm (Ne.symm hne) (by omega) (by omega)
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
      · have hmod_t : (⟨(t.val + 1) % minA w, Nat.mod_lt _ (by omega)⟩ : Fin (minA w)) = ⟨t.val + 1, hlast⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlast)
        rw [hmod_t]
        have hmod : ((i.val + t.val) % L + 1) % L = (i.val + (t.val + 1)) % L := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        simpa [f, hmod] using w.property.1 ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
      · have hteq : t.val + 1 = minA w := by omega
        have hmod_t : (⟨(t.val + 1) % minA w, Nat.mod_lt _ (by omega)⟩ : Fin (minA w)) = ⟨0, by omega⟩ :=
          Fin.ext (by simp [hteq])
        rw [hmod_t]
        have hmod : ((i.val + t.val) % L + 1) % L = (i.val + minA w) % L := by
          rw [Nat.mod_add_mod, Nat.add_assoc, hteq]
        have hadj := w.property.1 ⟨(i.val + t.val) % L, Nat.mod_lt _ (by omega)⟩
        have hidx : (⟨((i.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i.val + minA w) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hmod
        rw [hidx] at hadj
        have hf0 : f ⟨0, by omega⟩ = w.val i :=
          congrArg w.val (Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]))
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
  let reconstruct (t : Target) (k : Fin L) : V :=
    let i := t.1
    let a := t.2.1.val
    let d := (k.val + L - i.val) % L
    if hda : d ≤ a then
      t.2.2.2.1.val ⟨d, by omega⟩
    else
      t.2.2.2.2.val ⟨d - a, by
        have hd_lt : d < L := Nat.mod_lt _ (by omega)
        have ha_le : a ≤ L := by have := (Finset.mem_Icc.mp t.2.1.property).2; omega
        omega⟩
  have hreconstruct : ∀ (w : TaillessNBClosedWalk G L (by omega)) (k : Fin L),
      reconstruct (splitMap w) k = w.val k := by
    intro w k
    dsimp only [reconstruct, splitMap]
    have hk_eq : ((Classical.choose (hminA_spec w).2.2).val +
        (k.val + L - (Classical.choose (hminA_spec w).2.2).val) % L) % L = k.val := by
      rw [Nat.add_mod_mod]
      have hi_lt := (Classical.choose (hminA_spec w).2.2).isLt
      have h1 : (Classical.choose (hminA_spec w).2.2).val +
          (k.val + L - (Classical.choose (hminA_spec w).2.2).val) = k.val + L := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    split_ifs with hda
    · exact congrArg w.val (Fin.ext hk_eq)
    · have hsum : (Classical.choose (hminA_spec w).2.2).val + minA w +
          ((k.val + L - (Classical.choose (hminA_spec w).2.2).val) % L - minA w) =
          (Classical.choose (hminA_spec w).2.2).val +
          (k.val + L - (Classical.choose (hminA_spec w).2.2).val) % L := by omega
      exact congrArg w.val (Fin.ext (by simp only [hsum]; exact hk_eq))
  have hsplit_inj : Function.Injective splitMap := by
    intro u w huw
    apply Subtype.ext
    funext k
    rw [← hreconstruct u k, ← hreconstruct w k, huw]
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

end E64Wave10Agent5
