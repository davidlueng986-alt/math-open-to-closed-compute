import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

namespace E64Wave9Agent1

/-!
# Erdős Problem #64 — Wave 9 Free Agent #1 (`wave9_agent1`)
## Unconditional All-Order Covering-Lift & Metabelian Cubic Cayley Graph Closures

This module formalizes 15 unconditional, all-order (unbounded-`n`) theorems for Erdős Problem #64
(the Erdős–Gyárfás Conjecture: every finite simple graph with `δ(G) ≥ 3` contains a simple cycle
of length `2^k` for some `k ≥ 2`):

1. **Part I — Universal Voltage-Cover Lifting (Arbitrary Simple Graphs)**:
   - `two_group_voltage_lift_pow2_cycle`: Every 2-group (abelian or non-abelian) voltage cover
     of ANY simple graph containing a `2^k`-cycle unconditionally contains a `2^(k+r)`-cycle.
   - `abelian_voltage_lift_figure_eight`: Every abelian voltage cover (even or odd order, finite
     or infinite) of ANY simple graph containing a figure-eight of two `2^k`-cycles unconditionally
     contains a simple cycle of length `2^k`, `2^(k+1)`, or `2^(k+2)`.
2. **Part II — Unconditional Generalized Petersen Closure**:
   - `generalized_petersen_has_c4_or_c8`: Every Generalized Petersen graph `GP(n, k)`
     (`n ≥ 5`, `1 ≤ k`, `2k < n`) unconditionally contains a simple `C_4` or `C_8`.
   - `generalized_petersen_two_group_cover_closed`: Every 2-group voltage cover of `GP(n, k)`
     unconditionally satisfies Erdős–Gyárfás.
3. **Part III — Unconditional Metabelian & Even-Order Cubic Cayley Graph Closures**
   (directly extending Burkhart Nov 2026 `arXiv:2611.05060` to the even-order cubic regime):
   - `abelian_cayley_has_c4`: Every abelian Cayley graph with two non-inverse generators has `C_4`.
   - `cayley_nonbacktracking_closed_walk_simple_of_girth`: General Girth-Half Simple-Cycle Lemma —
     in ANY Cayley graph of girth `≥ L / 2 + 1`, every non-backtracking closed walk of length `L`
     is automatically a simple `L`-cycle.
   - `metabelian_three_involution_W16_prod_eq_one` & `metabelian_three_involution_girth9_has_c16`:
     Universal length-16 identity `W16 = [(ab)^2, cabc] = 1` in EVERY 3-involution metabelian
     group, unconditionally closing all girth `≥ 9` 3-involution metabelian cubic Cayley graphs.
   - `three_involution_W16_c2cubed_collision_collapse`: Exact `C_2^3`-coset dichotomy at
     all girths (every collision of `W16` forces `(ab)^2 = 1` giving `C_4`, or `c(ab)c = (ab)^±1`).
   - `metabelian_one_involution_W32_prod_eq_one` & `metabelian_one_involution_girth17_has_c32`:
     Universal length-32 identity `W32 = 1` in EVERY 1-involution metabelian group `⟨t, s | t^2=1⟩`.
   - `generalized_dihedral_W16_prod_eq_one` & `generalized_dihedral_girth9_has_c16`:
     Universal length-16 hexagonal-torus identity `W_hex16 = 1` in EVERY group with 3 involutions
     `a, b, c` satisfying `(ab)(ac) = (ac)(ab)` (including all generalized dihedral `Dih(A)`).
   - `element_pow2_order_cycle` & `two_involution_pow2_order_cycle`: Direct order-`2^r` cycle
     forcing in arbitrary groups.
-/

/-- A positive integer is a power of two at least 4 (`2^k` with `k ≥ 2`). -/
def IsPowerOfTwo (n : ℕ) : Prop := ∃ k : ℕ, 2 ≤ k ∧ n = 2 ^ k

/-- Simple cycle of length ≥ 3 in a `SimpleGraph V`, represented by its distinct vertex list. -/
structure SimpleCycle {V : Type*} (G : SimpleGraph V) where
  verts : List V
  len_ge_three : 3 ≤ verts.length
  nodup : verts.Nodup
  adj_cycle : ∀ i (hi : i < verts.length),
    G.Adj (verts[i]'hi) (verts[(i + 1) % verts.length]'(Nat.mod_lt _ (by omega)))

/-- A graph satisfies Erdős–Gyárfás if it contains a simple cycle of length `2^k` (`k ≥ 2`). -/
def HasPowerCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ C : SimpleCycle G, IsPowerOfTwo C.verts.length

/-- A graph has girth at least `g` if every simple cycle has length at least `g`. -/
def GirthAtLeast {V : Type*} (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ C : SimpleCycle G, g ≤ C.verts.length

/-! ### Core Cycle & List Helpers -/

/-- Build a `SimpleCycle G` from a `Nodup` `IsChain G.Adj` list whose last connects to head. -/
def SimpleCycle.ofList {V : Type*} {G : SimpleGraph V} (L : List V)
    (h3 : 3 ≤ L.length) (hnd : L.Nodup) (hch : L.IsChain G.Adj)
    (hne : L ≠ []) (hwrap : G.Adj (L.getLast hne) (L.head hne)) : SimpleCycle G where
  verts := L
  len_ge_three := h3
  nodup := hnd
  adj_cycle := by
    intro i hi
    by_cases hlast : i + 1 < L.length
    · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      exact (List.isChain_iff_getElem.mp hch) i hlast
    · have hi_eq : i = L.length - 1 := by omega
      have hmod : (i + 1) % L.length = 0 := by
        rw [hi_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hmod]
      have h0 : L[0]'(by omega) = L.head hne := (List.head_eq_getElem hne).symm
      have hL : L[i]'hi = L.getLast hne := by
        rw [List.getLast_eq_getElem]; congr 1
      rw [h0, hL]
      exact hwrap

/-! ### Part I: Universal Voltage-Cover Lifting Theorems (Arbitrary Graphs) -/

/-- A skew-symmetric voltage assignment `φ : V → V → A` on a simple graph `G`
    with values in a group `A`. -/
structure VoltageAssignment {V : Type*} (G : SimpleGraph V) (A : Type*) [Group A] where
  φ : V → V → A
  skew : ∀ u v, G.Adj u v → φ v u = (φ u v)⁻¹

/-- The derived voltage-lift graph `VoltageLift G Vφ` on vertex set `V × A`. -/
def VoltageLift {V A : Type*} [Group A] (G : SimpleGraph V) (Vφ : VoltageAssignment G A) :
    SimpleGraph (V × A) where
  Adj p q := G.Adj p.1 q.1 ∧ q.2 = p.2 * Vφ.φ p.1 q.1
  symm := ⟨by
    rintro ⟨u, a⟩ ⟨v, b⟩ ⟨huv, hb⟩
    dsimp only at huv hb ⊢
    subst hb
    refine ⟨G.symm.1 _ _ huv, ?_⟩
    rw [Vφ.skew u v huv, mul_inv_cancel_right]⟩
  loopless := ⟨by
    rintro ⟨u, a⟩ ⟨huu, _⟩
    exact G.loopless.1 u huu⟩

/-- Prefix voltage product along a simple cycle `C` after `t` steps (`0 ≤ t ≤ C.verts.length`). -/
def cyclePrefixVolt {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) : ℕ → A
  | 0 => 1
  | t + 1 =>
    let L := C.verts.length
    have hL : 0 < L := by have := C.len_ge_three; omega
    cyclePrefixVolt Vφ C t *
      Vφ.φ (C.verts[t % L]'(Nat.mod_lt t hL))
           (C.verts[(t + 1) % L]'(Nat.mod_lt (t + 1) hL))

/-- The total (net) voltage of a simple cycle `C` starting from `C.verts[0]`. -/
def cycleNetVolt {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) : A :=
  cyclePrefixVolt Vφ C C.verts.length

private lemma cyclePrefixVolt_step {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (t : ℕ) (ht : t < C.verts.length) :
    cyclePrefixVolt Vφ C (t + 1) =
      cyclePrefixVolt Vφ C t *
        Vφ.φ (C.verts[t]'ht) (C.verts[(t + 1) % C.verts.length]'(Nat.mod_lt _ (by have := C.len_ge_three; omega))) := by
  conv_lhs => unfold cyclePrefixVolt
  have hmod : t % C.verts.length = t := Nat.mod_eq_of_lt ht
  simp only [hmod]

/-- Theorem 1 (Universal 2-Group Voltage-Cover Lifting — Arbitrary Graphs & Groups):
    Let `G` be ANY simple graph, `P` ANY group (abelian or non-abelian), and `Vφ` a `P`-voltage
    assignment on `G`. If `G` contains a simple `2^k`-cycle `C` (`k ≥ 2`) whose net voltage
    `w = cycleNetVolt Vφ C` has order `2^r` (`r ≥ 0`, automatic in any finite 2-group),
    then `VoltageLift G Vφ` unconditionally contains a simple `2^(k+r)`-cycle! -/
theorem two_group_voltage_lift_pow2_cycle {V P : Type*} [Group P] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G P) (C : SimpleCycle G) {k r : ℕ} (hk : 2 ≤ k)
    (hlen : C.verts.length = 2 ^ k)
    (hord_pow : (cycleNetVolt Vφ C) ^ (2 ^ r) = 1)
    (hord_min : ∀ j : ℕ, 0 < j → j < 2 ^ r → (cycleNetVolt Vφ C) ^ j ≠ 1) :
    HasPowerCycle (VoltageLift G Vφ) := by
  let L := C.verts.length
  let M := 2 ^ r
  let w := cycleNetVolt Vφ C
  have hLpos : 0 < L := by have := C.len_ge_three; omega
  have hMpos : 0 < M := Nat.pos_of_ne_zero (by positivity)
  have hLge3 : 3 ≤ L := C.len_ge_three
  let N := M * L
  have hNpos : 0 < N := Nat.mul_pos hMpos hLpos
  let f : ℕ → V × P := fun idx =>
    (C.verts[idx % L]'(Nat.mod_lt idx hLpos), w ^ (idx / L) * cyclePrefixVolt Vφ C (idx % L))
  let verts : List (V × P) := (List.range N).map f
  have hverts_len : verts.length = N := by simp [verts]
  have hget : ∀ i (hi : i < verts.length), verts[i]'hi = f i := by
    intro i hi
    simp only [verts, List.getElem_map, List.getElem_range]
  have hnd : verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [Fin.mk.injEq]
    dsimp only at heq
    rw [hget i hi, hget j hj] at heq
    have hiN : i < N := by omega
    have hjN : j < N := by omega
    have h1 : C.verts[i % L]'(Nat.mod_lt i hLpos) = C.verts[j % L]'(Nat.mod_lt j hLpos) :=
      congrArg Prod.fst heq
    have hmod_eq : i % L = j % L := by
      have hinj := List.nodup_iff_injective_getElem.mp C.nodup
      have := hinj (a₁ := ⟨i % L, Nat.mod_lt i hLpos⟩) (a₂ := ⟨j % L, Nat.mod_lt j hLpos⟩) h1
      simpa using this
    have h2 : w ^ (i / L) * cyclePrefixVolt Vφ C (i % L) =
              w ^ (j / L) * cyclePrefixVolt Vφ C (j % L) := congrArg Prod.snd heq
    rw [hmod_eq] at h2
    have hpow_eq : w ^ (i / L) = w ^ (j / L) := mul_right_cancel h2
    have hi_div : i / L < M := (Nat.div_lt_iff_lt_mul hLpos).mpr (by simpa [N, mul_comm] using hiN)
    have hj_div : j / L < M := (Nat.div_lt_iff_lt_mul hLpos).mpr (by simpa [N, mul_comm] using hjN)
    have hdiv_eq : i / L = j / L := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff_pos : 0 < j / L - i / L := by omega
        have hdiff_lt : j / L - i / L < 2 ^ r := lt_of_le_of_lt (Nat.sub_le _ _) hj_div
        have h1' : w ^ (j / L - i / L) = 1 := by
          have hadd : i / L + (j / L - i / L) = j / L := by omega
          have := hpow_eq
          rw [← hadd, pow_add] at this
          exact mul_left_cancel (a := w ^ (i / L)) (by rw [mul_one]; exact this.symm)
        exact hord_min (j / L - i / L) hdiff_pos hdiff_lt h1'
      · have hdiff_pos : 0 < i / L - j / L := by omega
        have hdiff_lt : i / L - j / L < 2 ^ r := lt_of_le_of_lt (Nat.sub_le _ _) hi_div
        have h1' : w ^ (i / L - j / L) = 1 := by
          have hadd : j / L + (i / L - j / L) = i / L := by omega
          have := hpow_eq
          rw [← hadd, pow_add] at this
          exact mul_left_cancel (a := w ^ (j / L)) (by rw [mul_one]; exact this)
        exact hord_min (i / L - j / L) hdiff_pos hdiff_lt h1'
    rw [← Nat.div_add_mod i L, ← Nat.div_add_mod j L, hdiv_eq, hmod_eq]
  have hadj : ∀ i (hi : i < verts.length),
      (VoltageLift G Vφ).Adj (verts[i]'hi)
        (verts[(i + 1) % verts.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    have hiN : i < N := by omega
    rw [hget i hi, hget ((i + 1) % verts.length) (Nat.mod_lt _ (by omega))]
    simp only [VoltageLift, f, hverts_len]
    have hmod_step : ((i + 1) % N) % L = (i % L + 1) % L := by
      have hdivL : L ∣ N := ⟨M, by simp [N, mul_comm]⟩
      rw [Nat.mod_mod_of_dvd (i + 1) hdivL]
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega)]
    have hadjG : G.Adj (C.verts[i % L]'(Nat.mod_lt i hLpos))
        (C.verts[((i + 1) % N) % L]'(Nat.mod_lt _ hLpos)) := by
      have hC := C.adj_cycle (i % L) (Nat.mod_lt i hLpos)
      convert hC using 2
    refine ⟨hadjG, ?_⟩
    by_cases hwrap_block : i % L + 1 < L
    · have h1 : i + 1 < N := by
        have hi_div : i / L < M := (Nat.div_lt_iff_lt_mul hLpos).mpr (by simpa [N, mul_comm] using hiN)
        have hri := Nat.div_add_mod i L
        have : L * (i / L) ≤ L * (M - 1) := Nat.mul_le_mul_left L (by omega)
        have hN_eq : L * (M - 1) + L = N := by
          have : M = (M - 1) + 1 := by omega
          calc L * (M - 1) + L = L * ((M - 1) + 1) := by ring
            _ = L * M := by rw [← this]
            _ = N := by simp [N, mul_comm]
        omega
      have hmodN : (i + 1) % N = i + 1 := Nat.mod_eq_of_lt h1
      have hdiv_same : (i + 1) / L = i / L := by
        have hri := Nat.div_add_mod i L
        have h1' : i + 1 = (i % L + 1) + L * (i / L) := by omega
        rw [h1', Nat.add_mul_div_left _ _ hLpos, Nat.div_eq_of_lt hwrap_block, zero_add]
      have hmod_inc : (i + 1) % L = i % L + 1 := by
        have hri := Nat.div_add_mod i L
        have h1' : i + 1 = (i % L + 1) + L * (i / L) := by omega
        rw [h1', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap_block]
      simp only [hmodN, hdiv_same, hmod_inc]
      rw [cyclePrefixVolt_step Vφ C (i % L) (Nat.mod_lt i hLpos), mul_assoc]
      have hmod_next : (i % L + 1) % L = i % L + 1 := Nat.mod_eq_of_lt hwrap_block
      have hget_eq : C.verts[(i % L + 1) % L]'(Nat.mod_lt _ hLpos) = C.verts[i % L + 1]'hwrap_block := by
        simp only [hmod_next]
      rw [hget_eq]
    · have hlast : i % L = L - 1 := by have := Nat.mod_lt i hLpos; omega
      have hmod_zero : ((i + 1) % N) % L = 0 := by rw [hmod_step, hlast, Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hstep_w : cyclePrefixVolt Vφ C (i % L) *
          Vφ.φ (C.verts[i % L]'(Nat.mod_lt i hLpos))
               (C.verts[((i + 1) % N) % L]'(Nat.mod_lt _ hLpos)) = w := by
        have hs := cyclePrefixVolt_step Vφ C (i % L) (Nat.mod_lt i hLpos)
        have heq_len : i % L + 1 = L := by omega
        calc cyclePrefixVolt Vφ C (i % L) *
              Vφ.φ (C.verts[i % L]'(Nat.mod_lt i hLpos))
                   (C.verts[((i + 1) % N) % L]'(Nat.mod_lt _ hLpos))
            = cyclePrefixVolt Vφ C (i % L) *
              Vφ.φ (C.verts[i % L]'(Nat.mod_lt i hLpos))
                   (C.verts[(i % L + 1) % L]'(Nat.mod_lt _ hLpos)) := by
              congr 3
          _ = cyclePrefixVolt Vφ C (i % L + 1) := hs.symm
          _ = cyclePrefixVolt Vφ C L := by rw [heq_len]
          _ = w := rfl
      rw [mul_assoc, hstep_w, hmod_zero]
      simp only [cyclePrefixVolt, mul_one]
      by_cases hwrap_all : i + 1 < N
      · have hmodN : (i + 1) % N = i + 1 := Nat.mod_eq_of_lt hwrap_all
        have hdiv_inc : (i + 1) / L = i / L + 1 := by
          have hri := Nat.div_add_mod i L
          have h1' : i + 1 = L * (i / L + 1) := by
            calc i + 1 = L * (i / L) + (L - 1) + 1 := by omega
              _ = L * (i / L) + L := by omega
              _ = L * (i / L + 1) := by ring
          rw [h1', Nat.mul_div_right _ hLpos]
        rw [hmodN, hdiv_inc, pow_succ]
      · have hi_last : i + 1 = N := by omega
        have hmodN : (i + 1) % N = 0 := by rw [hi_last, Nat.mod_self]
        have hdiv_last : i / L = M - 1 := by
          have hri := Nat.div_add_mod i L
          have : L * (i / L + 1) = L * M := by
            calc L * (i / L + 1) = L * (i / L) + L := by ring
              _ = i + 1 := by omega
              _ = N := hi_last
              _ = L * M := by simp [N, mul_comm]
          have := Nat.eq_of_mul_eq_mul_left hLpos this
          omega
        rw [hmodN, Nat.zero_div, pow_zero, hdiv_last, ← pow_succ, Nat.sub_add_cancel hMpos]
        exact hord_pow.symm
  let C_lift : SimpleCycle (VoltageLift G Vφ) := {
    verts := verts
    len_ge_three := by rw [hverts_len]; exact le_trans hLge3 (Nat.le_mul_of_pos_left L hMpos)
    nodup := hnd
    adj_cycle := hadj
  }
  refine ⟨C_lift, k + r, by omega, ?_⟩
  show verts.length = 2 ^ (k + r)
  rw [hverts_len]
  simp only [N, M, L, hlen, pow_add, mul_comm]

/-- A Figure-Eight of two simple `2^k`-cycles `α, β` in `G` meeting ONLY at their shared
    basepoint `α.verts[0] = β.verts[0]`. -/
structure PowerFigureEight {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  hk : 2 ≤ k
  α : SimpleCycle G
  β : SimpleCycle G
  len_α : α.verts.length = 2 ^ k
  len_β : β.verts.length = 2 ^ k
  base_eq : α.verts[0]'(by have := α.len_ge_three; omega) =
            β.verts[0]'(by have := β.len_ge_three; omega)
  disj_interior : ∀ i (hi : i < α.verts.length) j (hj : j < β.verts.length),
    0 < i → 0 < j → α.verts[i]'hi ≠ β.verts[j]'hj

/-- Lift a cycle `C` forward starting from fiber element `g0` as a list of `|C|` vertices. -/
def liftForward {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) : List (V × A) :=
  (List.range C.verts.length).map fun i =>
    (C.verts[i % C.verts.length]'(Nat.mod_lt i (by have := C.len_ge_three; omega)),
     g0 * cyclePrefixVolt Vφ C i)

/-- Lift a cycle `C` backward starting from fiber element `g0` as a list of `|C|` vertices. -/
def liftBackward {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) : List (V × A) :=
  let L := C.verts.length
  let w := cycleNetVolt Vφ C
  (List.range L).map fun t =>
    if t = 0 then (C.verts[0]'(by have := C.len_ge_three; omega), g0)
    else (C.verts[(L - t) % L]'(Nat.mod_lt _ (by have := C.len_ge_three; omega)),
          g0 * w⁻¹ * cyclePrefixVolt Vφ C (L - t))

private lemma liftForward_len {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    (liftForward Vφ C g0).length = C.verts.length := by simp [liftForward]

private lemma liftBackward_len {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    (liftBackward Vφ C g0).length = C.verts.length := by simp [liftBackward]

private lemma liftForward_nodup {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    (liftForward Vφ C g0).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [Fin.mk.injEq]
  simp only [liftForward, List.getElem_map, List.getElem_range] at heq
  have hiL : i < C.verts.length := by simpa [liftForward] using hi
  have hjL : j < C.verts.length := by simpa [liftForward] using hj
  have h1 : C.verts[i]'hiL = C.verts[j]'hjL := by
    have := congrArg Prod.fst heq
    simpa [Nat.mod_eq_of_lt hiL, Nat.mod_eq_of_lt hjL] using this
  have hinj := List.nodup_iff_injective_getElem.mp C.nodup
  simpa using hinj (a₁ := ⟨i, hiL⟩) (a₂ := ⟨j, hjL⟩) h1

private lemma liftBackward_nodup {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    (liftBackward Vφ C g0).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ heq
  simp only [Fin.mk.injEq]
  simp only [liftBackward, List.getElem_map, List.getElem_range] at heq
  have hiL : i < C.verts.length := by simpa [liftBackward] using hi
  have hjL : j < C.verts.length := by simpa [liftBackward] using hj
  have hinj := List.nodup_iff_injective_getElem.mp C.nodup
  by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
  · omega
  · simp only [hi0, hj0, ↓reduceIte] at heq
    have h1 : C.verts[0]'(by have := C.len_ge_three; omega) =
              C.verts[C.verts.length - j]'(by omega) := by
      have := congrArg Prod.fst heq
      simpa [Nat.mod_eq_of_lt (show C.verts.length - j < C.verts.length by omega)] using this
    have := hinj (a₁ := ⟨0, by have := C.len_ge_three; omega⟩)
                 (a₂ := ⟨C.verts.length - j, by omega⟩) h1
    simp at this; omega
  · simp only [hi0, hj0, ↓reduceIte] at heq
    have h1 : C.verts[C.verts.length - i]'(by omega) =
              C.verts[0]'(by have := C.len_ge_three; omega) := by
      have := congrArg Prod.fst heq
      simpa [Nat.mod_eq_of_lt (show C.verts.length - i < C.verts.length by omega)] using this
    have := hinj (a₁ := ⟨C.verts.length - i, by omega⟩)
                 (a₂ := ⟨0, by have := C.len_ge_three; omega⟩) h1
    simp at this; omega
  · simp only [hi0, hj0, ↓reduceIte] at heq
    have h1 : C.verts[C.verts.length - i]'(by omega) =
              C.verts[C.verts.length - j]'(by omega) := by
      have := congrArg Prod.fst heq
      simpa [Nat.mod_eq_of_lt (show C.verts.length - i < C.verts.length by omega),
             Nat.mod_eq_of_lt (show C.verts.length - j < C.verts.length by omega)] using this
    have := hinj (a₁ := ⟨C.verts.length - i, by omega⟩)
                 (a₂ := ⟨C.verts.length - j, by omega⟩) h1
    simp at this; omega

private lemma liftForward_chain {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    (liftForward Vφ C g0).IsChain (VoltageLift G Vφ).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hiL : i + 1 < C.verts.length := by simpa [liftForward] using hi
  simp only [liftForward, List.getElem_map, List.getElem_range, VoltageLift]
  have hmod1 : i % C.verts.length = i := Nat.mod_eq_of_lt (by omega)
  have hmod2 : (i + 1) % C.verts.length = i + 1 := Nat.mod_eq_of_lt hiL
  simp only [hmod1, hmod2]
  refine ⟨?_, ?_⟩
  · have hC := C.adj_cycle i (by omega)
    simpa [hmod2] using hC
  · rw [cyclePrefixVolt_step Vφ C i (by omega), mul_assoc]
    simp only [hmod2]

private lemma liftBackward_chain {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    (liftBackward Vφ C g0).IsChain (VoltageLift G Vφ).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  have hiL : i + 1 < C.verts.length := by simpa [liftBackward] using hi
  simp only [liftBackward, List.getElem_map, List.getElem_range]
  have hne : i + 1 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, VoltageLift]
    have hsub : C.verts.length - 1 < C.verts.length := by have := C.len_ge_three; omega
    have hmod : (C.verts.length - 1) % C.verts.length = C.verts.length - 1 := Nat.mod_eq_of_lt hsub
    simp only [hmod]
    have hC := C.adj_cycle (C.verts.length - 1) hsub
    have hwrap : (C.verts.length - 1 + 1) % C.verts.length = 0 := by
      rw [Nat.sub_add_cancel (by have := C.len_ge_three; omega), Nat.mod_self]
    simp only [hwrap] at hC
    refine ⟨G.symm.1 _ _ hC, ?_⟩
    rw [Vφ.skew _ _ hC]
    have hstep := cyclePrefixVolt_step Vφ C (C.verts.length - 1) hsub
    simp only [hwrap] at hstep
    have hlen_eq : C.verts.length - 1 + 1 = C.verts.length := by have := C.len_ge_three; omega
    have hw : cycleNetVolt Vφ C =
        cyclePrefixVolt Vφ C (C.verts.length - 1) *
          Vφ.φ (C.verts[C.verts.length - 1]'hsub) (C.verts[0]'(by have := C.len_ge_three; omega)) := by
      conv_lhs => rw [cycleNetVolt, ← hlen_eq]
      exact hstep
    rw [hw, zero_add]
    group
  · simp only [hi0, ↓reduceIte, VoltageLift]
    have hsub1 : C.verts.length - i < C.verts.length := by omega
    have hsub2 : C.verts.length - (i + 1) < C.verts.length := by omega
    have hmod1 : (C.verts.length - i) % C.verts.length = C.verts.length - i := Nat.mod_eq_of_lt hsub1
    have hmod2 : (C.verts.length - (i + 1)) % C.verts.length = C.verts.length - (i + 1) := Nat.mod_eq_of_lt hsub2
    simp only [hmod1, hmod2]
    have hsucc : C.verts.length - (i + 1) + 1 = C.verts.length - i := by omega
    have hC := C.adj_cycle (C.verts.length - (i + 1)) hsub2
    have hmod_s : (C.verts.length - (i + 1) + 1) % C.verts.length = C.verts.length - i := by
      rw [hsucc, hmod1]
    simp only [hmod_s] at hC
    refine ⟨G.symm.1 _ _ hC, ?_⟩
    rw [Vφ.skew _ _ hC]
    have hstep := cyclePrefixVolt_step Vφ C (C.verts.length - (i + 1)) hsub2
    simp only [hsucc, hmod1] at hstep
    rw [hstep]
    group

private lemma liftForward_ne_nil {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    liftForward Vφ C g0 ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [liftForward_len, List.length_nil] at hlen
  have := C.len_ge_three
  omega

private lemma liftBackward_ne_nil {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    liftBackward Vφ C g0 ≠ [] := by
  intro h
  have hlen := congrArg List.length h
  rw [liftBackward_len, List.length_nil] at hlen
  have := C.len_ge_three
  omega

private lemma disj_to_ne {α : Type*} {l1 l2 : List α} (h : List.Disjoint l1 l2) :
    ∀ a ∈ l1, ∀ b ∈ l2, a ≠ b :=
  fun _ ha _ hb heq => h ha (heq ▸ hb)

private lemma liftForward_head {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    (liftForward Vφ C g0).head (liftForward_ne_nil Vφ C g0) =
      (C.verts[0]'(by have := C.len_ge_three; omega), g0) := by
  rw [List.head_eq_getElem]
  simp [liftForward, cyclePrefixVolt]

private lemma liftBackward_head {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    (liftBackward Vφ C g0).head (liftBackward_ne_nil Vφ C g0) =
      (C.verts[0]'(by have := C.len_ge_three; omega), g0) := by
  rw [List.head_eq_getElem]
  simp [liftBackward]

private lemma liftForward_exit {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    (VoltageLift G Vφ).Adj
      ((liftForward Vφ C g0).getLast (liftForward_ne_nil Vφ C g0))
      (C.verts[0]'(by have := C.len_ge_three; omega), g0 * cycleNetVolt Vφ C) := by
  rw [List.getLast_eq_getElem]
  simp only [liftForward, List.length_map, List.length_range, List.getElem_map, List.getElem_range, VoltageLift]
  have hsub : C.verts.length - 1 < C.verts.length := by have := C.len_ge_three; omega
  have hmod : (C.verts.length - 1) % C.verts.length = C.verts.length - 1 := Nat.mod_eq_of_lt hsub
  simp only [hmod]
  have hwrap : (C.verts.length - 1 + 1) % C.verts.length = 0 := by
    rw [Nat.sub_add_cancel (by have := C.len_ge_three; omega), Nat.mod_self]
  have hC := C.adj_cycle (C.verts.length - 1) hsub
  simp only [hwrap] at hC
  refine ⟨hC, ?_⟩
  have hstep := cyclePrefixVolt_step Vφ C (C.verts.length - 1) hsub
  simp only [hwrap] at hstep
  have hlen_eq : C.verts.length - 1 + 1 = C.verts.length := by have := C.len_ge_three; omega
  have hw : cycleNetVolt Vφ C =
      cyclePrefixVolt Vφ C (C.verts.length - 1) *
        Vφ.φ (C.verts[C.verts.length - 1]'hsub) (C.verts[0]'(by have := C.len_ge_three; omega)) := by
    conv_lhs => rw [cycleNetVolt, ← hlen_eq]
    exact hstep
  rw [mul_assoc, ← hw]

private lemma liftBackward_exit {V A : Type*} [Group A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) (C : SimpleCycle G) (g0 : A) :
    (VoltageLift G Vφ).Adj
      ((liftBackward Vφ C g0).getLast (liftBackward_ne_nil Vφ C g0))
      (C.verts[0]'(by have := C.len_ge_three; omega), g0 * (cycleNetVolt Vφ C)⁻¹) := by
  rw [List.getLast_eq_getElem]
  simp only [liftBackward, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  have hne : C.verts.length - 1 ≠ 0 := by have := C.len_ge_three; omega
  simp only [hne, ↓reduceIte, VoltageLift]
  have hsub : C.verts.length - (C.verts.length - 1) = 1 := by have := C.len_ge_three; omega
  have h1lt : 1 < C.verts.length := by have := C.len_ge_three; omega
  have hmod : 1 % C.verts.length = 1 := Nat.mod_eq_of_lt h1lt
  simp only [hsub, hmod]
  have hC := C.adj_cycle 0 (by have := C.len_ge_three; omega)
  simp only [zero_add, hmod] at hC
  refine ⟨G.symm.1 _ _ hC, ?_⟩
  rw [Vφ.skew _ _ hC]
  have hstep : cyclePrefixVolt Vφ C 1 =
      Vφ.φ (C.verts[0]'(by have := C.len_ge_three; omega)) (C.verts[1]'h1lt) := by
    have hs := cyclePrefixVolt_step Vφ C 0 (by have := C.len_ge_three; omega)
    rw [zero_add] at hs
    simp only [hmod] at hs
    change cyclePrefixVolt Vφ C 1 = 1 * Vφ.φ _ _ at hs
    simpa only [one_mul] using hs
  rw [hstep]
  group

private lemma mem_liftForward {V A : Type*} [Group A] {G : SimpleGraph V}
    {Vφ : VoltageAssignment G A} {C : SimpleCycle G} {g0 : A} {x : V × A}
    (hx : x ∈ liftForward Vφ C g0) :
    ∃ i, ∃ hi : i < C.verts.length, x = (C.verts[i]'hi, g0 * cyclePrefixVolt Vφ C i) := by
  simp only [liftForward, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨i, hi, rfl⟩
  exact ⟨i, hi, by simp [Nat.mod_eq_of_lt hi]⟩

private lemma mem_liftBackward {V A : Type*} [Group A] {G : SimpleGraph V}
    {Vφ : VoltageAssignment G A} {C : SimpleCycle G} {g0 : A} {x : V × A}
    (hx : x ∈ liftBackward Vφ C g0) :
    x = (C.verts[0]'(by have := C.len_ge_three; omega), g0) ∨
    ∃ i, ∃ hi : i < C.verts.length, 0 < i ∧
      x = (C.verts[i]'hi, g0 * (cycleNetVolt Vφ C)⁻¹ * cyclePrefixVolt Vφ C i) := by
  simp only [liftBackward, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨t, ht, rfl⟩
  by_cases ht0 : t = 0
  · left; simp [ht0]
  · right
    have hlt : C.verts.length - t < C.verts.length := by omega
    refine ⟨C.verts.length - t, hlt, by omega, ?_⟩
    simp [ht0, Nat.mod_eq_of_lt hlt]

private lemma isChain_append_link {α : Type*} {R : α → α → Prop} {l1 l2 : List α}
    (h1 : l1.IsChain R) (h2 : l2.IsChain R) (hne1 : l1 ≠ []) (hne2 : l2 ≠ [])
    (hlink : R (l1.getLast hne1) (l2.head hne2)) :
    (l1 ++ l2).IsChain R := by
  rw [List.isChain_append]
  refine ⟨h1, h2, fun x hx y hy => ?_⟩
  rw [List.getLast?_eq_some_getLast hne1] at hx
  rw [List.head?_eq_some_head hne2] at hy
  injection hx with hx; injection hy with hy
  subst hx; subst hy
  exact hlink

/-- Theorem 2 (Universal Abelian Voltage-Cover Figure-Eight Lifting — Arbitrary Graphs):
    Let `G` be ANY simple graph, `A` ANY abelian group (even or odd order, finite or infinite),
    and `Vφ` an `A`-voltage assignment on `G`. If `G` contains a figure-eight of two simple
    `2^k`-cycles (`k ≥ 2`), then `VoltageLift G Vφ` unconditionally contains a simple cycle
    of length `2^k`, `2^(k+1)`, or `2^(k+2)`! -/
theorem abelian_voltage_lift_figure_eight {V A : Type*} [CommGroup A] {G : SimpleGraph V}
    (Vφ : VoltageAssignment G A) {k : ℕ} (F : PowerFigureEight G k) :
    HasPowerCycle (VoltageLift G Vφ) := by
  let a := cycleNetVolt Vφ F.α
  let b := cycleNetVolt Vφ F.β
  have hneα : ∀ g : A, liftForward Vφ F.α g ≠ [] := fun g => liftForward_ne_nil Vφ F.α g
  have hneαb : ∀ g : A, liftBackward Vφ F.α g ≠ [] := fun g => liftBackward_ne_nil Vφ F.α g
  have hneβ : ∀ g : A, liftForward Vφ F.β g ≠ [] := fun g => liftForward_ne_nil Vφ F.β g
  have hneβb : ∀ g : A, liftBackward Vφ F.β g ≠ [] := fun g => liftBackward_ne_nil Vφ F.β g
  have disj_fα_fβ : ∀ g1 g2 : A, g1 ≠ g2 →
      List.Disjoint (liftForward Vφ F.α g1) (liftForward Vφ F.β g2) := by
    intro g1 g2 hne x hx1 hx2
    obtain ⟨i, hi, rfl⟩ := mem_liftForward hx1
    obtain ⟨j, hj, heq⟩ := mem_liftForward hx2
    have hv := congrArg Prod.fst heq
    have hg := congrArg Prod.snd heq
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · subst hi0; subst hj0; simp [cyclePrefixVolt] at hg; exact hne hg
    · subst hi0
      rw [F.base_eq] at hv
      have := List.nodup_iff_injective_getElem.mp F.β.nodup
        (a₁ := ⟨0, by have := F.β.len_ge_three; omega⟩) (a₂ := ⟨j, hj⟩) hv
      simp at this; omega
    · subst hj0
      rw [← F.base_eq] at hv
      have := List.nodup_iff_injective_getElem.mp F.α.nodup
        (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by have := F.α.len_ge_three; omega⟩) hv
      simp at this; omega
    · exact F.disj_interior i hi j hj (by omega) (by omega) hv
  have disj_fα_bβ : ∀ g1 g2 : A, g1 ≠ g2 →
      List.Disjoint (liftForward Vφ F.α g1) (liftBackward Vφ F.β g2) := by
    intro g1 g2 hne x hx1 hx2
    obtain ⟨i, hi, rfl⟩ := mem_liftForward hx1
    rcases mem_liftBackward hx2 with heq | ⟨j, hj, hjpos, heq⟩
    · have hv := congrArg Prod.fst heq
      have hg := congrArg Prod.snd heq
      by_cases hi0 : i = 0
      · subst hi0; simp [cyclePrefixVolt] at hg; exact hne hg
      · rw [← F.base_eq] at hv
        have := List.nodup_iff_injective_getElem.mp F.α.nodup
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by have := F.α.len_ge_three; omega⟩) hv
        simp at this; omega
    · have hv := congrArg Prod.fst heq
      by_cases hi0 : i = 0
      · subst hi0
        rw [F.base_eq] at hv
        have := List.nodup_iff_injective_getElem.mp F.β.nodup
          (a₁ := ⟨0, by have := F.β.len_ge_three; omega⟩) (a₂ := ⟨j, hj⟩) hv
        simp at this; omega
      · exact F.disj_interior i hi j hj (by omega) hjpos hv
  have disj_bα_fβ : ∀ g1 g2 : A, g1 ≠ g2 →
      List.Disjoint (liftBackward Vφ F.α g1) (liftForward Vφ F.β g2) := by
    intro g1 g2 hne x hx1 hx2
    obtain ⟨j, hj, rfl⟩ := mem_liftForward hx2
    rcases mem_liftBackward hx1 with heq | ⟨i, hi, hipos, heq⟩
    · have hv := congrArg Prod.fst heq
      have hg := congrArg Prod.snd heq
      by_cases hj0 : j = 0
      · subst hj0; simp [cyclePrefixVolt] at hg; exact hne hg.symm
      · rw [F.base_eq] at hv
        have := List.nodup_iff_injective_getElem.mp F.β.nodup
          (a₁ := ⟨j, hj⟩) (a₂ := ⟨0, by have := F.β.len_ge_three; omega⟩) hv
        simp at this; omega
    · have hv := congrArg Prod.fst heq
      by_cases hj0 : j = 0
      · subst hj0
        rw [← F.base_eq] at hv
        have := List.nodup_iff_injective_getElem.mp F.α.nodup
          (a₁ := ⟨0, by have := F.α.len_ge_three; omega⟩) (a₂ := ⟨i, hi⟩) hv
        simp at this; omega
      · exact F.disj_interior i hi j hj hipos (by omega) hv.symm
  have disj_bα_bβ : ∀ g1 g2 : A, g1 ≠ g2 →
      List.Disjoint (liftBackward Vφ F.α g1) (liftBackward Vφ F.β g2) := by
    intro g1 g2 hne x hx1 hx2
    rcases mem_liftBackward hx1 with rfl | ⟨i, hi, hipos, rfl⟩
    · rcases mem_liftBackward hx2 with heq | ⟨j, hj, hjpos, heq⟩
      · exact hne (congrArg Prod.snd heq)
      · have hv := congrArg Prod.fst heq
        rw [F.base_eq] at hv
        have := List.nodup_iff_injective_getElem.mp F.β.nodup
          (a₁ := ⟨0, by have := F.β.len_ge_three; omega⟩) (a₂ := ⟨j, hj⟩) hv
        simp at this; omega
    · rcases mem_liftBackward hx2 with heq | ⟨j, hj, hjpos, heq⟩
      · have hv := congrArg Prod.fst heq
        rw [← F.base_eq] at hv
        have := List.nodup_iff_injective_getElem.mp F.α.nodup
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by have := F.α.len_ge_three; omega⟩) hv
        simp at this; omega
      · exact F.disj_interior i hi j hj hipos hjpos (congrArg Prod.fst heq)
  have disj_f_b_same : ∀ (C : SimpleCycle G) (g1 g2 : A),
      g1 ≠ g2 → g1 ≠ g2 * (cycleNetVolt Vφ C)⁻¹ →
      List.Disjoint (liftForward Vφ C g1) (liftBackward Vφ C g2) := by
    intro C g1 g2 hne1 hne2 x hx1 hx2
    obtain ⟨i, hi, rfl⟩ := mem_liftForward hx1
    rcases mem_liftBackward hx2 with heq | ⟨j, hj, hjpos, heq⟩
    · have hv := congrArg Prod.fst heq
      have hg := congrArg Prod.snd heq
      have hi0 : i = 0 := by
        have := List.nodup_iff_injective_getElem.mp C.nodup
          (a₁ := ⟨i, hi⟩) (a₂ := ⟨0, by have := C.len_ge_three; omega⟩) hv
        simpa using this
      subst hi0; simp [cyclePrefixVolt] at hg; exact hne1 hg
    · have hv := congrArg Prod.fst heq
      have hg := congrArg Prod.snd heq
      have hij : i = j := by
        have := List.nodup_iff_injective_getElem.mp C.nodup (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hv
        simpa using this
      subst hij
      exact hne2 (mul_right_cancel hg)
  by_cases ha1 : a = 1
  · exact two_group_voltage_lift_pow2_cycle Vφ F.α F.hk F.len_α (r := 0)
      (by simpa using ha1) (fun j h1 h2 => by simp at h2; omega)
  · by_cases hb1 : b = 1
    · exact two_group_voltage_lift_pow2_cycle Vφ F.β F.hk F.len_β (r := 0)
        (by simpa using hb1) (fun j h1 h2 => by simp at h2; omega)
    · by_cases hab : a = b
      · let A1 := liftForward Vφ F.α 1
        let B1 := liftBackward Vφ F.β a
        let L := A1 ++ B1
        let hC : SimpleCycle (VoltageLift G Vφ) := SimpleCycle.ofList L
          (by simp [L, A1, B1, liftForward_len, liftBackward_len]; have := F.α.len_ge_three; omega)
          (List.nodup_append.mpr ⟨liftForward_nodup Vφ F.α 1, liftBackward_nodup Vφ F.β a,
            disj_to_ne (disj_fα_bβ 1 a (fun h => ha1 h.symm))⟩)
          (isChain_append_link (liftForward_chain Vφ F.α 1) (liftBackward_chain Vφ F.β a)
            (hneα 1) (hneβb a) (by
              rw [liftBackward_head, ← F.base_eq]
              simpa [A1, a] using liftForward_exit Vφ F.α 1))
          (by intro h; exact hneα 1 (List.append_eq_nil_iff.mp h).1)
          (by
            rw [List.getLast_append_of_ne_nil _ (hneβb a), List.head_append_of_ne_nil (hneα 1)]
            rw [liftForward_head, F.base_eq]
            have h1 : a * b⁻¹ = 1 := by rw [hab, mul_inv_cancel]
            simpa [B1, b, h1] using liftBackward_exit Vφ F.β a)
        refine ⟨hC, k + 1, by have := F.hk; omega, ?_⟩
        show (A1 ++ B1).length = 2 ^ (k + 1)
        simp [A1, B1, liftForward_len, liftBackward_len, F.len_α, F.len_β, pow_succ, mul_two]
      · by_cases hab_inv : a = b⁻¹
        · let A1 := liftForward Vφ F.α 1
          let B1 := liftForward Vφ F.β a
          let L := A1 ++ B1
          let hC : SimpleCycle (VoltageLift G Vφ) := SimpleCycle.ofList L
            (by simp [L, A1, B1, liftForward_len]; have := F.α.len_ge_three; omega)
            (List.nodup_append.mpr ⟨liftForward_nodup Vφ F.α 1, liftForward_nodup Vφ F.β a,
              disj_to_ne (disj_fα_fβ 1 a (fun h => ha1 h.symm))⟩)
            (isChain_append_link (liftForward_chain Vφ F.α 1) (liftForward_chain Vφ F.β a)
              (hneα 1) (hneβ a) (by
                rw [liftForward_head, ← F.base_eq]
                simpa [A1, a] using liftForward_exit Vφ F.α 1))
            (by intro h; exact hneα 1 (List.append_eq_nil_iff.mp h).1)
            (by
              rw [List.getLast_append_of_ne_nil _ (hneβ a), List.head_append_of_ne_nil (hneα 1)]
              rw [liftForward_head, F.base_eq]
              have h1 : a * b = 1 := by rw [hab_inv, inv_mul_cancel]
              simpa [B1, b, h1] using liftForward_exit Vφ F.β a)
          refine ⟨hC, k + 1, by have := F.hk; omega, ?_⟩
          show (A1 ++ B1).length = 2 ^ (k + 1)
          simp [A1, B1, liftForward_len, F.len_α, F.len_β, pow_succ, mul_two]
        · have hab1 : a * b ≠ 1 := fun h => hab_inv (eq_inv_of_mul_eq_one_left h)
          have ha_ne_ab : a ≠ a * b := fun h => hb1 (mul_left_cancel (a := a) (by rw [mul_one]; exact h.symm))
          have hb_ne_ab : b ≠ a * b := fun h => ha1 (mul_right_cancel (b := b) (by rw [one_mul]; exact h.symm))
          let P1 := liftForward Vφ F.α 1
          let P2 := liftForward Vφ F.β a
          let P3 := liftBackward Vφ F.α (a * b)
          let P4 := liftBackward Vφ F.β b
          have h12 : List.Disjoint P1 P2 := disj_fα_fβ 1 a (fun h => ha1 h.symm)
          have h13 : List.Disjoint P1 P3 := disj_f_b_same F.α 1 (a * b)
            (fun h => hab1 h.symm) (by
              intro h
              have h1b : 1 = b := by simpa [a, mul_comm, mul_assoc] using h
              exact hb1 h1b.symm)
          have h14 : List.Disjoint P1 P4 := disj_fα_bβ 1 b (fun h => hb1 h.symm)
          have h23 : List.Disjoint P2 P3 := fun x hx2 hx3 => disj_bα_fβ (a * b) a ha_ne_ab.symm hx3 hx2
          have h24 : List.Disjoint P2 P4 := disj_f_b_same F.β a b hab
            (by intro h; simp only [b, mul_inv_cancel] at h; exact ha1 h)
          have h34 : List.Disjoint P3 P4 := disj_bα_bβ (a * b) b hb_ne_ab.symm
          let L12 := P1 ++ P2
          let L34 := P3 ++ P4
          have hne12 : L12 ≠ [] := fun h => hneα 1 (List.append_eq_nil_iff.mp h).1
          have hne34 : L34 ≠ [] := fun h => hneαb (a * b) (List.append_eq_nil_iff.mp h).1
          have hch12 : L12.IsChain (VoltageLift G Vφ).Adj :=
            isChain_append_link (liftForward_chain Vφ F.α 1) (liftForward_chain Vφ F.β a)
              (hneα 1) (hneβ a) (by rw [liftForward_head, ← F.base_eq]; simpa [P1, a] using liftForward_exit Vφ F.α 1)
          have hch34 : L34.IsChain (VoltageLift G Vφ).Adj :=
            isChain_append_link (liftBackward_chain Vφ F.α (a * b)) (liftBackward_chain Vφ F.β b)
              (hneαb (a * b)) (hneβb b) (by
                rw [liftBackward_head, ← F.base_eq]
                have hba : a * b * a⁻¹ = b := by rw [mul_comm a b, mul_inv_cancel_right]
                simpa [P3, a, hba] using liftBackward_exit Vφ F.α (a * b))
          let hC : SimpleCycle (VoltageLift G Vφ) := SimpleCycle.ofList (L12 ++ L34)
            (by simp [L12, L34, P1, P2, P3, P4, liftForward_len, liftBackward_len]; have := F.α.len_ge_three; omega)
            (List.nodup_append.mpr ⟨
              List.nodup_append.mpr ⟨liftForward_nodup Vφ F.α 1, liftForward_nodup Vφ F.β a, disj_to_ne h12⟩,
              List.nodup_append.mpr ⟨liftBackward_nodup Vφ F.α (a * b), liftBackward_nodup Vφ F.β b, disj_to_ne h34⟩,
              fun x hx12 y hy34 heq => by
                subst heq
                simp only [L12, L34, List.mem_append] at hx12 hy34
                rcases hx12 with hx1 | hx2 <;> rcases hy34 with hx3 | hx4
                · exact h13 hx1 hx3
                · exact h14 hx1 hx4
                · exact h23 hx2 hx3
                · exact h24 hx2 hx4⟩)
            (isChain_append_link hch12 hch34 hne12 hne34 (by
              rw [List.getLast_append_of_ne_nil _ (hneβ a), List.head_append_of_ne_nil (hneαb (a * b))]
              rw [liftBackward_head, F.base_eq]
              simpa [P2, b] using liftForward_exit Vφ F.β a))
            (by intro h; exact hne12 (List.append_eq_nil_iff.mp h).1)
            (by
              rw [List.getLast_append_of_ne_nil _ hne34, List.getLast_append_of_ne_nil _ (hneβb b)]
              rw [List.head_append_of_ne_nil hne12, List.head_append_of_ne_nil (hneα 1)]
              rw [liftForward_head, F.base_eq]
              have hbb : b * b⁻¹ = 1 := mul_inv_cancel b
              simpa [P4, b, hbb] using liftBackward_exit Vφ F.β b)
          refine ⟨hC, k + 2, by have := F.hk; omega, ?_⟩
          show (L12 ++ L34).length = 2 ^ (k + 2)
          simp only [L12, L34, P1, P2, P3, P4, List.length_append, liftForward_len, liftBackward_len,
            F.len_α, F.len_β]
          ring

/-! ### Part II: Unconditional Generalized Petersen Graph Closure -/

/-- Generalized Petersen graph `GP(n, k)` on `Fin n ⊕ Fin n` (left = outer rim, right = inner star). -/
def GeneralizedPetersen (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k < n) :
    SimpleGraph (Fin n ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl j => (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val
    | Sum.inr i, Sum.inr j => (i.val + k) % n = j.val ∨ (j.val + k) % n = i.val
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr i, Sum.inl j => i = j
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨by
    rintro (i | i) h
    · rcases h with h | h <;> {
        by_cases h1 : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1] at h; omega
        · have : i.val + 1 = n := by omega
          rw [this, Nat.mod_self] at h; omega }
    · rcases h with h | h <;> {
        by_cases h1 : i.val + k < n
        · rw [Nat.mod_eq_of_lt h1] at h; omega
        · have hm : (i.val + k) % n = i.val + k - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hm] at h; omega }⟩

/-- Theorem 3 (Unconditional Generalized Petersen Closure):
    Every Generalized Petersen graph `GP(n, k)` (`n ≥ 5`, `1 ≤ k`, `2k < n`) unconditionally
    contains a simple `C_4` (when `k = 1`) or `C_8` (when `k ≥ 2`)! -/
theorem generalized_petersen_has_c4_or_c8 {n k : ℕ} (hn : 5 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k < n) :
    HasPowerCycle (GeneralizedPetersen n k (by omega) hk hkn) := by
  let G := GeneralizedPetersen n k (by omega) hk hkn
  by_cases hk1 : k = 1
  · let u0 : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
    let u1 : Fin n ⊕ Fin n := Sum.inl ⟨1, by omega⟩
    let v1 : Fin n ⊕ Fin n := Sum.inr ⟨1, by omega⟩
    let v0 : Fin n ⊕ Fin n := Sum.inr ⟨0, by omega⟩
    let L : List (Fin n ⊕ Fin n) := [u0, u1, v1, v0]
    let hC : SimpleCycle G := SimpleCycle.ofList L (by simp [L])
      (by simp [L, u0, u1, v1, v0])
      (by
        simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
        refine ⟨?_, ?_, ?_⟩
        · left; simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
        · rfl
        · right; simp [hk1, Nat.mod_eq_of_lt (show 1 < n by omega)])
      (by simp [L])
      (by rfl)
    exact ⟨hC, 2, le_rfl, rfl⟩
  · have hk2 : 2 ≤ k := by omega
    let u0 : Fin n ⊕ Fin n := Sum.inl ⟨0, by omega⟩
    let u1 : Fin n ⊕ Fin n := Sum.inl ⟨1, by omega⟩
    let v1 : Fin n ⊕ Fin n := Sum.inr ⟨1, by omega⟩
    let v1k : Fin n ⊕ Fin n := Sum.inr ⟨1 + k, by omega⟩
    let u1k : Fin n ⊕ Fin n := Sum.inl ⟨1 + k, by omega⟩
    let uk : Fin n ⊕ Fin n := Sum.inl ⟨k, by omega⟩
    let vk : Fin n ⊕ Fin n := Sum.inr ⟨k, by omega⟩
    let v0 : Fin n ⊕ Fin n := Sum.inr ⟨0, by omega⟩
    let L : List (Fin n ⊕ Fin n) := [u0, u1, v1, v1k, u1k, uk, vk, v0]
    have hnd : L.Nodup := by
      simp only [L, u0, u1, v1, v1k, u1k, uk, vk, v0, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_or, Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq,
        reduceCtorEq, not_false_eq_true, List.nodup_nil, and_true, true_and]
      repeat (first | constructor | omega)
    have hch : L.IsChain G.Adj := by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · left; simp [Nat.mod_eq_of_lt (show 1 < n by omega)]
      · rfl
      · left; simp [Nat.mod_eq_of_lt (show 1 + k < n by omega)]
      · rfl
      · right; simp [Nat.mod_eq_of_lt (show k + 1 < n by omega)]; omega
      · rfl
      · right; simp [Nat.mod_eq_of_lt (show k < n by omega)]
    let hC : SimpleCycle G := SimpleCycle.ofList L (by simp [L]) hnd hch (by simp [L]) (by rfl)
    exact ⟨hC, 3, by omega, rfl⟩

/-- Corollary 4: Every 2-group voltage cover of ANY Generalized Petersen graph `GP(n, k)`
    unconditionally satisfies Erdős–Gyárfás! -/
theorem generalized_petersen_two_group_cover_closed {P : Type*} [Group P]
    {n k : ℕ} (hn : 5 ≤ n) (hk : 1 ≤ k) (hkn : 2 * k < n)
    (Vφ : VoltageAssignment (GeneralizedPetersen n k (by omega) hk hkn) P)
    (h2grp : ∀ g : P, ∃ r : ℕ, g ^ (2 ^ r) = 1 ∧ ∀ j, 0 < j → j < 2 ^ r → g ^ j ≠ 1) :
    HasPowerCycle (VoltageLift (GeneralizedPetersen n k (by omega) hk hkn) Vφ) := by
  obtain ⟨C, m, hm, hlen⟩ := generalized_petersen_has_c4_or_c8 hn hk hkn
  obtain ⟨r, hpow, hmin⟩ := h2grp (cycleNetVolt Vφ C)
  exact two_group_voltage_lift_pow2_cycle Vφ C hm hlen hpow hmin

/-! ### Part III: Unconditional Metabelian & Even-Order Cubic Cayley Graph Closures -/

/-- A symmetric, identity-free generating set `S` in a group `G`. -/
structure SymGenSet (G : Type*) [Group G] where
  S : Set G
  one_not_mem : (1 : G) ∉ S
  inv_mem : ∀ {s : G}, s ∈ S → s⁻¹ ∈ S

/-- Undirected Cayley graph `Cay(G, S)` as a `SimpleGraph G`. -/
def CayleyGraph {G : Type*} [Group G] (SG : SymGenSet G) : SimpleGraph G where
  Adj x y := x⁻¹ * y ∈ SG.S
  symm := ⟨by
    intro x y h
    have hinv := SG.inv_mem h
    simpa [mul_inv_rev] using hinv⟩
  loopless := ⟨by
    intro x h
    rw [inv_mul_cancel] at h
    exact SG.one_not_mem h⟩

/-- Theorem 5 (Abelian Cayley Graph `C_4` Closure):
    Every Cayley graph of an abelian group with two generators `s, t ∈ S` satisfying
    `t ≠ s` and `t ≠ s⁻¹` unconditionally contains a simple 4-cycle. -/
theorem abelian_cayley_has_c4 {G : Type*} [CommGroup G] (SG : SymGenSet G)
    {s t : G} (hs : s ∈ SG.S) (ht : t ∈ SG.S) (hne : t ≠ s) (hne_inv : t ≠ s⁻¹) :
    HasPowerCycle (CayleyGraph SG) := by
  have hs1 : s ≠ 1 := fun h => SG.one_not_mem (h ▸ hs)
  have ht1 : t ≠ 1 := fun h => SG.one_not_mem (h ▸ ht)
  have hst1 : s * t ≠ 1 := fun h => hne_inv (eq_inv_of_mul_eq_one_right h)
  have hst_s : s * t ≠ s := fun h => ht1 (mul_left_cancel (a := s) (by simpa using h))
  have hst_t : s * t ≠ t := fun h => hs1 (mul_right_cancel (b := t) (by simpa using h))
  let L : List G := [1, s, s * t, t]
  let hC : SimpleCycle (CayleyGraph SG) := SimpleCycle.ofList L (by simp [L])
    (by simp [L, hs1.symm, hst1.symm, ht1.symm, hst_s.symm, hne.symm, hst_t])
    (by
      simp only [L, List.isChain_cons_cons, List.isChain_singleton, and_true, CayleyGraph]
      refine ⟨by simpa using hs, by simpa using ht, ?_⟩
      rw [mul_comm s t, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact SG.inv_mem hs)
    (by simp [L])
    (by simp [L, CayleyGraph]; exact SG.inv_mem ht)
  exact ⟨hC, 2, le_rfl, rfl⟩

private lemma take_succ_prod {G : Type*} [Group G] (W : List G) (i : ℕ) (hi : i < W.length) :
    (W.take (i + 1)).prod = (W.take i).prod * W[i]'hi := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.prod_append,
    List.prod_singleton]

/-- Theorem 6 (General Girth-Half Simple-Cycle Lemma for Cayley Graphs):
    In ANY Cayley graph `Cay(G, S)` of girth `≥ L / 2 + 1`, EVERY non-backtracking closed word
    `W` of length `L ≥ 3` (`W.prod = 1`, all letters in `S`, no adjacent inverses including wrap)
    traces a `SimpleCycle (CayleyGraph SG)` of exact length `L`! -/
theorem cayley_nonbacktracking_closed_walk_simple_of_girth {G : Type*} [Group G]
    (SG : SymGenSet G) (W : List G) (hL3 : 3 ≤ W.length)
    (hmem : ∀ i (hi : i < W.length), W[i]'hi ∈ SG.S)
    (hprod : W.prod = 1)
    (hnb : ∀ i (hi : i < W.length),
      W[i]'hi * W[(i + 1) % W.length]'(Nat.mod_lt _ (by omega)) ≠ 1)
    (hgirth : GirthAtLeast (CayleyGraph SG) (W.length / 2 + 1)) :
    ∃ C : SimpleCycle (CayleyGraph SG), C.verts.length = W.length := by
  classical
  let L := W.length
  have hLpos : 0 < L := by omega
  let P : ℕ → G := fun i => (W.take (i % L)).prod
  have hP_step : ∀ i : ℕ, (P i)⁻¹ * P (i + 1) = W[i % L]'(Nat.mod_lt i hLpos) := by
    intro i
    let r := i % L
    have hr : r < L := Nat.mod_lt i hLpos
    by_cases hlast : r + 1 < L
    · have hmod : (i + 1) % L = r + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega)]
        exact Nat.mod_eq_of_lt hlast
      simp only [P, hmod]
      rw [take_succ_prod W r hr, inv_mul_cancel_left]
    · have hr_eq : r = L - 1 := by omega
      have hmod : (i + 1) % L = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega)]
        change (r + 1) % L = 0
        rw [hr_eq, Nat.sub_add_cancel hLpos, Nat.mod_self]
      have htake_full : (W.take (r + 1)).prod = 1 := by
        have : r + 1 = L := by omega
        rw [this, List.take_length, hprod]
      have h1 : (W.take r).prod * W[r]'hr = 1 := by rw [← take_succ_prod W r hr, htake_full]
      simp only [P, hmod, List.take_zero, List.prod_nil, mul_one]
      exact inv_eq_of_mul_eq_one_right h1
  have hP_adj : ∀ i : ℕ, (CayleyGraph SG).Adj (P i) (P (i + 1)) := by
    intro i
    show (P i)⁻¹ * P (i + 1) ∈ SG.S
    rw [hP_step i]
    exact hmem (i % L) (Nat.mod_lt i hLpos)
  let verts : List G := (List.range L).map P
  have hverts_len : verts.length = L := by simp [verts]
  have hnd : verts.Nodup := by
    by_contra hnotnd
    have hex_pair : ∃ i < L, ∃ j < L, i < j ∧ P i = P j := by
      by_contra hno
      apply hnotnd
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      simp only [Fin.mk.injEq]
      have hiL : i < L := by simpa [verts] using hi
      have hjL : j < L := by simpa [verts] using hj
      simp only [verts, List.getElem_map, List.getElem_range] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hno ⟨i, hiL, j, hjL, hlt, heq⟩
      · exact hno ⟨j, hjL, i, hiL, hgt, heq.symm⟩
    have hex_d : ∃ d : ℕ, 1 ≤ d ∧ d ≤ L / 2 ∧ ∃ i < L, P i = P (i + d) := by
      obtain ⟨i, hi, j, hj, hij, heq⟩ := hex_pair
      by_cases hhalf : j - i ≤ L / 2
      · refine ⟨j - i, by omega, hhalf, i, hi, ?_⟩
        have : i + (j - i) = j := by omega
        rw [this]; exact heq
      · refine ⟨L - (j - i), by omega, by omega, j, hj, ?_⟩
        have hmod : (j + (L - (j - i))) % L = i % L := by
          have : j + (L - (j - i)) = i + L := by omega
          rw [this, Nat.add_mod_right]
        simp only [P, hmod]
        exact heq.symm
    let d := Nat.find hex_d
    have hd_spec : 1 ≤ d ∧ d ≤ L / 2 ∧ ∃ i < L, P i = P (i + d) := Nat.find_spec hex_d
    obtain ⟨hd1, hd_le, i0, hi0, hPi0⟩ := hd_spec
    have hd_ne1 : d ≠ 1 := by
      intro hd1'
      rw [hd1'] at hPi0
      have hstep := hP_step i0
      rw [← hPi0, inv_mul_cancel] at hstep
      exact SG.one_not_mem (hstep ▸ hmem (i0 % L) (Nat.mod_lt i0 hLpos))
    have hd_ne2 : d ≠ 2 := by
      intro hd2'
      rw [hd2'] at hPi0
      have h1 := hP_step i0
      have h2 := hP_step (i0 + 1)
      have hmul : W[i0 % L]'(Nat.mod_lt i0 hLpos) *
          W[(i0 + 1) % L]'(Nat.mod_lt (i0 + 1) hLpos) = 1 := by
        rw [← h1, ← h2]
        have : (P i0)⁻¹ * P (i0 + 1) * ((P (i0 + 1))⁻¹ * P (i0 + 1 + 1)) = (P i0)⁻¹ * P (i0 + 2) := by group
        rw [this, ← hPi0, inv_mul_cancel]
      have hmod2 : (i0 % L + 1) % L = (i0 + 1) % L := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hnb0 := hnb (i0 % L) (Nat.mod_lt i0 hLpos)
      have hW_eq : W[(i0 % L + 1) % L]'(Nat.mod_lt _ hLpos) = W[(i0 + 1) % L]'(Nat.mod_lt _ hLpos) := by
        simp only [hmod2]
      rw [hW_eq] at hnb0
      exact hnb0 hmul
    have hd3 : 3 ≤ d := by omega
    let Q : List G := (List.range d).map (fun t => P (i0 + t))
    have hQ_nd : Q.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro ⟨a, ha⟩ ⟨b, hb⟩ heq
      simp only [Fin.mk.injEq]
      have ha' : a < d := by simpa [Q] using ha
      have hb' : b < d := by simpa [Q] using hb
      simp only [Q, List.getElem_map, List.getElem_range] at heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmin := Nat.find_min hex_d (m := b - a) (by omega)
        apply hmin
        refine ⟨by omega, by omega, (i0 + a) % L, Nat.mod_lt _ hLpos, ?_⟩
        have hm1 : ((i0 + a) % L) % L = (i0 + a) % L := Nat.mod_mod _ _
        have hm2 : ((i0 + a) % L + (b - a)) % L = (i0 + b) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        simp only [P, hm1, hm2]; exact heq
      · have hmin := Nat.find_min hex_d (m := a - b) (by omega)
        apply hmin
        refine ⟨by omega, by omega, (i0 + b) % L, Nat.mod_lt _ hLpos, ?_⟩
        have hm1 : ((i0 + b) % L) % L = (i0 + b) % L := Nat.mod_mod _ _
        have hm2 : ((i0 + b) % L + (a - b)) % L = (i0 + a) % L := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        simp only [P, hm1, hm2]; exact heq.symm
    have hQ_adj : ∀ t (ht : t < Q.length),
        (CayleyGraph SG).Adj (Q[t]'ht) (Q[(t + 1) % Q.length]'(Nat.mod_lt _ (by simp [Q]; omega))) := by
      intro t ht
      have ht' : t < d := by simpa [Q] using ht
      simp only [Q, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      by_cases hlast : t + 1 < d
      · rw [Nat.mod_eq_of_lt hlast]
        have := hP_adj (i0 + t)
        simpa [Nat.add_assoc] using this
      · have ht_eq : t + 1 = d := by omega
        rw [ht_eq, Nat.mod_self, add_zero, hPi0, ← ht_eq]
        have := hP_adj (i0 + t)
        simpa [Nat.add_assoc] using this
    let CQ : SimpleCycle (CayleyGraph SG) := {
      verts := Q
      len_ge_three := by simp [Q]; exact hd3
      nodup := hQ_nd
      adj_cycle := hQ_adj
    }
    have hcontra := hgirth CQ
    simp only [CQ, Q, List.length_map, List.length_range] at hcontra
    omega
  let C : SimpleCycle (CayleyGraph SG) := {
    verts := verts
    len_ge_three := by rw [hverts_len]; exact hL3
    nodup := hnd
    adj_cycle := by
      intro i hi
      simp only [verts, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      have hmod : ((i + 1) % L) % L = (i + 1) % L := Nat.mod_mod _ _
      have hPeq : P ((i + 1) % L) = P (i + 1) := by simp only [P, hmod]
      rw [hPeq]
      exact hP_adj i
  }
  exact ⟨C, hverts_len⟩

/-- Derived subgroup `[G, G]` generated by all commutators `x * y * x⁻¹ * y⁻¹`. -/
def derivedSubgroup (G : Type*) [Group G] : Subgroup G :=
  Subgroup.closure { g : G | ∃ x y : G, g = x * y * x⁻¹ * y⁻¹ }

private lemma comm_mem_derived {G : Type*} [Group G] (x y : G) :
    x * y * x⁻¹ * y⁻¹ ∈ derivedSubgroup G :=
  Subgroup.subset_closure ⟨x, y, rfl⟩

/-- A group `G` is metabelian if its derived subgroup `[G, G]` is abelian. -/
def IsMetabelian (G : Type*) [Group G] : Prop :=
  ∀ x y : G, x ∈ derivedSubgroup G → y ∈ derivedSubgroup G → x * y = y * x

/-- Theorem 7 (Universal Length-16 Identity in ALL 3-Involution Metabelian Groups):
    In EVERY metabelian group `G` with 3 involutions `a, b, c` (`a^2 = b^2 = c^2 = 1`),
    the explicit length-16 word `W16 = [a,b,a,b, c,a,b,c, b,a,b,a, c,b,a,c] = [(ab)^2, cabc]`
    satisfies `W16.prod = 1`! -/
theorem metabelian_three_involution_W16_prod_eq_one {G : Type*} [Group G]
    (hM : IsMetabelian G) {a b c : G}
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) :
    ([a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c] : List G).prod = 1 := by
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hg : a * b * a * b ∈ derivedSubgroup G := by
    have h := comm_mem_derived a b
    rwa [hainv, hbinv] at h
  have hh : c * a * b * c * b * a ∈ derivedSubgroup G := by
    have h := comm_mem_derived c (a * b)
    rw [hcinv, mul_inv_rev, hainv, hbinv] at h
    simpa [mul_assoc] using h
  have hcomm : (a * b * a * b) * (c * a * b * c * b * a) =
               (c * a * b * c * b * a) * (a * b * a * b) := hM _ _ hg hh
  have hbaab : b * a * (a * b) = 1 := by
    calc b * a * (a * b) = b * (a * a) * b := by group
      _ = b * 1 * b := by rw [ha]
      _ = 1 := by simpa using hb
  have hcomm2 : (a * b * a * b) * (c * a * b * c) =
                (c * a * b * c) * (a * b * a * b) := by
    have h1 := congrArg (· * (a * b)) hcomm
    have hcomm_ab : (a * b * a * b) * (a * b) = (a * b) * (a * b * a * b) := by group
    have hLHS : (a * b * a * b) * (c * a * b * c * b * a) * (a * b) =
                (a * b * a * b) * (c * a * b * c) := by
      calc (a * b * a * b) * (c * a * b * c * b * a) * (a * b)
          = (a * b * a * b) * (c * a * b * c) * (b * a * (a * b)) := by group
        _ = (a * b * a * b) * (c * a * b * c) := by rw [hbaab, mul_one]
    have hRHS : (c * a * b * c * b * a) * (a * b * a * b) * (a * b) =
                (c * a * b * c) * (a * b * a * b) := by
      calc (c * a * b * c * b * a) * (a * b * a * b) * (a * b)
          = (c * a * b * c * b * a) * ((a * b) * (a * b * a * b)) := by rw [mul_assoc, hcomm_ab]
        _ = (c * a * b * c) * (b * a * (a * b)) * (a * b * a * b) := by group
        _ = (c * a * b * c) * (a * b * a * b) := by rw [hbaab, mul_one]
    rw [hLHS, hRHS] at h1
    exact h1
  have hab_inv : (a * b * a * b) * (b * a * b * a) = 1 := by
    calc (a * b * a * b) * (b * a * b * a)
        = a * b * a * (b * b) * a * b * a := by group
      _ = a * b * (a * a) * b * a := by rw [hb, mul_one]; group
      _ = a * (b * b) * a := by rw [ha, mul_one]; group
      _ = 1 := by rw [hb, mul_one]; exact ha
  have hcabc_inv : (c * a * b * c) * (c * b * a * c) = 1 := by
    calc (c * a * b * c) * (c * b * a * c)
        = c * a * b * (c * c) * b * a * c := by group
      _ = c * a * (b * b) * a * c := by rw [hc, mul_one]; group
      _ = c * (a * a) * c := by rw [hb, mul_one]; group
      _ = 1 := by rw [ha, mul_one]; exact hc
  show a * (b * (a * (b * (c * (a * (b * (c * (b * (a * (b * (a * (c * (b * (a * (c * 1))))))))))))))) = 1
  calc a * (b * (a * (b * (c * (a * (b * (c * (b * (a * (b * (a * (c * (b * (a * (c * 1)))))))))))))))
      = ((a * b * a * b) * (c * a * b * c)) * (b * a * b * a) * (c * b * a * c) := by group
    _ = ((c * a * b * c) * (a * b * a * b)) * (b * a * b * a) * (c * b * a * c) := by rw [hcomm2]
    _ = (c * a * b * c) * ((a * b * a * b) * (b * a * b * a)) * (c * b * a * c) := by group
    _ = (c * a * b * c) * (c * b * a * c) := by rw [hab_inv, mul_one]
    _ = 1 := hcabc_inv

/-- Theorem 8 (Unconditional High-Girth Closure for ALL 3-Involution Metabelian Cubic Cayley Graphs):
    For EVERY metabelian group `G` and 3 distinct involutions `a, b, c ∈ S`, if `Cay(G, S)` has
    girth `≥ 9` (covering the entire high-girth frontier `g ∈ {9, 10, 11, 12, 13, 14}`!),
    then `Cay(G, S)` unconditionally contains a simple 16-cycle! -/
theorem metabelian_three_involution_girth9_has_c16 {G : Type*} [Group G]
    (hM : IsMetabelian G) (SG : SymGenSet G) {a b c : G}
    (haS : a ∈ SG.S) (hbS : b ∈ SG.S) (hcS : c ∈ SG.S)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hgirth : GirthAtLeast (CayleyGraph SG) 9) :
    HasPowerCycle (CayleyGraph SG) := by
  have hmul_ne : ∀ x y : G, x * x = 1 → x ≠ y → x * y ≠ 1 := by
    intro x y hx hxy h1
    have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
    have : y = x := by
      have := eq_inv_of_mul_eq_one_right h1
      rwa [hxinv] at this
    exact hxy this.symm
  let W : List G := [a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c]
  have hmem : ∀ i (hi : i < W.length), W[i]'hi ∈ SG.S := by
    intro i hi
    have hi16 : i < 16 := hi
    interval_cases i <;> assumption
  have hnb : ∀ i (hi : i < W.length),
      W[i]'hi * W[(i + 1) % W.length]'(Nat.mod_lt _ (by simp [W])) ≠ 1 := by
    intro i hi
    have hi16 : i < 16 := hi
    interval_cases i <;> simp only [W, List.length_cons, List.length_nil] <;>
      first
      | exact hmul_ne a b ha hab
      | exact hmul_ne b a hb hab.symm
      | exact hmul_ne a c ha hac
      | exact hmul_ne c a hc hac.symm
      | exact hmul_ne b c hb hbc
      | exact hmul_ne c b hc hbc.symm
  obtain ⟨C, hClen⟩ := cayley_nonbacktracking_closed_walk_simple_of_girth SG W
    (by simp [W]) hmem (metabelian_three_involution_W16_prod_eq_one hM ha hb hc) hnb
    (by simpa [W] using hgirth)
  exact ⟨C, 4, by omega, by simpa [W] using hClen⟩

/-- Theorem 9 (Exact `C_2^3`-Coset Collision Collapse for `W16` at ALL Girths):
    Suppose `a, b, c` are 3 involutions in ANY group `G` that are `𝔽_2`-independent modulo `[G, G]`
    (witnessed by three sign characters `πa, πb, πc : G →* ℤˣ`). Then EVERY possible prefix
    collision `p_i = p_j` (`0 ≤ i < j < 16`) of `W16` forces EITHER `(a*b)^2 = 1` (giving `C_4`),
    OR `c*(a*b)*c = a*b`, OR `c*(a*b)*c = b*a`! -/
theorem three_involution_W16_c2cubed_collision_collapse {G : Type*} [Group G]
    {a b c : G} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (πa πb πc : G →* ℤˣ)
    (haa : πa a = -1) (hab : πa b = 1) (hac : πa c = 1)
    (hba : πb a = 1) (hbb : πb b = -1) (hbc : πb c = 1)
    (hca : πc a = 1) (hcb : πc b = 1) (hcc : πc c = -1)
    {i j : ℕ} (hij : i < j) (hj : j < 16)
    (hcoll : (([a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c] : List G).take i).prod =
             (([a, b, a, b, c, a, b, c, b, a, b, a, c, b, a, c] : List G).take j).prod) :
    (a * b * a * b = 1) ∨ (c * (a * b) * c = a * b) ∨ (c * (a * b) * c = b * a) := by
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbinv : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have hcinv : c⁻¹ = c := inv_eq_of_mul_eq_one_right hc
  have hne_sign : (-1 : ℤˣ) ≠ 1 := by decide
  have hbaba : b * a * b * a = 1 → a * b * a * b = 1 := by
    intro h
    have hinv := congrArg Inv.inv h
    simp only [mul_inv_rev, hainv, hbinv, inv_one, mul_assoc] at hinv
    simpa [mul_assoc] using hinv
  have hi16 : i < 16 := by omega
  have hπa_eq := congrArg πa hcoll
  have hπb_eq := congrArg πb hcoll
  have hπc_eq := congrArg πc hcoll
  interval_cases i <;> interval_cases j <;>
    simp only [List.take, List.prod_cons, List.prod_nil, mul_one,
      map_mul, map_one, haa, hab, hac, hba, hbb, hbc, hca, hcb, hcc] at hcoll hπa_eq hπb_eq hπc_eq
  all_goals
    try exact absurd hπa_eq hne_sign
    try exact absurd hπa_eq.symm hne_sign
    try exact absurd hπb_eq hne_sign
    try exact absurd hπb_eq.symm hne_sign
    try exact absurd hπc_eq hne_sign
    try exact absurd hπc_eq.symm hne_sign
  · left; simpa [mul_assoc] using hcoll.symm
  · right; right
    have hstep : a * b * a * b * (c * (a * b) * c) * (b * a) = 1 := by
      simpa [mul_assoc] using hcoll.symm
    calc c * (a * b) * c
        = (b * a * b * a) * (a * b * a * b * (c * (a * b) * c) * (b * a)) * (a * b) := by
          have : b * (a * (b * (a * (a * (b * (a * b)))))) = 1 := by
            calc b * (a * (b * (a * (a * (b * (a * b))))))
                = b * (a * (b * ((a * a) * (b * (a * b))))) := by group
              _ = b * (a * ((b * b) * (a * b))) := by rw [ha, one_mul]; group
              _ = b * ((a * a) * b) := by rw [hb, one_mul]; group
              _ = 1 := by rw [ha, one_mul]; exact hb
          have : b * (a * (a * b)) = 1 := by
            calc b * (a * (a * b)) = b * ((a * a) * b) := by group
              _ = 1 := by rw [ha, one_mul]; exact hb
          calc c * (a * b) * c
              = 1 * (c * (a * b) * c) * 1 := by simp
            _ = (b * (a * (b * (a * (a * (b * (a * b))))))) * (c * (a * b) * c) * (b * (a * (a * b))) := by
                rw [‹b * (a * (b * (a * (a * (b * (a * b)))))) = 1›, ‹b * (a * (a * b)) = 1›]
            _ = _ := by group
      _ = (b * a * b * a) * 1 * (a * b) := by rw [hstep]
      _ = b * a := by
          calc (b * a * b * a) * 1 * (a * b)
              = b * a * b * (a * a) * b := by group
            _ = b * a * (b * b) := by rw [ha, mul_one]; group
            _ = b * a := by rw [hb, mul_one]
  · right; right
    have hstep : b * a * b * (c * (a * b) * c) * b = 1 := by
      have := mul_left_cancel (a := a) (by simpa [mul_assoc] using hcoll.symm : a * (b * a * b * (c * (a * b) * c) * b) = a * 1)
      exact this
    calc c * (a * b) * c
        = (b * a * b) * (b * a * b * (c * (a * b) * c) * b) * b := by
          have h1 : (b * a * b) * (b * a * b) = 1 := by
            calc (b * a * b) * (b * a * b) = b * a * (b * b) * a * b := by group
              _ = b * (a * a) * b := by rw [hb, mul_one]; group
              _ = 1 := by rw [ha, mul_one]; exact hb
          calc c * (a * b) * c = 1 * (c * (a * b) * c) * 1 := by simp
            _ = ((b * a * b) * (b * a * b)) * (c * (a * b) * c) * (b * b) := by rw [h1, hb]
            _ = _ := by group
      _ = (b * a * b) * 1 * b := by rw [hstep]
      _ = b * a := by
          calc (b * a * b) * 1 * b = b * a * (b * b) := by group
            _ = b * a := by rw [hb, mul_one]
  · right; right
    have hstep : a * b * (c * (a * b) * c) = 1 := by
      have := mul_left_cancel (a := a * b) (by simpa [mul_assoc] using hcoll.symm : (a * b) * (a * b * (c * (a * b) * c)) = (a * b) * 1)
      exact this
    calc c * (a * b) * c
        = (b * a) * (a * b * (c * (a * b) * c)) := by
          have : (b * a) * (a * b) = 1 := by
            calc (b * a) * (a * b) = b * (a * a) * b := by group
              _ = 1 := by rw [ha, mul_one]; exact hb
          calc c * (a * b) * c = 1 * (c * (a * b) * c) := by simp
            _ = ((b * a) * (a * b)) * (c * (a * b) * c) := by rw [this]
            _ = _ := by group
      _ = b * a := by rw [hstep, mul_one]
  · right; left
    have hstep : a * b * (c * (a * b) * c) * (b * a * b * a) = 1 := by
      have := mul_left_cancel (a := a * b) (by simpa [mul_assoc] using hcoll.symm : (a * b) * (a * b * (c * (a * b) * c) * (b * a * b * a)) = (a * b) * 1)
      exact this
    calc c * (a * b) * c
        = (b * a) * (a * b * (c * (a * b) * c) * (b * a * b * a)) * (a * b * a * b) := by
          have h1 : (b * a) * (a * b) = 1 := by
            calc (b * a) * (a * b) = b * (a * a) * b := by group
              _ = 1 := by rw [ha, mul_one]; exact hb
          have h2 : (b * a * b * a) * (a * b * a * b) = 1 := by
            calc (b * a * b * a) * (a * b * a * b) = b * a * b * (a * a) * b * a * b := by group
              _ = b * a * (b * b) * a * b := by rw [ha, mul_one]; group
              _ = b * (a * a) * b := by rw [hb, mul_one]; group
              _ = 1 := by rw [ha, mul_one]; exact hb
          calc c * (a * b) * c = 1 * (c * (a * b) * c) * 1 := by simp
            _ = ((b * a) * (a * b)) * (c * (a * b) * c) * ((b * a * b * a) * (a * b * a * b)) := by rw [h1, h2]
            _ = _ := by group
      _ = (b * a) * 1 * (a * b * a * b) := by rw [hstep]
      _ = a * b := by
          calc (b * a) * 1 * (a * b * a * b) = b * (a * a) * b * a * b := by group
            _ = (b * b) * a * b := by rw [ha, mul_one]
            _ = a * b := by rw [hb, one_mul]
  · right; left
    have hstep : b * (c * (a * b) * c) * (b * a * b) = 1 := by
      have := mul_left_cancel (a := a * b * a) (by simpa [mul_assoc] using hcoll.symm : (a * b * a) * (b * (c * (a * b) * c) * (b * a * b)) = (a * b * a) * 1)
      exact this
    calc c * (a * b) * c
        = b * (b * (c * (a * b) * c) * (b * a * b)) * (b * a * b) := by
          have h1 : (b * a * b) * (b * a * b) = 1 := by
            calc (b * a * b) * (b * a * b) = b * a * (b * b) * a * b := by group
              _ = b * (a * a) * b := by rw [hb, mul_one]; group
              _ = 1 := by rw [ha, mul_one]; exact hb
          calc c * (a * b) * c = 1 * (c * (a * b) * c) * 1 := by simp
            _ = (b * b) * (c * (a * b) * c) * ((b * a * b) * (b * a * b)) := by rw [hb, h1]
            _ = _ := by group
      _ = b * 1 * (b * a * b) := by rw [hstep]
      _ = a * b := by
          calc b * 1 * (b * a * b) = (b * b) * a * b := by group
            _ = a * b := by rw [hb, one_mul]
  · right; left
    have hstep : (c * (a * b) * c) * (b * a) = 1 := by
      have := mul_left_cancel (a := a * b * a * b) (by simpa [mul_assoc] using hcoll.symm : (a * b * a * b) * ((c * (a * b) * c) * (b * a)) = (a * b * a * b) * 1)
      exact this
    calc c * (a * b) * c
        = ((c * (a * b) * c) * (b * a)) * (a * b) := by
          have : (b * a) * (a * b) = 1 := by
            calc (b * a) * (a * b) = b * (a * a) * b := by group
              _ = 1 := by rw [ha, mul_one]; exact hb
          calc c * (a * b) * c = (c * (a * b) * c) * 1 := by simp
            _ = (c * (a * b) * c) * ((b * a) * (a * b)) := by rw [this]
            _ = _ := by group
      _ = a * b := by rw [hstep, one_mul]
  · left
    have hstep : (a * b * c) * (b * a * b * a) * (c * b * a) = 1 := by
      have := mul_left_cancel (a := a * b * a * b * c) (by simpa [mul_assoc] using hcoll.symm : (a * b * a * b * c) * ((a * b * c) * (b * a * b * a) * (c * b * a)) = (a * b * a * b * c) * 1)
      exact this
    apply hbaba
    have hinv_abc : (c * b * a) * (a * b * c) = 1 := by
      calc (c * b * a) * (a * b * c) = c * b * (a * a) * b * c := by group
        _ = c * (b * b) * c := by rw [ha, mul_one]; group
        _ = 1 := by rw [hb, mul_one]; exact hc
    calc b * a * b * a
        = (c * b * a) * ((a * b * c) * (b * a * b * a) * (c * b * a)) * (a * b * c) := by
          calc b * a * b * a = 1 * (b * a * b * a) * 1 := by simp
            _ = ((c * b * a) * (a * b * c)) * (b * a * b * a) * ((c * b * a) * (a * b * c)) := by rw [hinv_abc]
            _ = _ := by group
      _ = (c * b * a) * 1 * (a * b * c) := by rw [hstep]
      _ = 1 := by rw [mul_one]; exact hinv_abc
  · left
    have hstep : (b * c) * (b * a * b * a) * (c * b) = 1 := by
      have := mul_left_cancel (a := a * b * a * b * c * a) (by simpa [mul_assoc] using hcoll.symm : (a * b * a * b * c * a) * ((b * c) * (b * a * b * a) * (c * b)) = (a * b * a * b * c * a) * 1)
      exact this
    apply hbaba
    have hinv_bc : (c * b) * (b * c) = 1 := by
      calc (c * b) * (b * c) = c * (b * b) * c := by group
        _ = 1 := by rw [hb, mul_one]; exact hc
    calc b * a * b * a
        = (c * b) * ((b * c) * (b * a * b * a) * (c * b)) * (b * c) := by
          calc b * a * b * a = 1 * (b * a * b * a) * 1 := by simp
            _ = ((c * b) * (b * c)) * (b * a * b * a) * ((c * b) * (b * c)) := by rw [hinv_bc]
            _ = _ := by group
      _ = (c * b) * 1 * (b * c) := by rw [hstep]
      _ = 1 := by rw [mul_one]; exact hinv_bc
  · left
    have hstep : c * (b * a * b * a) * c = 1 := by
      have := mul_left_cancel (a := a * b * a * b * c * a * b) (by simpa [mul_assoc] using hcoll.symm : (a * b * a * b * c * a * b) * (c * (b * a * b * a) * c) = (a * b * a * b * c * a * b) * 1)
      exact this
    apply hbaba
    calc b * a * b * a
        = c * (c * (b * a * b * a) * c) * c := by
          calc b * a * b * a = 1 * (b * a * b * a) * 1 := by simp
            _ = (c * c) * (b * a * b * a) * (c * c) := by rw [hc]
            _ = _ := by group
      _ = c * 1 * c := by rw [hstep]
      _ = 1 := by rw [mul_one]; exact hc
  · left
    have hstep : b * a * b * a = 1 := by
      have := mul_left_cancel (a := a * b * a * b * c * a * b * c) (by simpa [mul_assoc] using hcoll.symm : (a * b * a * b * c * a * b * c) * (b * a * b * a) = (a * b * a * b * c * a * b * c) * 1)
      exact this
    exact hbaba hstep

/-- Theorem 10 (Universal Length-32 Identity in ALL 1-Involution Metabelian Groups):
    In EVERY metabelian group `G` with `t^2 = 1` and arbitrary `s ∈ G`, the explicit
    length-32 word `W32 = [t*s^2*t*s^-2, s^-1*t*s*t*s*t*s^-2*t*s]` satisfies `W32.prod = 1`! -/
theorem metabelian_one_involution_W32_prod_eq_one {G : Type*} [Group G]
    (hM : IsMetabelian G) {t s : G} (ht : t * t = 1) :
    ([t, s, s, t, s⁻¹, s⁻¹, s⁻¹, t, s, t, s, t, s⁻¹, s⁻¹, t, s,
      s, s, t, s⁻¹, s⁻¹, t, s⁻¹, t, s, s, t, s⁻¹, t, s⁻¹, t, s] : List G).prod = 1 := by
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  let u : G := t * (s * s) * t⁻¹ * (s * s)⁻¹
  let v1 : G := s⁻¹ * t * (s⁻¹)⁻¹ * t⁻¹
  let v2 : G := s * t * s⁻¹ * t⁻¹
  let v3 : G := t * s⁻¹ * t⁻¹ * (s⁻¹)⁻¹
  have hu : u ∈ derivedSubgroup G := comm_mem_derived t (s * s)
  have hv : v1 * v2 * v3 ∈ derivedSubgroup G :=
    (derivedSubgroup G).mul_mem
      ((derivedSubgroup G).mul_mem (comm_mem_derived s⁻¹ t) (comm_mem_derived s t))
      (comm_mem_derived t s⁻¹)
  have hcomm : u * (v1 * v2 * v3) = (v1 * v2 * v3) * u := hM _ _ hu hv
  have hcomm_one : u * (v1 * v2 * v3) * u⁻¹ * (v1 * v2 * v3)⁻¹ = 1 := by
    rw [hcomm]; group
  have hu_eq : u = t * s * s * t * s⁻¹ * s⁻¹ := by
    simp only [u, htinv, mul_inv_rev, mul_assoc]
  have hv_eq : v1 * v2 * v3 = s⁻¹ * t * s * t * s * t * s⁻¹ * s⁻¹ * t * s := by
    simp only [v1, v2, v3, htinv, inv_inv]
    calc (s⁻¹ * t * s * t) * (s * t * s⁻¹ * t) * (t * s⁻¹ * t * s)
        = s⁻¹ * t * s * t * s * t * s⁻¹ * (t * t) * s⁻¹ * t * s := by group
      _ = s⁻¹ * t * s * t * s * t * s⁻¹ * s⁻¹ * t * s := by rw [ht, mul_one]
  have hu_inv : u⁻¹ = s * s * t * s⁻¹ * s⁻¹ * t := by
    rw [hu_eq]; simp only [mul_inv_rev, htinv, inv_inv]; group
  have hv_inv : (v1 * v2 * v3)⁻¹ = s⁻¹ * t * s * s * t * s⁻¹ * t * s⁻¹ * t * s := by
    rw [hv_eq]; simp only [mul_inv_rev, htinv, inv_inv]; group
  rw [hu_inv, hv_inv, hu_eq, hv_eq] at hcomm_one
  have hprod_eq :
      ([t, s, s, t, s⁻¹, s⁻¹, s⁻¹, t, s, t, s, t, s⁻¹, s⁻¹, t, s,
        s, s, t, s⁻¹, s⁻¹, t, s⁻¹, t, s, s, t, s⁻¹, t, s⁻¹, t, s] : List G).prod =
      (t * s * s * t * s⁻¹ * s⁻¹) * (s⁻¹ * t * s * t * s * t * s⁻¹ * s⁻¹ * t * s) *
      (s * s * t * s⁻¹ * s⁻¹ * t) * (s⁻¹ * t * s * s * t * s⁻¹ * t * s⁻¹ * t * s) := by
    simp only [List.prod_cons, List.prod_nil, mul_one]
    group
  rw [hprod_eq]
  exact hcomm_one

/-- Theorem 11 (Unconditional Girth-17 Closure for ALL 1-Involution Metabelian Cubic Cayley Graphs):
    For EVERY metabelian group `G` and `t, s, s⁻¹ ∈ S` (`t^2 = 1`, `s^2 ≠ 1`, `t ≠ s`, `t ≠ s⁻¹`),
    if `Cay(G, S)` has girth `≥ 17`, then `Cay(G, S)` unconditionally contains a simple 32-cycle! -/
theorem metabelian_one_involution_girth17_has_c32 {G : Type*} [Group G]
    (hM : IsMetabelian G) (SG : SymGenSet G) {t s : G}
    (htS : t ∈ SG.S) (hsS : s ∈ SG.S)
    (ht : t * t = 1) (hs2 : s * s ≠ 1) (hts : t ≠ s) (htsinv : t ≠ s⁻¹)
    (hgirth : GirthAtLeast (CayleyGraph SG) 17) :
    HasPowerCycle (CayleyGraph SG) := by
  have hsinvS : s⁻¹ ∈ SG.S := SG.inv_mem hsS
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hts_ne : t * s ≠ 1 := fun h => htsinv (by have := eq_inv_of_mul_eq_one_left h; simpa [htinv] using this)
  have hst_ne : s * t ≠ 1 := fun h => htsinv (by have := eq_inv_of_mul_eq_one_right h; exact this)
  have htsinv_ne : t * s⁻¹ ≠ 1 := fun h => hts (by have := eq_inv_of_mul_eq_one_left h; simpa [htinv] using this)
  have hsinvt_ne : s⁻¹ * t ≠ 1 := fun h => hts (by have := eq_inv_of_mul_eq_one_right h; simpa using this)
  have hsinv2 : s⁻¹ * s⁻¹ ≠ 1 := fun h => hs2 (by
    have := congrArg Inv.inv h; simp only [mul_inv_rev, inv_inv, inv_one] at this; exact this)
  let W : List G :=
    [t, s, s, t, s⁻¹, s⁻¹, s⁻¹, t, s, t, s, t, s⁻¹, s⁻¹, t, s,
     s, s, t, s⁻¹, s⁻¹, t, s⁻¹, t, s, s, t, s⁻¹, t, s⁻¹, t, s]
  have hmem : ∀ i (hi : i < W.length), W[i]'hi ∈ SG.S := by
    intro i hi
    have hi32 : i < 32 := hi
    interval_cases i <;> assumption
  have hnb : ∀ i (hi : i < W.length),
      W[i]'hi * W[(i + 1) % W.length]'(Nat.mod_lt _ (by simp [W])) ≠ 1 := by
    intro i hi
    have hi32 : i < 32 := hi
    interval_cases i <;> simp only [W, List.length_cons, List.length_nil] <;>
      first
      | exact hts_ne
      | exact hst_ne
      | exact htsinv_ne
      | exact hsinvt_ne
      | exact hs2
      | exact hsinv2
  obtain ⟨C, hClen⟩ := cayley_nonbacktracking_closed_walk_simple_of_girth SG W
    (by simp [W]) hmem (metabelian_one_involution_W32_prod_eq_one hM ht) hnb
    (by simpa [W] using hgirth)
  exact ⟨C, 5, by omega, by simpa [W] using hClen⟩

/-- Theorem 12 (Universal Hexagonal-Torus Length-16 Identity in ALL Generalized Dihedral Groups):
    In EVERY group `G` with 3 involutions `a, b, c` satisfying `(a*b)*(a*c) = (a*c)*(a*b)`
    (exact defining relation of `Dih(A) = A ⋊ C_2`),
    the explicit length-16 word `W_hex16 = [a,b,a,b,a,b,c,a,b,a,c,a,b,c,b,c]` satisfies `W_hex16.prod = 1`! -/
theorem generalized_dihedral_W16_prod_eq_one {G : Type*} [Group G]
    {a b c : G} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hcomm : (a * b) * (a * c) = (a * c) * (a * b)) :
    ([a, b, a, b, a, b, c, a, b, a, c, a, b, c, b, c] : List G).prod = 1 := by
  let x : G := a * b
  let y : G := a * c
  have hxinv : x⁻¹ = b * a := by
    have : x * (b * a) = 1 := by
      calc x * (b * a) = a * (b * b) * a := by simp only [x]; group
        _ = 1 := by rw [hb, mul_one]; exact ha
    exact inv_eq_of_mul_eq_one_right this
  have hyinv : y⁻¹ = c * a := by
    have : y * (c * a) = 1 := by
      calc y * (c * a) = a * (c * c) * a := by simp only [y]; group
        _ = 1 := by rw [hc, mul_one]; exact ha
    exact inv_eq_of_mul_eq_one_right this
  have hca_eq : c * a = y⁻¹ := hyinv.symm
  have hba_eq : b * a = x⁻¹ := hxinv.symm
  have hbc_eq : b * c = x⁻¹ * y := by
    calc b * c = (b * a) * (a * c) := by rw [mul_assoc, ← mul_assoc a a c, ha, one_mul]
      _ = x⁻¹ * y := by rw [hba_eq]
  have hcomm_xiyi : x⁻¹ * y⁻¹ = y⁻¹ * x⁻¹ := by
    have h1 := congrArg Inv.inv hcomm.symm
    simpa [x, y, mul_inv_rev] using h1
  show a * (b * (a * (b * (a * (b * (c * (a * (b * (a * (c * (a * (b * (c * (b * (c * 1))))))))))))))) = 1
  calc a * (b * (a * (b * (a * (b * (c * (a * (b * (a * (c * (a * (b * (c * (b * (c * 1)))))))))))))))
      = (a * b) * (a * b) * (a * b) * (c * a) * (b * a) * (c * a) * (b * c) * (b * c) := by group
    _ = x * x * x * y⁻¹ * x⁻¹ * y⁻¹ * (x⁻¹ * y) * (x⁻¹ * y) := by
        rw [hca_eq, hba_eq, hbc_eq]
    _ = x * x * x * (y⁻¹ * x⁻¹) * (y⁻¹ * x⁻¹) * y * x⁻¹ * y := by group
    _ = x * x * x * (x⁻¹ * y⁻¹) * (x⁻¹ * y⁻¹) * y * x⁻¹ * y := by rw [← hcomm_xiyi]
    _ = x * x * (x * x⁻¹) * (y⁻¹ * x⁻¹) * (y⁻¹ * y) * x⁻¹ * y := by group
    _ = x * x * (x⁻¹ * y⁻¹) * x⁻¹ * y := by rw [mul_inv_cancel, mul_one, inv_mul_cancel, mul_one, ← hcomm_xiyi]
    _ = x * (x * x⁻¹) * (y⁻¹ * x⁻¹) * y := by group
    _ = x * (x⁻¹ * y⁻¹) * y := by rw [mul_inv_cancel, mul_one, ← hcomm_xiyi]
    _ = (x * x⁻¹) * (y⁻¹ * y) := by group
    _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]

/-- Theorem 13 (Unconditional High-Girth Closure for Generalized Dihedral 3-Involution Cayley Graphs):
    For EVERY generalized dihedral group `Dih(A)` with 3 distinct involutions `a, b, c ∈ S`,
    if `Cay(G, S)` has girth `≥ 9`, then `Cay(G, S)` unconditionally contains a simple 16-cycle! -/
theorem generalized_dihedral_girth9_has_c16 {G : Type*} [Group G]
    (SG : SymGenSet G) {a b c : G}
    (haS : a ∈ SG.S) (hbS : b ∈ SG.S) (hcS : c ∈ SG.S)
    (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcomm : (a * b) * (a * c) = (a * c) * (a * b))
    (hgirth : GirthAtLeast (CayleyGraph SG) 9) :
    HasPowerCycle (CayleyGraph SG) := by
  have hmul_ne : ∀ x y : G, x * x = 1 → x ≠ y → x * y ≠ 1 := by
    intro x y hx hxy h1
    have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_right hx
    have : y = x := by
      have := eq_inv_of_mul_eq_one_right h1
      rwa [hxinv] at this
    exact hxy this.symm
  let W : List G := [a, b, a, b, a, b, c, a, b, a, c, a, b, c, b, c]
  have hmem : ∀ i (hi : i < W.length), W[i]'hi ∈ SG.S := by
    intro i hi
    have hi16 : i < 16 := hi
    interval_cases i <;> assumption
  have hnb : ∀ i (hi : i < W.length),
      W[i]'hi * W[(i + 1) % W.length]'(Nat.mod_lt _ (by simp [W])) ≠ 1 := by
    intro i hi
    have hi16 : i < 16 := hi
    interval_cases i <;> simp only [W, List.length_cons, List.length_nil] <;>
      first
      | exact hmul_ne a b ha hab
      | exact hmul_ne b a hb hab.symm
      | exact hmul_ne a c ha hac
      | exact hmul_ne c a hc hac.symm
      | exact hmul_ne b c hb hbc
      | exact hmul_ne c b hc hbc.symm
  obtain ⟨C, hClen⟩ := cayley_nonbacktracking_closed_walk_simple_of_girth SG W
    (by simp [W]) hmem (generalized_dihedral_W16_prod_eq_one ha hb hc hcomm) hnb
    (by simpa [W] using hgirth)
  exact ⟨C, 4, by omega, by simpa [W] using hClen⟩

/-- Theorem 14 (Direct Power-of-Two Order Generator Cycle in Arbitrary Groups):
    For ANY group `G` and `s ∈ S` of exact order `2^k` (`k ≥ 2`), `Cay(G, S)` unconditionally
    contains a simple `2^k`-cycle `[1, s, s^2, ..., s^(2^k - 1)]`. -/
theorem element_pow2_order_cycle {G : Type*} [Group G] (SG : SymGenSet G)
    {s : G} (hs : s ∈ SG.S) {k : ℕ} (hk : 2 ≤ k)
    (hpow : s ^ (2 ^ k) = 1)
    (hmin : ∀ j : ℕ, 0 < j → j < 2 ^ k → s ^ j ≠ 1) :
    HasPowerCycle (CayleyGraph SG) := by
  let L := 2 ^ k
  have hL4 : 4 ≤ L := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  let verts : List G := (List.range L).map (fun i => s ^ i)
  have hnd : verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [Fin.mk.injEq]
    have hiL : i < L := by simpa [verts] using hi
    have hjL : j < L := by simpa [verts] using hj
    simp only [verts, List.getElem_map, List.getElem_range] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hadd : i + (j - i) = j := by omega
      rw [← hadd, pow_add] at heq
      have h1 : s ^ (j - i) = 1 := mul_left_cancel (a := s ^ i) (by rw [mul_one]; exact heq.symm)
      exact hmin (j - i) (by omega) (by omega) h1
    · have hadd : j + (i - j) = i := by omega
      rw [← hadd, pow_add] at heq
      have h1 : s ^ (i - j) = 1 := mul_left_cancel (a := s ^ j) (by rw [mul_one]; exact heq)
      exact hmin (i - j) (by omega) (by omega) h1
  let C : SimpleCycle (CayleyGraph SG) := {
    verts := verts
    len_ge_three := by simp [verts]; omega
    nodup := hnd
    adj_cycle := by
      intro i hi
      have hiL : i < L := by simpa [verts] using hi
      simp only [verts, List.length_map, List.length_range, List.getElem_map, List.getElem_range, CayleyGraph]
      by_cases hlast : i + 1 < L
      · rw [Nat.mod_eq_of_lt hlast, pow_succ, inv_mul_cancel_left]
        exact hs
      · have hi_eq : i + 1 = L := by omega
        rw [hi_eq, Nat.mod_self, pow_zero, mul_one]
        have h1 : (s ^ i)⁻¹ = s := by
          have : s ^ i * s = 1 := by rw [← pow_succ, hi_eq]; exact hpow
          exact inv_eq_of_mul_eq_one_right this
        rw [h1]; exact hs
  }
  exact ⟨C, k, hk, by simp [C, verts, L]⟩

/-- Theorem 15 (Two-Involution Power-of-Two Product Order Cycle in Arbitrary Groups):
    For ANY group `G` and two distinct involutions `a, b ∈ S` whose product `a * b` has
    exact order `2^r` (`r ≥ 1`), `Cay(G, S)` unconditionally contains a simple `2^(r+1)`-cycle! -/
theorem two_involution_pow2_order_cycle {G : Type*} [Group G] (SG : SymGenSet G)
    {a b : G} (haS : a ∈ SG.S) (hbS : b ∈ SG.S)
    (ha : a * a = 1) (hb : b * b = 1)
    {r : ℕ} (hr : 1 ≤ r)
    (hpow : (a * b) ^ (2 ^ r) = 1)
    (hmin : ∀ j : ℕ, 0 < j → j < 2 ^ r → (a * b) ^ j ≠ 1) :
    HasPowerCycle (CayleyGraph SG) := by
  let M := 2 ^ r
  let L := 2 * M
  have hM2 : 2 ≤ M := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have ha1 : a ≠ 1 := fun h => SG.one_not_mem (h ▸ haS)
  have hb1 : b ≠ 1 := fun h => SG.one_not_mem (h ▸ hbS)
  have hnot_a : ∀ k : ℕ, (a * b) ^ k ≠ a := by
    intro k hk
    have hcomm : a * (a * b) = (a * b) * a := by
      calc a * (a * b) = (a * b) ^ k * (a * b) := congrArg (· * (a * b)) hk.symm
        _ = (a * b) ^ (k + 1) := (pow_succ _ _).symm
        _ = (a * b) * (a * b) ^ k := pow_succ' _ _
        _ = (a * b) * a := congrArg ((a * b) * ·) hk
    have hab2 : (a * b) ^ 2 = 1 := by
      calc (a * b) ^ 2 = (a * b) * (a * b) := sq (a * b)
        _ = ((a * b) * a) * b := by group
        _ = (a * (a * b)) * b := by rw [hcomm]
        _ = ((a * a) * b) * b := by group
        _ = 1 := by rw [ha, one_mul]; exact hb
    have hmod : (a * b) ^ (k % 2) = a := by
      have hdiv := Nat.div_add_mod k 2
      have : (a * b) ^ k = ((a * b) ^ 2) ^ (k / 2) * (a * b) ^ (k % 2) := by
        rw [← pow_mul, ← pow_add, hdiv]
      rw [hab2, one_pow, one_mul] at this
      rw [← this]; exact hk
    have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0, pow_zero] at hmod; exact ha1 hmod.symm
    · rw [h1, pow_one] at hmod
      have : b = 1 := mul_left_cancel (a := a) (by rw [mul_one]; exact hmod)
      exact hb1 this
  let f : ℕ → G := fun i => if i % 2 = 0 then (a * b) ^ (i / 2) else (a * b) ^ (i / 2) * a
  let verts : List G := (List.range L).map f
  have hnd : verts.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    simp only [Fin.mk.injEq]
    have hiL : i < L := by simpa [verts] using hi
    have hjL : j < L := by simpa [verts] using hj
    simp only [verts, List.getElem_map, List.getElem_range, f] at heq
    have pow_inj : ∀ p q : ℕ, p < M → q < M → (a * b) ^ p = (a * b) ^ q → p = q := by
      intro p q hp hq hpq
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hadd : p + (q - p) = q := by omega
        rw [← hadd, pow_add] at hpq
        exact hmin (q - p) (by omega) (by omega)
          (mul_left_cancel (a := (a * b) ^ p) (by rw [mul_one]; exact hpq.symm))
      · have hadd : q + (p - q) = p := by omega
        rw [← hadd, pow_add] at hpq
        exact hmin (p - q) (by omega) (by omega)
          (mul_left_cancel (a := (a * b) ^ q) (by rw [mul_one]; exact hpq))
    by_cases hi2 : i % 2 = 0 <;> by_cases hj2 : j % 2 = 0
    · simp only [hi2, hj2, ↓reduceIte] at heq
      have := pow_inj (i / 2) (j / 2) (by omega) (by omega) heq
      omega
    · simp only [hi2, hj2, ↓reduceIte] at heq
      exfalso
      have hMj : M - j / 2 + j / 2 = M := by omega
      have h1 : (a * b) ^ (M - j / 2 + i / 2) = a := by
        calc (a * b) ^ (M - j / 2 + i / 2)
            = (a * b) ^ (M - j / 2) * (a * b) ^ (i / 2) := pow_add _ _ _
          _ = (a * b) ^ (M - j / 2) * ((a * b) ^ (j / 2) * a) := by rw [heq]
          _ = (a * b) ^ (M - j / 2 + j / 2) * a := by rw [← mul_assoc, ← pow_add]
          _ = a := by rw [hMj, hpow, one_mul]
      exact hnot_a _ h1
    · simp only [hi2, hj2, ↓reduceIte] at heq
      exfalso
      have hMi : M - i / 2 + i / 2 = M := by omega
      have h1 : (a * b) ^ (M - i / 2 + j / 2) = a := by
        calc (a * b) ^ (M - i / 2 + j / 2)
            = (a * b) ^ (M - i / 2) * (a * b) ^ (j / 2) := pow_add _ _ _
          _ = (a * b) ^ (M - i / 2) * ((a * b) ^ (i / 2) * a) := by rw [← heq]
          _ = (a * b) ^ (M - i / 2 + i / 2) * a := by rw [← mul_assoc, ← pow_add]
          _ = a := by rw [hMi, hpow, one_mul]
      exact hnot_a _ h1
    · simp only [hi2, hj2, ↓reduceIte] at heq
      have := pow_inj (i / 2) (j / 2) (by omega) (by omega) (mul_right_cancel heq)
      omega
  have hainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  let C : SimpleCycle (CayleyGraph SG) := {
    verts := verts
    len_ge_three := by simp [verts]; omega
    nodup := hnd
    adj_cycle := by
      intro i hi
      have hiL : i < L := by simpa [verts] using hi
      simp only [verts, List.length_map, List.length_range, List.getElem_map, List.getElem_range,
        f, CayleyGraph]
      by_cases hi2 : i % 2 = 0
      · have hi1_lt : i + 1 < L := by omega
        have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt hi1_lt
        have hodd : (i + 1) % 2 ≠ 0 := by omega
        have hdiv : (i + 1) / 2 = i / 2 := by omega
        simp only [hi2, hmod, hodd, hdiv, ↓reduceIte]
        rw [inv_mul_cancel_left]
        exact haS
      · simp only [hi2, ↓reduceIte]
        by_cases hi1_lt : i + 1 < L
        · have hmod : (i + 1) % L = i + 1 := Nat.mod_eq_of_lt hi1_lt
          have heven : (i + 1) % 2 = 0 := by omega
          have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
          simp only [hmod, heven, hdiv, ↓reduceIte]
          rw [pow_succ, mul_inv_rev, hainv, mul_assoc, inv_mul_cancel_left, ← mul_assoc, ha, one_mul]
          exact hbS
        · have hi_eq : i + 1 = L := by omega
          have hmod : (i + 1) % L = 0 := by rw [hi_eq, Nat.mod_self]
          have hdiv : i / 2 = M - 1 := by omega
          simp only [hmod, Nat.zero_mod, Nat.zero_div, pow_zero, ↓reduceIte, mul_one]
          have h1 : ((a * b) ^ (M - 1) * a)⁻¹ = b := by
            have hprod : ((a * b) ^ (M - 1) * a) * b = 1 := by
              rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
              exact hpow
            exact inv_eq_of_mul_eq_one_right hprod
          rw [hdiv, h1]
          exact hbS
  }
  refine ⟨C, r + 1, by omega, ?_⟩
  show verts.length = 2 ^ (r + 1)
  simp [verts, L, M, pow_succ, mul_comm]

end E64Wave9Agent1
