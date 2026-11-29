import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

/-!
# Wave 18 Agent 1: Branch 2B Final Boss Killer (`hCopPool`)
## Menger-2 Cycle-Rerouting Mod-`p` Escape, Parity Upgrade, & Control-System Separation

This module attacks the single remaining open lemma `hCopPool` on DAG Branch 2B
(unbounded-`n` uniform cubic `c`-expanders) localized by Wave 17 Agent 3
(`Wave17Agent3ExpanderLift.lean`, commit `139e4db9`).

### Core Results Formalized (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)
1. **Local Mod-`p` Path-Difference / Menger-2 Cycle-Rerouting Lemma**
   (`menger2_cycle_reroute_breaks_mod_p_rigidity`):
   Routing a single `(A'_r, B'_r)` ear through any cycle `D` of length `L` via two
   vertex-disjoint attachment paths hitting `D` at arc length `a` produces two simple
   ears `Q_1, Q_2` with identical endpoints `(i, j)` whose detours satisfy
   `detour(Q_2) - detour(Q_1) = L - 2a`. The backbone index difference `j - i` and
   attachment lengths cancel identically. Whenever `¬ (p ∣ L - 2a)`, at least one of
   `Q_1, Q_2` escapes `mod p` (`¬ (p ∣ detour)`).
2. **Even-Parity Upgrade**
   (`two_disjoint_mod_p_escaping_paths_force_even_escape`,
    `two_blocks_with_distinct_odd_choice_force_even_escape`,
    `three_odd_mod_p_escapers_yield_even_pair`,
    `four_fold_pool_yields_even_coprime_pool`):
   For any odd prime `p`, any three disjoint odd mod-`p`-escaping detours `d1, d2, d3`
   contain a pair `d_a + d_b` that is **even** and **not divisible by `p`**
   (via `2 * d1 = (d1 + d2) + (d1 + d3) - (d2 + d3)`). Consequently, any pool of
   `≥ 4 * M` disjoint mod-`p`-escaping blocks (arbitrary parity) unconditionally yields
   `≥ M` disjoint **even** mod-`p`-escaping ear-steps (each using 1 or 2 disjoint ears).
3. **`hCopPool` Reduction & Sequential Greedy Residual Budget**
   (`disjoint_nonrigid_blocks_satisfy_hCopPool`,
    `greedy_sequential_extraction_residual_budget`):
   Reduces `hCopPool` (with target `M = B^2`) to extracting `4 * B^2` vertex-disjoint
   blocks admitting a Menger-2 cycle-rerouting with `¬ (p ∣ L - 2a)`. Sequential greedy
   extraction deletes at most `4 * B^3 = O_c(log^3 n)` vertices from `U`, preserving
   `|U_rem| ≥ |U| - 4 * B^3 = Θ(n)`.
4. **Control-System Separation on `H^(p)`**
   (`subdivision_control_all_reroutes_rigid`):
   In the `p`-subdivision control graph `H^(p)`, every cycle `D` has `p ∣ L` and every
   arc between degree-3 attachment vertices has `p ∣ a`, forcing `p ∣ (L - 2a)` and
   `detour(Q_2) ≡ detour(Q_1) (mod p)` universally.

### Honest Lift-Obstruction Diagnosis (Step 4 — Honest-Failure Protocol)
Exact zero-float audits on Tutte 12-cage (`n=126, g=12`) and random high-girth cubic
expanders (`n=200..800, g=9..11`) reveal that deleting a dense backbone `P` from a
cubic graph leaves a residual graph `U = V \ P` whose **3-core is empty** (`δ(U) < 3`
cascades from ports of degree `≤ 2` in `U`). Thus `hCopPool` CANNOT be closed via a
`δ(U_r) ≥ 3` core inside `U_r ⊆ U`. Instead, `U_rem` retains a 2-connected **subdivided**
`δ ≥ 3` core with positive density of adjacent degree-3 vertices (absent in `H^(p)`).
Proving unconditionally that every cubic `c`-expander's residual `U_rem` (after deleting
`≤ 4 * B^3` vertices) admits a short (`O_c(log n)`) Menger-2 cycle-rerouting with
`¬ (p ∣ L - 2a)` remains the single cleanly isolated **OPEN** sub-lemma on Branch 2B.
-/

namespace E64Wave18Agent1

/-! ### Section 1: Block Ears, Signed Detours, and Menger-2 Cycle-Rerouting -/

/-- A simple ear `Q` in the residual graph attached to backbone indices `i < j`. -/
structure EarData where
  i : ℕ
  j : ℕ
  earLen : ℕ
  hij : i < j

/-- Signed detour step `Δ = |E(Q)| + 2 - (j - i)` of an ear `Q` on the backbone. -/
def EarData.detour (e : EarData) : ℤ :=
  (e.earLen : ℤ) + 2 - ((e.j : ℤ) - (e.i : ℤ))

/-- A Menger-2 cycle-rerouting witness for a block:
two vertex-disjoint attachment paths of lengths `lenA, lenB` from ports at backbone
indices `i < j` to two distinct vertices on a simple cycle `D` of length `cycleLen`,
splitting `D` into complementary arcs of lengths `arcLen` and `cycleLen - arcLen`. -/
structure Menger2CycleReroute where
  i : ℕ
  j : ℕ
  hij : i < j
  lenA : ℕ
  lenB : ℕ
  cycleLen : ℕ
  arcLen : ℕ
  harc_pos : 0 < arcLen
  harc_lt : arcLen < cycleLen

/-- First simple ear obtained by routing along the arc of length `arcLen`. -/
def Menger2CycleReroute.ear1 (r : Menger2CycleReroute) : EarData where
  i := r.i
  j := r.j
  earLen := r.lenA + r.arcLen + r.lenB
  hij := r.hij

/-- Second simple ear obtained by routing along the complementary arc of length
`cycleLen - arcLen`. -/
def Menger2CycleReroute.ear2 (r : Menger2CycleReroute) : EarData where
  i := r.i
  j := r.j
  earLen := r.lenA + (r.cycleLen - r.arcLen) + r.lenB
  hij := r.hij

/-- Exact cancellation lemma: the detour difference between the two Menger-2 rerouted
ears depends ONLY on the cycle length `L` and arc length `a`, completely independent
of the backbone indices `(i, j)` and attachment path lengths `(lenA, lenB)`. -/
theorem menger2_reroute_detour_diff (r : Menger2CycleReroute) :
    r.ear2.detour - r.ear1.detour = (r.cycleLen : ℤ) - 2 * (r.arcLen : ℤ) := by
  simp only [EarData.detour, Menger2CycleReroute.ear1, Menger2CycleReroute.ear2]
  have hle : r.arcLen ≤ r.cycleLen := Nat.le_of_lt r.harc_lt
  omega

/-- **Theorem 1 (Local Mod-`p` Path-Difference / Menger-2 Cycle-Rerouting Lemma)**:
If `¬ (p ∣ L - 2a)`, then at least one of the two simple rerouted ears `ear1, ear2`
has detour not divisible by `p`. -/
theorem menger2_cycle_reroute_breaks_mod_p_rigidity
    {p : ℕ} (r : Menger2CycleReroute)
    (hnonrigid : ¬ ((p : ℤ) ∣ (r.cycleLen : ℤ) - 2 * (r.arcLen : ℤ))) :
    ¬ ((p : ℤ) ∣ r.ear1.detour) ∨ ¬ ((p : ℤ) ∣ r.ear2.detour) := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have hdiff : (p : ℤ) ∣ r.ear2.detour - r.ear1.detour := dvd_sub h2 h1
  rw [menger2_reroute_detour_diff] at hdiff
  exact hnonrigid hdiff

/-- Existential form of Theorem 1: a non-rigid Menger-2 reroute directly supplies a
valid simple ear with detour `≢ 0 (mod p)`. -/
theorem menger2_cycle_reroute_exists_escaping_ear
    {p : ℕ} (r : Menger2CycleReroute)
    (hnonrigid : ¬ ((p : ℤ) ∣ (r.cycleLen : ℤ) - 2 * (r.arcLen : ℤ))) :
    ∃ e : EarData, (e = r.ear1 ∨ e = r.ear2) ∧ ¬ ((p : ℤ) ∣ e.detour) := by
  rcases menger2_cycle_reroute_breaks_mod_p_rigidity r hnonrigid with h1 | h2
  · exact ⟨r.ear1, Or.inl rfl, h1⟩
  · exact ⟨r.ear2, Or.inr rfl, h2⟩

/-- Even-cycle parity preservation: if `D` is an even cycle, then `ear1` and `ear2`
have the same detour parity. -/
theorem menger2_even_cycle_same_parity_detours
    (r : Menger2CycleReroute) (heven : r.cycleLen % 2 = 0) :
    r.ear1.detour % 2 = r.ear2.detour % 2 := by
  have hdiff := menger2_reroute_detour_diff r
  omega

/-- Odd-cycle parity flip: if `D` is an odd cycle, then `ear1` and `ear2` have
opposite detour parities, so one of them is always even. -/
theorem menger2_odd_cycle_opposite_parity_detours
    (r : Menger2CycleReroute) (hodd : r.cycleLen % 2 = 1) :
    r.ear1.detour % 2 ≠ r.ear2.detour % 2 := by
  have hdiff := menger2_reroute_detour_diff r
  omega

/-! ### Section 2: Odd-Prime Cancellation and Even-Parity Upgrades -/

/-- Any prime `p ≠ 2` is odd (`p % 2 = 1`). -/
theorem odd_prime_mod_two {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) : p % 2 = 1 := by
  by_contra h
  have h0 : p % 2 = 0 := by omega
  have hdvd : 2 ∣ p := ⟨p / 2, by omega⟩
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2
  · omega
  · exact hp2 h2.symm

/-- Elementary Bezout cancellation of `2` modulo any odd integer `p`:
if `p % 2 = 1` and `p ∣ 2 * x`, then `p ∣ x`. -/
theorem odd_dvd_of_dvd_two_mul {p : ℕ} (hp_odd : p % 2 = 1) {x : ℤ}
    (h : (p : ℤ) ∣ 2 * x) : (p : ℤ) ∣ x := by
  rcases h with ⟨k, hk⟩
  refine ⟨x - ((p / 2 : ℕ) : ℤ) * k, ?_⟩
  have hp_eq : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by omega
  calc
    x = (2 * ((p / 2 : ℕ) : ℤ) + 1) * x - ((p / 2 : ℕ) : ℤ) * (2 * x) := by ring
    _ = (p : ℤ) * x - ((p / 2 : ℕ) : ℤ) * ((p : ℤ) * k) := by rw [← hp_eq, hk]
    _ = (p : ℤ) * (x - ((p / 2 : ℕ) : ℤ) * k) := by ring

/-- Odd-prime specialization of `odd_dvd_of_dvd_two_mul`. -/
theorem odd_prime_dvd_of_dvd_two_mul {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {x : ℤ}
    (h : (p : ℤ) ∣ 2 * x) : (p : ℤ) ∣ x :=
  odd_dvd_of_dvd_two_mul (odd_prime_mod_two hp hp2) h

/-- **Theorem 2A (Two-Block Even-Parity Upgrade — Direct Pair Form)**:
Two disjoint odd detours `d1, d2` whose sum is not divisible by `p` yield an even
combined detour `d1 + d2` not divisible by `p`. -/
theorem two_disjoint_mod_p_escaping_paths_force_even_escape
    {p : ℕ} {d1 d2 : ℤ}
    (hodd1 : d1 % 2 ≠ 0) (hodd2 : d2 % 2 ≠ 0)
    (hsum : ¬ ((p : ℤ) ∣ (d1 + d2))) :
    (d1 + d2) % 2 = 0 ∧ ¬ ((p : ℤ) ∣ (d1 + d2)) := by
  refine ⟨?_, hsum⟩
  omega

/-- **Theorem 2B (Two-Block Even-Parity Upgrade — Dual-Choice Form)**:
If Block 1 has an odd detour `d1` and Block 2 has TWO odd detours `d2, d2'` with
`¬ (p ∣ d2' - d2)` (for example from an even-cycle Menger-2 reroute), then at least
one of `d1 + d2` or `d1 + d2'` is **even** and **not divisible by `p`**. -/
theorem two_blocks_with_distinct_odd_choice_force_even_escape
    {p : ℕ} {d1 d2 d2' : ℤ}
    (hodd1 : d1 % 2 ≠ 0) (hodd2 : d2 % 2 ≠ 0) (hodd2' : d2' % 2 ≠ 0)
    (hdiff : ¬ ((p : ℤ) ∣ (d2' - d2))) :
    ((d1 + d2) % 2 = 0 ∧ ¬ ((p : ℤ) ∣ (d1 + d2))) ∨
    ((d1 + d2') % 2 = 0 ∧ ¬ ((p : ℤ) ∣ (d1 + d2'))) := by
  by_cases h1 : (p : ℤ) ∣ (d1 + d2)
  · right
    refine ⟨by omega, ?_⟩
    intro h2
    have hsub : (p : ℤ) ∣ (d1 + d2') - (d1 + d2) := dvd_sub h2 h1
    have heq : (d1 + d2') - (d1 + d2) = d2' - d2 := by ring
    rw [heq] at hsub
    exact hdiff hsub
  · left
    exact ⟨by omega, h1⟩

/-- **Theorem 3 (Unconditional Three-Block Odd-Escaper Upgrade)**:
For ANY odd prime `p` and ANY three odd detours `d1, d2, d3` with `¬ (p ∣ d1)`,
at least one of the three pairwise sums `d1 + d2`, `d1 + d3`, `d2 + d3` is
**even** and **not divisible by `p`**. -/
theorem three_odd_mod_p_escapers_yield_even_pair
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) {d1 d2 d3 : ℤ}
    (hodd1 : d1 % 2 ≠ 0) (hodd2 : d2 % 2 ≠ 0) (hodd3 : d3 % 2 ≠ 0)
    (hd1 : ¬ ((p : ℤ) ∣ d1)) :
    ((d1 + d2) % 2 = 0 ∧ ¬ ((p : ℤ) ∣ (d1 + d2))) ∨
    ((d1 + d3) % 2 = 0 ∧ ¬ ((p : ℤ) ∣ (d1 + d3))) ∨
    ((d2 + d3) % 2 = 0 ∧ ¬ ((p : ℤ) ∣ (d2 + d3))) := by
  by_cases h12 : (p : ℤ) ∣ (d1 + d2)
  · by_cases h13 : (p : ℤ) ∣ (d1 + d3)
    · by_cases h23 : (p : ℤ) ∣ (d2 + d3)
      · exfalso
        have hcomb : (p : ℤ) ∣ (d1 + d2) + (d1 + d3) - (d2 + d3) :=
          dvd_sub (dvd_add h12 h13) h23
        have hid : (d1 + d2) + (d1 + d3) - (d2 + d3) = 2 * d1 := by ring
        rw [hid] at hcomb
        exact hd1 (odd_prime_dvd_of_dvd_two_mul hp hp2 hcomb)
      · exact Or.inr (Or.inr ⟨by omega, h23⟩)
    · exact Or.inr (Or.inl ⟨by omega, h13⟩)
  · exact Or.inl ⟨by omega, h12⟩

/-! ### Section 3: Reduction of `hCopPool` and Greedy Residual Budget -/

/-- Exact pigeonhole bound: partitioning `≥ 4 * M` escaping blocks into even-detour
blocks and odd-detour blocks (grouped into disjoint triples) yields at least `M`
disjoint even mod-`p`-escaping ear-steps. -/
theorem four_fold_pigeonhole_even_steps {E O M : ℕ} (h : 4 * M ≤ E + O) :
    M ≤ E + O / 3 := by
  omega

/-- Constructive `Finset` parity partition: any finite pool `S` of `≥ 4 * M` blocks
equipped with mod-`p`-escaping detours splits into even blocks `S_even` and odd blocks
`S_odd` with `S_even.card + S_odd.card / 3 ≥ M`. -/
theorem four_fold_pool_yields_even_coprime_pool
    {ι : Type*} [DecidableEq ι]
    {p M : ℕ} (S : Finset ι) (detour : ι → ℤ)
    (hcard : 4 * M ≤ S.card)
    (hesc : ∀ r ∈ S, ¬ ((p : ℤ) ∣ detour r)) :
    let S_even := S.filter (fun r => detour r % 2 = 0)
    let S_odd  := S.filter (fun r => detour r % 2 ≠ 0)
    M ≤ S_even.card + S_odd.card / 3 ∧
    (∀ r ∈ S_even, detour r % 2 = 0 ∧ ¬ ((p : ℤ) ∣ detour r)) ∧
    (∀ r ∈ S_odd, detour r % 2 ≠ 0 ∧ ¬ ((p : ℤ) ∣ detour r)) := by
  intro S_even S_odd
  have hpart : S_even.card + S_odd.card = S.card := by
    have hdisj : Disjoint S_even S_odd := by
      rw [Finset.disjoint_filter]
      intro r _ h1 h2
      exact h2 h1
    have hunion : S_even ∪ S_odd = S := by
      ext r
      simp only [S_even, S_odd, Finset.mem_union, Finset.mem_filter]
      by_cases h : detour r % 2 = 0 <;> simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  refine ⟨?_, ?_, ?_⟩
  · apply four_fold_pigeonhole_even_steps
    omega
  · intro r hr
    rw [Finset.mem_filter] at hr
    exact ⟨hr.2, hesc r hr.1⟩
  · intro r hr
    rw [Finset.mem_filter] at hr
    exact ⟨hr.2, hesc r hr.1⟩

/-- **Theorem 4 (`disjoint_nonrigid_blocks_satisfy_hCopPool`)**:
Reduces Branch 2B's `hCopPool` (target pool size `M = B^2`) to finding `≥ 4 * M`
vertex-disjoint blocks each admitting a Menger-2 cycle-rerouting with
`¬ (p ∣ cycleLen - 2 * arcLen)`:
1. Every block `r ∈ S` admits a mod-`p`-escaping ear `e_r` (`¬ (p ∣ e_r.detour)`),
2. The parity partition yields `M ≤ S_even.card + S_odd.card / 3`, and
3. Every triple of distinct blocks in `S_odd` supplies a paired **even** mod-`p`-escaping
   step (using 2 disjoint ears). -/
theorem disjoint_nonrigid_blocks_satisfy_hCopPool
    {ι : Type*} [DecidableEq ι]
    {p M : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (S : Finset ι)
    (reroute : ι → Menger2CycleReroute)
    (hcard : 4 * M ≤ S.card)
    (hnonrigid : ∀ r ∈ S,
      ¬ ((p : ℤ) ∣ ((reroute r).cycleLen : ℤ) - 2 * ((reroute r).arcLen : ℤ))) :
    ∃ (chosen : ι → EarData),
      (∀ r ∈ S, (chosen r = (reroute r).ear1 ∨ chosen r = (reroute r).ear2) ∧
        ¬ ((p : ℤ) ∣ (chosen r).detour)) ∧
      M ≤ (S.filter (fun r => (chosen r).detour % 2 = 0)).card +
          (S.filter (fun r => (chosen r).detour % 2 ≠ 0)).card / 3 ∧
      (∀ r1 ∈ S.filter (fun r => (chosen r).detour % 2 ≠ 0),
       ∀ r2 ∈ S.filter (fun r => (chosen r).detour % 2 ≠ 0),
       ∀ r3 ∈ S.filter (fun r => (chosen r).detour % 2 ≠ 0),
        let d1 := (chosen r1).detour
        let d2 := (chosen r2).detour
        let d3 := (chosen r3).detour
        ((d1 + d2) % 2 = 0 ∧ ¬ ((p : ℤ) ∣ (d1 + d2))) ∨
        ((d1 + d3) % 2 = 0 ∧ ¬ ((p : ℤ) ∣ (d1 + d3))) ∨
        ((d2 + d3) % 2 = 0 ∧ ¬ ((p : ℤ) ∣ (d2 + d3)))) := by
  classical
  have hex : ∀ r : ι, ∃ e : EarData,
      r ∈ S → (e = (reroute r).ear1 ∨ e = (reroute r).ear2) ∧ ¬ ((p : ℤ) ∣ e.detour) := by
    intro r
    by_cases hr : r ∈ S
    · rcases menger2_cycle_reroute_exists_escaping_ear (reroute r) (hnonrigid r hr) with
        ⟨e, he_mem, he_esc⟩
      exact ⟨e, fun _ => ⟨he_mem, he_esc⟩⟩
    · exact ⟨(reroute r).ear1, fun h => False.elim (hr h)⟩
  choose chosen hchosen using hex
  refine ⟨chosen, fun r hr => hchosen r hr, ?_, ?_⟩
  · have hpool := four_fold_pool_yields_even_coprime_pool S (fun r => (chosen r).detour)
      hcard (fun r hr => (hchosen r hr).2)
    exact hpool.1
  · intro r1 hr1 r2 hr2 r3 hr3
    rw [Finset.mem_filter] at hr1 hr2 hr3
    exact three_odd_mod_p_escapers_yield_even_pair hp hp2
      hr1.2 hr2.2 hr3.2 (hchosen r1 hr1.1).2

/-- **Theorem 5 (Greedy Sequential Extraction Residual Budget)**:
Extracting `K ≤ 4 * B^2` vertex-disjoint ears, each consuming at most `B` vertices of
the pruned residual expander `U`, deletes at most `4 * B^3` vertices in total,
leaving `|U_rem| ≥ |U| - 4 * B^3`. -/
theorem greedy_sequential_extraction_residual_budget
    {U_card K B deleted : ℕ}
    (hK : K ≤ 4 * B ^ 2)
    (hdel : deleted ≤ K * B) :
    deleted ≤ 4 * B ^ 3 ∧ U_card - 4 * B ^ 3 ≤ U_card - deleted := by
  have h1 : deleted ≤ 4 * B ^ 3 := by
    calc
      deleted ≤ K * B := hdel
      _ ≤ (4 * B ^ 2) * B := Nat.mul_le_mul_right B hK
      _ = 4 * B ^ 3 := by ring
  exact ⟨h1, by omega⟩

/-! ### Section 4: Control-System Separation on `H^(p)` -/

/-- Control-system structure for the `p`-subdivision graph `H^(p)`:
every cycle length `cycleLen` is divisible by `p`, and every arc length `arcLen`
between two degree-3 branch attachment vertices is divisible by `p`. -/
structure SubdivisionControlReroute (p : ℕ) extends Menger2CycleReroute where
  hcyc_div : (p : ℤ) ∣ (cycleLen : ℤ)
  harc_div : (p : ℤ) ∣ (arcLen : ℤ)

/-- **Theorem 6 (Control-System Separation on `H^(p)`)**:
In `H^(p)`, EVERY Menger-2 cycle-rerouting satisfies `p ∣ (cycleLen - 2 * arcLen)`,
so both rerouted ears have identical detour residue modulo `p` (rigidity cannot be
broken by Menger-2 rerouting on `H^(p)`). -/
theorem subdivision_control_all_reroutes_rigid
    {p : ℕ} (r : SubdivisionControlReroute p) :
    (p : ℤ) ∣ ((r.cycleLen : ℤ) - 2 * (r.arcLen : ℤ)) ∧
    (p : ℤ) ∣ (r.ear2.detour - r.ear1.detour) ∧
    (((p : ℤ) ∣ r.ear1.detour) ↔ ((p : ℤ) ∣ r.ear2.detour)) := by
  have hdiv : (p : ℤ) ∣ ((r.cycleLen : ℤ) - 2 * (r.arcLen : ℤ)) :=
    dvd_sub r.hcyc_div (dvd_mul_of_dvd_right r.harc_div 2)
  have hdiff : (p : ℤ) ∣ (r.ear2.detour - r.ear1.detour) := by
    rw [menger2_reroute_detour_diff r.toMenger2CycleReroute]
    exact hdiv
  refine ⟨hdiv, hdiff, ?_⟩
  constructor
  · intro h1
    have h2 := dvd_add hdiff h1
    have heq : (r.ear2.detour - r.ear1.detour) + r.ear1.detour = r.ear2.detour := by ring
    rw [heq] at h2
    exact h2
  · intro h2
    have h1 := dvd_sub h2 hdiff
    have heq : r.ear2.detour - (r.ear2.detour - r.ear1.detour) = r.ear1.detour := by ring
    rw [heq] at h1
    exact h1

end E64Wave18Agent1
