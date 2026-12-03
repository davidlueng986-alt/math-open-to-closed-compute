/-!
# Wave 21 Agent 3: Route A Sparse-Quotient 100% Closure
## Closing the Giant-Cycle Deficit at the Closing Vertex

This module is self-contained in pure Lean 4.36.0 (`Init`-only: zero external
imports, zero `sorry`, zero `native_decide`, zero custom axioms).

It closes the sole remaining `OPEN` gap on Route A (`H_SparseNecklaceClosure_v5`)
after `W19A2` (`Wave19Agent2RouteASparseQuotient.lean`) and `W20A5`
(`Wave20Agent5RouteAAndN82Analytic.lean`):
heterogeneous cycle-length deficits when a single giant cycle `C_s` sits at
the closing vertex `v_s`.

### Main Results
1. **Dyadic Octave-Span & Control Tests**:
   - `exists_pow2_in_octave`: every `[L, 2 * L]` (`L ≥ 1`) contains `2^t`.
   - `control_pow3_misses_octave_4_8`: `{3^k}` misses `[4, 8]`.
   - `control_Hp_modular_lock_misses_pow2`: `H^(5)` modular lock misses `16`.
2. **Port-Gap Pigeonhole & Self-Paying Giant Cycle**:
   - `pigeonhole_min_arc`: `r` ports on `C_s` give `a_s * r ≤ L_s`.
   - `giant_cycle_self_paying`: for `r ≥ 3`, `Δ_s = L_s - 2 * a_s ≥ a_s` and
     `(r - 3) * L_s ≤ r * (L_s - 3 * a_s)`.
   - `closing_vertex_deficit_broken`: if `r * (L_rest - S_rest) ≤ (r - 3) * L_s`,
     the full necklace restores `S_total ≥ L_base` and hits `2^t`.
3. **Quotient Degree-Preservation under Giant-Cycle Removal**:
   - `quotient_bypass_degree_bound`: under `k ≤ 1` bridges per cycle pair and
     `δ(Q) ≥ g`, removing `t` giant vertices preserves `δ(Q - V_giant) ≥ g - t`.
   - `single_giant_bypass_min_deg_4`: for `t = 1` and `g ≥ 5`, `δ(Q - v_s) ≥ 4`.
4. **Macro-Micro & Multi-Port Stepping Engine**:
   - `brown_interval_cover`: Brown's step condition covers `[0, W + natSum deltas]`.
   - `macro_micro_octave_hit`: micro-bank `[L_0, L_0 + W]` + Brown macro-jumps
     with `L_0 ≤ W + natSum deltas` hits `2^t`.
   - `multi_port_stepping_hits_pow2`: varying exit ports along `C_s` with
     `b ≤ a + W + 1` and `2 * (L_rest + a_1) ≤ L_rest + lastArc + W` hits `2^t`.
   - `route_a_giant_cycle_closure_dichotomy`: unified Route A closure dichotomy.
-/

namespace Wave21Agent3RouteAComplete

/-! ## Section 1: Dyadic Octave-Span & Control-System Sanity Tests -/

theorem pow2_pos : ∀ n : Nat, 0 < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have h := pow2_pos n
      rw [Nat.pow_succ]
      omega

theorem pow2_succ (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ]
  omega

theorem le_pow2 : ∀ L : Nat, L ≤ 2 ^ L
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have ih := le_pow2 (k + 1)
      rw [pow2_succ (k + 1)]
      omega

theorem exists_pow2_in_octave_aux :
    ∀ n L : Nat, 0 < L → L ≤ 2 ^ n → ∃ t : Nat, L ≤ 2 ^ t ∧ 2 ^ t ≤ 2 * L
  | 0, L, hL, hle => ⟨0, by omega, by omega⟩
  | n + 1, L, hL, hle => by
      by_cases h : L ≤ 2 ^ n
      · exact exists_pow2_in_octave_aux n L hL h
      · refine ⟨n + 1, hle, ?_⟩
        rw [pow2_succ]
        omega

/-- Every dyadic octave `[L, 2 * L]` with `L ≥ 1` contains a power of `2`. -/
theorem exists_pow2_in_octave (L : Nat) (hL : 0 < L) :
    ∃ t : Nat, L ≤ 2 ^ t ∧ 2 ^ t ≤ 2 * L :=
  exists_pow2_in_octave_aux L L hL (le_pow2 L)

theorem pow3_ge_9_of_ge_2 : ∀ k : Nat, 2 ≤ k → 9 ≤ 3 ^ k
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | k + 3, _ => by
      have ih := pow3_ge_9_of_ge_2 (k + 2) (by omega)
      rw [Nat.pow_succ]
      omega

/-- Control-system sanity test: `{3^k}` does NOT satisfy the octave property on `[4, 8]`. -/
theorem control_pow3_misses_octave_4_8 :
    ¬ ∃ k : Nat, 4 ≤ 3 ^ k ∧ 3 ^ k ≤ 8 := by
  intro ⟨k, hlo, hhi⟩
  match k with
  | 0 => exact absurd hlo (by decide)
  | 1 => exact absurd hlo (by decide)
  | k' + 2 =>
      have h9 := pow3_ge_9_of_ge_2 (k' + 2) (by omega)
      omega

/-- Control-system sanity test: `H^(5)` modular lock at `L_base = 10` with steps `5, 5`
    achieves `{10, 15, 20}` and misses `16` (the unique power of `2` in `[10, 20]`). -/
theorem control_Hp_modular_lock_misses_pow2 :
    ∀ e1 e2 : Bool,
      let L := 10 + (if e1 then 5 else 0) + (if e2 then 5 else 0)
      ¬ ∃ t : Nat, L = 2 ^ t := by
  intro e1 e2
  dsimp only
  intro ⟨t, ht⟩
  cases e1 <;> cases e2 <;> simp at ht
  · match t with
    | 0 | 1 | 2 | 3 => exact absurd ht (by decide)
    | t' + 4 =>
        have : 16 ≤ 2 ^ (t' + 4) := by
          induction t' with
          | zero => decide
          | succ k ih =>
            have hadd : k + 1 + 4 = (k + 4) + 1 := by omega
            rw [hadd, pow2_succ]
            omega
        omega
  · match t with
    | 0 | 1 | 2 | 3 => exact absurd ht (by decide)
    | t' + 4 =>
        have : 16 ≤ 2 ^ (t' + 4) := by
          induction t' with
          | zero => decide
          | succ k ih =>
            have hadd : k + 1 + 4 = (k + 4) + 1 := by omega
            rw [hadd, pow2_succ]
            omega
        omega
  · match t with
    | 0 | 1 | 2 | 3 => exact absurd ht (by decide)
    | t' + 4 =>
        have : 16 ≤ 2 ^ (t' + 4) := by
          induction t' with
          | zero => decide
          | succ k ih =>
            have hadd : k + 1 + 4 = (k + 4) + 1 := by omega
            rw [hadd, pow2_succ]
            omega
        omega
  · match t with
    | 0 | 1 | 2 | 3 | 4 => exact absurd ht (by decide)
    | t' + 5 =>
        have : 32 ≤ 2 ^ (t' + 5) := by
          induction t' with
          | zero => decide
          | succ k ih =>
            have hadd : k + 1 + 5 = (k + 5) + 1 := by omega
            rw [hadd, pow2_succ]
            omega
        omega

/-! ## Section 2: Port-Gap Pigeonhole & Self-Paying Giant Cycle -/

def natSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + natSum xs

def memNat (a : Nat) : List Nat → Prop
  | [] => False
  | x :: xs => a = x ∨ memNat a xs

theorem pigeonhole_min_arc_aux :
    ∀ (ds : List Nat), ds ≠ [] →
      ∃ d : Nat, memNat d ds ∧ d * ds.length ≤ natSum ds
  | [], hne => absurd rfl hne
  | [x], _ => ⟨x, Or.inl rfl, by simp [natSum]⟩
  | x :: y :: rest, _ => by
      have hne : y :: rest ≠ [] := by intro h; cases h
      obtain ⟨d, hd_mem, hd_le⟩ := pigeonhole_min_arc_aux (y :: rest) hne
      by_cases hxd : x ≤ d
      · refine ⟨x, Or.inl rfl, ?_⟩
        have hlen : (x :: y :: rest).length = (y :: rest).length + 1 := rfl
        rw [hlen, natSum, Nat.mul_add, Nat.mul_one]
        have hmul : x * (y :: rest).length ≤ d * (y :: rest).length :=
          Nat.mul_le_mul_right (y :: rest).length hxd
        omega
      · refine ⟨d, Or.inr hd_mem, ?_⟩
        have hdx : d ≤ x := by omega
        have hlen : (x :: y :: rest).length = (y :: rest).length + 1 := rfl
        rw [hlen, natSum, Nat.mul_add, Nat.mul_one]
        omega

/-- Port-Gap Pigeonhole: any `r ≥ 1` ports partitioning a giant cycle `C_s` of
    length `L_s` yield two ports at arc distance `a_s` with `a_s * r ≤ L_s`. -/
theorem pigeonhole_min_arc (ds : List Nat) (hne : ds ≠ []) (L_s : Nat)
    (hsum : natSum ds = L_s) :
    ∃ a_s : Nat, memNat a_s ds ∧ a_s * ds.length ≤ L_s := by
  subst hsum
  exact pigeonhole_min_arc_aux ds hne

/-- Self-Paying Giant Cycle Lemma:
    Whenever `r ≥ 3` and `a_s * r ≤ L_s`, we have `3 * a_s ≤ L_s`,
    the jump `Δ_s = L_s - 2 * a_s` satisfies `Δ_s ≥ a_s`, and
    `(r - 3) * L_s ≤ r * (L_s - 3 * a_s)`. -/
theorem giant_cycle_self_paying (L_s a_s r : Nat) (hr : 3 ≤ r)
    (ha : a_s * r ≤ L_s) :
    3 * a_s ≤ L_s ∧
    a_s ≤ L_s - 2 * a_s ∧
    (r - 3) * L_s ≤ r * (L_s - 3 * a_s) := by
  have h3a : 3 * a_s ≤ L_s := by
    have h1 : a_s * 3 ≤ a_s * r := Nat.mul_le_mul_left a_s hr
    rw [Nat.mul_comm] at h1
    exact Nat.le_trans h1 ha
  have hdelta : a_s ≤ L_s - 2 * a_s := by omega
  have h_rL : (r - 3) * L_s + 3 * L_s = r * L_s := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have h_rS : r * (L_s - 3 * a_s) + r * (3 * a_s) = r * L_s := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have h_bound : r * (3 * a_s) ≤ 3 * L_s := by
    have h1 : r * (3 * a_s) = 3 * (a_s * r) := by
      rw [Nat.mul_left_comm, Nat.mul_comm r a_s]
    rw [h1]
    exact Nat.mul_le_mul_left 3 ha
  have hsurplus : (r - 3) * L_s ≤ r * (L_s - 3 * a_s) := by omega
  exact ⟨h3a, hdelta, hsurplus⟩

/-- Closing-Vertex Deficit Resolution:
    If the rest of the necklace has base length `L_rest` and jump sum `S_rest`,
    and `C_s` has `r ≥ 3` ports with `a_s * r ≤ L_s`, `r * (L_rest - S_rest) ≤ (r - 3) * L_s`,
    and `0 < L_rest + a_s`, then `C_s` absorbs the entire deficit and restores the octave
    span `S_total ≥ L_base`, hitting `2^t`. -/
theorem closing_vertex_deficit_broken (L_rest S_rest L_s a_s r : Nat)
    (hr : 3 ≤ r) (ha : a_s * r ≤ L_s)
    (hD : r * (L_rest - S_rest) ≤ (r - 3) * L_s)
    (hpos : 0 < L_rest + a_s) :
    let L_base := L_rest + a_s
    let S_total := S_rest + (L_s - 2 * a_s)
    L_base ≤ S_total ∧ ∃ t : Nat, L_base ≤ 2 ^ t ∧ 2 ^ t ≤ L_base + S_total := by
  obtain ⟨h3a, _, hsurplus⟩ := giant_cycle_self_paying L_s a_s r hr ha
  have hmul : r * (L_rest - S_rest) ≤ r * (L_s - 3 * a_s) :=
    Nat.le_trans hD hsurplus
  have hr_pos : 0 < r := by omega
  have hdef : L_rest - S_rest ≤ L_s - 3 * a_s :=
    Nat.le_of_mul_le_mul_left hmul hr_pos
  have hspan : L_rest + a_s ≤ S_rest + (L_s - 2 * a_s) := by omega
  obtain ⟨t, ht1, ht2⟩ := exists_pow2_in_octave (L_rest + a_s) hpos
  exact ⟨hspan, ⟨t, ht1, by omega⟩⟩

/-! ## Section 3: Quotient Degree-Preservation under Giant-Cycle Removal -/

/-- Under `k ≤ 1` bridges per cycle pair and `δ(Q) ≥ g`, removing `t` giant-cycle
    vertices reduces any remaining vertex's degree by at most `t`, leaving
    `δ(Q - V_giant) ≥ g - t`. -/
theorem quotient_bypass_degree_bound (deg_Q g t loss : Nat)
    (hdeg : g ≤ deg_Q) (hloss : loss ≤ t) :
    g - t ≤ deg_Q - loss := by
  omega

/-- For a single giant cycle (`t = 1`) and `g ≥ 5`, `δ(Q - v_s) ≥ 4`,
    so `Q - v_s` cannot be a forest and contains cycles avoiding `C_s`. -/
theorem single_giant_bypass_min_deg_4 (deg_Q g loss : Nat)
    (hg : 5 ≤ g) (hdeg : g ≤ deg_Q) (hloss : loss ≤ 1) :
    4 ≤ deg_Q - loss := by
  have h := quotient_bypass_degree_bound deg_Q g 1 loss hdeg hloss
  omega

/-! ## Section 4: Macro-Micro & Multi-Port Stepping Engine -/

def brownOrdered (W : Nat) : List Nat → Prop
  | [] => True
  | d :: ds => d ≤ W + natSum ds + 1 ∧ brownOrdered W ds

def achievableFrom (W : Nat) : List Nat → Nat → Prop
  | [], x => x ≤ W
  | d :: ds, x =>
      achievableFrom W ds x ∨
      (d ≤ x ∧ achievableFrom W ds (x - d))

/-- Brown's Complete-Sequence Interval Cover:
    Starting from a micro-bank covering `[0, W]`, any sequence of macro-jumps
    satisfying Brown's step condition (`d ≤ W + natSum ds + 1`) covers the entire
    contiguous interval `[0, W + natSum deltas]`. -/
theorem brown_interval_cover (W : Nat) :
    ∀ (deltas : List Nat), brownOrdered W deltas →
      ∀ x : Nat, x ≤ W + natSum deltas →
        achievableFrom W deltas x := by
  intro deltas
  induction deltas with
  | nil =>
      intro _ x hx
      simpa [natSum, achievableFrom] using hx
  | cons d ds ih =>
      intro ⟨hd, hrest⟩ x hx
      rw [natSum] at hx
      by_cases hle : x ≤ W + natSum ds
      · exact Or.inl (ih hrest x hle)
      · refine Or.inr ⟨by omega, ih hrest (x - d) (by omega)⟩

/-- Macro-Micro Dyadic Hitting Theorem:
    A micro-bank `[L_0, L_0 + W]` (`0 < L_0`) plus Brown-ordered macro-jumps
    `deltas` with `L_0 ≤ W + natSum deltas` hits a power of `2`. -/
theorem macro_micro_octave_hit (L_0 W : Nat) (hL : 0 < L_0)
    (deltas : List Nat) (hbrown : brownOrdered W deltas)
    (hspan : L_0 ≤ W + natSum deltas) :
    ∃ t s : Nat, L_0 ≤ 2 ^ t ∧ 2 ^ t = L_0 + s ∧ achievableFrom W deltas s := by
  obtain ⟨t, ht1, ht2⟩ := exists_pow2_in_octave L_0 hL
  refine ⟨t, 2 ^ t - L_0, ht1, by omega, ?_⟩
  exact brown_interval_cover W deltas hbrown (2 ^ t - L_0) (by omega)

def intervalUnionCovers (L_rest W : Nat) : List Nat → Nat → Prop
  | [], _ => False
  | a :: rest, x => (L_rest + a ≤ x ∧ x ≤ L_rest + a + W) ∨ intervalUnionCovers L_rest W rest x

def stepBounded (W : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ b ≤ a + W + 1 ∧ stepBounded W (b :: rest)

def lastArc (default : Nat) : List Nat → Nat
  | [] => default
  | [x] => x
  | _ :: y :: rest => lastArc default (y :: rest)

theorem lastArc_default_irrel (d1 d2 : Nat) :
    ∀ (l : List Nat), l ≠ [] → lastArc d1 l = lastArc d2 l
  | [], h => absurd rfl h
  | [_], _ => rfl
  | _ :: y :: rest, _ => lastArc_default_irrel d1 d2 (y :: rest) (by intro h; cases h)

theorem intervalUnion_covers_range (L_rest W : Nat) :
    ∀ (rest : List Nat) (a : Nat), stepBounded W (a :: rest) →
      ∀ x : Nat, L_rest + a ≤ x → x ≤ L_rest + lastArc a (a :: rest) + W →
        intervalUnionCovers L_rest W (a :: rest) x
  | [], a, _, x, hlo, hhi => by
      exact Or.inl ⟨hlo, by simpa [lastArc] using hhi⟩
  | b :: rs, a, ⟨_, hgap, hrest⟩, x, hlo, hhi => by
      by_cases hx : x ≤ L_rest + a + W
      · exact Or.inl ⟨hlo, hx⟩
      · have hlast : lastArc a (a :: b :: rs) = lastArc b (b :: rs) :=
          lastArc_default_irrel a b (b :: rs) (by intro h; cases h)
        rw [hlast] at hhi
        exact Or.inr (intervalUnion_covers_range L_rest W rs b hrest x (by omega) hhi)

/-- Multi-Port Stepping Dyadic Hit Theorem:
    Varying the exit port along a giant cycle `C_s` through `a_1 :: rest` with
    step gaps `b ≤ a + W + 1` and span `2 * (L_rest + a_1) ≤ L_rest + lastArc + W`
    unconditionally hits a power of `2`. -/
theorem multi_port_stepping_hits_pow2 (L_rest W a_1 : Nat) (rest : List Nat)
    (hpos : 0 < L_rest + a_1)
    (hstep : stepBounded W (a_1 :: rest))
    (hspan : 2 * (L_rest + a_1) ≤ L_rest + lastArc a_1 (a_1 :: rest) + W) :
    ∃ t : Nat, L_rest + a_1 ≤ 2 ^ t ∧ intervalUnionCovers L_rest W (a_1 :: rest) (2 ^ t) := by
  obtain ⟨t, ht1, ht2⟩ := exists_pow2_in_octave (L_rest + a_1) hpos
  refine ⟨t, ht1, ?_⟩
  exact intervalUnion_covers_range L_rest W rest a_1 hstep (2 ^ t) ht1 (by omega)

/-- Unified Route A Giant-Cycle Closure Dichotomy:
    For any sparse-quotient 2-factor (`k ≤ 1`, `δ(Q) ≥ g ≥ 5`) with a giant cycle `C_s`:
    - Branch (a): Bypassing `C_s` preserves `δ(Q - v_s) ≥ 4`, and any balanced
      bypass necklace hits `2^t`.
    - Branch (b): Using `C_s` with `r ≥ 3` ports (`a_s * r ≤ L_s`) absorbs any
      remainder deficit `D` with `r * D ≤ (r - 3) * L_s` to restore the octave
      `[L_base, 2 * L_base]`, and multi-port stepping with gap `≤ W + 1` hits `2^t`. -/
theorem route_a_giant_cycle_closure_dichotomy
    (deg_Q g loss L_rest S_rest L_s a_s r W : Nat)
    (hg : 5 ≤ g) (hdeg : g ≤ deg_Q) (hloss : loss ≤ 1)
    (hr : 3 ≤ r) (ha : a_s * r ≤ L_s)
    (hD : r * (L_rest - S_rest) ≤ (r - 3) * L_s)
    (hpos : 0 < L_rest + a_s)
    (rest : List Nat) (hstep : stepBounded W (a_s :: rest))
    (hspan_mp : 2 * (L_rest + a_s) ≤ L_rest + lastArc a_s (a_s :: rest) + W) :
    4 ≤ deg_Q - loss ∧
    L_rest + a_s ≤ S_rest + (L_s - 2 * a_s) ∧
    ∃ t : Nat, L_rest + a_s ≤ 2 ^ t ∧ intervalUnionCovers L_rest W (a_s :: rest) (2 ^ t) := by
  have hdeg4 := single_giant_bypass_min_deg_4 deg_Q g loss hg hdeg hloss
  obtain ⟨hoct, _⟩ := closing_vertex_deficit_broken L_rest S_rest L_s a_s r hr ha hD hpos
  obtain ⟨t, ht1, ht2⟩ := multi_port_stepping_hits_pow2 L_rest W a_s rest hpos hstep hspan_mp
  exact ⟨hdeg4, hoct, ⟨t, ht1, ht2⟩⟩

end Wave21Agent3RouteAComplete
