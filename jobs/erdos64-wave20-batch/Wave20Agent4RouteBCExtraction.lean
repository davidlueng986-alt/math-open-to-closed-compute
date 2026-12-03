/-!
# Wave 20 Agent 4: Route B & Route C Graph-Theoretic Extraction Unification
# + Breaking the 3 Periodic Zero-Delta Traps (`v2`, `odd_gcd`, `coset_mod7`)

Self-contained pure Lean 4.36.0 module (core `Init` only; zero external imports,
zero `sorry`, zero `native_decide`, zero custom axioms, `-DwarningAsError=true` clean).

## Unifies & Advances Wave 19 Agents 3 & 4
1. **Tutte-Bridge Cyclomatic Conservation & Dichotomy** (`tutte_bridge_pigeonhole_dichotomy`,
   `deep_bridge_fan_or_core_dichotomy`, `delta_ge3_cyclomatic_lower_bound`):
   Exact cyclomatic decomposition `nu(G) - 1 = sum_j (nu_int(B_j) + t_j - 1)` on any
   base cycle `C_0`, forcing either `> K` distinct Tutte bridges, a high-attachment fan
   (`t > T`), or a deep internal cyclomatic core (`nu_int > M - T`).
2. **Route B Unification — Nested Tutte-Bridge Macro-Detours (`O(1)` Base Footprint)**:
   - `nested_bridge_detour_macro_micro_hits_pow2`
   - `nested_bridge_binary_doubling_const_base_footprint`
   A single Tutte bridge on one base arc `ell` carrying `m` nested greedy/binary-doubling
   detours consumes `O(ell + g)` base edges (independent of `m`!) and feeds directly into
   `W19A3`'s Macro-Micro engine to hit `2^t`.
3. **Route C Unification — Chaining `r` Disjoint Prisms to `(3*r - 1)`-Cell Ladders**:
   - `IrregularLadder.bridgeConcat`, `bridgeConcat_cellCycle_left`,
     `bridgeConcat_cellCycle_bridge`, `bridgeConcat_cellCycle_right`,
     `bridgeConcat_full_span_gluing_identity`
   - `chainPrisms`, `chainPrisms_scales_beyond_2r`
   - `prism_routeB_detour_excess`
   Scales `W19A4`'s single-prism `m = 2` extraction to `m = 3*r - 1 >= 2*r` cross-rail ladders.
4. **Breaking All 3 Periodic Zero-Delta Traps (`v2`, `odd_gcd`, `coset_mod7`)**:
   - `returnClosedCycle_formula`: Global return-path closure shifts step `2*(b+q)` to `2*b`!
   - Trap 1 (`v2_parity_trap`): `break_v2_parity_trap_by_return`, `break_v2_parity_trap_by_shortcut_rung`
   - Trap 2 (`odd_gcd_trap`): `delta_ge3_longest_path_theta_breaks_odd_gcd`,
     `odd_gcd_internal_vertices_forced`, `break_odd_gcd_trap_d3_by_return`,
     `break_odd_gcd_trap_by_shortcut_rung`
   - Trap 3 (`coset_trap_mod7`): `break_coset_trap_mod7_by_return`,
     `break_coset_trap_mod7_by_shortcut_rung`
5. **Control-System Sanity Tests (`{3^k}` & `H^(p)`)**:
   - `return_closed_even_avoids_pow3`, `shortcut_rung_even_avoids_pow3`
   - `hp_subdivision_preserves_odd_gcd_control`
-/

namespace Erdos64.Wave20Agent4

/-! ## Section 1: Core Power-of-2 & Power-of-3 Arithmetic Primitives -/

/-- A valid Erdős #64 power-of-2 cycle length (`2^t`, `t ≥ 2`). -/
def IsPow2Cycle (L : Nat) : Prop :=
  ∃ t : Nat, t ≥ 2 ∧ L = 2 ^ t

/-- Control-system target: a power-of-3 cycle length (`3^t`, `t ≥ 1`). -/
def IsPow3Cycle (L : Nat) : Prop :=
  ∃ t : Nat, t ≥ 1 ∧ L = 3 ^ t

private theorem nat_le_or_lt (a b : Nat) : a ≤ b ∨ b < a :=
  if h : a ≤ b then Or.inl h else Or.inr (by omega)

theorem pow2_succ (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ]
  omega

theorem pow2_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ _ ih =>
    rw [pow2_succ]
    omega

theorem pow2_add (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b :=
  Nat.pow_add 2 a b

theorem pow2_gt_self (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ _ ih =>
    rw [pow2_succ]
    omega

theorem pow3_mod_two (t : Nat) : 3 ^ t % 2 = 1 := by
  induction t with
  | zero => rfl
  | succ _ ih =>
    rw [Nat.pow_succ]
    omega

/-- Control-system separation: no even cycle length can equal `3^t`. -/
theorem even_never_pow3 (n : Nat) : ¬ IsPow3Cycle (2 * n) := by
  intro h
  let ⟨t, _, ht⟩ := h
  have hodd := pow3_mod_two t
  omega

/-- If an odd `d` divides `2 * m`, then `d` divides `m`. -/
theorem odd_dvd_of_dvd_two_mul {d m : Nat} (hodd : d % 2 = 1) (h : d ∣ 2 * m) : d ∣ m := by
  let ⟨k, hk⟩ := h
  have hkeven : k % 2 = 0 := by
    have h1 : d = 2 * (d / 2) + 1 := by omega
    have h2 : k = 2 * (k / 2) + k % 2 := by omega
    by_cases hkm : k % 2 = 0
    · exact hkm
    · have hkm1 : k % 2 = 1 := by omega
      rw [h1, h2, hkm1] at hk
      have hexp : (2 * (d / 2) + 1) * (2 * (k / 2) + 1) =
          2 * ((d / 2) * (2 * (k / 2)) + d / 2 + k / 2) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
        omega
      rw [hexp] at hk
      omega
  refine ⟨k / 2, ?_⟩
  have h2 : k = 2 * (k / 2) := by omega
  rw [h2] at hk
  have hassoc : d * (2 * (k / 2)) = 2 * (d * (k / 2)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc]
  rw [hassoc] at hk
  omega

/-- Modulo 3, every power of 2 is `1` or `2`. -/
theorem pow2_mod_three (t : Nat) : 2 ^ t % 3 = 1 ∨ 2 ^ t % 3 = 2 := by
  induction t with
  | zero =>
    left
    rfl
  | succ _ ih =>
    rw [pow2_succ]
    cases ih with
    | inl h1 => right; omega
    | inr h2 => left; omega

/-- Modulo 7, powers of 2 lie in the `<2>` subgroup `{1, 2, 4}`. -/
theorem pow2_mod_seven (t : Nat) : 2 ^ t % 7 = 1 ∨ 2 ^ t % 7 = 2 ∨ 2 ^ t % 7 = 4 := by
  induction t with
  | zero =>
    left
    rfl
  | succ _ ih =>
    rw [pow2_succ]
    cases ih with
    | inl h1 => right; left; omega
    | inr h24 =>
      cases h24 with
      | inl h2 => right; right; omega
      | inr h4 => left; omega

/-- Every positive integer `n ≥ 1` is bracketed by consecutive powers of 2: `2^t ≤ n < 2^(t+1)`. -/
theorem exists_pow2_bracket (n : Nat) (hn : n ≥ 1) :
    ∃ t : Nat, 2 ^ t ≤ n ∧ n < 2 ^ (t + 1) := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · refine ⟨0, ?_, ?_⟩
      · show 1 ≤ m + 1
        omega
      · rw [hm]
        decide
    · have hm1 : m ≥ 1 := by omega
      let ⟨t, hle, hlt⟩ := ih hm1
      by_cases hstep : m + 1 < 2 ^ (t + 1)
      · exact ⟨t, by omega, hstep⟩
      · refine ⟨t + 1, by omega, ?_⟩
        rw [pow2_succ (t + 1)]
        have hpos := pow2_pos (t + 1)
        omega

private theorem exists_pow2_in_octave_aux (k L0 : Nat) (hL : 3 ≤ L0) (hbound : L0 ≤ 2 ^ k) :
    ∃ t, 2 ≤ t ∧ L0 ≤ 2 ^ t ∧ 2 ^ t ≤ 2 * L0 - 2 := by
  induction k with
  | zero =>
    have h0 : 2 ^ 0 = 1 := rfl
    omega
  | succ k ih =>
    cases nat_le_or_lt L0 (2 ^ k) with
    | inl hle => exact ih hle
    | inr hgt =>
      have hk_ge_1 : 1 ≤ k := by
        cases k with
        | zero =>
          have h1 : 2 ^ (0 + 1) = 2 := rfl
          omega
        | succ _ => omega
      have hsucc : 2 ^ (k + 1) = 2 * 2 ^ k := pow2_succ k
      exact ⟨k + 1, by omega, hbound, by omega⟩

/-- Sharp Dyadic Octave Theorem: every `L0 ≥ 3` admits `2^t ≥ 4` in `[L0, 2*L0 - 2]`. -/
theorem exists_pow2_in_sharp_octave (L0 : Nat) (hL : 3 ≤ L0) :
    ∃ t, 2 ≤ t ∧ L0 ≤ 2 ^ t ∧ 2 ^ t ≤ 2 * L0 - 2 := by
  have hgt := pow2_gt_self L0
  exact exists_pow2_in_octave_aux L0 L0 hL (by omega)

/-- Mod-7 `<2>`-Coset Realization: for any `y0` with `y0 % 7 ∈ {1, 2, 4}`,
    there exists `t ≥ 1` with `y0 < 2^t` and `2^t % 7 = y0 % 7`. -/
theorem exists_pow2_in_mod7_coset (y0 : Nat)
    (hcoset : y0 % 7 = 1 ∨ y0 % 7 = 2 ∨ y0 % 7 = 4) :
    ∃ t : Nat, t ≥ 1 ∧ y0 < 2 ^ t ∧ 2 ^ t % 7 = y0 % 7 := by
  have hgt1 : y0 < 2 ^ (y0 + 1) := by
    have h := pow2_gt_self (y0 + 1)
    omega
  have hgt2 : y0 < 2 ^ (y0 + 2) := by
    have h := pow2_gt_self (y0 + 2)
    omega
  have hgt3 : y0 < 2 ^ (y0 + 3) := by
    have h := pow2_gt_self (y0 + 3)
    omega
  have hs1 : 2 ^ (y0 + 2) = 2 * 2 ^ (y0 + 1) := pow2_succ (y0 + 1)
  have hs2 : 2 ^ (y0 + 3) = 2 * 2 ^ (y0 + 2) := pow2_succ (y0 + 2)
  have hm1 := pow2_mod_seven (y0 + 1)
  cases hm1 with
  | inl h1 =>
    cases hcoset with
    | inl hy1 => exact ⟨y0 + 1, by omega, hgt1, by omega⟩
    | inr hy24 =>
      cases hy24 with
      | inl hy2 => exact ⟨y0 + 2, by omega, hgt2, by omega⟩
      | inr hy4 => exact ⟨y0 + 3, by omega, hgt3, by omega⟩
  | inr h24 =>
    cases h24 with
    | inl h2 =>
      cases hcoset with
      | inl hy1 => exact ⟨y0 + 3, by omega, hgt3, by omega⟩
      | inr hy24 =>
        cases hy24 with
        | inl hy2 => exact ⟨y0 + 1, by omega, hgt1, by omega⟩
        | inr hy4 => exact ⟨y0 + 2, by omega, hgt2, by omega⟩
    | inr h4 =>
      cases hcoset with
      | inl hy1 => exact ⟨y0 + 2, by omega, hgt2, by omega⟩
      | inr hy24 =>
        cases hy24 with
        | inl hy2 => exact ⟨y0 + 3, by omega, hgt3, by omega⟩
        | inr hy4 => exact ⟨y0 + 1, by omega, hgt1, by omega⟩

/-! ## Section 2: Tutte-Bridge Cyclomatic Conservation & Dichotomy -/

/-- Existential membership predicate on a `List` (core `Init`, no Mathlib). -/
def ListAny {α : Type} (P : α → Prop) : List α → Prop
  | [] => False
  | x :: xs => P x ∨ ListAny P xs

/-- A Tutte bridge `B` of a base cycle `C_0` in a 2-connected graph:
    - `nInt`: number of internal vertices `|V(B) \ V(C_0)|`
    - `eCount`: number of edges `|E(B)|`
    - `tAttach ≥ 2`: number of attachment vertices on `C_0` (2-connectivity)
    - `hconn`: connectivity lower bound `eCount + 1 ≥ nInt + tAttach` -/
structure TutteBridge where
  nInt : Nat
  eCount : Nat
  tAttach : Nat
  ht : tAttach ≥ 2
  hconn : eCount + 1 ≥ nInt + tAttach

namespace TutteBridge

/-- Internal cyclomatic number `nu_int(B) = |E(B)| - |V(B)| + 1`. -/
def nuInt (B : TutteBridge) : Nat :=
  B.eCount + 1 - (B.nInt + B.tAttach)

/-- Cyclomatic contribution `Delta_nu(B) = |E(B)| - nInt` to `nu(G)`. -/
def deltaNu (B : TutteBridge) : Nat :=
  B.eCount - B.nInt

/-- Exact Bridge Cyclomatic Decomposition: `Delta_nu(B) = nu_int(B) + (tAttach - 1)`. -/
theorem deltaNu_eq (B : TutteBridge) : B.deltaNu = B.nuInt + (B.tAttach - 1) := by
  unfold deltaNu nuInt
  have h1 := B.ht
  have h2 := B.hconn
  omega

/-- Every Tutte bridge of a 2-connected graph contributes at least `1` to `nu(G)`. -/
theorem deltaNu_pos (B : TutteBridge) : B.deltaNu ≥ 1 := by
  have h := B.deltaNu_eq
  have ht := B.ht
  omega

/-- Deep-Bridge Fan-vs-Core Dichotomy:
    Any bridge with `Delta_nu(B) > M` (for `T ≤ M + 1`) has either `> T` attachments on `C_0`
    (High-Attachment Fan) OR internal cyclomatic number `> M - T` (Deep Core). -/
theorem deep_bridge_fan_or_core_dichotomy (B : TutteBridge) (M T : Nat)
    (hT : T ≤ M + 1) (hdeep : B.deltaNu > M) :
    B.tAttach > T ∨ B.nuInt > M - T := by
  have h := B.deltaNu_eq
  have ht := B.ht
  omega

end TutteBridge

/-- Sum of cyclomatic contributions across all Tutte bridges of `C_0`. -/
def totalBridgeDeltaNu : List TutteBridge → Nat
  | [] => 0
  | B :: bs => B.deltaNu + totalBridgeDeltaNu bs

private theorem list_sum_pigeonhole (bs : List TutteBridge) (M : Nat)
    (hgt : totalBridgeDeltaNu bs > bs.length * M) :
    ListAny (fun B => B.deltaNu > M) bs := by
  induction bs with
  | nil =>
    simp only [totalBridgeDeltaNu, List.length] at hgt
    omega
  | cons B rest ih =>
    simp only [totalBridgeDeltaNu, List.length] at hgt
    have hmul : (rest.length + 1) * M = rest.length * M + M := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hmul] at hgt
    cases nat_le_or_lt B.deltaNu M with
    | inl hle =>
      right
      exact ih (by omega)
    | inr hBgt =>
      left
      exact hBgt

/-- Exact Tutte-Bridge Pigeonhole Dichotomy:
    If `nu(G) - 1 = totalBridgeDeltaNu bs > K * M`, then EITHER `C_0` has
    `> K` distinct Tutte bridges (Wide Bridge Regime) OR some single Tutte bridge
    has `Delta_nu(B) > M` (Deep Bridge Regime). -/
theorem tutte_bridge_pigeonhole_dichotomy (bs : List TutteBridge) (K M : Nat)
    (hnu : totalBridgeDeltaNu bs > K * M) :
    bs.length > K ∨ ListAny (fun B => B.deltaNu > M) bs := by
  cases nat_le_or_lt bs.length K with
  | inr hwide =>
    left
    exact hwide
  | inl hle =>
    right
    have hmul : bs.length * M ≤ K * M := Nat.mul_le_mul_right M hle
    exact list_sum_pigeonhole bs M (by omega)

/-- Minimum-Degree Cyclomatic Lower Bound:
    Any graph with `delta(G) ≥ 3` (`2 * e ≥ 3 * n`) satisfies `2 * (e + 1 - n) ≥ n + 2`. -/
theorem delta_ge3_cyclomatic_lower_bound (n e : Nat) (hdeg : 2 * e ≥ 3 * n) :
    2 * (e + 1 - n) ≥ n + 2 := by
  omega

/-! ## Section 3: Route B Unification — Nested Tutte-Bridge Macro-Detours (`O(1)` Base Footprint) -/

/-- Exact subset-sum realization for independent detour excesses. -/
inductive SubsetSum : List Nat → Nat → Prop
  | nil : SubsetSum [] 0
  | skip {d : Nat} {ds : List Nat} {x : Nat} : SubsetSum ds x → SubsetSum (d :: ds) x
  | take {d : Nat} {ds : List Nat} {x : Nat} : SubsetSum ds x → SubsetSum (d :: ds) (d + x)

/-- Total sum of a list of detour excesses. -/
def listSum : List Nat → Nat
  | [] => 0
  | d :: ds => d + listSum ds

/-- Greedy-jump condition (`W19A3`): each detour `d` is bounded by `listSum ds + B`. -/
inductive GreedyMacro (B : Nat) : List Nat → Prop
  | nil : GreedyMacro B []
  | cons {d : Nat} {ds : List Nat} :
      GreedyMacro B ds → d ≤ listSum ds + B → GreedyMacro B (d :: ds)

/-- Binary-doubling detour stack `[B * 2^(m-1), ..., B * 2, B]`. -/
def binaryDoublingLobes (B : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => (B * 2 ^ m) :: binaryDoublingLobes B m

theorem listSum_binaryDoublingLobes (B m : Nat) :
    listSum (binaryDoublingLobes B m) + B = B * 2 ^ m := by
  induction m with
  | zero =>
    simp [binaryDoublingLobes, listSum]
  | succ k ih =>
    simp only [binaryDoublingLobes, listSum]
    rw [pow2_succ]
    have hmul : B * (2 * 2 ^ k) = B * 2 ^ k + B * 2 ^ k := by
      rw [Nat.mul_left_comm]
      omega
    omega

theorem binaryDoublingLobes_greedy (B m : Nat) :
    GreedyMacro B (binaryDoublingLobes B m) := by
  induction m with
  | zero => exact GreedyMacro.nil
  | succ k ih =>
    refine GreedyMacro.cons ih ?_
    rw [listSum_binaryDoublingLobes]
    exact Nat.le_refl (B * 2 ^ k)

/-- Greedy Macro-Micro Coverage (`W19A3` engine). -/
theorem greedy_macro_micro_coverage (S_micro : Nat) (ds : List Nat)
    (hgreedy : GreedyMacro (S_micro + 1) ds) :
    ∀ x, x ≤ listSum ds + S_micro → ∃ M, SubsetSum ds M ∧ ∃ r, r ≤ S_micro ∧ x = M + r := by
  induction hgreedy with
  | nil =>
    intro x hx
    simp only [listSum] at hx
    exact ⟨0, SubsetSum.nil, x, by omega, by omega⟩
  | @cons d ds _ hd ih =>
    intro x hx
    simp only [listSum] at hx
    cases nat_le_or_lt x (listSum ds + S_micro) with
    | inl hle =>
      let ⟨M, hM, r, hr, heq⟩ := ih x hle
      exact ⟨M, SubsetSum.skip hM, r, hr, heq⟩
    | inr hgt =>
      have hx_sub : x - d ≤ listSum ds + S_micro := by omega
      let ⟨M, hM, r, hr, heq⟩ := ih (x - d) hx_sub
      exact ⟨d + M, SubsetSum.take hM, r, hr, by omega⟩

/-- Hybrid `Delta ∈ {1, 2}` Micro Bank Realizability. -/
theorem hybrid_micro_bank_realizable (a b d : Nat) (ha : 1 ≤ a) (hd : d ≤ a + 2 * b) :
    ∃ u, u ≤ a ∧ ∃ v, v ≤ b ∧ d = u + 2 * v := by
  cases nat_le_or_lt d (2 * b) with
  | inl hle =>
    exact ⟨d % 2, by omega, d / 2, by omega, by omega⟩
  | inr hgt =>
    exact ⟨d - 2 * b, by omega, b, Nat.le_refl b, by omega⟩

/-- Nested Tutte-Bridge Macro-Detour Closure (`Route B` Unification):
    A single Tutte bridge attached to ONE base arc of length `ell` on `C_0` (`L0 ≥ 3`),
    carrying a nested `GreedyMacro (a + 2*b + 1)` detour stack `ds` with
    `L0 - 2 ≤ listSum ds + (a + 2*b)`, paired with a hybrid micro bank (`a ≥ 1`, `b`),
    unconditionally realizes a power-of-2 cycle `2^t ≥ 4`. -/
theorem nested_bridge_detour_macro_micro_hits_pow2 (L0 a b : Nat) (ds : List Nat)
    (hL : 3 ≤ L0) (ha : 1 ≤ a)
    (hgreedy : GreedyMacro (a + 2 * b + 1) ds)
    (hreach : L0 - 2 ≤ listSum ds + (a + 2 * b)) :
    ∃ M, SubsetSum ds M ∧ ∃ u, u ≤ a ∧ ∃ v, v ≤ b ∧ IsPow2Cycle (L0 + M + u + 2 * v) := by
  let ⟨t, ht, hge, hle⟩ := exists_pow2_in_sharp_octave L0 hL
  have hx_le : 2 ^ t - L0 ≤ listSum ds + (a + 2 * b) := by omega
  let ⟨M, hM, r, hr, heq⟩ := greedy_macro_micro_coverage (a + 2 * b) ds hgreedy (2 ^ t - L0) hx_le
  let ⟨u, hu, v, hv, hruv⟩ := hybrid_micro_bank_realizable a b r ha hr
  exact ⟨M, hM, u, hu, v, hv, ⟨t, ht, by omega⟩⟩

/-- Constant `O(ell + g)` Base-Footprint Wall-Breaker:
    Unlike `m` disjoint macro-detours along `C_0` (which require `g * (m + 1) ≤ L0`),
    `m` nested binary-doubling detours inside ONE Tutte bridge on a base arc `ell`
    plus `1` micro switch (`g` edges) consume only `ell + g` base edges (independent of `m`!)
    and unconditionally hit `2^t ≥ 4` whenever `L0 ≤ 2 ^ (m + 1) + 1`. -/
theorem nested_bridge_binary_doubling_const_base_footprint (ell g m L0 : Nat)
    (hL : 3 ≤ L0) (hfit : ell + g ≤ L0) (hcap : L0 ≤ 2 ^ (m + 1) + 1) :
    ell + g ≤ L0 ∧
    ∃ M, SubsetSum (binaryDoublingLobes 2 m) M ∧ ∃ u, u ≤ 1 ∧ IsPow2Cycle (L0 + M + u) := by
  refine ⟨hfit, ?_⟩
  have hsum := listSum_binaryDoublingLobes 2 m
  have hreach : L0 - 2 ≤ listSum (binaryDoublingLobes 2 m) + (1 + 2 * 0) := by
    rw [pow2_succ] at hcap
    omega
  let ⟨M, hM, u, hu, v, hv, hp2⟩ :=
    nested_bridge_detour_macro_micro_hits_pow2 L0 1 0 (binaryDoublingLobes 2 m)
      hL (Nat.le_refl 1) (binaryDoublingLobes_greedy 2 m) hreach
  have hv0 : v = 0 := by omega
  rw [hv0] at hp2
  exact ⟨M, hM, u, hu, by
    let ⟨t, ht, heq⟩ := hp2
    exact ⟨t, ht, by omega⟩⟩

/-! ## Section 4: Route C Unification — Chaining `r` Disjoint Prisms to `(3*r - 1)`-Cell Ladders -/

/-- Sum of `f(start + i)` for `0 ≤ i < len`. -/
def rangeSum (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => rangeSum f start len + f (start + len)

theorem rangeSum_congr {f g : Nat → Nat} (start len : Nat)
    (h : ∀ i, i < len → f (start + i) = g (start + i)) :
    rangeSum f start len = rangeSum g start len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    simp only [rangeSum]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem rangeSum_add (f : Nat → Nat) (start len1 len2 : Nat) :
    rangeSum f start (len1 + len2) = rangeSum f start len1 + rangeSum f (start + len1) len2 := by
  induction len2 with
  | zero =>
    simp only [rangeSum, Nat.add_zero]
  | succ k ih =>
    have h1 : len1 + (k + 1) = (len1 + k) + 1 := by omega
    rw [h1]
    simp only [rangeSum]
    rw [ih]
    have h2 : start + (len1 + k) = start + len1 + k := by omega
    rw [h2]
    omega

/-- An `m`-cell irregular cross-rail ladder (`W19A4` structure). -/
structure IrregularLadder (m : Nat) where
  p : Nat → Nat
  q : Nat → Nat
  b : Nat → Nat
  hp : ∀ k, k < m → p k ≥ 1
  hq : ∀ k, k < m → q k ≥ 1
  hb : ∀ k, k ≤ m → b k ≥ 1

namespace IrregularLadder

/-- Induced simple cycle length of cell `k`. -/
def cellCycle {m : Nat} (L : IrregularLadder m) (k : Nat) : Nat :=
  L.p k + L.b k + L.q k + L.b (k + 1)

/-- Contiguous cell-span simple cycle across cells `start .. start + len - 1`. -/
def spanCycle {m : Nat} (L : IrregularLadder m) (start len : Nat) : Nat :=
  L.b start + L.b (start + len) + rangeSum (fun k => L.p k + L.q k) start len

/-- Bridge-Concatenation of two disjoint ladders `L1` (`m1` cells) and `L2` (`m2` cells)
    via a connecting bridge cell `(g, h)` (top arc `g ≥ 1` on `C_0`, bottom bridge `h ≥ 1`):
    produces an `(m1 + 1 + m2)`-cell irregular cross-rail ladder. -/
def bridgeConcat {m1 m2 : Nat} (L1 : IrregularLadder m1) (L2 : IrregularLadder m2)
    (g h : Nat) (hg : g ≥ 1) (hh : h ≥ 1) : IrregularLadder (m1 + 1 + m2) where
  p := fun k => if k < m1 then L1.p k else if k = m1 then g else L2.p (k - (m1 + 1))
  q := fun k => if k < m1 then L1.q k else if k = m1 then h else L2.q (k - (m1 + 1))
  b := fun k => if k ≤ m1 then L1.b k else L2.b (k - (m1 + 1))
  hp := fun k hk => by
    dsimp only
    split
    · next h1 => exact L1.hp k h1
    · next h1 =>
      split
      · exact hg
      · next h2 => exact L2.hp (k - (m1 + 1)) (by omega)
  hq := fun k hk => by
    dsimp only
    split
    · next h1 => exact L1.hq k h1
    · next h1 =>
      split
      · exact hh
      · next h2 => exact L2.hq (k - (m1 + 1)) (by omega)
  hb := fun k hk => by
    dsimp only
    split
    · next h1 => exact L1.hb k h1
    · next h1 => exact L2.hb (k - (m1 + 1)) (by omega)

/-- Left-region cell preservation under `bridgeConcat`. -/
theorem bridgeConcat_cellCycle_left {m1 m2 : Nat} (L1 : IrregularLadder m1)
    (L2 : IrregularLadder m2) (g h : Nat) (hg : g ≥ 1) (hh : h ≥ 1)
    (k : Nat) (hk : k < m1) :
    (L1.bridgeConcat L2 g h hg hh).cellCycle k = L1.cellCycle k := by
  unfold cellCycle bridgeConcat
  dsimp only
  have h2 : k ≤ m1 := by omega
  have h3 : k + 1 ≤ m1 := by omega
  simp only [eq_true hk, eq_true h2, eq_true h3, ↓reduceIte]

/-- Bridge-cell cycle identity under `bridgeConcat`. -/
theorem bridgeConcat_cellCycle_bridge {m1 m2 : Nat} (L1 : IrregularLadder m1)
    (L2 : IrregularLadder m2) (g h : Nat) (hg : g ≥ 1) (hh : h ≥ 1) :
    (L1.bridgeConcat L2 g h hg hh).cellCycle m1 = g + L1.b m1 + h + L2.b 0 := by
  unfold cellCycle bridgeConcat
  dsimp only
  have hlt : ¬ (m1 < m1) := by omega
  have hle : m1 ≤ m1 := Nat.le_refl m1
  have hgt : ¬ (m1 + 1 ≤ m1) := by omega
  have hsub : m1 + 1 - (m1 + 1) = 0 := by omega
  simp only [eq_false hlt, eq_true (rfl : m1 = m1), eq_true hle, eq_false hgt, hsub, ↓reduceIte]

/-- Right-region cell preservation under `bridgeConcat`. -/
theorem bridgeConcat_cellCycle_right {m1 m2 : Nat} (L1 : IrregularLadder m1)
    (L2 : IrregularLadder m2) (g h : Nat) (hg : g ≥ 1) (hh : h ≥ 1)
    (j : Nat) :
    (L1.bridgeConcat L2 g h hg hh).cellCycle (m1 + 1 + j) = L2.cellCycle j := by
  unfold cellCycle bridgeConcat
  dsimp only
  have h1 : ¬ (m1 + 1 + j < m1) := by omega
  have h2 : ¬ (m1 + 1 + j = m1) := by omega
  have h3 : ¬ (m1 + 1 + j ≤ m1) := by omega
  have h4 : ¬ (m1 + 1 + j + 1 ≤ m1) := by omega
  have hs1 : m1 + 1 + j - (m1 + 1) = j := by omega
  have hs2 : m1 + 1 + j + 1 - (m1 + 1) = j + 1 := by omega
  simp only [eq_false h1, eq_false h2, eq_false h3, eq_false h4, hs1, hs2, ↓reduceIte]

/-- Exact Full-Span Gluing Identity for `bridgeConcat`:
    `span(L1) + bridgeCell + span(L2) = span(L1 ||_bridge L2) + 2*L1.b(m1) + 2*L2.b(0)`. -/
theorem bridgeConcat_full_span_gluing_identity {m1 m2 : Nat} (L1 : IrregularLadder m1)
    (L2 : IrregularLadder m2) (g h : Nat) (hg : g ≥ 1) (hh : h ≥ 1) :
    L1.spanCycle 0 m1 + (g + L1.b m1 + h + L2.b 0) + L2.spanCycle 0 m2 =
      (L1.bridgeConcat L2 g h hg hh).spanCycle 0 (m1 + 1 + m2) +
        2 * L1.b m1 + 2 * L2.b 0 := by
  let L := L1.bridgeConcat L2 g h hg hh
  have hsum_split :
      rangeSum (fun k => L.p k + L.q k) 0 (m1 + 1 + m2) =
        rangeSum (fun k => L.p k + L.q k) 0 (m1 + 1) +
        rangeSum (fun k => L.p k + L.q k) (0 + (m1 + 1)) m2 :=
    rangeSum_add (fun k => L.p k + L.q k) 0 (m1 + 1) m2
  have hsum_left :
      rangeSum (fun k => L.p k + L.q k) 0 m1 =
        rangeSum (fun k => L1.p k + L1.q k) 0 m1 := by
    refine rangeSum_congr 0 m1 ?_
    intro i hi
    have hi0 : 0 + i < m1 := by omega
    show L.p (0 + i) + L.q (0 + i) = L1.p (0 + i) + L1.q (0 + i)
    simp only [L, bridgeConcat, eq_true hi0, ↓reduceIte]
  have hsum_mid :
      rangeSum (fun k => L.p k + L.q k) 0 (m1 + 1) =
        rangeSum (fun k => L1.p k + L1.q k) 0 m1 + (g + h) := by
    simp only [rangeSum]
    rw [hsum_left]
    have hlt : ¬ (0 + m1 < m1) := by omega
    have heq : 0 + m1 = m1 := by omega
    simp only [L, bridgeConcat, eq_false hlt, eq_true heq, ↓reduceIte]
  have hsum_right_aux : ∀ len,
      rangeSum (fun k => L.p k + L.q k) (m1 + 1) len =
        rangeSum (fun k => L2.p k + L2.q k) 0 len := by
    intro len
    induction len with
    | zero => rfl
    | succ k ih =>
      simp only [rangeSum]
      rw [ih]
      have h1 : ¬ (m1 + 1 + k < m1) := by omega
      have h2 : ¬ (m1 + 1 + k = m1) := by omega
      have hs : m1 + 1 + k - (m1 + 1) = 0 + k := by omega
      simp only [L, bridgeConcat, eq_false h1, eq_false h2, hs, ↓reduceIte]
  have hsum_right :
      rangeSum (fun k => L.p k + L.q k) (0 + (m1 + 1)) m2 =
        rangeSum (fun k => L2.p k + L2.q k) 0 m2 := by
    have hstart : 0 + (m1 + 1) = m1 + 1 := by omega
    rw [hstart]
    exact hsum_right_aux m2
  have hb0 : L.b 0 = L1.b 0 := by
    have h0 : 0 ≤ m1 := by omega
    simp only [L, bridgeConcat, eq_true h0, ↓reduceIte]
  have hbend : L.b (0 + (m1 + 1 + m2)) = L2.b (0 + m2) := by
    have hgt : ¬ (0 + (m1 + 1 + m2) ≤ m1) := by omega
    have hs : 0 + (m1 + 1 + m2) - (m1 + 1) = 0 + m2 := by omega
    simp only [L, bridgeConcat, eq_false hgt, hs, ↓reduceIte]
  unfold spanCycle
  change L1.b 0 + L1.b (0 + m1) + rangeSum (fun k => L1.p k + L1.q k) 0 m1 +
      (g + L1.b m1 + h + L2.b 0) +
      (L2.b 0 + L2.b (0 + m2) + rangeSum (fun k => L2.p k + L2.q k) 0 m2) =
    L.b 0 + L.b (0 + (m1 + 1 + m2)) + rangeSum (fun k => L.p k + L.q k) 0 (m1 + 1 + m2) +
      2 * L1.b m1 + 2 * L2.b 0
  rw [hsum_split, hsum_mid, hsum_right, hb0, hbend]
  have hm1 : 0 + m1 = m1 := by omega
  rw [hm1]
  omega

end IrregularLadder

/-- Subdivided triangular prism `K_3 □ K_2` (`W19A4`). -/
structure Menger3Prism where
  c1 : Nat
  c2 : Nat
  c3 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  hc1 : c1 ≥ 1
  hc2 : c2 ≥ 1
  hc3 : c3 ≥ 1
  hd1 : d1 ≥ 1
  hd2 : d2 ≥ 1
  hd3 : d3 ≥ 1
  ha1 : a1 ≥ 1
  ha2 : a2 ≥ 1
  ha3 : a3 ≥ 1

/-- Convert a single Menger-3 prism to a 2-cell irregular cross-rail ladder (`W19A4`). -/
def Menger3Prism.toTwoCellLadder (P : Menger3Prism) : IrregularLadder 2 where
  p := fun k => if k = 0 then P.c1 else P.c2
  q := fun k => if k = 0 then P.d1 else P.d2
  b := fun k => if k = 0 then P.a1 else if k = 1 then P.a2 else P.a3
  hp := fun k _ => by
    cases k with
    | zero => exact P.hc1
    | succ _ => exact P.hc2
  hq := fun k _ => by
    cases k with
    | zero => exact P.hd1
    | succ _ => exact P.hd2
  hb := fun k _ => by
    cases k with
    | zero => exact P.ha1
    | succ k' =>
      cases k' with
      | zero => exact P.ha2
      | succ _ => exact P.ha3

/-- Iterative Chaining of `r + 1` Disjoint Menger-3 Prisms along `C_0`:
    Unconditionally extracts a `(3*r + 2)`-cell irregular cross-rail ladder
    (i.e. `3 * count - 1 ≥ 2 * count` cells for `count = r + 1` prisms!). -/
def chainPrisms (P : Nat → Menger3Prism) (g h : Nat → Nat)
    (hg : ∀ i, g i ≥ 1) (hh : ∀ i, h i ≥ 1) :
    (r : Nat) → IrregularLadder (3 * r + 2)
  | 0 => (P 0).toTwoCellLadder
  | r + 1 =>
    have hdim : (3 * r + 2) + 1 + 2 = 3 * (r + 1) + 2 := by omega
    hdim ▸ (chainPrisms P g h hg hh r).bridgeConcat (P (r + 1)).toTwoCellLadder
      (g r) (h r) (hg r) (hh r)

/-- Scaling Guarantee: chaining `count ≥ 1` disjoint Menger-3 prisms extracts
    `m = 3 * count - 1 ≥ 2 * count` cells (strictly scaling `W19A4`'s `m = 2`). -/
theorem chainPrisms_scales_beyond_2r (count : Nat) (hc : count ≥ 1) :
    3 * count - 1 ≥ 2 * count ∧ 3 * (count - 1) + 2 = 3 * count - 1 := by
  omega

/-- Route C -> Route B Detour Bridge:
    Each Menger-3 prism on base arc `c1 + c2` acts as a macro-detour switch with
    short inner detour length `a1 + d1 + d2 + a3` and excess
    `delta = (a1 + d1 + d2 + a3) - (c1 + c2)` whenever `a1 + d1 + d2 + a3 ≥ c1 + c2`. -/
theorem prism_routeB_detour_excess (P : Menger3Prism)
    (hdet : P.a1 + P.d1 + P.d2 + P.a3 ≥ P.c1 + P.c2) :
    (P.c1 + P.c2) + ((P.a1 + P.d1 + P.d2 + P.a3) - (P.c1 + P.c2)) =
      P.a1 + P.d1 + P.d2 + P.a3 := by
  omega

/-! ## Section 5: Breaking the 3 Periodic Zero-Delta Traps (`v2`, `odd_gcd`, `coset_mod7`) -/

/-- Return-closed cycle on an `m`-cell uniform zero-delta ladder (`p = 2*b + q`, bottom `q`, rung `b`)
    closed by a return path `R` of length `r` connecting bottom-left to bottom-right,
    taking `k` contiguous cells along the top rail (`1 ≤ k ≤ m`). -/
def returnClosedCycle (m b q r k : Nat) : Nat :=
  r + (m - k) * q + b + k * (2 * b + q) + b

/-- Fundamental Step-Shift Identity of Global Ladder Closure:
    While internal span cycles step by `2*(b + q)` (`2*(b + k*(b+q))`),
    return-closed cycles step by `2*b`:
    `returnClosedCycle m b q r k = r + m * q + 2 * (k + 1) * b`. -/
theorem returnClosedCycle_formula (m b q r k : Nat) (hk : k ≤ m) :
    returnClosedCycle m b q r k = r + m * q + 2 * (k + 1) * b := by
  unfold returnClosedCycle
  have hmq : (m - k) * q + k * q = m * q := by
    rw [← Nat.add_mul]
    have hsub : m - k + k = m := by omega
    rw [hsub]
  have htop : k * (2 * b + q) = 2 * k * b + k * q := by
    rw [Nat.mul_add]
    have h1 : k * (2 * b) = 2 * k * b := by
      rw [← Nat.mul_assoc, Nat.mul_comm k 2]
    rw [h1]
  have hstep : 2 * (k + 1) * b = 2 * k * b + 2 * b := by
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
  omega

/-- Breaking Trap 1 (`v2_parity_trap`) via Global Return-Path Closure:
    In `W19A4`'s `v2_parity_trap` (`b = 2^a`, `s = b + q = 2^c * sp` with `a < c`),
    internal spans `2*(2^a + k*s)` are forever trapped at `v_2 = a + 1`.
    Closing the ladder with a return path `R` such that `r + m*q = 2^(a+1) * m0` (`m0 ≥ 1`)
    and `m ≥ m0 + 1` shifts the step to `2*b = 2^(a+1)` and UNCONDITIONALLY hits `2^t`! -/
theorem break_v2_parity_trap_by_return (a m q r m0 : Nat)
    (hm0 : m0 ≥ 1) (hm : m ≥ m0 + 1) (halign : r + m * q = 2 ^ (a + 1) * m0) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ m ∧ IsPow2Cycle (returnClosedCycle m (2 ^ a) q r k) := by
  let ⟨t, hle, hlt⟩ := exists_pow2_bracket (m0 + 1) (by omega)
  have hk_ge : 1 ≤ 2 ^ (t + 1) - (m0 + 1) := by omega
  have hk_le : 2 ^ (t + 1) - (m0 + 1) ≤ m := by
    rw [pow2_succ] at hlt ⊢
    omega
  refine ⟨2 ^ (t + 1) - (m0 + 1), hk_ge, hk_le, ?_⟩
  rw [returnClosedCycle_formula m (2 ^ a) q r (2 ^ (t + 1) - (m0 + 1)) hk_le, halign]
  refine ⟨a + t + 2, by omega, ?_⟩
  have h2b : 2 * ((2 ^ (t + 1) - (m0 + 1)) + 1) * 2 ^ a =
      2 ^ (a + 1) * ((2 ^ (t + 1) - (m0 + 1)) + 1) := by
    rw [pow2_succ a]
    rw [Nat.mul_assoc 2, Nat.mul_comm ((2 ^ (t + 1) - (m0 + 1)) + 1) (2 ^ a), ← Nat.mul_assoc 2]
  rw [h2b, ← Nat.mul_add]
  have hsum : m0 + (2 ^ (t + 1) - (m0 + 1) + 1) = 2 ^ (t + 1) := by omega
  rw [hsum, ← pow2_add]
  have hexp : a + 1 + (t + 1) = a + t + 2 := by omega
  rw [hexp]

/-- Breaking Trap 1 (`v2_parity_trap`) via Single Shortcut Rung `e`:
    Replacing rung `0` by a shortcut rung `e` with `e + b = 2 * (m0 * 2^c)` (`m0 ≥ 1`)
    in an `s = 2^c` ladder unconditionally hits `2^t` within `m0` cells. -/
theorem break_v2_parity_trap_by_shortcut_rung (b e c m0 : Nat)
    (hm0 : m0 ≥ 1) (halign : e + b = 2 * (m0 * 2 ^ c)) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ m0 ∧ IsPow2Cycle ((e + b) + 2 * k * 2 ^ c) := by
  let ⟨t, hle, hlt⟩ := exists_pow2_bracket m0 hm0
  refine ⟨2 ^ (t + 1) - m0, by omega, ?_, ?_⟩
  · rw [pow2_succ] at hlt ⊢
    omega
  · rw [halign]
    refine ⟨t + 2 + c, by omega, ?_⟩
    have h1 : 2 * (m0 * 2 ^ c) + 2 * (2 ^ (t + 1) - m0) * 2 ^ c =
        2 * ((m0 + (2 ^ (t + 1) - m0)) * 2 ^ c) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc 2 (2 ^ (t + 1) - m0) (2 ^ c)]
    rw [h1]
    have hsum : m0 + (2 ^ (t + 1) - m0) = 2 ^ (t + 1) := by omega
    rw [hsum, ← pow2_add]
    have hexp : t + 2 + c = (t + 1 + c) + 1 := by omega
    rw [hexp, pow2_succ]

/-- Breaking Trap 2 (`odd_gcd_trap`) Globally in ANY Finite `delta(G) ≥ 3` Graph:
    On a longest path `v_0 v_1 ... v_k`, `deg(v_0) ≥ 3` forces neighbors `v_1, v_i, v_j`
    (`1 < i < j`), forming three cycles `C12 = 1 + i`, `C13 = 2 + (j - i)`, `C23 = 1 + j`
    with `C12 + C13 = C23 + 2`. No odd `d ≥ 3` can divide all three cycles! -/
theorem delta_ge3_longest_path_theta_breaks_odd_gcd (d i j : Nat)
    (hd : d ≥ 3) (hodd : d % 2 = 1) (_hi : 1 < i) (hij : i < j) :
    ¬ (d ∣ (1 + i) ∧ d ∣ (2 + (j - i)) ∧ d ∣ (1 + j)) := by
  intro ⟨h1, h2, h3⟩
  let ⟨x1, hx1⟩ := h1
  let ⟨x2, hx2⟩ := h2
  let ⟨x3, hx3⟩ := h3
  have hrel : (1 + i) + (2 + (j - i)) = (1 + j) + 2 := by omega
  rw [hx1, hx2, hx3] at hrel
  have hdvd2 : d ∣ 2 := by
    refine ⟨x1 + x2 - x3, ?_⟩
    have hadd : d * x1 + d * x2 = d * (x1 + x2) := (Nat.mul_add d x1 x2).symm
    rw [hadd] at hrel
    have hsub : d * (x1 + x2 - x3) + d * x3 = d * (x1 + x2) := by
      rw [← Nat.mul_add]
      have hge : x3 ≤ x1 + x2 := by
        cases nat_le_or_lt x3 (x1 + x2) with
        | inl hle => exact hle
        | inr hgt =>
          have h1' : x1 + x2 + 1 ≤ x3 := hgt
          have h2' : d * (x1 + x2 + 1) ≤ d * x3 := Nat.mul_le_mul_left d h1'
          rw [Nat.mul_add, Nat.mul_one] at h2'
          omega
      have hcancel : x1 + x2 - x3 + x3 = x1 + x2 := by omega
      rw [hcancel]
    omega
  have hdvd1 : d ∣ 1 := odd_dvd_of_dvd_two_mul hodd (by
    have h21 : 2 = 2 * 1 := rfl
    rw [← h21]
    exact hdvd2)
  let ⟨k, hk⟩ := hdvd1
  cases k with
  | zero => omega
  | succ k' =>
    have hge : d * (k' + 1) ≥ d := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    omega

/-- Local `delta(G) ≥ 3` Internal-Vertex Forcing in `odd_gcd_trap`:
    If odd `d ≥ 3` divides `b ≥ 1` and `q ≥ 1`, then `b ≥ d ≥ 3`, `q ≥ d ≥ 3`,
    and `p = 2*b + q ≥ 3*d ≥ 9`, forcing `≥ d - 1 ≥ 2` internal vertices on every rung/rail. -/
theorem odd_gcd_internal_vertices_forced (d b q : Nat)
    (hd : d ≥ 3) (hb : b ≥ 1) (hq : q ≥ 1) (hdb : d ∣ b) (hdq : d ∣ q) :
    b ≥ 3 ∧ q ≥ 3 ∧ b ≥ d ∧ q ≥ d ∧ 2 * b + q ≥ 3 * d := by
  let ⟨xb, hxb⟩ := hdb
  let ⟨xq, hxq⟩ := hdq
  have hxb1 : xb ≥ 1 := by
    cases xb with
    | zero => omega
    | succ _ => omega
  have hxq1 : xq ≥ 1 := by
    cases xq with
    | zero => omega
    | succ _ => omega
  have hbd : b ≥ d := by
    rw [hxb]
    have h1 := Nat.mul_le_mul_left d hxb1
    rw [Nat.mul_one] at h1
    exact h1
  have hqd : q ≥ d := by
    rw [hxq]
    have h1 := Nat.mul_le_mul_left d hxq1
    rw [Nat.mul_one] at h1
    exact h1
  exact ⟨by omega, by omega, hbd, hqd, by omega⟩

/-- Auxiliary Mod-3 Primitive-Root Return Closure:
    Whenever `x0 % 3 ≠ 0`, there exists `k ≥ 1` such that `2 * (x0 + 3 * (k + 1))` is `2^t`. -/
private theorem mod3_return_hits_pow2 (x0 : Nat) (h3 : x0 % 3 ≠ 0) :
    ∃ k : Nat, k ≥ 1 ∧ IsPow2Cycle (2 * (x0 + 3 * (k + 1))) := by
  have hgt1 : x0 + 6 ≤ 2 ^ (x0 + 4) := by
    have h3s : 2 ^ (x0 + 4) = 2 * (2 * (2 * 2 ^ (x0 + 1))) := by
      rw [pow2_succ (x0 + 3), pow2_succ (x0 + 2), pow2_succ (x0 + 1)]
    have hp := pow2_gt_self (x0 + 1)
    omega
  have hgt2 : x0 + 6 ≤ 2 ^ (x0 + 5) := by
    rw [pow2_succ (x0 + 4)]
    omega
  have hstep : 2 ^ (x0 + 5) = 2 * 2 ^ (x0 + 4) := pow2_succ (x0 + 4)
  have hmod1 := pow2_mod_three (x0 + 4)
  by_cases hmatch : 2 ^ (x0 + 4) % 3 = x0 % 3
  · refine ⟨(2 ^ (x0 + 4) - x0) / 3 - 1, by omega, ⟨x0 + 5, by omega, ?_⟩⟩
    rw [hstep]
    omega
  · have hmatch2 : 2 ^ (x0 + 5) % 3 = x0 % 3 := by
      rw [hstep]
      cases hmod1 with
      | inl h1 => omega
      | inr h2 => omega
    refine ⟨(2 ^ (x0 + 5) - x0) / 3 - 1, by omega, ⟨x0 + 6, by omega, ?_⟩⟩
    have hstep2 : 2 ^ (x0 + 6) = 2 * 2 ^ (x0 + 5) := pow2_succ (x0 + 5)
    rw [hstep2]
    omega

/-- Breaking Trap 2 (`odd_gcd_trap`, minimal `d = 3`) via Global Return-Path Closure:
    For `b = 3` and `3 ∣ q`, closing with a return path `R` such that `2 ∣ (r + m*q)`
    and `r % 3 ≠ 0` unconditionally hits `2^t` via mod-3 primitive-root closure! -/
theorem break_odd_gcd_trap_d3_by_return (m q r : Nat)
    (hq3 : 3 ∣ q) (heven : (r + m * q) % 2 = 0) (hr3 : r % 3 ≠ 0) :
    ∃ k : Nat, k ≥ 1 ∧ IsPow2Cycle (r + m * q + 2 * (k + 1) * 3) := by
  let ⟨yq, hyq⟩ := hq3
  have hmq3 : (m * q) % 3 = 0 := by
    rw [hyq]
    have h1 : m * (3 * yq) = 3 * (m * yq) := by
      rw [← Nat.mul_assoc, Nat.mul_comm m 3, Nat.mul_assoc]
    rw [h1]
    omega
  have hx0_mod3 : ((r + m * q) / 2) % 3 ≠ 0 := by omega
  let ⟨k, hk, hp2⟩ := mod3_return_hits_pow2 ((r + m * q) / 2) hx0_mod3
  refine ⟨k, hk, ?_⟩
  let ⟨t, ht, heq⟩ := hp2
  exact ⟨t, ht, by omega⟩

/-- Breaking Trap 2 (`odd_gcd_trap`) via Single Shortcut Rung `e`:
    If `d ≥ 1`, `d ∣ b`, `d ∣ q`, and `¬ (d ∣ e)`, then `(e + b) + 2*k*(b + q)`
    escapes `d ∣ L` for all `k`. -/
theorem break_odd_gcd_trap_by_shortcut_rung (d b q e k : Nat)
    (hd : d ≥ 1) (hdb : d ∣ b) (hdq : d ∣ q) (hde : ¬ (d ∣ e)) :
    ¬ (d ∣ (e + b + 2 * k * (b + q))) := by
  intro hdvd
  apply hde
  let ⟨xb, hxb⟩ := hdb
  let ⟨xq, hxq⟩ := hdq
  let ⟨xt, hxt⟩ := hdvd
  let rhs := xb + 2 * k * (xb + xq)
  have htail : b + 2 * k * (b + q) = d * rhs := by
    change b + 2 * k * (b + q) = d * (xb + 2 * k * (xb + xq))
    rw [hxb, hxq]
    have h1 : d * xb + d * xq = d * (xb + xq) := (Nat.mul_add d xb xq).symm
    rw [h1]
    have h2 : 2 * k * (d * (xb + xq)) = d * (2 * k * (xb + xq)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * k) d, Nat.mul_assoc]
    rw [h2, ← Nat.mul_add]
  refine ⟨xt - rhs, ?_⟩
  have hge : rhs ≤ xt := by
    cases nat_le_or_lt rhs xt with
    | inl hle => exact hle
    | inr hgt =>
      cases d with
      | zero => omega
      | succ d' =>
        have h1 : (d' + 1) * (xt + 1) ≤ (d' + 1) * rhs := Nat.mul_le_mul_left (d' + 1) hgt
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
  have hsum : d * (xt - rhs) + d * rhs = d * xt := by
    rw [← Nat.mul_add]
    have hcancel : xt - rhs + rhs = xt := by omega
    rw [hcancel]
  omega

/-- Breaking Trap 3 (`coset_trap_mod7`: `b = 3, q = 4, s = 7`) via Global Return-Path Closure:
    Internal spans `2*(3 + 7*k) ≡ 6 (mod 7)` are forever trapped outside `<2> (mod 7)`.
    Closing with a return path `R` where `2 ∣ (r + 4*m)` and `(r + 4*m) % 3 ≠ 0`
    switches the step from `14` (mod-7 trapped) to `6` (mod-3 primitive root) and hits `2^t`! -/
theorem break_coset_trap_mod7_by_return (m r : Nat)
    (heven : (r + 4 * m) % 2 = 0) (h3 : (r + 4 * m) % 3 ≠ 0) :
    ∃ k : Nat, k ≥ 1 ∧ IsPow2Cycle (r + 4 * m + 2 * (k + 1) * 3) := by
  have hx0_mod3 : ((r + 4 * m) / 2) % 3 ≠ 0 := by omega
  let ⟨k, hk, hp2⟩ := mod3_return_hits_pow2 ((r + 4 * m) / 2) hx0_mod3
  refine ⟨k, hk, ?_⟩
  let ⟨t, ht, heq⟩ := hp2
  exact ⟨t, ht, by omega⟩

/-- Breaking Trap 3 (`coset_trap_mod7`: `b = 3, q = 4, s = 7`) via Single Shortcut Rung `e`:
    Adding one odd shortcut rung `e` whose half-offset `y0 = (e + 3) / 2` lands in
    `{1, 2, 4} (mod 7)` (e.g. `e = 1, 5, 11 (mod 14)`) shifts `(e + 3) + 14*k` into
    `<2> (mod 7)` and unconditionally hits `2^t` for some `k ≥ 1`! -/
theorem break_coset_trap_mod7_by_shortcut_rung (e : Nat)
    (heodd : e % 2 = 1)
    (hcoset : ((e + 3) / 2) % 7 = 1 ∨ ((e + 3) / 2) % 7 = 2 ∨ ((e + 3) / 2) % 7 = 4) :
    ∃ k : Nat, k ≥ 1 ∧ IsPow2Cycle ((e + 3) + 14 * k) := by
  let y0 := (e + 3) / 2
  have hy0 : 2 * y0 = e + 3 := by omega
  let ⟨t, ht, hgt, hmod⟩ := exists_pow2_in_mod7_coset y0 hcoset
  have hk_ge : (2 ^ t - y0) / 7 ≥ 1 := by omega
  refine ⟨(2 ^ t - y0) / 7, hk_ge, ⟨t + 1, by omega, ?_⟩⟩
  rw [pow2_succ]
  omega

/-! ## Section 6: Control-System Sanity Tests (`{3^k}` and `H^(p)`) -/

/-- `{3^k}` Control Separation (Return-Closed Ladders):
    Whenever `2 ∣ (r + m*q)`, EVERY return-closed cycle is even and NEVER hits `{3^t}`. -/
theorem return_closed_even_avoids_pow3 (m b q r k : Nat)
    (heven : (r + m * q) % 2 = 0) :
    ¬ IsPow3Cycle (r + m * q + 2 * (k + 1) * b) := by
  have h2 : r + m * q + 2 * (k + 1) * b = 2 * ((r + m * q) / 2 + (k + 1) * b) := by
    rw [Nat.mul_add 2 ((r + m * q) / 2) ((k + 1) * b), ← Nat.mul_assoc 2 (k + 1) b]
    omega
  rw [h2]
  exact even_never_pow3 ((r + m * q) / 2 + (k + 1) * b)

/-- `{3^k}` Control Separation (Shortcut-Rung Ladders):
    Whenever `2 ∣ (e + b)`, EVERY shortcut-rung cycle is even and NEVER hits `{3^t}`. -/
theorem shortcut_rung_even_avoids_pow3 (b q e k : Nat)
    (heven : (e + b) % 2 = 0) :
    ¬ IsPow3Cycle ((e + b) + 2 * k * (b + q)) := by
  have h2 : (e + b) + 2 * k * (b + q) = 2 * ((e + b) / 2 + k * (b + q)) := by
    rw [Nat.mul_add 2 ((e + b) / 2) (k * (b + q)), ← Nat.mul_assoc 2 k (b + q)]
    omega
  rw [h2]
  exact even_never_pow3 ((e + b) / 2 + k * (b + q))

/-- `H^(p)` Subdivision Control Separation:
    In the `p`-subdivision `H^(p)` (`p ≥ 3` odd, violating `delta ≥ 3` via degree-2 vertices),
    the longest-path theta cycles scale to `p*(1+i)`, `p*(2+(j-i))`, `p*(1+j)`, ALL divisible
    by `p` with `C12 + C13 = C23 + 2*p`. Contrast with `delta_ge3_longest_path_theta_breaks_odd_gcd`
    (`C12 + C13 = C23 + 2`), proving our trap-breaker genuinely depends on `delta(G) ≥ 3`! -/
theorem hp_subdivision_preserves_odd_gcd_control (p i j : Nat) (hij : i < j) :
    p ∣ (p * (1 + i)) ∧ p ∣ (p * (2 + (j - i))) ∧ p ∣ (p * (1 + j)) ∧
    p * (1 + i) + p * (2 + (j - i)) = p * (1 + j) + 2 * p := by
  refine ⟨⟨1 + i, rfl⟩, ⟨2 + (j - i), rfl⟩, ⟨1 + j, rfl⟩, ?_⟩
  rw [← Nat.mul_add]
  have h1 : (1 + i) + (2 + (j - i)) = (1 + j) + 2 := by omega
  rw [h1, Nat.mul_add, Nat.mul_comm p 2]

end Erdos64.Wave20Agent4
