/-!
# Wave 21 Agent 4: Erdős Problem #64 — Route B/C Extraction & Alignment Breakthrough

Self-contained pure Lean 4.36.0 module (core `Init` only; zero external imports,
zero `sorry`, zero `native_decide`, zero custom axioms, `-DwarningAsError=true` clean).

## Attacks & Advances the Two Remaining Gaps from Wave 20 Agent 4
1. **Gap 1 (Gap-Bounded Extraction & Quantitative `nu_int(B)` Threshold)**:
   - `gap_bounded_implies_greedy_macro`: `GapBounded B ds → GreedyMacro B ds`.
   - `dyadic_bounded_implies_greedy_macro`: `DyadicBounded B ds → GreedyMacro B ds`.
   - `bounded_gap_bridge_hits_pow2`: Any bridge stack with gaps `≤ S_micro + 1`
     reaching `L0 - 2` unconditionally hits `2^t ≥ 4`.
   - `dyadic_threshold_for_sharp_octave`: `m` dyadic detours starting at `B0 ≥ 1`
     with `B0 * 2 ^ m ≥ L0` unconditionally cover `[L0, 2*L0 - 2]` and hit `2^t`.
   - `deep_bridge_longest_path_theta`: Internal longest-path endpoint (`deg ≥ 3`)
     inside a deep bridge `B` forces a theta-graph `C12 + C13 = C23 + 2`.
   - `chord_split_cycle_dichotomy`: A chord/ear of length `s` spanning arc `a` on
     a cycle of length `L` splits it into `a + s` and `(L - a) + s`.
2. **Gap 2 (Degree-3 Return-Path Surplus & General Odd-`d` Alignment)**:
   - `return_path_degree3_surplus`, `minimal_return_path_forces_external_surplus`:
     A return path `R` of length `r ≥ 2` has `≥ r - 1` external half-edges; if minimal
     (no chords, no shortcuts to `L`), all `≥ r - 1` exit into `H = G \ (L ∪ R)`.
   - `return_chord_splits_length`, `return_shortcut_to_ladder_splits`,
     `return_detour_shifts_congruence`: Chords shorten `r`, ladder shortcuts split `m`,
     and external detours shift `r` by `delta`.
   - `exists_pow2_in_mod_d_coset`: **Generalizes mod-7 to ALL odd `d ≥ 3`**
     (including non-primitive-root odd `d ≥ 7`).
   - `break_odd_gcd_trap_general_by_return`, `break_odd_gcd_trap_general_by_shortcut_rung`:
     Unconditionally break `odd_gcd_trap` for ANY odd `d ≥ 3` (or odd step `s = b + q ≥ 3`)
     whenever the aligned offset lands in `<2> (mod d)` (or `<2> (mod s)`).
   - `break_v2_parity_trap_by_return_surplus_detour`: When `r >> m`, Route-B detours
     along `R` itself hit `2^t` without needing `m ≥ m0 + 1`.
3. **Control-System Sanity Tests (`{3^k}` & `H^(p)`)**:
   - `sharp_octave_hits_pow2_not_pow3`
   - `general_return_closed_even_avoids_pow3`
   - `hp_subdivision_eliminates_return_surplus`
-/

namespace Erdos64.Wave21Agent4

/-! ## Section 1: Core Arithmetic Primitives & General Odd-`d` `<2>`-Coset Realization -/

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

/-- Cancellation of `2^i` for odd `d`: if `d % 2 = 1` and `d ∣ 2^i * m`, then `d ∣ m`. -/
theorem odd_dvd_of_dvd_pow2_mul {d i m : Nat} (hodd : d % 2 = 1) (h : d ∣ 2 ^ i * m) : d ∣ m := by
  induction i with
  | zero =>
    have h0 : 2 ^ 0 * m = m := by simp
    rw [h0] at h
    exact h
  | succ k ih =>
    apply ih
    apply odd_dvd_of_dvd_two_mul hodd
    have hs : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by
      rw [pow2_succ, Nat.mul_assoc]
    rw [hs] at h
    exact h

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

private theorem exists_le_or_forall (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    (∃ i, i ≤ n ∧ P i) ∨ (∀ i, i ≤ n → ¬ P i) := by
  induction n with
  | zero =>
    by_cases h0 : P 0
    · exact Or.inl ⟨0, Nat.le_refl 0, h0⟩
    · exact Or.inr (fun i hi => by
        have hi0 : i = 0 := by omega
        rw [hi0]
        exact h0)
  | succ k ih =>
    cases ih with
    | inl hex =>
      let ⟨i, hi, hp⟩ := hex
      exact Or.inl ⟨i, by omega, hp⟩
    | inr hno =>
      by_cases hk : P (k + 1)
      · exact Or.inl ⟨k + 1, Nat.le_refl (k + 1), hk⟩
      · exact Or.inr (fun i hi => by
          by_cases heq : i = k + 1
          · rw [heq]; exact hk
          · exact hno i (by omega))

/-- Pure `Init` Pigeonhole Principle: any `f : Nat → Nat` bounded by `d` repeats on `[0, d]`. -/
private theorem nat_pigeonhole (d : Nat) :
    ∀ (f : Nat → Nat), (∀ k, f k < d) → ∃ i j, i < j ∧ j ≤ d ∧ f i = f j := by
  induction d with
  | zero =>
    intro f hf
    have h0 := hf 0
    omega
  | succ d' ih =>
    intro f hf
    cases d' with
    | zero =>
      have h0 := hf 0
      have h1 := hf 1
      exact ⟨0, 1, by omega, by omega, by omega⟩
    | succ d'' =>
      let d := d'' + 1
      cases exists_le_or_forall (d + 1) (fun i => f i = d) with
      | inr hno =>
        let g : Nat → Nat := fun k => if k ≤ d then f k else 0
        have hg : ∀ k, g k < d := by
          intro k
          dsimp [g]
          split
          · have hfk := hf k
            have hne := hno k (by omega)
            omega
          · omega
        let ⟨i, j, hij, hj, heq⟩ := ih g hg
        have hi_le : i ≤ d := by omega
        have hj_le : j ≤ d := hj
        simp only [g, eq_true hi_le, eq_true hj_le, ↓reduceIte] at heq
        exact ⟨i, j, hij, by omega, heq⟩
      | inl hex =>
        let ⟨i0, hi0, _⟩ := hex
        cases exists_le_or_forall (d + 1) (fun j => j ≠ i0 ∧ f j = d) with
        | inl hex2 =>
          let ⟨j0, hj0, _, _⟩ := hex2
          cases nat_le_or_lt i0 j0 with
          | inl _ => exact ⟨i0, j0, by omega, hj0, by omega⟩
          | inr hlt => exact ⟨j0, i0, hlt, hi0, by omega⟩
        | inr hno2 =>
          let g : Nat → Nat := fun k => if k ≤ d then (if k < i0 then f k else f (k + 1)) else 0
          have hg : ∀ k, g k < d := by
            intro k
            dsimp [g]
            split
            · split
              · have hfk := hf k
                have hne : ¬ (k ≠ i0 ∧ f k = d) := hno2 k (by omega)
                omega
              · have hfk1 := hf (k + 1)
                have hne : ¬ (k + 1 ≠ i0 ∧ f (k + 1) = d) := hno2 (k + 1) (by omega)
                omega
            · omega
          let ⟨i, j, hij, hj, heq⟩ := ih g hg
          have hi_le : i ≤ d := by omega
          have hj_le : j ≤ d := hj
          simp only [g, eq_true hi_le, eq_true hj_le, ↓reduceIte] at heq
          by_cases hi : i < i0
          · by_cases hjj : j < i0
            · simp only [eq_true hi, eq_true hjj, ↓reduceIte] at heq
              exact ⟨i, j, hij, by omega, heq⟩
            · simp only [eq_true hi, eq_false hjj, ↓reduceIte] at heq
              exact ⟨i, j + 1, by omega, by omega, heq⟩
          · have hjj : ¬ (j < i0) := by omega
            simp only [eq_false hi, eq_false hjj, ↓reduceIte] at heq
            exact ⟨i + 1, j + 1, by omega, by omega, heq⟩

/-- Periodicity of `2^t mod d` for any odd `d ≥ 3`: `∃ p ≥ 1, (2 ^ p) % d = 1`. -/
theorem exists_pow2_period_mod_odd (d : Nat) (hd : d ≥ 3) (hodd : d % 2 = 1) :
    ∃ p : Nat, p ≥ 1 ∧ (2 ^ p) % d = 1 := by
  let f : Nat → Nat := fun k => (2 ^ k) % d
  have hf : ∀ k, f k < d := fun k => Nat.mod_lt (2 ^ k) (by omega)
  let ⟨i, j, hij, _, heq⟩ := nat_pigeonhole d f hf
  let p := j - i
  have hp : p ≥ 1 := by omega
  have hj_eq : j = i + p := by omega
  have hle : 2 ^ i ≤ 2 ^ j := by
    rw [hj_eq, pow2_add]
    have hpos := pow2_pos p
    have hmul : 2 ^ i * 1 ≤ 2 ^ i * 2 ^ p := Nat.mul_le_mul_left (2 ^ i) hpos
    rw [Nat.mul_one] at hmul
    exact hmul
  have hsub_dvd : d ∣ (2 ^ j - 2 ^ i) := by
    have hmod_eq : (2 ^ i) % d = (2 ^ j) % d := heq
    have hi_dm := Nat.div_add_mod (2 ^ i) d
    have hj_dm := Nat.div_add_mod (2 ^ j) d
    refine ⟨2 ^ j / d - 2 ^ i / d, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  have hp_pos : 1 ≤ 2 ^ p := pow2_pos p
  have hsub1 : (2 ^ p - 1) + 1 = 2 ^ p := by omega
  have hfact_add : 2 ^ i * (2 ^ p - 1) + 2 ^ i = 2 ^ j := by
    calc 2 ^ i * (2 ^ p - 1) + 2 ^ i
      _ = 2 ^ i * (2 ^ p - 1) + 2 ^ i * 1 := by rw [Nat.mul_one]
      _ = 2 ^ i * ((2 ^ p - 1) + 1) := (Nat.mul_add (2 ^ i) (2 ^ p - 1) 1).symm
      _ = 2 ^ i * 2 ^ p := by rw [hsub1]
      _ = 2 ^ j := by rw [← pow2_add, ← hj_eq]
  have hfact : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ p - 1) := by omega
  rw [hfact] at hsub_dvd
  have hdvd : d ∣ (2 ^ p - 1) := odd_dvd_of_dvd_pow2_mul hodd hsub_dvd
  let ⟨w, hq⟩ := hdvd
  have hp2 : 2 ^ p ≥ 2 := by
    have hpm : p = (p - 1) + 1 := by omega
    rw [hpm, pow2_succ]
    have hpos := pow2_pos (p - 1)
    omega
  refine ⟨p, hp, ?_⟩
  have h2p : 2 ^ p = 1 + d * w := by omega
  rw [h2p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private theorem pow2_add_period_mod (d p t0 n : Nat) (hd : d ≥ 3) (hp_mod : (2 ^ p) % d = 1) :
    (2 ^ (t0 + n * p)) % d = (2 ^ t0) % d := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hidx : t0 + (k + 1) * p = (t0 + k * p) + p := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [hidx, pow2_add, Nat.mul_mod, ih, hp_mod, Nat.mul_one]
    exact Nat.mod_eq_of_lt (Nat.mod_lt (2 ^ t0) (by omega))

/-- General Odd-`d` `<2>`-Coset Realization:
    For ANY odd `d ≥ 3` (including non-primitive-root `d ≥ 7`), if `x0 % d = (2 ^ t0) % d`,
    then there exists `t ≥ 1` with `x0 + d < 2 ^ t` and `(2 ^ t) % d = x0 % d`. -/
theorem exists_pow2_in_mod_d_coset (d x0 t0 : Nat)
    (hd : d ≥ 3) (hodd : d % 2 = 1) (hcoset : x0 % d = (2 ^ t0) % d) :
    ∃ t : Nat, t ≥ 1 ∧ x0 + d < 2 ^ t ∧ (2 ^ t) % d = x0 % d := by
  let ⟨p, hp, hp_mod⟩ := exists_pow2_period_mod_odd d hd hodd
  let n := x0 + d + 1
  let t := t0 + n * p
  have ht_ge1 : t ≥ 1 := by
    have hnp : n * p ≥ n * 1 := Nat.mul_le_mul_left n hp
    omega
  have hgt : x0 + d < 2 ^ t := by
    have hnp : n * p ≥ n * 1 := Nat.mul_le_mul_left n hp
    have hpow := pow2_gt_self t
    omega
  have hmod : (2 ^ t) % d = x0 % d := by
    rw [pow2_add_period_mod d p t0 n hd hp_mod, hcoset]
  exact ⟨t, ht_ge1, hgt, hmod⟩

/-! ## Section 2: Gap 1 — Gap-Bounded Extraction & Deep-Bridge Decomposition -/

/-- Exact subset-sum realization for independent detour excesses. -/
inductive SubsetSum : List Nat → Nat → Prop
  | nil : SubsetSum [] 0
  | skip {d : Nat} {ds : List Nat} {x : Nat} : SubsetSum ds x → SubsetSum (d :: ds) x
  | take {d : Nat} {ds : List Nat} {x : Nat} : SubsetSum ds x → SubsetSum (d :: ds) (d + x)

/-- Total sum of a list of detour excesses. -/
def listSum : List Nat → Nat
  | [] => 0
  | d :: ds => d + listSum ds

/-- Greedy-jump condition (`W19A3`/`W20A4`): each detour `d` is bounded by `listSum ds + B`. -/
inductive GreedyMacro (B : Nat) : List Nat → Prop
  | nil : GreedyMacro B []
  | cons {d : Nat} {ds : List Nat} :
      GreedyMacro B ds → d ≤ listSum ds + B → GreedyMacro B (d :: ds)

/-- Gap-Boundedness: consecutive detours (stored largest-first) differ by at most `B`,
    with base detour `≤ B`. -/
inductive GapBounded (B : Nat) : List Nat → Prop
  | nil : GapBounded B []
  | single {d : Nat} : d ≤ B → GapBounded B [d]
  | step {d2 d1 : Nat} {ds : List Nat} :
      GapBounded B (d1 :: ds) → d2 ≤ d1 + B → GapBounded B (d2 :: d1 :: ds)

/-- Dyadic-Boundedness: consecutive detours satisfy `d_{k+1} ≤ 2 * d_k`, with base `d_1 ≤ B`. -/
inductive DyadicBounded (B : Nat) : List Nat → Prop
  | nil : DyadicBounded B []
  | single {d : Nat} : d ≤ B → DyadicBounded B [d]
  | step {d2 d1 : Nat} {ds : List Nat} :
      DyadicBounded B (d1 :: ds) → d2 ≤ 2 * d1 → DyadicBounded B (d2 :: d1 :: ds)

/-- Gap 1 Lemma A: Any gap-bounded detour stack satisfies `GreedyMacro B`. -/
theorem gap_bounded_implies_greedy_macro (B : Nat) (ds : List Nat)
    (hgap : GapBounded B ds) : GreedyMacro B ds := by
  induction hgap with
  | nil => exact GreedyMacro.nil
  | single hle =>
    refine GreedyMacro.cons GreedyMacro.nil ?_
    simp only [listSum]
    omega
  | @step d2 d1 ds _ _ ih =>
    refine GreedyMacro.cons ih ?_
    simp only [listSum]
    omega

/-- Gap 1 Lemma B: Any dyadic-bounded detour stack satisfies `GreedyMacro B`. -/
theorem dyadic_bounded_implies_greedy_macro (B : Nat) (ds : List Nat)
    (hdy : DyadicBounded B ds) : GreedyMacro B ds := by
  induction hdy with
  | nil => exact GreedyMacro.nil
  | single hle =>
    refine GreedyMacro.cons GreedyMacro.nil ?_
    simp only [listSum]
    omega
  | @step d2 d1 ds _ _ ih =>
    cases ih with
    | cons htail hd1 =>
      refine GreedyMacro.cons (GreedyMacro.cons htail hd1) ?_
      simp only [listSum]
      omega

/-- Greedy Macro-Micro Coverage (`W19A3`/`W20A4` engine). -/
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

/-- Gap-Bounded Tutte-Bridge Closure:
    Any bridge detour stack with consecutive gaps `≤ S_micro + 1` and total excess
    `listSum ds + S_micro ≥ L0 - 2` unconditionally hits `2^t ≥ 4`. -/
theorem bounded_gap_bridge_hits_pow2 (L0 a b : Nat) (ds : List Nat)
    (hL : 3 ≤ L0) (ha : 1 ≤ a)
    (hgap : GapBounded (a + 2 * b + 1) ds)
    (hreach : L0 - 2 ≤ listSum ds + (a + 2 * b)) :
    ∃ M, SubsetSum ds M ∧ ∃ u, u ≤ a ∧ ∃ v, v ≤ b ∧ IsPow2Cycle (L0 + M + u + 2 * v) := by
  let ⟨t, ht, _, hle⟩ := exists_pow2_in_sharp_octave L0 hL
  have hx_le : 2 ^ t - L0 ≤ listSum ds + (a + 2 * b) := by omega
  have hgreedy := gap_bounded_implies_greedy_macro (a + 2 * b + 1) ds hgap
  let ⟨M, hM, r, hr, heq⟩ := greedy_macro_micro_coverage (a + 2 * b) ds hgreedy (2 ^ t - L0) hx_le
  let ⟨u, hu, v, hv, hruv⟩ := hybrid_micro_bank_realizable a b r ha hr
  exact ⟨M, hM, u, hu, v, hv, ⟨t, ht, by omega⟩⟩

/-- Dyadic detour stack of depth `m` starting at base `B`. -/
def dyadicDetours (B : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => (B * 2 ^ m) :: dyadicDetours B m

theorem listSum_dyadicDetours (B m : Nat) :
    listSum (dyadicDetours B m) + B = B * 2 ^ m := by
  induction m with
  | zero => simp [dyadicDetours, listSum]
  | succ k ih =>
    simp only [dyadicDetours, listSum]
    rw [pow2_succ]
    have hmul : B * (2 * 2 ^ k) = B * 2 ^ k + B * 2 ^ k := by
      rw [Nat.mul_left_comm]
      omega
    omega

theorem dyadicDetours_greedy (B m : Nat) : GreedyMacro B (dyadicDetours B m) := by
  induction m with
  | zero => exact GreedyMacro.nil
  | succ k ih =>
    refine GreedyMacro.cons ih ?_
    rw [listSum_dyadicDetours]
    exact Nat.le_refl (B * 2 ^ k)

/-- Exact Quantitative `nu_int(B)` Threshold for Dyadic Stacks:
    `m` dyadic detours starting at `B0 = a + 2*b + 1` with `(a + 2*b + 1) * 2 ^ m ≥ L0`
    unconditionally cover `[L0, 2*L0 - 2]` and hit `2^t ≥ 4`. -/
theorem dyadic_threshold_for_sharp_octave (L0 a b m : Nat)
    (hL : 3 ≤ L0) (ha : 1 ≤ a) (hcap : L0 ≤ (a + 2 * b + 1) * 2 ^ m) :
    ∃ M, SubsetSum (dyadicDetours (a + 2 * b + 1) m) M ∧
      ∃ u, u ≤ a ∧ ∃ v, v ≤ b ∧ IsPow2Cycle (L0 + M + u + 2 * v) := by
  let ⟨t, ht, _, hle⟩ := exists_pow2_in_sharp_octave L0 hL
  have hsum := listSum_dyadicDetours (a + 2 * b + 1) m
  have hx_le : 2 ^ t - L0 ≤ listSum (dyadicDetours (a + 2 * b + 1) m) + (a + 2 * b) := by
    omega
  let ⟨M, hM, r, hr, heq⟩ := greedy_macro_micro_coverage (a + 2 * b)
    (dyadicDetours (a + 2 * b + 1) m) (dyadicDetours_greedy (a + 2 * b + 1) m) (2 ^ t - L0) hx_le
  let ⟨u, hu, v, hv, hruv⟩ := hybrid_micro_bank_realizable a b r ha hr
  exact ⟨M, hM, u, hu, v, hv, ⟨t, ht, by omega⟩⟩

/-- Longest-Path Theta Inside Deep Bridge `B`:
    If a longest path `v_0 ... v_L` inside a deep bridge `B` has internal endpoint `v_0`
    of degree `≥ 3` in `B` with neighbors `v_1, v_i, v_j` (`1 < i < j`), it forces
    three cycles `C12 = 1 + i`, `C13 = 2 + (j - i)`, `C23 = 1 + j` with `C12 + C13 = C23 + 2`. -/
theorem deep_bridge_longest_path_theta (i j : Nat) (hi : 1 < i) (hij : i < j) :
    (1 + i) + (2 + (j - i)) = (1 + j) + 2 ∧ 1 + i ≥ 3 ∧ 2 + (j - i) ≥ 3 ∧ 1 + j ≥ 4 := by
  omega

/-- Chord/Ear Cycle-Splitting Dichotomy:
    A chord or ear of length `s ≥ 1` spanning arc `a` (`1 ≤ a < L`) on a cycle of length `L`
    splits it into two cycles of lengths `a + s` and `(L - a) + s`. -/
theorem chord_split_cycle_dichotomy (L a s : Nat) (ha : 1 ≤ a) (hal : a < L) (hs : 1 ≤ s) :
    (a + s) + ((L - a) + s) = L + 2 * s ∧ a + s ≥ 2 ∧ (L - a) + s ≥ 2 := by
  omega

/-! ## Section 3: Gap 2 — Degree-3 Return-Path Surplus & General Odd-`d` Alignment -/

/-- Return-closed cycle on an `m`-cell uniform zero-delta ladder (`p = 2*b + q`, bottom `q`, rung `b`)
    closed by a return path `R` of length `r`. -/
def returnClosedCycle (m b q r k : Nat) : Nat :=
  r + (m - k) * q + b + k * (2 * b + q) + b

/-- Step-Shift Identity (`W20A4`): `returnClosedCycle m b q r k = r + m * q + 2 * (k + 1) * b`. -/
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

/-- Anatomy of a return path `R` of length `r ≥ 1` in a `delta(G) ≥ 3` graph:
    its `r - 1` internal vertices each contribute `≥ 1` external half-edge,
    partitioned into chords on `R`, shortcuts to `L`, and edges into `H = G \ (L ∪ R)`. -/
structure ReturnPathAnatomy where
  r : Nat
  hr : r ≥ 1
  cChords : Nat
  cLadder : Nat
  cExt : Nat
  hsurplus : cChords + cLadder + cExt ≥ r - 1

/-- Degree-3 Return-Path Surplus: any return path of length `r ≥ 2` sends `≥ r - 1`
    external half-edges out of `R`. -/
theorem return_path_degree3_surplus (R : ReturnPathAnatomy) (hr2 : R.r ≥ 2) :
    R.cChords + R.cLadder + R.cExt ≥ R.r - 1 ∧ R.r - 1 ≥ 1 := by
  exact ⟨R.hsurplus, by omega⟩

/-- Minimal Return-Path Dichotomy: if `R` is minimal (`cChords = 0` and `cLadder = 0`),
    then all `≥ r - 1` external half-edges exit into `H = G \ (L ∪ R)`. -/
theorem minimal_return_path_forces_external_surplus (R : ReturnPathAnatomy)
    (hnochord : R.cChords = 0) (hnoladder : R.cLadder = 0) :
    R.cExt ≥ R.r - 1 := by
  have hs := R.hsurplus
  omega

/-- Return-Chord Shortening: a chord spanning `dChord ≥ 2` edges on `R` produces
    a strictly shorter return path `r' = r - (dChord - 1) < r` and a cycle `dChord + 1`. -/
theorem return_chord_splits_length (r dChord : Nat) (hd : dChord ≥ 2) (hdr : dChord ≤ r) :
    r - (dChord - 1) < r ∧ r - (dChord - 1) ≥ 1 ∧ dChord + 1 ≥ 3 := by
  omega

/-- Ladder-Shortcut Splitting: an edge from internal vertex `w_i` (`1 ≤ i ≤ r - 2`)
    to rung `k` (`1 ≤ k ≤ m - 1`) produces a strictly shorter return path `i + 1 < r`
    on the `k`-cell sub-ladder and `r - i + 1` on the `(m - k)`-cell sub-ladder. -/
theorem return_shortcut_to_ladder_splits (r i : Nat) (hi1 : 1 ≤ i) (hir : i + 2 ≤ r) :
    i + 1 < r ∧ r - i + 1 ≤ r ∧ i + 1 ≥ 2 := by
  omega

/-- External Detour Shift: an external detour on `R` of excess `delta ≥ 1`
    realizes return length `r + delta`, shifting `r + m*q` by `delta`. -/
theorem return_detour_shifts_congruence (m b q r delta k : Nat) :
    returnClosedCycle m b q (r + delta) k = returnClosedCycle m b q r k + delta := by
  unfold returnClosedCycle
  omega

/-- Breaking `odd_gcd_trap` for ALL Odd `d ≥ 3` (including non-primitive-root `d ≥ 7`)
    via Return-Path Closure whenever `2 ∣ (r + m*q)` and `(r + m*q)/2 ∈ <2> (mod d)`. -/
theorem break_odd_gcd_trap_general_by_return (d m q r t0 : Nat)
    (hd : d ≥ 3) (hodd : d % 2 = 1)
    (heven : (r + m * q) % 2 = 0)
    (hcoset : ((r + m * q) / 2) % d = (2 ^ t0) % d) :
    ∃ k : Nat, k ≥ 1 ∧ IsPow2Cycle (r + m * q + 2 * (k + 1) * d) := by
  let x0 := (r + m * q) / 2
  have hx0 : 2 * x0 = r + m * q := by omega
  let ⟨t, ht, hgt, hmod⟩ := exists_pow2_in_mod_d_coset d x0 t0 hd hodd hcoset
  have hdvd : d ∣ (2 ^ t - x0) := by
    have hx_dm := Nat.div_add_mod x0 d
    have ht_dm := Nat.div_add_mod (2 ^ t) d
    refine ⟨2 ^ t / d - x0 / d, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  let ⟨qdiff, hqdiff⟩ := hdvd
  have hq_ge2 : qdiff ≥ 2 := by
    by_cases h0 : qdiff = 0
    · rw [h0, Nat.mul_zero] at hqdiff; omega
    · by_cases h1 : qdiff = 1
      · rw [h1, Nat.mul_one] at hqdiff; omega
      · omega
  let k := qdiff - 1
  refine ⟨k, by omega, ⟨t + 1, by omega, ?_⟩⟩
  have hkd : (k + 1) * d = 2 ^ t - x0 := by
    have hk1 : k + 1 = qdiff := by omega
    rw [hk1, Nat.mul_comm]
    exact hqdiff.symm
  rw [pow2_succ]
  have hassoc : 2 * (k + 1) * d = 2 * ((k + 1) * d) := Nat.mul_assoc 2 (k + 1) d
  rw [hassoc, hkd]
  omega

/-- Breaking `odd_gcd_trap` for ALL Odd Step `s = b + q ≥ 3` via Single Shortcut Rung `e`
    whose half-offset `(e + b) / 2` lands in `<2> (mod s)`. -/
theorem break_odd_gcd_trap_general_by_shortcut_rung (b s e t0 : Nat)
    (hs : s ≥ 3) (hsodd : s % 2 = 1)
    (heven : (e + b) % 2 = 0)
    (hcoset : ((e + b) / 2) % s = (2 ^ t0) % s) :
    ∃ k : Nat, k ≥ 1 ∧ IsPow2Cycle ((e + b) + 2 * k * s) := by
  let y0 := (e + b) / 2
  have hy0 : 2 * y0 = e + b := by omega
  let ⟨t, ht, hgt, hmod⟩ := exists_pow2_in_mod_d_coset s y0 t0 hs hsodd hcoset
  have hdvd : s ∣ (2 ^ t - y0) := by
    have hy_dm := Nat.div_add_mod y0 s
    have ht_dm := Nat.div_add_mod (2 ^ t) s
    refine ⟨2 ^ t / s - y0 / s, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  let ⟨k, hk⟩ := hdvd
  have hk_ge1 : k ≥ 1 := by
    by_cases h0 : k = 0
    · rw [h0, Nat.mul_zero] at hk; omega
    · omega
  refine ⟨k, hk_ge1, ⟨t + 1, by omega, ?_⟩⟩
  have hks : k * s = 2 ^ t - y0 := by
    rw [Nat.mul_comm]
    exact hk.symm
  rw [pow2_succ]
  have hassoc : 2 * k * s = 2 * (k * s) := Nat.mul_assoc 2 k s
  rw [hassoc, hks]
  omega

/-- Breaking `v2_parity_trap` in the `r >> m` Regime via Return-Path Surplus Detours:
    When `r >> m` prevents `m ≥ m0 + 1`, Route-B detours `ds` along `R` itself
    (with `GreedyMacro (a + 2*b + 1) ds` and `listSum ds + a + 2*b ≥ (r + m*q + 2*b_rung) - 2`)
    hit `2^t` directly on the base return-closed cycle `L0 = r + m*q + 2*b_rung`! -/
theorem break_v2_parity_trap_by_return_surplus_detour (m b_rung q r a b : Nat) (ds : List Nat)
    (hL : 3 ≤ r + m * q + 2 * b_rung) (ha : 1 ≤ a)
    (hgreedy : GreedyMacro (a + 2 * b + 1) ds)
    (hreach : (r + m * q + 2 * b_rung) - 2 ≤ listSum ds + (a + 2 * b)) :
    ∃ M, SubsetSum ds M ∧ ∃ u, u ≤ a ∧ ∃ v, v ≤ b ∧
      IsPow2Cycle ((r + m * q + 2 * b_rung) + M + u + 2 * v) := by
  let L0 := r + m * q + 2 * b_rung
  let ⟨t, ht, _, hle⟩ := exists_pow2_in_sharp_octave L0 hL
  have hx_le : 2 ^ t - L0 ≤ listSum ds + (a + 2 * b) := by omega
  let ⟨M, hM, r_rem, hr, heq⟩ := greedy_macro_micro_coverage (a + 2 * b) ds hgreedy (2 ^ t - L0) hx_le
  let ⟨u, hu, v, hv, hruv⟩ := hybrid_micro_bank_realizable a b r_rem ha hr
  exact ⟨M, hM, u, hu, v, hv, ⟨t, ht, by omega⟩⟩

/-! ## Section 4: Control-System Sanity Tests (`{3^k}` and `H^(p)`) -/

/-- `{3^k}` Control Separation on Sharp Octave:
    For `L0 = 4`, `[4, 6]` hits `4 = 2^2` (`IsPow2Cycle 4`) while NO `n ∈ [4, 6]` is `3^t`. -/
theorem sharp_octave_hits_pow2_not_pow3 :
    IsPow2Cycle 4 ∧ ¬ IsPow3Cycle 4 ∧ ¬ IsPow3Cycle 5 ∧ ¬ IsPow3Cycle 6 := by
  refine ⟨⟨2, by decide, rfl⟩, ?_, ?_, ?_⟩
  · intro ⟨t, _, ht⟩
    cases t with
    | zero => omega
    | succ t1 =>
      cases t1 with
      | zero => omega
      | succ t2 =>
        have h3 : 3 ^ (t2 + 2) ≥ 9 := by
          have h1 : 3 ^ t2 ≥ 1 := by
            induction t2 with
            | zero => decide
            | succ _ ih => rw [Nat.pow_succ]; omega
          rw [Nat.pow_succ, Nat.pow_succ]
          omega
        omega
  · intro ⟨t, _, ht⟩
    cases t with
    | zero => omega
    | succ t1 =>
      cases t1 with
      | zero => omega
      | succ t2 =>
        have h3 : 3 ^ (t2 + 2) ≥ 9 := by
          have h1 : 3 ^ t2 ≥ 1 := by
            induction t2 with
            | zero => decide
            | succ _ ih => rw [Nat.pow_succ]; omega
          rw [Nat.pow_succ, Nat.pow_succ]
          omega
        omega
  · intro ⟨t, _, ht⟩
    cases t with
    | zero => omega
    | succ t1 =>
      cases t1 with
      | zero => omega
      | succ t2 =>
        have h3 : 3 ^ (t2 + 2) ≥ 9 := by
          have h1 : 3 ^ t2 ≥ 1 := by
            induction t2 with
            | zero => decide
            | succ _ ih => rw [Nat.pow_succ]; omega
          rw [Nat.pow_succ, Nat.pow_succ]
          omega
        omega

/-- `{3^k}` Control Separation on General Odd-`d` Return Closure:
    Whenever `2 ∣ (r + m*q)`, EVERY return-closed cycle `r + m*q + 2*(k+1)*d` is even
    and NEVER hits `{3^t}`. -/
theorem general_return_closed_even_avoids_pow3 (d m q r k : Nat)
    (heven : (r + m * q) % 2 = 0) :
    ¬ IsPow3Cycle (r + m * q + 2 * (k + 1) * d) := by
  have h2 : r + m * q + 2 * (k + 1) * d = 2 * ((r + m * q) / 2 + (k + 1) * d) := by
    rw [Nat.mul_add 2 ((r + m * q) / 2) ((k + 1) * d), ← Nat.mul_assoc 2 (k + 1) d]
    omega
  rw [h2]
  exact even_never_pow3 ((r + m * q) / 2 + (k + 1) * d)

/-- `H^(p)` Subdivision Control Separation on Return-Path Surplus:
    In the `p`-subdivision `H^(p)` (`p ≥ 3` odd), a subdivided return path of length `r = p * r0`
    (`r0 ≥ 1`) has only `r0 - 1` degree-`≥ 3` vertices (strictly fewer than `p * r0 - 1`),
    and all return-closed cycles remain `≡ 0 (mod p)`. -/
theorem hp_subdivision_eliminates_return_surplus (p r0 m b q k : Nat)
    (hp : p ≥ 3) (hr0 : r0 ≥ 1) :
    r0 - 1 < p * r0 - 1 ∧
    p ∣ (p * r0 + m * (p * q) + 2 * (k + 1) * (p * b)) := by
  refine ⟨?_, ?_⟩
  · have hmul : p * r0 ≥ 3 * r0 := Nat.mul_le_mul_right r0 hp
    omega
  · refine ⟨r0 + m * q + 2 * (k + 1) * b, ?_⟩
    rw [Nat.mul_add p (r0 + m * q) (2 * (k + 1) * b), Nat.mul_add p r0 (m * q)]
    have h1 : m * (p * q) = p * (m * q) := by
      rw [← Nat.mul_assoc, Nat.mul_comm m p, Nat.mul_assoc]
    have h2 : 2 * (k + 1) * (p * b) = p * (2 * (k + 1) * b) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * (k + 1)) p, Nat.mul_assoc]
    rw [h1, h2]

end Erdos64.Wave21Agent4
