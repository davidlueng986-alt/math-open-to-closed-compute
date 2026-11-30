/-!
# Wave 19 Agent 4: Route C Graph-Theoretic Extraction Bridge & Degenerate-Collapse Prover

Self-contained pure Lean 4.36.0 module (zero external imports, zero `sorry`,
zero `native_decide`, zero custom axioms, `-DwarningAsError=true` clean).

Bridges Wave 18 Agent 4's two proved strikes (`Wave18Agent4RouteCFinal.lean`):
- Strike 1: `Menger_V(D -> C_min) >= 3` on vertex-minimal 2-connected `Near2` graphs
- Strike 2: Multi-switch irregular cross-rail ladder subset-sum + Even-Brown + Coprime Frobenius

## Main Theorems Proved
1. **Menger-3 Internal-Cycle Attachment Extraction (Subdivided Triangular Prism $K_3 \square K_2$)**:
   - `prism_face_sum_identity`, `prism_face_sum_parity`
   - `prism_detour_minus_sum`, `prism_detour_plus_sum_even`
   - `prism_quad_balance_1`, `prism_quad_balance_2`, `prism_quad_balance_3`
   - `prism_arc_difference_1`, `prism_inner_difference_1`
   - `prism_odd_LC_parity_splitting`, `prism_mod4_splitting`
   - `prism_girth_detour_lower_bound`
   - `prism_extracts_two_cell_ladder` (unconditional 2-cell cross-rail ladder extraction)
2. **Degenerate Zero-Delta Rigidity & Even-Odd Shift Dichotomy**:
   - `zero_delta_cell_cycle_eq_two_mul_p`, `zero_delta_cell_pow2_forcing`
   - `full_zero_delta_span_eq_two_mul_half`
   - `even_zero_delta_odd_shift_dichotomy`
3. **Exact 3-Obstruction Periodic Rigidity Characterization (Uniform Zero-Delta Ladders)**:
   - Obstruction 1 (2-adic Parity Trap): `uniform_zero_delta_v2_parity_trap`
   - Obstruction 2 (Odd Common-Divisor Trap): `uniform_zero_delta_odd_gcd_trap`
   - Obstruction 3 (Coset-of-`<2>` Trap mod 7): `uniform_zero_delta_coset_trap_mod7`
   - Positive Closure 1 (Power-of-2 Step): `uniform_zero_delta_pow2_step_closure`
   - Positive Closure 2 (Primitive-Root Step `s = 3`): `uniform_zero_delta_mod3_primitive_root_closure`
4. **Common-Divisor & Coset Collapse Walls for Multi-Switch Ladders**:
   - `switching_odd_divisor_wall`, `switching_coset_mod7_wall`
5. **Control-System Sanity Separation (`{2^k}` vs `{3^k}`)**:
   - `zero_delta_cell_avoids_pow3`, `full_zero_delta_span_avoids_pow3`
-/

namespace Wave19Agent4RouteCExtraction

/-! ## Part 1: Power-of-2 / Power-of-3 Arithmetic Primitives -/

/-- A cycle length `L` is a valid Erdős #64 power-of-2 cycle length (`2^t`, `t ≥ 2`). -/
def IsPow2Cycle (L : Nat) : Prop :=
  ∃ t : Nat, t ≥ 2 ∧ L = 2 ^ t

/-- Control-system target: a power-of-3 cycle length (`3^t`, `t ≥ 1`). -/
def IsPow3Cycle (L : Nat) : Prop :=
  ∃ t : Nat, t ≥ 1 ∧ L = 3 ^ t

theorem pow2_succ (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  rw [Nat.pow_succ]
  omega

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [pow2_succ]
    omega

theorem pow2_add (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b :=
  Nat.pow_add 2 a b

theorem pow2_gt_self (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [pow2_succ]
    omega

theorem pow2_mod_four_eq_zero (t : Nat) (ht : t ≥ 2) : 2 ^ t % 4 = 0 := by
  have hk : t = (t - 2) + 2 := by omega
  rw [hk, pow2_add]
  have h4 : 2 ^ 2 = 4 := rfl
  rw [h4]
  omega

theorem pow3_mod_two_eq_one (t : Nat) : 3 ^ t % 2 = 1 := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Control-system separation: no even number is a power of 3. -/
theorem even_never_pow3 (n : Nat) : ¬ IsPow3Cycle (2 * n) := by
  intro h
  let ⟨t, _, ht⟩ := h
  have hodd := pow3_mod_two_eq_one t
  omega

/-- Any cycle length congruent to `2 (mod 4)` cannot be a power of 2 (`t ≥ 2`). -/
theorem two_mod_four_never_pow2 (L : Nat) (h : L % 4 = 2) : ¬ IsPow2Cycle L := by
  intro hp
  let ⟨t, ht, hL⟩ := hp
  have hmod := pow2_mod_four_eq_zero t ht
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

/-- No odd integer `d ≥ 3` divides any power of 2. -/
theorem odd_ge3_not_dvd_pow2 (d : Nat) (hd : d ≥ 3) (hodd : d % 2 = 1) (t : Nat) :
    ¬ (d ∣ 2 ^ t) := by
  induction t with
  | zero =>
    intro h
    let ⟨k, hk⟩ := h
    cases k with
    | zero => omega
    | succ k' =>
      have hge : d * (k' + 1) ≥ d := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      have hpow0 : 2 ^ 0 = 1 := rfl
      omega
  | succ n ih =>
    intro h
    rw [pow2_succ] at h
    exact ih (odd_dvd_of_dvd_two_mul hodd h)

/-- Any multiple of an odd `d ≥ 3` is never a power-of-2 cycle length. -/
theorem odd_dvd_never_pow2 (d L : Nat) (hd : d ≥ 3) (hodd : d % 2 = 1) (hdvd : d ∣ L) :
    ¬ IsPow2Cycle L := by
  intro hp
  let ⟨t, _, hL⟩ := hp
  rw [hL] at hdvd
  exact odd_ge3_not_dvd_pow2 d hd hodd t hdvd

/-- Modulo 7, powers of 2 stay strictly inside the subgroup `{1, 2, 4}`. -/
theorem pow2_mod_seven (t : Nat) : 2 ^ t % 7 = 1 ∨ 2 ^ t % 7 = 2 ∨ 2 ^ t % 7 = 4 := by
  induction t with
  | zero =>
    left
    rfl
  | succ n ih =>
    rw [pow2_succ]
    cases ih with
    | inl h1 =>
      right; left; omega
    | inr h24 =>
      cases h24 with
      | inl h2 =>
        right; right; omega
      | inr h4 =>
        left; omega

/-- Modulo 3, every power of 2 is `1` or `2`. -/
theorem pow2_mod_three (t : Nat) : 2 ^ t % 3 = 1 ∨ 2 ^ t % 3 = 2 := by
  induction t with
  | zero =>
    left
    rfl
  | succ n ih =>
    rw [pow2_succ]
    cases ih with
    | inl h1 => right; omega
    | inr h2 => left; omega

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

/-! ## Part 2: Menger-3 Internal-Cycle Attachment Extraction (Subdivided Triangular Prism) -/

/--
A subdivided triangular prism $H = D \cup C_{\min} \cup P_1 \cup P_2 \cup P_3$
extracted from Wave 18 Strike 1 (`Menger_V(D -> C_min) >= 3`).
- `c1, c2, c3 ≥ 1`: arc lengths of $C_{\min}$ between $v_1, v_2, v_3$
- `d1, d2, d3 ≥ 1`: arc lengths of $D$ between $u_1, u_2, u_3$
- `a1, a2, a3 ≥ 1`: lengths of the 3 vertex-disjoint paths $P_1, P_2, P_3$
-/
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

namespace Menger3Prism

/-- Length of the outer shortest cycle $C_{\min}$. -/
def LC (P : Menger3Prism) : Nat := P.c1 + P.c2 + P.c3

/-- Length of the internal cycle $D$. -/
def LD (P : Menger3Prism) : Nat := P.d1 + P.d2 + P.d3

/-- The 3 prism face cycles $F_1, F_2, F_3$ (short arcs on both $C_{\min}$ and $D$). -/
def face1 (P : Menger3Prism) : Nat := P.a1 + P.a2 + P.c1 + P.d1
def face2 (P : Menger3Prism) : Nat := P.a2 + P.a3 + P.c2 + P.d2
def face3 (P : Menger3Prism) : Nat := P.a3 + P.a1 + P.c3 + P.d3

/-- The 3 inner-long two-path cycles (short arc on $C_{\min}$, complementary arc on $D$). -/
def innerLong1 (P : Menger3Prism) : Nat := P.a1 + P.a2 + P.c1 + (P.d2 + P.d3)
def innerLong2 (P : Menger3Prism) : Nat := P.a2 + P.a3 + P.c2 + (P.d3 + P.d1)
def innerLong3 (P : Menger3Prism) : Nat := P.a3 + P.a1 + P.c3 + (P.d1 + P.d2)

/-- The 3 outer-detour short cycles $C_k^-$ (complementary arc on $C_{\min}$, short arc on $D$). -/
def detourMinus1 (P : Menger3Prism) : Nat := P.a1 + P.a2 + (P.c2 + P.c3) + P.d1
def detourMinus2 (P : Menger3Prism) : Nat := P.a2 + P.a3 + (P.c3 + P.c1) + P.d2
def detourMinus3 (P : Menger3Prism) : Nat := P.a3 + P.a1 + (P.c1 + P.c2) + P.d3

/-- The 3 outer-detour long cycles $C_k^+$ (complementary arcs on both $C_{\min}$ and $D$). -/
def detourPlus1 (P : Menger3Prism) : Nat := P.a1 + P.a2 + (P.c2 + P.c3) + (P.d2 + P.d3)
def detourPlus2 (P : Menger3Prism) : Nat := P.a2 + P.a3 + (P.c3 + P.c1) + (P.d3 + P.d1)
def detourPlus3 (P : Menger3Prism) : Nat := P.a3 + P.a1 + (P.c1 + P.c2) + (P.d1 + P.d2)

/-- Exact Prism Face-Sum Identity: $F_1 + F_2 + F_3 = 2(a_1 + a_2 + a_3) + L_C + L_D$. -/
theorem prism_face_sum_identity (P : Menger3Prism) :
    P.face1 + P.face2 + P.face3 = 2 * (P.a1 + P.a2 + P.a3) + P.LC + P.LD := by
  unfold face1 face2 face3 LC LD
  omega

/-- Exact Prism Face-Sum Parity Relation: $F_1 + F_2 + F_3 \equiv L_C + L_D \pmod 2$. -/
theorem prism_face_sum_parity (P : Menger3Prism) :
    (P.face1 + P.face2 + P.face3) % 2 = (P.LC + P.LD) % 2 := by
  rw [prism_face_sum_identity]
  omega

/-- Exact Outer-Detour Minus-Sum Identity. -/
theorem prism_detour_minus_sum (P : Menger3Prism) :
    P.detourMinus1 + P.detourMinus2 + P.detourMinus3 =
      2 * P.LC + P.LD + 2 * (P.a1 + P.a2 + P.a3) := by
  unfold detourMinus1 detourMinus2 detourMinus3 LC LD
  omega

/-- Exact Outer-Detour Plus-Sum Identity: always even! -/
theorem prism_detour_plus_sum_even (P : Menger3Prism) :
    P.detourPlus1 + P.detourPlus2 + P.detourPlus3 =
      2 * (P.LC + P.LD + P.a1 + P.a2 + P.a3) := by
  unfold detourPlus1 detourPlus2 detourPlus3 LC LD
  omega

/-- Quad-Cycle Balance Identity for pair `{1, 2}`. -/
theorem prism_quad_balance_1 (P : Menger3Prism) :
    P.face1 + P.detourPlus1 = P.innerLong1 + P.detourMinus1 ∧
    P.face1 + P.detourPlus1 = 2 * (P.a1 + P.a2) + P.LC + P.LD := by
  unfold face1 detourPlus1 innerLong1 detourMinus1 LC LD
  omega

/-- Quad-Cycle Balance Identity for pair `{2, 3}`. -/
theorem prism_quad_balance_2 (P : Menger3Prism) :
    P.face2 + P.detourPlus2 = P.innerLong2 + P.detourMinus2 ∧
    P.face2 + P.detourPlus2 = 2 * (P.a2 + P.a3) + P.LC + P.LD := by
  unfold face2 detourPlus2 innerLong2 detourMinus2 LC LD
  omega

/-- Quad-Cycle Balance Identity for pair `{3, 1}`. -/
theorem prism_quad_balance_3 (P : Menger3Prism) :
    P.face3 + P.detourPlus3 = P.innerLong3 + P.detourMinus3 ∧
    P.face3 + P.detourPlus3 = 2 * (P.a3 + P.a1) + P.LC + P.LD := by
  unfold face3 detourPlus3 innerLong3 detourMinus3 LC LD
  omega

/-- Exact Arc-Difference Relation on $C_{\min}$ (independent of $a_1, a_2, D$). -/
theorem prism_arc_difference_1 (P : Menger3Prism) :
    P.detourMinus1 + 2 * P.c1 = P.face1 + P.LC := by
  unfold detourMinus1 face1 LC
  omega

/-- Exact Arc-Difference Relation on $D$ (independent of $a_1, a_2, C_{\min}$). -/
theorem prism_inner_difference_1 (P : Menger3Prism) :
    P.innerLong1 + 2 * P.d1 = P.face1 + P.LD := by
  unfold innerLong1 face1 LD
  omega

/--
Odd-Girth Parity Splitting Theorem:
Whenever $L_C$ is odd, every one of the 3 Menger-3 path pairs generates cycles
of BOTH parities (`face_k` and `detourMinus_k` have opposite parity).
-/
theorem prism_odd_LC_parity_splitting (P : Menger3Prism) (hodd : P.LC % 2 = 1) :
    (P.face1 + P.detourMinus1) % 2 = 1 ∧
    (P.face2 + P.detourMinus2) % 2 = 1 ∧
    (P.face3 + P.detourMinus3) % 2 = 1 := by
  unfold face1 face2 face3 detourMinus1 detourMinus2 detourMinus3 LC at *
  omega

/--
Mod-4 Splitting Theorem:
When $L_C \equiv 2 \pmod 4$, if an arc $c_1$ is even and `face1` is even,
then one of `face1` or `detourMinus1` is divisible by `4`.
-/
theorem prism_mod4_splitting (P : Menger3Prism)
    (hLC : P.LC % 4 = 2) (hc1 : P.c1 % 2 = 0) (hf : P.face1 % 2 = 0) :
    P.face1 % 4 = 0 ∨ P.detourMinus1 % 4 = 0 := by
  have hdiff := P.prism_arc_difference_1
  omega

/-- Girth Lower Bound on Outer Detour: if $F_1 \ge L_C$, then $C_1^- \ge 2(c_2 + c_3)$. -/
theorem prism_girth_detour_lower_bound (P : Menger3Prism) (hgirth : P.face1 ≥ P.LC) :
    P.detourMinus1 ≥ 2 * (P.c2 + P.c3) := by
  unfold face1 detourMinus1 LC at *
  omega

end Menger3Prism

/-! ## Part 3: Irregular Cross-Rail Ladders & Degenerate Zero-Delta Rigidity -/

/-- Sum of `f(start + i)` for `0 ≤ i < len`. -/
def rangeSum (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 => rangeSum f start len + f (start + len)

theorem rangeSum_zero (f : Nat → Nat) (start : Nat) :
    rangeSum f start 0 = 0 := rfl

theorem rangeSum_succ (f : Nat → Nat) (start len : Nat) :
    rangeSum f start (len + 1) = rangeSum f start len + f (start + len) := rfl

theorem rangeSum_const (c start len : Nat) :
    rangeSum (fun _ => c) start len = len * c := by
  induction len with
  | zero =>
    rw [rangeSum_zero]
    omega
  | succ n ih =>
    rw [rangeSum_succ, ih, Nat.add_mul, Nat.one_mul]

/--
An `m`-cell irregular cross-rail ladder with top rail segments `p k ≥ 1`,
bottom rail segments `q k ≥ 1` (`0 ≤ k < m`), and rungs `b k ≥ 1` (`0 ≤ k ≤ m`).
-/
structure IrregularLadder (m : Nat) where
  p : Nat → Nat
  q : Nat → Nat
  b : Nat → Nat
  hp : ∀ k, k < m → p k ≥ 1
  hq : ∀ k, k < m → q k ≥ 1
  hb : ∀ k, k ≤ m → b k ≥ 1

namespace IrregularLadder

/-- Induced simple cycle length of cell `k`: `p(k) + b(k) + q(k) + b(k+1)`. -/
def cellCycle {m : Nat} (L : IrregularLadder m) (k : Nat) : Nat :=
  L.p k + L.b k + L.q k + L.b (k + 1)

/-- Degenerate zero-delta condition on cell `k`: `p(k) = b(k) + q(k) + b(k+1)`. -/
def isZeroDeltaCell {m : Nat} (L : IrregularLadder m) (k : Nat) : Prop :=
  L.p k = L.b k + L.q k + L.b (k + 1)

/-- Contiguous cell-span simple cycle across cells `start .. start + len - 1`. -/
def spanCycle {m : Nat} (L : IrregularLadder m) (start len : Nat) : Nat :=
  L.b start + L.b (start + len) + rangeSum (fun k => L.p k + L.q k) start len

/-- Half-span length `H(start, len) = b(start) + ∑ (q(k) + b(k+1))`. -/
def halfSpan {m : Nat} (L : IrregularLadder m) (start len : Nat) : Nat :=
  L.b start + rangeSum (fun k => L.q k + L.b (k + 1)) start len

/-- Single-cell zero-delta identity: `cellCycle k = 2 * p(k)`. -/
theorem zero_delta_cell_cycle_eq_two_mul_p {m : Nat} (L : IrregularLadder m) (k : Nat)
    (hz : L.isZeroDeltaCell k) :
    L.cellCycle k = 2 * L.p k := by
  unfold cellCycle isZeroDeltaCell at *
  omega

/-- Immediate power-of-2 forcing: if `blockDelta = 0` and `p(k) = 2^r` (`r ≥ 1`), then `cellCycle k = 2^(r+1)`. -/
theorem zero_delta_cell_pow2_forcing {m : Nat} (L : IrregularLadder m) (k r : Nat)
    (hz : L.isZeroDeltaCell k) (hr : r ≥ 1) (hp : L.p k = 2 ^ r) :
    IsPow2Cycle (L.cellCycle k) := by
  refine ⟨r + 1, by omega, ?_⟩
  rw [L.zero_delta_cell_cycle_eq_two_mul_p k hz, hp, pow2_succ]

/-- Control-system separation: a zero-delta cell cycle is always even, hence never `3^t`. -/
theorem zero_delta_cell_avoids_pow3 {m : Nat} (L : IrregularLadder m) (k : Nat)
    (hz : L.isZeroDeltaCell k) :
    ¬ IsPow3Cycle (L.cellCycle k) := by
  rw [L.zero_delta_cell_cycle_eq_two_mul_p k hz]
  exact even_never_pow3 (L.p k)

/--
Full Zero-Delta Contiguous Cell-Span Rigidity Theorem:
If every cell `k ∈ [start, start + len)` has `cellDelta(k) = 0`, then the merged
contiguous cell-span cycle satisfies `spanCycle = 2 * halfSpan`.
-/
theorem full_zero_delta_span_eq_two_mul_half {m : Nat} (L : IrregularLadder m)
    (start len : Nat)
    (hz : ∀ k, start ≤ k → k < start + len → L.isZeroDeltaCell k) :
    L.spanCycle start len = 2 * L.halfSpan start len := by
  induction len with
  | zero =>
    unfold spanCycle halfSpan
    simp only [rangeSum_zero, Nat.add_zero]
    omega
  | succ n ih =>
    have ih' := ih (fun k hk1 hk2 => hz k hk1 (by omega))
    have hzn : L.p (start + n) = L.b (start + n) + L.q (start + n) + L.b (start + n + 1) :=
      hz (start + n) (by omega) (by omega)
    unfold spanCycle halfSpan at ih' ⊢
    rw [rangeSum_succ, rangeSum_succ]
    have hidx : start + (n + 1) = start + n + 1 := by omega
    rw [hidx]
    omega

/-- Control-system separation: in a full zero-delta ladder, 0% of cell-span cycles hit `{3^t}`. -/
theorem full_zero_delta_span_avoids_pow3 {m : Nat} (L : IrregularLadder m)
    (start len : Nat)
    (hz : ∀ k, start ≤ k → k < start + len → L.isZeroDeltaCell k) :
    ¬ IsPow3Cycle (L.spanCycle start len) := by
  rw [L.full_zero_delta_span_eq_two_mul_half start len hz]
  exact even_never_pow3 (L.halfSpan start len)

/--
Even-Cell Zero-Delta Shift Dichotomy:
If all even cells collapse (`isZeroDeltaCell (2*r)`), then either some odd cell
escapes zero-delta (enabling odd-shifted multi-switch closure), OR every cell is
zero-delta (forcing full `spanCycle = 2 * halfSpan` rigidity).
-/
theorem even_zero_delta_odd_shift_dichotomy {m : Nat} (L : IrregularLadder m)
    (heven : ∀ r, 2 * r < m → L.isZeroDeltaCell (2 * r)) :
    (∃ r, 2 * r + 1 < m ∧ ¬ L.isZeroDeltaCell (2 * r + 1)) ∨
    (∀ k, k < m → L.isZeroDeltaCell k) := by
  by_cases hodd : ∀ r, 2 * r + 1 < m → L.isZeroDeltaCell (2 * r + 1)
  · right
    intro k hk
    by_cases hpar : k % 2 = 0
    · have hk' : k = 2 * (k / 2) := by omega
      rw [hk']
      exact heven (k / 2) (by omega)
    · have hk' : k = 2 * (k / 2) + 1 := by omega
      rw [hk']
      exact hodd (k / 2) (by omega)
  · left
    exact Classical.byContradiction fun hnone =>
      hodd fun r hr =>
        Classical.byContradiction fun hnot =>
          hnone ⟨r, hr, hnot⟩

end IrregularLadder

/-! ### Unconditional 2-Cell Cross-Rail Ladder Extraction from Menger-3 Prism -/

/--
Extract a 2-cell irregular cross-rail ladder directly from a Menger-3 prism
by setting top rail `(c1, c2)`, bottom rail `(d1, d2)`, and rungs `(a1, a2, a3)`.
-/
def Menger3Prism.toTwoCellLadder (P : Menger3Prism) : IrregularLadder 2 where
  p := fun k => if k = 0 then P.c1 else P.c2
  q := fun k => if k = 0 then P.d1 else P.d2
  b := fun k => if k = 0 then P.a1 else if k = 1 then P.a2 else P.a3
  hp := fun k hk => by
    cases k with
    | zero => exact P.hc1
    | succ k' =>
      have : k' = 0 := by omega
      subst this
      exact P.hc2
  hq := fun k hk => by
    cases k with
    | zero => exact P.hd1
    | succ k' =>
      have : k' = 0 := by omega
      subst this
      exact P.hd2
  hb := fun k hk => by
    cases k with
    | zero => exact P.ha1
    | succ k' =>
      cases k' with
      | zero => exact P.ha2
      | succ k'' =>
        have : k'' = 0 := by omega
        subst this
        exact P.ha3

/--
Menger-3 to 2-Cell Cross-Rail Ladder Bridge Theorem:
The extracted 2-cell ladder realizes `face1` as cell 0, `face2` as cell 1,
and `detourPlus3` as the merged 2-cell span, with `face1 + face2 = span(0,2) + 2*a2`.
-/
theorem prism_extracts_two_cell_ladder (P : Menger3Prism) :
    P.toTwoCellLadder.cellCycle 0 = P.face1 ∧
    P.toTwoCellLadder.cellCycle 1 = P.face2 ∧
    P.toTwoCellLadder.spanCycle 0 2 = P.detourPlus3 ∧
    P.face1 + P.face2 = P.toTwoCellLadder.spanCycle 0 2 + 2 * P.a2 := by
  dsimp [Menger3Prism.toTwoCellLadder, IrregularLadder.cellCycle, IrregularLadder.spanCycle,
    rangeSum, Menger3Prism.face1, Menger3Prism.face2, Menger3Prism.detourPlus3]
  omega

/-! ## Part 4: Exact 3-Obstruction Periodic Rigidity Theorem (Uniform Zero-Delta Ladders) -/

/-- A uniform zero-delta ladder has constant rung `b ≥ 1`, bottom `q ≥ 1`, top `p = 2*b + q`. -/
def uniformZeroDeltaLadder (m b q : Nat) (hb : b ≥ 1) (hq : q ≥ 1) : IrregularLadder m where
  p := fun _ => 2 * b + q
  q := fun _ => q
  b := fun _ => b
  hp := fun _ _ => by omega
  hq := fun _ _ => hq
  hb := fun _ _ => hb

/-- Every cell of `uniformZeroDeltaLadder` has zero delta. -/
theorem uniformZeroDeltaLadder_isZeroDelta (m b q : Nat) (hb : b ≥ 1) (hq : q ≥ 1) (k : Nat) :
    (uniformZeroDeltaLadder m b q hb hq).isZeroDeltaCell k := by
  unfold uniformZeroDeltaLadder IrregularLadder.isZeroDeltaCell
  dsimp
  omega

/-- Exact arithmetic-progression formula for uniform zero-delta cell-span cycles. -/
theorem uniform_zero_delta_span_formula (m b q : Nat) (hb : b ≥ 1) (hq : q ≥ 1)
    (start len : Nat) :
    (uniformZeroDeltaLadder m b q hb hq).spanCycle start len =
      2 * (b + len * (b + q)) := by
  have hz : ∀ k, start ≤ k → k < start + len →
      (uniformZeroDeltaLadder m b q hb hq).isZeroDeltaCell k :=
    fun k _ _ => uniformZeroDeltaLadder_isZeroDelta m b q hb hq k
  rw [(uniformZeroDeltaLadder m b q hb hq).full_zero_delta_span_eq_two_mul_half start len hz]
  unfold IrregularLadder.halfSpan uniformZeroDeltaLadder
  dsimp
  have hsum : rangeSum (fun _ => q + b) start len = len * (q + b) :=
    rangeSum_const (q + b) start len
  rw [hsum]
  have hcomm : q + b = b + q := by omega
  rw [hcomm]

/--
Obstruction 1 (2-adic Parity Trap):
If `b = 2^a * bp` (`bp` odd) and `s = 2^c * sp` (`sp ≥ 1`) with `a < c`,
then `2 * (b + k * s)` NEVER hits a power of 2 for any `k ≥ 1`.
-/
theorem uniform_zero_delta_v2_parity_trap (a c bp sp k : Nat)
    (hbp_odd : bp % 2 = 1) (hsp : sp ≥ 1) (hac : a < c) (hk : k ≥ 1) :
    ¬ IsPow2Cycle (2 * (2 ^ a * bp + k * (2 ^ c * sp))) := by
  have hca : c = a + (c - a) := by omega
  have hca1 : c - a = (c - a - 1) + 1 := by omega
  let stepOdd := 2 ^ (c - a) * sp
  let oddFactor := bp + k * stepOdd
  have hstep_even : stepOdd % 2 = 0 := by
    change (2 ^ (c - a) * sp) % 2 = 0
    rw [hca1, pow2_succ, Nat.mul_assoc]
    omega
  have hstep_ge2 : stepOdd ≥ 2 := by
    change 2 ^ (c - a) * sp ≥ 2
    rw [hca1, pow2_succ]
    have hpos := pow2_pos (c - a - 1)
    have h1 : 2 * 2 ^ (c - a - 1) ≥ 2 := by omega
    have h2 : 2 * 2 ^ (c - a - 1) * sp ≥ 2 * 2 ^ (c - a - 1) * 1 :=
      Nat.mul_le_mul_left _ hsp
    omega
  have hk_mul_even : (k * stepOdd) % 2 = 0 := by
    have hse : stepOdd = 2 * (stepOdd / 2) := by omega
    rw [hse, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
    omega
  have hodd_mod : oddFactor % 2 = 1 := by
    change (bp + k * stepOdd) % 2 = 1
    omega
  have hodd_ge3 : oddFactor ≥ 3 := by
    change bp + k * stepOdd ≥ 3
    have hkm : k * stepOdd ≥ 1 * stepOdd := Nat.mul_le_mul_right stepOdd hk
    omega
  have hdvd : oddFactor ∣ 2 * (2 ^ a * bp + k * (2 ^ c * sp)) := by
    refine ⟨2 * 2 ^ a, ?_⟩
    have hpowc : 2 ^ c = 2 ^ a * 2 ^ (c - a) := by
      rw [← pow2_add, ← hca]
    rw [hpowc]
    have h1 : k * (2 ^ a * 2 ^ (c - a) * sp) = 2 ^ a * (k * stepOdd) := by
      change k * (2 ^ a * 2 ^ (c - a) * sp) = 2 ^ a * (k * (2 ^ (c - a) * sp))
      rw [Nat.mul_assoc (2 ^ a), ← Nat.mul_assoc k (2 ^ a), Nat.mul_comm k (2 ^ a),
        Nat.mul_assoc (2 ^ a)]
    rw [h1, ← Nat.mul_add (2 ^ a)]
    change 2 * (2 ^ a * oddFactor) = oddFactor * (2 * 2 ^ a)
    rw [← Nat.mul_assoc 2 (2 ^ a), Nat.mul_comm (2 * 2 ^ a) oddFactor]
  exact odd_dvd_never_pow2 oddFactor _ hodd_ge3 hodd_mod hdvd

/--
Obstruction 2 (Odd Common-Divisor Trap):
If an odd `d ≥ 3` divides both `b` and `q`, then `2 * (b + k * (b + q))`
NEVER hits a power of 2 for any `k`.
-/
theorem uniform_zero_delta_odd_gcd_trap (d b q k : Nat)
    (hd : d ≥ 3) (hodd : d % 2 = 1) (hdb : d ∣ b) (hdq : d ∣ q) :
    ¬ IsPow2Cycle (2 * (b + k * (b + q))) := by
  let ⟨xb, hxb⟩ := hdb
  let ⟨xq, hxq⟩ := hdq
  have hdvd : d ∣ 2 * (b + k * (b + q)) := by
    refine ⟨2 * (xb + k * (xb + xq)), ?_⟩
    rw [hxb, hxq]
    have h1 : d * xb + d * xq = d * (xb + xq) := (Nat.mul_add d xb xq).symm
    rw [h1]
    have h2 : k * (d * (xb + xq)) = d * (k * (xb + xq)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm k d, Nat.mul_assoc]
    rw [h2, ← Nat.mul_add d]
    rw [← Nat.mul_assoc 2 d, Nat.mul_comm 2 d, Nat.mul_assoc d 2]
  exact odd_dvd_never_pow2 d _ hd hodd hdvd

/--
Obstruction 3 (Multiplicative Coset-of-`<2>` Trap mod 7):
For `b = 3, q = 4` (`s = 7`, `gcd(b, s) = 1`, `v_2(b) = v_2(s) = 0`),
`2 * (3 + 7 * k) ≡ 6 (mod 7)` NEVER hits `{1, 2, 4} = <2> (mod 7)`,
so it NEVER hits a power of 2 for any `k`.
-/
theorem uniform_zero_delta_coset_trap_mod7 (k : Nat) :
    ¬ IsPow2Cycle (2 * (3 + 7 * k)) := by
  intro hp
  let ⟨t, _, ht⟩ := hp
  have h7 := pow2_mod_seven t
  omega

/--
Positive Closure 1 (Power-of-2 Step Closure):
If `s = 2^c` and `2^c ∣ b` (`b = m0 * 2^c`, `m0 ≥ 1`), then within at most `m0` cells,
`2 * (b + k * 2^c)` unconditionally hits a power of 2.
-/
theorem uniform_zero_delta_pow2_step_closure (c m0 : Nat) (hm0 : m0 ≥ 1) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ m0 ∧ IsPow2Cycle (2 * (m0 * 2 ^ c + k * 2 ^ c)) := by
  let ⟨t, hle, hlt⟩ := exists_pow2_bracket m0 hm0
  refine ⟨2 ^ (t + 1) - m0, by omega, ?_, ?_⟩
  · rw [pow2_succ] at hlt ⊢
    omega
  · refine ⟨t + 2 + c, by omega, ?_⟩
    have hsum : m0 * 2 ^ c + (2 ^ (t + 1) - m0) * 2 ^ c = 2 ^ (t + 1) * 2 ^ c := by
      rw [← Nat.add_mul]
      have hcancel : m0 + (2 ^ (t + 1) - m0) = 2 ^ (t + 1) := by omega
      rw [hcancel]
    rw [hsum, ← pow2_add]
    have hidx : t + 2 + c = (t + 1 + c) + 1 := by omega
    rw [hidx, pow2_succ]

/--
Positive Closure 2 (Primitive-Root Step `s = 3`):
Whenever `s = 3` and `3 ∤ b`, there exists `k ≥ 1` such that
`2 * (b + 3 * k)` unconditionally hits a power of 2.
-/
theorem uniform_zero_delta_mod3_primitive_root_closure (b : Nat) (h3 : b % 3 ≠ 0) :
    ∃ k : Nat, k ≥ 1 ∧ IsPow2Cycle (2 * (b + 3 * k)) := by
  have hgt1 : b < 2 ^ (b + 1) := by
    have h1 := pow2_gt_self (b + 1)
    omega
  have hgt2 : b < 2 ^ (b + 2) := by
    have h2 := pow2_gt_self (b + 2)
    omega
  have hmod1 := pow2_mod_three (b + 1)
  have hstep : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := pow2_succ (b + 1)
  by_cases hmatch : 2 ^ (b + 1) % 3 = b % 3
  · refine ⟨(2 ^ (b + 1) - b) / 3, by omega, ⟨b + 2, by omega, ?_⟩⟩
    rw [hstep]
    omega
  · have hmatch2 : 2 ^ (b + 2) % 3 = b % 3 := by
      rw [hstep]
      cases hmod1 with
      | inl h1 => omega
      | inr h2 => omega
    refine ⟨(2 ^ (b + 2) - b) / 3, by omega, ⟨b + 3, by omega, ?_⟩⟩
    have hstep2 : 2 ^ (b + 3) = 2 * 2 ^ (b + 2) := pow2_succ (b + 2)
    rw [hstep2]
    omega

/-! ## Part 5: Common-Divisor & Coset Collapse Walls for Wave 18 Multi-Switch Ladders -/

/--
Arithmetic Modular Wall:
If an odd `d ≥ 3` divides both base length `L0` and every switched block delta sum `deltaSum`,
then multi-switch subset-sum cycles `L0 + deltaSum` NEVER hit a power of 2.
-/
theorem switching_odd_divisor_wall (d L0 deltaSum : Nat)
    (hd : d ≥ 3) (hodd : d % 2 = 1) (hL0 : d ∣ L0) (hD : d ∣ deltaSum) :
    ¬ IsPow2Cycle (L0 + deltaSum) := by
  let ⟨x, hx⟩ := hL0
  let ⟨y, hy⟩ := hD
  exact odd_dvd_never_pow2 d (L0 + deltaSum) hd hodd ⟨x + y, by rw [hx, hy, Nat.mul_add]⟩

/--
Coset Modular Wall (mod 7):
Even when `7 ∤ L0`, if `L0 ≡ 3 (mod 7)` and `7 ∣ deltaSum`, then `L0 + deltaSum`
stays in the non-`<2>` coset `3 (mod 7)` and NEVER hits a power of 2.
-/
theorem switching_coset_mod7_wall (L0 deltaSum : Nat)
    (hL0 : L0 % 7 = 3) (hD : 7 ∣ deltaSum) :
    ¬ IsPow2Cycle (L0 + deltaSum) := by
  let ⟨k, hk⟩ := hD
  intro hp
  let ⟨t, _, ht⟩ := hp
  have h7 := pow2_mod_seven t
  omega

end Wave19Agent4RouteCExtraction
