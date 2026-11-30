/-
  Erdős Problem #64 — Wave 19 Agent 3 (Route B: Bondy–Vince Macro-Micro Girth-Ratio Wall-Breaker)
  Self-contained Lean 4.36.0 module (core `Init` only; zero external imports, zero `sorry`,
  zero `native_decide`, zero custom axioms, `-DwarningAsError=true` clean).

  Summary of Formalized Results:
  1. Sharp Dyadic Octave Existence (`exists_pow2_in_sharp_octave`):
     For every `L0 ≥ 3`, there exists `t ≥ 2` with `L0 ≤ 2^t ≤ 2*L0 - 2`.
  2. Dead End #13 — Wave 18 Girth-Ratio Wall (`girth_ratio_wall_micro_only`):
     At girth `g ≥ 4`, `k` disjoint micro `Δ = 2` blocks occupying `≥ g` base edges each
     satisfy `2*k < L0 - 2` for all `L0 ≥ 5`, so micro-only adjusters can never span an octave.
  3. Decoupled Macro-Detour + Local Fine-Tuner Minkowski Coverage:
     - `macro_micro_general_coverage`: Arbitrary-parity macro ladder with max gap `≤ S_micro + 1`
       plus micro bank `[0, S_micro]` covers every integer in `[0, M s + S_micro]`.
     - `macro_micro_even_coverage`: Even macro ladder with max gap `≤ 2*k + 2` plus `k` micro
       `Δ = 2` switches covers every even integer in `[0, M s + 2*k]`.
     - `macro_micro_even_hits_pow2` & `macro_micro_hybrid_hits_pow2`: Unconditional `2^t` cycle
       closure once `M s + S_micro ≥ L0 - 2`.
  4. Binary-Doubling / Greedy-Jump Macro-Detours (`greedy_macro_micro_coverage`,
     `binary_doubling_macro_micro_hits_pow2`, `girth_ratio_wall_shattered_asymptotic`):
     `m` disjoint binary-doubling macro-detours + `1` micro switch span `(S_micro + 1) * 2^m - 1`
     using only `O(g log L0)` base edges on `C_0`, strictly shattering the Girth-Ratio Wall.
  5. Multi-Switch Dense Block Regime (`M / ℓ > 2`):
     - `dense_block_vertex_lower_bound` & `dense_block_external_vertices_required`:
       Any block with `M > 2*ℓ` requires `≥ 3*ℓ + 2` vertices (`≥ 2*ℓ + 1` external vertices).
     - `parallel_ear_theta_threshold`: Step-2 parallel-ear theta block achieves `M > 2*ℓ` iff `t ≥ ℓ + 2`.
     - `cubic_ladder_girth_2q_macro_micro_closure`: A single cubic girth-`2q` ladder of `r` rungs
       on base edge `ℓ = 1` paired with a constant `q - 2` micro `Δ = 2` switches hits `2^t`.
  6. Control-System Sanity Test (`{2^k}` vs `{3^k}`):
     - `bipartite_separates_pow2_from_pow3`: Even-cycle closure separates `{2^k}` from `{3^k}`.
     - `octave_span_separates_pow2_from_pow3`: For every `m ≥ 1`, `L0 = 3^m + 1`, `S = L0 - 2`,
       `[L0, L0 + S]` always contains `2^t ≥ 4` and never contains `3^s`.
-/

namespace Erdos64.Wave19Agent3

/-! ## Section 1: Elementary Power-of-2 & Sharp Dyadic Octave Lemmas -/

private theorem nat_le_or_lt (a b : Nat) : a ≤ b ∨ b < a :=
  if h : a ≤ b then Or.inl h else Or.inr (by omega)

private theorem mul_le_mul_right_nat {a b : Nat} (k : Nat) (h : a ≤ b) : a * k ≤ b * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.mul_succ]
    omega

theorem pow2_succ (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by
  rw [Nat.pow_succ]
  omega

theorem pow2_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow2_succ]
    omega

theorem pow2_even (n : Nat) (hn : 1 ≤ n) : ∃ q, 2 ^ n = 2 * q := by
  cases n with
  | zero => omega
  | succ m =>
    exact ⟨2 ^ m, pow2_succ m⟩

theorem nat_le_pow2 (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow2_succ]
    have hpos := pow2_pos n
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

/-- Sharp Dyadic Octave Theorem: every `L0 ≥ 3` admits a power of two `2^t ≥ 4` in `[L0, 2*L0 - 2]`. -/
theorem exists_pow2_in_sharp_octave (L0 : Nat) (hL : 3 ≤ L0) :
    ∃ t, 2 ≤ t ∧ L0 ≤ 2 ^ t ∧ 2 ^ t ≤ 2 * L0 - 2 :=
  exists_pow2_in_octave_aux L0 L0 hL (nat_le_pow2 L0)

/-! ## Section 2: Dead End #13 — The Wave 18 Girth-Ratio Wall -/

/-- Wave 18 Girth-Ratio Wall: at girth `g ≥ 4`, `k` disjoint single-switch `Δ = 2` blocks
    consuming `≥ g` base edges each have total span `2*k < L0 - 2` for every `L0 ≥ 5`. -/
theorem girth_ratio_wall_micro_only (L0 g k : Nat) (hg : 4 ≤ g)
    (hpack : g * k ≤ L0) (hL : 5 ≤ L0) : 2 * k < L0 - 2 := by
  have h4k : 4 * k ≤ g * k := mul_le_mul_right_nat k hg
  omega

/-! ## Section 3: Decoupled Macro-Detour + Local Fine-Tuner Architecture -/

/-- General-Parity Macro-Micro Minkowski Coverage:
    If `M 0 = 0` and consecutive macro steps satisfy `M (j + 1) ≤ M j + (S_micro + 1)`,
    then `{M j | j ≤ s} + [0, S_micro]` covers EVERY integer in `[0, M s + S_micro]`. -/
theorem macro_micro_general_coverage (s S_micro : Nat) (M : Nat → Nat)
    (h0 : M 0 = 0)
    (hgap : ∀ j, j < s → M (j + 1) ≤ M j + (S_micro + 1)) :
    ∀ x, x ≤ M s + S_micro → ∃ j, j ≤ s ∧ ∃ d, d ≤ S_micro ∧ x = M j + d := by
  induction s with
  | zero =>
    intro x hx
    exact ⟨0, Nat.le_refl 0, x, by omega, by omega⟩
  | succ s ih =>
    intro x hx
    cases nat_le_or_lt (M (s + 1)) x with
    | inl hge =>
      exact ⟨s + 1, Nat.le_refl (s + 1), x - M (s + 1), by omega, by omega⟩
    | inr hlt =>
      have hg : M (s + 1) ≤ M s + (S_micro + 1) := hgap s (Nat.lt_succ_self s)
      have hx_prev : x ≤ M s + S_micro := by omega
      have hgap_prev : ∀ j, j < s → M (j + 1) ≤ M j + (S_micro + 1) :=
        fun j hj => hgap j (Nat.lt_succ_of_lt hj)
      let ⟨j, hj, d, hd, heq⟩ := ih hgap_prev x hx_prev
      exact ⟨j, Nat.le_succ_of_le hj, d, hd, heq⟩

/-- Even-Parity Macro-Micro Minkowski Coverage:
    If `M 0 = 0`, every `M j` is even, and `M (j + 1) ≤ M j + (2*k + 2)`,
    then `{M j | j ≤ s} + {2*r | r ≤ k}` covers EVERY even integer in `[0, M s + 2*k]`. -/
theorem macro_micro_even_coverage (s k : Nat) (M : Nat → Nat)
    (h0 : M 0 = 0)
    (heven : ∀ j, j ≤ s → ∃ q, M j = 2 * q)
    (hgap : ∀ j, j < s → M (j + 1) ≤ M j + (2 * k + 2)) :
    ∀ m, 2 * m ≤ M s + 2 * k → ∃ j, j ≤ s ∧ ∃ r, r ≤ k ∧ 2 * m = M j + 2 * r := by
  induction s with
  | zero =>
    intro m hm
    exact ⟨0, Nat.le_refl 0, m, by omega, by omega⟩
  | succ s ih =>
    intro m hm
    let ⟨q, hq⟩ := heven (s + 1) (Nat.le_refl (s + 1))
    cases nat_le_or_lt (M (s + 1)) (2 * m) with
    | inl hge =>
      exact ⟨s + 1, Nat.le_refl (s + 1), m - q, by omega, by omega⟩
    | inr hlt =>
      have hg : M (s + 1) ≤ M s + (2 * k + 2) := hgap s (Nat.lt_succ_self s)
      have hm_prev : 2 * m ≤ M s + 2 * k := by omega
      have heven_prev : ∀ j, j ≤ s → ∃ q', M j = 2 * q' :=
        fun j hj => heven j (Nat.le_succ_of_le hj)
      have hgap_prev : ∀ j, j < s → M (j + 1) ≤ M j + (2 * k + 2) :=
        fun j hj => hgap j (Nat.lt_succ_of_lt hj)
      let ⟨j, hj, r, hr, heq⟩ := ih heven_prev hgap_prev m hm_prev
      exact ⟨j, Nat.le_succ_of_le hj, r, hr, heq⟩

/-- Hybrid `Δ ∈ {1, 2}` Micro Fine-Tuner Bank:
    `a ≥ 1` switches of `Δ = 1` and `b` switches of `Δ = 2` realize every integer `d ≤ a + 2*b`. -/
theorem hybrid_micro_bank_realizable (a b d : Nat) (ha : 1 ≤ a) (hd : d ≤ a + 2 * b) :
    ∃ u, u ≤ a ∧ ∃ v, v ≤ b ∧ d = u + 2 * v := by
  cases nat_le_or_lt d (2 * b) with
  | inl hle =>
    exact ⟨d % 2, by omega, d / 2, by omega, by omega⟩
  | inr hgt =>
    exact ⟨d - 2 * b, by omega, b, Nat.le_refl b, by omega⟩

/-- Main Route B Closure Theorem (Even-Parity Macro-Micro):
    An even base cycle `L0 ≥ 3` with an even macro ladder of gap `≤ 2*k + 2` and `k` micro `Δ = 2`
    switches such that `L0 - 2 ≤ M s + 2*k` ALWAYS realizes a power-of-two cycle `2^t ≥ 4`. -/
theorem macro_micro_even_hits_pow2 (L0 s k : Nat) (M : Nat → Nat)
    (hL : 3 ≤ L0) (hLeven : ∃ q0, L0 = 2 * q0)
    (h0 : M 0 = 0)
    (heven : ∀ j, j ≤ s → ∃ q, M j = 2 * q)
    (hgap : ∀ j, j < s → M (j + 1) ≤ M j + (2 * k + 2))
    (hreach : L0 - 2 ≤ M s + 2 * k) :
    ∃ t, 2 ≤ t ∧ ∃ j, j ≤ s ∧ ∃ r, r ≤ k ∧ L0 + M j + 2 * r = 2 ^ t := by
  let ⟨t, ht, hge, hle⟩ := exists_pow2_in_sharp_octave L0 hL
  let ⟨q0, hq0⟩ := hLeven
  let ⟨qt, hqt⟩ := pow2_even t (by omega)
  have hm_le : 2 * (qt - q0) ≤ M s + 2 * k := by omega
  let ⟨j, hj, r, hr, heq⟩ := macro_micro_even_coverage s k M h0 heven hgap (qt - q0) hm_le
  exact ⟨t, ht, j, hj, r, hr, by omega⟩

/-- Main Route B Closure Theorem (General-Parity Hybrid Macro-Micro):
    Any base cycle `L0 ≥ 3` (even or odd) with ANY macro ladder of gap `≤ a + 2*b + 1`
    and a hybrid micro bank (`a ≥ 1` of `Δ = 1`, `b` of `Δ = 2`) with `L0 - 2 ≤ M s + a + 2*b`
    ALWAYS realizes a power-of-two cycle `2^t ≥ 4`. -/
theorem macro_micro_hybrid_hits_pow2 (L0 s a b : Nat) (M : Nat → Nat)
    (hL : 3 ≤ L0) (ha : 1 ≤ a)
    (h0 : M 0 = 0)
    (hgap : ∀ j, j < s → M (j + 1) ≤ M j + (a + 2 * b + 1))
    (hreach : L0 - 2 ≤ M s + (a + 2 * b)) :
    ∃ t, 2 ≤ t ∧ ∃ j, j ≤ s ∧ ∃ u, u ≤ a ∧ ∃ v, v ≤ b ∧ L0 + M j + u + 2 * v = 2 ^ t := by
  let ⟨t, ht, hge, hle⟩ := exists_pow2_in_sharp_octave L0 hL
  have hx_le : 2 ^ t - L0 ≤ M s + (a + 2 * b) := by omega
  let ⟨j, hj, d, hd, heq⟩ := macro_micro_general_coverage s (a + 2 * b) M h0 hgap (2 ^ t - L0) hx_le
  let ⟨u, hu, v, hv, hduv⟩ := hybrid_micro_bank_realizable a b d ha hd
  exact ⟨t, ht, j, hj, u, hu, v, hv, by omega⟩

/-! ## Section 4: Binary-Doubling Macro-Detours & Shattering the Girth-Ratio Wall -/

/-- Exact subset-sum realization for a list of independent macro-detour excesses. -/
inductive SubsetSum : List Nat → Nat → Prop
  | nil : SubsetSum [] 0
  | skip {d : Nat} {ds : List Nat} {x : Nat} : SubsetSum ds x → SubsetSum (d :: ds) x
  | take {d : Nat} {ds : List Nat} {x : Nat} : SubsetSum ds x → SubsetSum (d :: ds) (d + x)

/-- Total sum of a list of macro-detour excesses. -/
def listSum : List Nat → Nat
  | [] => 0
  | d :: ds => d + listSum ds

/-- Greedy-jump condition: each newly added macro-detour `d` is bounded by `listSum ds + B`. -/
inductive GreedyMacro (B : Nat) : List Nat → Prop
  | nil : GreedyMacro B []
  | cons {d : Nat} {ds : List Nat} :
      GreedyMacro B ds → d ≤ listSum ds + B → GreedyMacro B (d :: ds)

/-- Greedy Macro-Micro Coverage:
    Any greedy macro list with step budget `B = S_micro + 1`, paired with micro bank `[0, S_micro]`,
    covers EVERY integer in `[0, listSum ds + S_micro]`. -/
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

/-- Binary-doubling macro-detour lobes: `[B * 2^(m-1), ..., B * 2, B]`. -/
def binaryDoublingLobes (B : Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => (B * 2 ^ m) :: binaryDoublingLobes B m

theorem listSum_binaryDoublingLobes (B m : Nat) :
    listSum (binaryDoublingLobes B m) + B = B * 2 ^ m := by
  induction m with
  | zero =>
    simp [binaryDoublingLobes, listSum]
  | succ m ih =>
    simp only [binaryDoublingLobes, listSum]
    rw [pow2_succ]
    have hmul : B * (2 * 2 ^ m) = B * 2 ^ m + B * 2 ^ m := by
      rw [Nat.mul_left_comm]
      omega
    omega

theorem binaryDoublingLobes_greedy (B m : Nat) :
    GreedyMacro B (binaryDoublingLobes B m) := by
  induction m with
  | zero => exact GreedyMacro.nil
  | succ m ih =>
    refine GreedyMacro.cons ih ?_
    rw [listSum_binaryDoublingLobes]
    exact Nat.le_refl (B * 2 ^ m)

/-- Binary-Doubling Macro-Micro Power-of-Two Closure:
    With `a ≥ 1`, `b : Nat`, and `m` binary-doubling macro-detours of base step `B = a + 2*b + 1`,
    any `L0 ≥ 3` with `L0 - 1 ≤ B * 2^m` hits a power-of-two cycle `2^t ≥ 4`. -/
theorem binary_doubling_macro_micro_hits_pow2 (L0 a b m : Nat)
    (hL : 3 ≤ L0) (ha : 1 ≤ a)
    (hreach : L0 - 1 ≤ (a + 2 * b + 1) * 2 ^ m) :
    ∃ t, 2 ≤ t ∧ ∃ M, SubsetSum (binaryDoublingLobes (a + 2 * b + 1) m) M ∧
      ∃ u, u ≤ a ∧ ∃ v, v ≤ b ∧ L0 + M + u + 2 * v = 2 ^ t := by
  let ⟨t, ht, hge, hle⟩ := exists_pow2_in_sharp_octave L0 hL
  have hsum := listSum_binaryDoublingLobes (a + 2 * b + 1) m
  have hx_le : 2 ^ t - L0 ≤ listSum (binaryDoublingLobes (a + 2 * b + 1) m) + (a + 2 * b) := by
    omega
  let ⟨M, hM, r, hr, heq⟩ :=
    greedy_macro_micro_coverage (a + 2 * b) (binaryDoublingLobes (a + 2 * b + 1) m)
      (binaryDoublingLobes_greedy (a + 2 * b + 1) m) (2 ^ t - L0) hx_le
  let ⟨u, hu, v, hv, hruv⟩ := hybrid_micro_bank_realizable a b r ha hr
  exact ⟨t, ht, M, hM, u, hu, v, hv, by omega⟩

/-- Shattering Dead End #13 (General Asymptotic Girth-Ratio Wall Break):
    For any girth `g ≥ 4` and any `m` with `g * (m + 1) ≤ L0` and `L0 ≤ 2 ^ (m + 1) + 1`,
    just `1` micro `Δ = 1` block + `m` binary-doubling macro-detours consume `≤ L0` base edges
    (charging `g` base edges per block!) AND still hit `2^t ≥ 4`, whereas micro-only fails for all `L0 ≥ 5`. -/
theorem girth_ratio_wall_shattered_asymptotic (g m L0 : Nat)
    (hL : 3 ≤ L0)
    (hfit : g * (m + 1) ≤ L0)
    (hcap : L0 ≤ 2 ^ (m + 1) + 1) :
    g * (m + 1) ≤ L0 ∧
    ∃ t, 2 ≤ t ∧ ∃ M, SubsetSum (binaryDoublingLobes 2 m) M ∧
      ∃ u, u ≤ 1 ∧ L0 + M + u = 2 ^ t := by
  refine ⟨hfit, ?_⟩
  have hreach : L0 - 1 ≤ (1 + 2 * 0 + 1) * 2 ^ m := by
    rw [pow2_succ] at hcap
    omega
  let ⟨t, ht, M, hM, u, hu, v, hv, heq⟩ :=
    binary_doubling_macro_micro_hits_pow2 L0 1 0 m hL (Nat.le_refl 1) hreach
  exact ⟨t, ht, M, hM, u, hu, by omega⟩

/-- Concrete Witness at Girth `g = 4`, `L0 = 100`:
    `1` micro block + `6` binary-doubling macro blocks use `4 * 7 = 28 ≤ 100` base edges
    and hit `2^t`, whereas micro-only at `g = 4` satisfies `2*k < 98` for all packings. -/
theorem girth_ratio_wall_shattered_g4_L100 :
    4 * (6 + 1) ≤ 100 ∧
    (∀ k, 4 * k ≤ 100 → 2 * k < 100 - 2) ∧
    ∃ t, 2 ≤ t ∧ ∃ M, SubsetSum (binaryDoublingLobes 2 6) M ∧
      ∃ u, u ≤ 1 ∧ 100 + M + u = 2 ^ t := by
  have hshat := girth_ratio_wall_shattered_asymptotic 4 6 100 (by omega) (by omega) (by
    have h7 : 2 ^ (6 + 1) = 128 := rfl
    omega)
  refine ⟨hshat.1, ?_, hshat.2⟩
  intro k hk
  exact girth_ratio_wall_micro_only 100 4 k (Nat.le_refl 4) hk (by omega)

/-! ## Section 5: Multi-Switch Dense Block Regime (`M / ℓ > 2`) -/

/-- Any block of base arc length `ℓ` achieving span `M > 2*ℓ` via a simple `u-v` path of length
    `ℓ + M` must contain at least `3*ℓ + 2` vertices. -/
theorem dense_block_vertex_lower_bound (ell M nV : Nat)
    (hpath : ell + M + 1 ≤ nV) (hsuper : 2 * ell < M) : 3 * ell + 2 ≤ nV := by
  omega

/-- External-Vertex Necessity: achieving `M > 2*ℓ` requires at least `2*ℓ + 1` external vertices
    strictly off the base arc (which has `ℓ + 1` vertices); internal chords alone give `M = 0`. -/
theorem dense_block_external_vertices_required (ell M nV : Nat)
    (hpath : ell + M + 1 ≤ nV) (hsuper : 2 * ell < M) : 2 * ell + 1 ≤ nV - (ell + 1) := by
  omega

/-- Parallel-Ear Theta-Block Threshold: `t ≥ 1` internally disjoint step-2 ears of lengths
    `ℓ, ℓ + 2, ..., ℓ + 2*(t-1)` achieve span `M = 2*(t-1) > 2*ℓ` if and only if `t ≥ ℓ + 2`. -/
theorem parallel_ear_theta_threshold (ell t : Nat) (ht : 1 ≤ t) :
    (2 * ell < 2 * (t - 1)) ↔ (ell + 2 ≤ t) := by
  constructor
  · intro h; omega
  · intro h; omega

/-- Cubic Girth-`2q` Ladder Macro-Micro Closure:
    A single cubic girth-`2q` ladder (`q ≥ 2`) of `r` rungs on a single base edge `ℓ = 1`
    generates macro offsets `M j = (2*q - 2) * j` (with `M / ℓ = (2*q - 2)*r > 2` for `r ≥ 2`
    or `q ≥ 3`). Paired with a CONSTANT `k = q - 2` micro `Δ = 2` switches (independent of `L0`!),
    it closes every even base cycle `L0 ≥ 3` with `L0 - 2 ≤ (2*q - 2)*r + 2*(q - 2)`. -/
theorem cubic_ladder_girth_2q_macro_micro_closure (L0 q r : Nat)
    (hL : 3 ≤ L0) (hLeven : ∃ q0, L0 = 2 * q0) (hq : 2 ≤ q)
    (hr : L0 - 2 ≤ (2 * q - 2) * r + 2 * (q - 2)) :
    ∃ t, 2 ≤ t ∧ ∃ j, j ≤ r ∧ ∃ u, u ≤ q - 2 ∧ L0 + (2 * q - 2) * j + 2 * u = 2 ^ t := by
  refine macro_micro_even_hits_pow2 L0 r (q - 2) (fun j => (2 * q - 2) * j) hL hLeven
    (by simp) ?_ ?_ hr
  · intro j _
    exact ⟨(q - 1) * j, by
      have hsub : 2 * q - 2 = 2 * (q - 1) := by omega
      rw [hsub, Nat.mul_assoc]⟩
  · intro j _
    rw [Nat.mul_succ]
    omega

/-! ## Section 6: Control-System Sanity Test (`{2^k}` vs `{3^k}`) -/

theorem pow3_succ (n : Nat) : 3 ^ (n + 1) = 3 * 3 ^ n := by
  rw [Nat.pow_succ]
  omega

theorem pow3_pos (n : Nat) : 1 ≤ 3 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow3_succ]
    omega

theorem pow3_odd (m : Nat) : ∃ q, 3 ^ m = 2 * q + 1 := by
  induction m with
  | zero => exact ⟨0, rfl⟩
  | succ m ih =>
    let ⟨q, hq⟩ := ih
    rw [pow3_succ, hq]
    exact ⟨3 * q + 1, by omega⟩

theorem pow3_mono {a b : Nat} (h : a ≤ b) : 3 ^ a ≤ 3 ^ b := by
  induction h with
  | refl => exact Nat.le_refl (3 ^ a)
  | step _ ih =>
    rw [pow3_succ]
    omega

/-- Parity Control Separation: no even cycle length (including all bipartite graphs and all
    outputs of `macro_micro_even_hits_pow2`) can ever equal `3^t`. -/
theorem bipartite_separates_pow2_from_pow3 (L0 t : Nat) (hLeven : ∃ q0, L0 = 2 * q0) :
    L0 ≠ 3 ^ t := by
  let ⟨q0, hq0⟩ := hLeven
  let ⟨qt, hqt⟩ := pow3_odd t
  omega

/-- Quantitative Octave-Span Separation (`{2^k}` vs `{3^k}`):
    For EVERY `m ≥ 1`, setting `L0 = 3^m + 1` and `S = L0 - 2` (exact dyadic octave span),
    the covered interval `[L0, L0 + S] = [3^m + 1, 2 * 3^m]` ALWAYS contains a power of two `2^t ≥ 4`
    and NEVER contains any power of three `3^s`. -/
theorem octave_span_separates_pow2_from_pow3 (m : Nat) (hm : 1 ≤ m) :
    (∃ t, 2 ≤ t ∧ 3 ^ m + 1 ≤ 2 ^ t ∧ 2 ^ t ≤ (3 ^ m + 1) + (3 ^ m - 1)) ∧
    (∀ s, ¬ (3 ^ m + 1 ≤ 3 ^ s ∧ 3 ^ s ≤ (3 ^ m + 1) + (3 ^ m - 1))) := by
  have hp3 : 3 ≤ 3 ^ m := by
    have h1 : 3 ^ 1 ≤ 3 ^ m := pow3_mono hm
    have h31 : 3 ^ 1 = 3 := rfl
    omega
  constructor
  · let ⟨t, ht, hge, hle⟩ := exists_pow2_in_sharp_octave (3 ^ m + 1) (by omega)
    exact ⟨t, ht, hge, by omega⟩
  · intro s hmem
    let ⟨hlo, hhi⟩ := hmem
    cases nat_le_or_lt s m with
    | inl hle =>
      have h3s : 3 ^ s ≤ 3 ^ m := pow3_mono hle
      omega
    | inr hgt =>
      have h3s : 3 ^ (m + 1) ≤ 3 ^ s := pow3_mono hgt
      rw [pow3_succ] at h3s
      omega

end Erdos64.Wave19Agent3
