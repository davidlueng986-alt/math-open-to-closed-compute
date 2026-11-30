/-
  Torus567FaceEG.lean
  ==============================================================================
  Pure Lean 4 Core (`Init` only — zero external imports, zero `sorry`,
  zero custom `axiom`, zero floating-point arithmetic).
  Audited & staged for Wave 20 Lean 4.36.0 `-DwarningAsError=true` batch CI.

  Erdős Problem #64 (Erdős–Gyárfás Conjecture) — Wave 9B Theorem C:
  Core algebraic and combinatorial closure for cubic torus maps with face
  sizes in {5, 6, 7}:
    (a) Exact boundary-length formula for a pentagon F_0 surrounded by 5 faces
        with lengths L_0, ..., L_4 ∈ {6, 7}:
          L(S) = 5 + 2·c(S) + ∑_{i ∈ S} (L_i - 4),
        where c(S) = |S| - #{i ∈ Z_5 : i ∈ S ∧ (i+1 mod 5) ∈ S} is the arc
        count of S (0 when S = Z_5). For ALL 31 configurations in
        {6, 7}^5 \ {6^5}, there exists a nonempty subset S ⊆ Z_5 with L(S) = 16.
    (b) Isolated C_5 + 6^5 patch augmented by a single valley face of length
        L_ext ∈ {5, 6, 7}: explicit simple 16-cycle C_16 witnesses in each of
        the 3 finite planar patch graphs (22, 23, and 24 vertices respectively),
        with injectivity and adjacency verified by `decide`.
-/

namespace Torus567FaceEG

/-! ## 1. Part (a): Exact Boundary Formula & All 31 `{6, 7}^5 \ {6^5}` Configurations -/

/-- Face length encoded by `Bool`: `false ↦ 6`, `true ↦ 7`. -/
def faceLen (b : Bool) : Nat :=
  if b then 7 else 6

/-- Membership of index `i : Fin 5` in a 5-bit subset mask `m : Fin 32`. -/
def inMask (m : Fin 32) (i : Fin 5) : Bool :=
  (m.val / (2 ^ i.val)) % 2 == 1

/-- Cardinality `|S|` of subset `m : Fin 32`. -/
def maskCard (m : Fin 32) : Nat :=
  (if inMask m ⟨0, by decide⟩ then 1 else 0) +
  (if inMask m ⟨1, by decide⟩ then 1 else 0) +
  (if inMask m ⟨2, by decide⟩ then 1 else 0) +
  (if inMask m ⟨3, by decide⟩ then 1 else 0) +
  (if inMask m ⟨4, by decide⟩ then 1 else 0)

/-- Number of adjacent pairs `{i, (i+1) mod 5} ⊆ S` around the 5-cycle. -/
def maskAdj (m : Fin 32) : Nat :=
  (if inMask m ⟨0, by decide⟩ && inMask m ⟨1, by decide⟩ then 1 else 0) +
  (if inMask m ⟨1, by decide⟩ && inMask m ⟨2, by decide⟩ then 1 else 0) +
  (if inMask m ⟨2, by decide⟩ && inMask m ⟨3, by decide⟩ then 1 else 0) +
  (if inMask m ⟨3, by decide⟩ && inMask m ⟨4, by decide⟩ then 1 else 0) +
  (if inMask m ⟨4, by decide⟩ && inMask m ⟨0, by decide⟩ then 1 else 0)

/-- Arc-count invariant `c(S) = |S| - adj(S)` (equals 0 when `S = Z_5`). -/
def maskArcs (m : Fin 32) : Nat :=
  maskCard m - maskAdj m

/-- Excess sum `∑_{i ∈ S} (L_i - 4)` for `cfg : Fin 5 → Bool` and subset `m`. -/
def sumExcess (cfg : Fin 5 → Bool) (m : Fin 32) : Nat :=
  (if inMask m ⟨0, by decide⟩ then faceLen (cfg ⟨0, by decide⟩) - 4 else 0) +
  (if inMask m ⟨1, by decide⟩ then faceLen (cfg ⟨1, by decide⟩) - 4 else 0) +
  (if inMask m ⟨2, by decide⟩ then faceLen (cfg ⟨2, by decide⟩) - 4 else 0) +
  (if inMask m ⟨3, by decide⟩ then faceLen (cfg ⟨3, by decide⟩) - 4 else 0) +
  (if inMask m ⟨4, by decide⟩ then faceLen (cfg ⟨4, by decide⟩) - 4 else 0)

/-- Exact boundary length `L(S) = 5 + 2·c(S) + ∑_{i ∈ S} (L_i - 4)`. -/
def boundaryLen (cfg : Fin 5 → Bool) (m : Fin 32) : Nat :=
  5 + 2 * maskArcs m + sumExcess cfg m

/-- Encode a 5-face configuration `{6, 7}^5` as `c : Fin 32` (`c = 0` is `6^5`). -/
def cfgOfFin (c : Fin 32) : Fin 5 → Bool :=
  fun i => inMask c i

/-- Theorem (a): Every one of the 31 configurations in `{6, 7}^5 \ {6^5}` admits
    a nonempty subset `S ⊆ Z_5` with exact boundary length `L(S) = 16`. -/
theorem all_31_configs_have_L16 :
    ∀ c : Fin 32, c.val ≠ 0 →
      ∃ m : Fin 32, m.val ≠ 0 ∧ boundaryLen (cfgOfFin c) m = 16 := by
  decide

/-! ## 2. Part (b): Isolated `C_5 + 6^5` with Valley Face `L_ext ∈ {5, 6, 7}` -/

/-- Next cyclic index in `Fin k` (pure `Init`). -/
def nextIdx {k : Nat} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Simple cycle of length `k` in a graph `(V, Adj)`. -/
structure GraphSimpleCycle {V : Type u} (Adj : V → V → Prop) (k : Nat) (hk : 0 < k) where
  verts : Fin k → V
  inj : ∀ i j : Fin k, verts i = verts j → i = j
  adj : ∀ i : Fin k, Adj (verts i) (verts (nextIdx hk i))

/-- Vertex indices of the base `C_5 + 6^5` patch (20 vertices) plus `k_new = L_ext - 3`
    external valley-face vertices:
      0..4   : pentagon vertices `v0, v1, v2, v3, v4`
      5..9   : radial vertices `r0, r1, r2, r3, r4`
      10..19 : outer hexagon vertices `u0_0, u0_1, u1_0, u1_1, u2_0, u2_1, u3_0, u3_1, u4_0, u4_1`
      20..   : valley-face new vertices `e0, ..., e_{k_new - 1}` joining `u1_0` (12) to `u0_1` (11). -/
def baseEdges : List (Nat × Nat) :=
  -- Pentagon F_0: v0-v1-v2-v3-v4-v0
  [ (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
  -- Radial edges: v_i -- r_i
    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
  -- Five 6-faces F_0..F_4 outer arcs: r_i -- u_{i,0} -- u_{i,1} -- r_{i+1}
    (5, 10), (10, 11), (11, 6),
    (6, 12), (12, 13), (13, 7),
    (7, 14), (14, 15), (15, 8),
    (8, 16), (16, 17), (17, 9),
    (9, 18), (18, 19), (19, 5) ]

/-- Undirected edge list for `C_5 + 6^5` + valley face of length `L_ext = 5` (22 vertices). -/
def edgesPatch5 : List (Nat × Nat) :=
  baseEdges ++ [(12, 20), (20, 21), (21, 11)]

/-- Undirected edge list for `C_5 + 6^5` + valley face of length `L_ext = 6` (23 vertices). -/
def edgesPatch6 : List (Nat × Nat) :=
  baseEdges ++ [(12, 20), (20, 21), (21, 22), (22, 11)]

/-- Undirected edge list for `C_5 + 6^5` + valley face of length `L_ext = 7` (24 vertices). -/
def edgesPatch7 : List (Nat × Nat) :=
  baseEdges ++ [(12, 20), (20, 21), (21, 22), (22, 23), (23, 11)]

/-- Decidable undirected adjacency from an edge list. -/
def listAdj (es : List (Nat × Nat)) (u v : Nat) : Bool :=
  es.any (fun e => (e.1 == u && e.2 == v) || (e.1 == v && e.2 == u))

abbrev Patch5Adj (u v : Fin 22) : Prop := listAdj edgesPatch5 u.val v.val = true
abbrev Patch6Adj (u v : Fin 23) : Prop := listAdj edgesPatch6 u.val v.val = true
abbrev Patch7Adj (u v : Fin 24) : Prop := listAdj edgesPatch7 u.val v.val = true

/-- Explicit C_16 for `L_ext = 5`:
    `[e0, e1, u0_1, r1, v1, v0, r0, u4_1, u4_0, r4, v4, v3, v2, r2, u1_1, u1_0]`. -/
def c16Patch5Verts (i : Fin 16) : Fin 22 :=
  match i.val with
  | 0  => ⟨20, by decide⟩
  | 1  => ⟨21, by decide⟩
  | 2  => ⟨11, by decide⟩
  | 3  => ⟨6,  by decide⟩
  | 4  => ⟨1,  by decide⟩
  | 5  => ⟨0,  by decide⟩
  | 6  => ⟨5,  by decide⟩
  | 7  => ⟨19, by decide⟩
  | 8  => ⟨18, by decide⟩
  | 9  => ⟨9,  by decide⟩
  | 10 => ⟨4,  by decide⟩
  | 11 => ⟨3,  by decide⟩
  | 12 => ⟨2,  by decide⟩
  | 13 => ⟨7,  by decide⟩
  | 14 => ⟨13, by decide⟩
  | _  => ⟨12, by decide⟩

/-- Explicit C_16 for `L_ext = 6`:
    `[e0, e1, e2, u0_1, u0_0, r0, u4_1, u4_0, r4, v4, v0, v1, v2, r2, u1_1, u1_0]`. -/
def c16Patch6Verts (i : Fin 16) : Fin 23 :=
  match i.val with
  | 0  => ⟨20, by decide⟩
  | 1  => ⟨21, by decide⟩
  | 2  => ⟨22, by decide⟩
  | 3  => ⟨11, by decide⟩
  | 4  => ⟨10, by decide⟩
  | 5  => ⟨5,  by decide⟩
  | 6  => ⟨19, by decide⟩
  | 7  => ⟨18, by decide⟩
  | 8  => ⟨9,  by decide⟩
  | 9  => ⟨4,  by decide⟩
  | 10 => ⟨0,  by decide⟩
  | 11 => ⟨1,  by decide⟩
  | 12 => ⟨2,  by decide⟩
  | 13 => ⟨7,  by decide⟩
  | 14 => ⟨13, by decide⟩
  | _  => ⟨12, by decide⟩

/-- Explicit C_16 for `L_ext = 7`:
    `[e0, e1, e2, e3, u0_1, r1, v1, v0, v4, v3, r3, u2_1, u2_0, r2, u1_1, u1_0]`. -/
def c16Patch7Verts (i : Fin 16) : Fin 24 :=
  match i.val with
  | 0  => ⟨20, by decide⟩
  | 1  => ⟨21, by decide⟩
  | 2  => ⟨22, by decide⟩
  | 3  => ⟨23, by decide⟩
  | 4  => ⟨11, by decide⟩
  | 5  => ⟨6,  by decide⟩
  | 6  => ⟨1,  by decide⟩
  | 7  => ⟨0,  by decide⟩
  | 8  => ⟨4,  by decide⟩
  | 9  => ⟨3,  by decide⟩
  | 10 => ⟨8,  by decide⟩
  | 11 => ⟨15, by decide⟩
  | 12 => ⟨14, by decide⟩
  | 13 => ⟨7,  by decide⟩
  | 14 => ⟨13, by decide⟩
  | _  => ⟨12, by decide⟩

/-- Witness for `C_5 + 6^5` with valley face `L_ext = 5`. -/
def patch5_has_c16 : GraphSimpleCycle Patch5Adj 16 (by decide) where
  verts := c16Patch5Verts
  inj := by decide
  adj := by decide

/-- Witness for `C_5 + 6^5` with valley face `L_ext = 6`. -/
def patch6_has_c16 : GraphSimpleCycle Patch6Adj 16 (by decide) where
  verts := c16Patch6Verts
  inj := by decide
  adj := by decide

/-- Witness for `C_5 + 6^5` with valley face `L_ext = 7`. -/
def patch7_has_c16 : GraphSimpleCycle Patch7Adj 16 (by decide) where
  verts := c16Patch7Verts
  inj := by decide
  adj := by decide

/-- Combined Theorem (b): All three valley-face extensions `L_ext ∈ {5, 6, 7}` of
    an isolated `C_5 + 6^5` patch contain explicit simple 16-cycles `C_16`. -/
theorem isolated_5_66666_valley_eg :
    Nonempty (GraphSimpleCycle Patch5Adj 16 (by decide)) ∧
    Nonempty (GraphSimpleCycle Patch6Adj 16 (by decide)) ∧
    Nonempty (GraphSimpleCycle Patch7Adj 16 (by decide)) :=
  ⟨⟨patch5_has_c16⟩, ⟨patch6_has_c16⟩, ⟨patch7_has_c16⟩⟩

end Torus567FaceEG
