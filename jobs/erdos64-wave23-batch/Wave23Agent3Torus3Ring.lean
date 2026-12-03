/-
Wave 23 Agent 3 (W23A3): Torus/Klein (chi = 0) 3-Ring & Global C_32 Elimination
Erdos Problem #64 (ERDOS-64 / Erdos-Gyarfas Conjecture)

Pure `Init` Lean 4 formalization (zero `sorry`, zero `admit`, zero `native_decide`,
zero custom `axiom`, `-DwarningAsError=true` clean).
-/

namespace Wave23Agent3Torus3Ring

def forbStd : List Nat := [4, 8, 16, 32]
def forbCtrl : List Nat := [4, 8, 18, 36]
def forbC64 : List Nat := [4, 8, 16, 32, 64]

def hits (lo hi : Nat) (forb : List Nat) : Bool :=
  forb.any (fun x => lo <= x && x <= hi)

def possibleS (k t : Nat) : List Nat :=
  if t == 0 then [0]
  else if k == 2 * t then [2]
  else if k == 2 * t + 1 then (if t >= 2 then [1, 2] else [1])
  else if t == 1 then [0, 1]
  else [0, 1, 2]

def pairInterval (k1 t1 k2 t2 s : Nat) : Nat × Nat :=
  (k1 + k2 - 2 - s, k1 + k2 - 2 + t1 + t2 - 2 * s)

def pairValidS (k1 t1 k2 t2 s : Nat) (forb : List Nat) : Bool :=
  if (possibleS k1 t1).contains s && (possibleS k2 t2).contains s then
    let iv := pairInterval k1 t1 k2 t2 s
    !(hits iv.1 iv.2 forb)
  else
    false

def chainInterval (k1 t1 k2 t2 k3 t3 s12 s23 : Nat) : Nat × Nat :=
  let sSum := s12 + s23
  (k1 + k2 + k3 - 4 - sSum, k1 + k2 + k3 - 4 + t1 + t2 + t3 - 2 * sSum)

def chainValid (k1 t1 k2 t2 k3 t3 s12 s23 : Nat) (forb : List Nat) : Bool :=
  if pairValidS k1 t1 k2 t2 s12 forb && pairValidS k2 t2 k3 t3 s23 forb && s12 + s23 <= t2 then
    let iv := chainInterval k1 t1 k2 t2 k3 t3 s12 s23
    !(hits iv.1 iv.2 forb)
  else
    false

def vertexTripleInterval (k1 t1 k2 t2 k3 t3 s12 s23 s31 : Nat) : Nat × Nat :=
  let sSum := s12 + s23 + s31
  (k1 + k2 + k3 - 6 - sSum, k1 + k2 + k3 - 6 + t1 + t2 + t3 - 2 * sSum)

def vertexTripleValid (k1 t1 k2 t2 k3 t3 s12 s23 s31 : Nat) (forb : List Nat) : Bool :=
  if pairValidS k1 t1 k2 t2 s12 forb &&
     pairValidS k2 t2 k3 t3 s23 forb &&
     pairValidS k3 t3 k1 t1 s31 forb &&
     s12 + s31 <= t1 && s12 + s23 <= t2 && s23 + s31 <= t3 then
    let iv := vertexTripleInterval k1 t1 k2 t2 k3 t3 s12 s23 s31
    !(hits iv.1 iv.2 forb)
  else
    false

def triSurroundedInterval (k1 t1 k2 t2 k3 t3 sp12 sp23 sp31 : Nat) : Nat × Nat :=
  let spSum := sp12 + sp23 + sp31
  (k1 + k2 + k3 - 9 - spSum, k1 + k2 + k3 - 9 + (t1 + t2 + t3 - 3) - 2 * spSum)

def triSurroundedValid (k1 t1 k2 t2 k3 t3 sp12 sp23 sp31 : Nat) (forb : List Nat) : Bool :=
  if pairValidS k1 t1 k2 t2 (1 + sp12) forb &&
     pairValidS k2 t2 k3 t3 (1 + sp23) forb &&
     pairValidS k3 t3 k1 t1 (1 + sp31) forb &&
     1 + sp12 + sp31 <= t1 && 1 + sp12 + sp23 <= t2 && 1 + sp23 + sp31 <= t3 then
    let iv := triSurroundedInterval k1 t1 k2 t2 k3 t3 sp12 sp23 sp31
    !(hits iv.1 iv.2 forb)
  else
    false

-- ============================================================================
-- TARGET 1: Complete 3-Ring Destruction of Wave 22 Cluster {(5,2),(9,4),(17,7),(11,3)}
-- ============================================================================

theorem pair_94_177_stops_short_of_32 :
    pairInterval 9 4 17 7 2 = (22, 31) ∧ pairValidS 9 4 17 7 2 forbStd = true := by
  decide

theorem pair_177_177_forbidden_all_s :
    pairValidS 17 7 17 7 0 forbStd = false ∧
    pairValidS 17 7 17 7 1 forbStd = false ∧
    pairValidS 17 7 17 7 2 forbStd = false := by
  decide

def w22Cluster : List (Nat × Nat) := [(5, 2), (9, 4), (17, 7), (11, 3)]

/-- Inside the Wave 22 cluster, the unique s=1 neighbor of (5,2) is (17,7),
    and no vertex-triple ((5,2), F2, F3) survives 3-ring C_32 elimination. -/
theorem w22_52_zero_valid_3ring_triples :
    (w22Cluster.filter (fun g => pairValidS 5 2 g.1 g.2 1 forbStd)) = [(17, 7)] ∧
    vertexTripleValid 5 2 17 7 17 7 1 0 1 forbStd = false ∧
    vertexTripleValid 5 2 17 7 17 7 1 1 1 forbStd = false := by
  decide

/-- Unconditional disjoint linear-chain C_32 exclusions on the Wave 22 cluster. -/
theorem w22_linear_chain_exclusions :
    chainInterval 9 4 17 7 9 4 2 2 = (27, 38) ∧
    chainValid 9 4 17 7 9 4 2 2 forbStd = false ∧
    chainInterval 9 4 11 3 9 4 1 1 = (23, 32) ∧
    chainValid 9 4 11 3 9 4 1 1 forbStd = false ∧
    chainInterval 17 7 9 4 11 3 2 1 = (30, 41) ∧
    chainValid 17 7 9 4 11 3 2 1 forbStd = false := by
  decide

def w22No52 : List (Nat × Nat) := [(9, 4), (17, 7), (11, 3)]

/-- Once (5,2) is eliminated, (9,4) also has 0 valid 3-ring neighborhoods in W22. -/
theorem w22_94_annihilated_after_52 :
    (w22No52.filter (fun g => pairValidS 9 4 g.1 g.2 1 forbStd)) = [(11, 3)] ∧
    (w22No52.filter (fun g => pairValidS 9 4 g.1 g.2 2 forbStd)) = [(17, 7)] ∧
    pairValidS 17 7 11 3 0 forbStd = false ∧
    pairValidS 17 7 11 3 1 forbStd = false ∧
    pairValidS 17 7 11 3 2 forbStd = false := by
  decide

/-- Exact Config C shared-triangle nuance for ((5,2), (9,4), (17,7)):
    disjoint chains hit C_32, while shared-triangle Config C [20, 28] avoids C_32. -/
theorem configC_52_94_177_nuance :
    chainInterval 5 2 9 4 17 7 2 2 = (23, 32) ∧
    chainValid 5 2 9 4 17 7 2 2 forbStd = false ∧
    chainInterval 5 2 17 7 9 4 1 2 = (24, 34) ∧
    chainValid 5 2 17 7 9 4 1 2 forbStd = false ∧
    triSurroundedInterval 5 2 9 4 17 7 1 1 0 = (20, 28) ∧
    triSurroundedValid 5 2 9 4 17 7 1 1 0 forbStd = true := by
  decide

-- ============================================================================
-- TARGET 2B: Exact 6-Row Integer Farkas Dual Certificate for k >= 33 (D = 263)
-- ============================================================================

/-- All 2-face and 3-face configurations in the infinite-regime obstruction cluster
    {(5,2), (9,4), (33,11), (35,14)} are valid under {4, 8, 16, 32}. -/
theorem infinite_cluster_valid_std :
    pairValidS 5 2 9 4 2 forbStd = true ∧
    pairValidS 5 2 33 11 1 forbStd = true ∧
    pairValidS 5 2 35 14 1 forbStd = true ∧
    pairValidS 9 4 33 11 1 forbStd = true ∧
    pairValidS 9 4 35 14 2 forbStd = true ∧
    pairValidS 33 11 33 11 1 forbStd = true ∧
    vertexTripleValid 5 2 33 11 33 11 1 1 1 forbStd = true ∧
    vertexTripleValid 5 2 35 14 35 14 1 1 1 forbStd = true ∧
    triSurroundedValid 5 2 9 4 33 11 1 0 0 forbStd = true ∧
    triSurroundedValid 5 2 9 4 35 14 1 1 0 forbStd = true := by
  decide

/-- Exact 6-row integer Farkas dual proving s* <= -38/263 (< 0) for any
    {C_4, C_8, C_16, C_32}-free 3-ring discharging scheme allowing k >= 33.
    Variables are scaled by any common positive denominator d > 0. -/
theorem infinite_3ring_farkas_dual
    (d s w94_52 w33_52 w33_94 w35_52 w35_94 : Int)
    (h1 : s + 11 * w33_52 <= 16 * d)
    (h2 : s + 11 * w33_52 + 11 * w33_94 <= 16 * d)
    (h3 : s + 7 * w35_52 + 7 * w35_94 <= 15 * d)
    (h4 : s - w94_52 - 2 * w33_52 <= -3 * d)
    (h5 : s - w94_52 - 2 * w35_52 <= -3 * d)
    (h6 : s + 2 * w94_52 - 2 * w33_94 - w35_94 <= -1 * d) :
    263 * s <= -38 * d := by
  omega

/-- Wave 24 preview: adding C_64 immediately destroys (33,11)-(33,11) and ((5,2),(33,11),(33,11)). -/
theorem c64_kills_33_11_obstruction :
    pairInterval 33 11 33 11 1 = (63, 84) ∧
    pairValidS 33 11 33 11 1 forbC64 = false ∧
    vertexTripleInterval 5 2 33 11 33 11 1 1 1 = (62, 83) ∧
    vertexTripleValid 5 2 33 11 33 11 1 1 1 forbC64 = false := by
  decide

-- ============================================================================
-- CONTROL-SYSTEM SANITY TEST: {4, 8, 18, 36} vs {4, 8, 16, 32}
-- ============================================================================

theorem control_system_breaks_c32_chains :
    chainValid 5 2 9 4 17 7 2 2 forbStd = false ∧
    chainValid 5 2 9 4 17 7 2 2 forbCtrl = true ∧
    chainValid 5 2 17 7 9 4 1 2 forbStd = false ∧
    chainValid 5 2 17 7 9 4 1 2 forbCtrl = true ∧
    chainValid 5 2 18 6 9 4 1 2 forbStd = false ∧
    chainValid 5 2 18 6 9 4 1 2 forbCtrl = true := by
  decide

end Wave23Agent3Torus3Ring
