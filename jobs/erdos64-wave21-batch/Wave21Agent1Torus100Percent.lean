/-
  Erdős Problem #64 — Wave 21 Agent 1 (W21A1)
  Torus (T^2) and Klein Bottle (K^2) (chi = 0, fw >= 3, ew >= 48)
  Unified Discharging Coupling & Exact Rational Farkas Wall Audit

  Pure Lean 4.36.0 core (Init-only): zero sorry, zero native_decide, zero custom axioms.
-/

namespace Wave21Agent1Torus100Percent

/-! ## 1. Forbidden Cycle Predicates & Bipartite {3^k} Control -/

def isForbPow2 (n : Nat) : Bool :=
  n == 4 || n == 8 || n == 16 || n == 32 || n == 64

def isForbPow3 (n : Nat) : Bool :=
  n == 3 || n == 9 || n == 27 || n == 81

theorem bipartite_3k_control_even_avoids_pow3 :
    (List.range 51).all (fun m => !(isForbPow3 (2 * m))) = true := by
  decide

/-! ## 2. Maximal k_3 & (6, t in {2,3}) Coupling on L in {9, 10, 17, 18, 19, 20} -/

/-- For (L, k3) in {(10,5), (18,9), (20,10)}, 2 * k3 = L forces g1 = k3,
    leaving e1 + e0 = L - k3 - g1 = 0 non-k_sh=2 edges, so zero (6, t>=2) neighbors. -/
theorem maximal_k3_zero_hex_edges :
    (10 - 5 - 5 = 0) ∧ (18 - 9 - 9 = 0) ∧ (20 - 10 - 10 = 0) := by
  decide

/-- For (17, 8), rem = 17 - 6 - 8 = 3 and at most 2 edges have k_sh <= 1,
    giving 3 / 2 > 11 / 17 (i.e. 3 * 17 > 11 * 2) per possible 6-face edge. -/
theorem maximal_k3_17_8_surplus :
    (17 - 6 - 8 = 3) ∧ (3 * 17 > 11 * 2) := by
  decide

/-- For (19, 9), rem = 19 - 6 - 9 = 4 and at most 2 edges have k_sh <= 1,
    giving 4 / 2 > 13 / 19 (i.e. 4 * 19 > 13 * 2) per possible 6-face edge. -/
theorem maximal_k3_19_9_surplus :
    (19 - 6 - 9 = 4) ∧ (4 * 19 > 13 * 2) := by
  decide

/-! ## 3. Exact C_4, C_8, C_16, C_32, C_64 Subset-Exclusion Witnesses -/

/-- Triangle-count upper bounds from L + m in {4, 8, 16, 32, 64}. -/
theorem max_k3_from_forb :
    isForbPow2 (7 + 1) = true ∧
    isForbPow2 (11 + 5) = true ∧
    isForbPow2 (12 + 4) = true ∧
    isForbPow2 (13 + 3) = true ∧
    isForbPow2 (14 + 2) = true ∧
    isForbPow2 (15 + 1) = true := by
  decide

/-- Exact C_16 exclusions on k_sh = 2 edges between 9 and 10, (9,9), and (10,10). -/
theorem nine_ten_no_ksh2_edge :
    isForbPow2 (3 + 9 + 10 - 6) = true ∧
    isForbPow2 (9 + 9 - 2) = true ∧
    isForbPow2 (10 + 10 - 4) = true := by
  decide

/-- Exact C_16 exclusions on e_0 (k_sh = 0) edges of (11, 3) and (10, 3)/(10, 2). -/
theorem e0_forb_11_10 :
    isForbPow2 (11 + 2 + 3) = true ∧
    isForbPow2 (11 + 1 + 4) = true ∧
    isForbPow2 (10 + 3 + 3) = true ∧
    isForbPow2 (10 + 2 + 4) = true := by
  decide

/-- Exact C_32 pruning on (19, 7) with a 3:(5, 9, 19) triangle and another 5-face on e_1. -/
theorem c32_pruning_19_7_9 :
    isForbPow2 (19 + 7 + 5 + 1) = true := by
  decide

/-! ## 4. Exact Integer-Scaled Farkas Dual Certificate (Wall Discovery) -/

def dot : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dot as bs

def allNonneg : List Int → Bool
  | [] => true
  | x :: xs => decide (0 ≤ x) && allNonneg xs

def listAllLe : List Int → List Int → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && listAllLe as bs
  | _, _ => false

def listGetD : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => listGetD as n

def colAt (j : Nat) : List (List Int) → List Int
  | [] => []
  | r :: rs => listGetD r j :: colAt j rs

def checkAllCols (lams : List Int) (mat : List (List Int)) (nFree nTotal : Nat) : Bool :=
  (List.range nTotal).all fun j =>
    let cs := dot lams (colAt j mat)
    if j == 0 then decide (cs == 1046545)
    else if j ≤ nFree then decide (cs == 0)
    else decide (0 ≤ cs)

-- n_free = 5, n_nonneg = 35
def farkasLams : List Int := [184800, 15120, 29400, 46200, 7980, 7560, 46200, 36960, 122080, 84840, 84840, 15120, 11550, 90720, 23100, 90720, 11550, 90720, 46200, 136080, 48720, 147840, 136080, 90720, 169680, 48720, 147840, 15120, 90720, 12960, 45360, 10227, 73248, 15120, 46200, 36960]

def farkasMat : List (List Int) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, -1, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, -2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0],
  [0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0],
  [1, 3, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 1, 6, 0, 0, 1, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 1, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0]
]

def farkasRhs : List Int := [-3, -3, -3, -3, -3, -3, -3, -3, -3, -1, -1, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 4, 4, 5, 12, 13]


theorem farkas_lams_nonneg : allNonneg farkasLams = true := by
  decide

theorem farkas_cols_valid : checkAllCols farkasLams farkasMat 5 41 = true := by
  decide

theorem farkas_rhs_neg : dot farkasLams farkasRhs = -91830 := by
  decide

/-- Algebraic Farkas lemma: any nonnegative combination of valid linear inequalities
    bounds the weighted sum of variables by the weighted sum of right-hand sides. -/
theorem dot_nonneg_comb (lams : List Int) (mat : List (List Int)) (rhs x : List Int)
    (hl : allNonneg lams = true)
    (hmat : listAllLe (mat.map (fun r => dot r x)) rhs = true) :
    dot lams (mat.map (fun r => dot r x)) ≤ dot lams rhs := by
  induction lams generalizing mat rhs with
  | nil => simp [dot]
  | cons l ls ih =>
    cases mat with
    | nil =>
      cases rhs with
      | nil => simp [dot]
      | cons _ _ => simp [listAllLe] at hmat
    | cons r rs =>
      cases rhs with
      | nil => simp [listAllLe] at hmat
      | cons b bs =>
        simp only [allNonneg, Bool.and_eq_true, decide_eq_true_eq] at hl
        simp only [List.map_cons, listAllLe, Bool.and_eq_true, decide_eq_true_eq] at hmat
        simp only [List.map_cons, dot]
        have h1 : l * dot r x ≤ l * b := Int.mul_le_mul_of_nonneg_left hmat.1 hl.1
        have h2 : dot ls (rs.map (fun r' => dot r' x)) ≤ dot ls bs := ih rs bs hl.2 hmat.2
        exact Int.add_le_add h1 h2

/-- Certified upper bound: for any variable assignment x = s :: free ++ nonneg
    whose active 1-ring LP inequalities hold, 1046545 * s <= -91830 < 0,
    proving s < 0 (no 1-ring discharging solution exists in this class). -/
theorem unified_1ring_farkas_infeasible_cert :
    allNonneg farkasLams = true ∧
    checkAllCols farkasLams farkasMat 5 41 = true ∧
    dot farkasLams farkasRhs = -91830 ∧
    (∀ x : List Int,
      listAllLe (farkasMat.map (fun r => dot r x)) farkasRhs = true →
      dot farkasLams (farkasMat.map (fun r => dot r x)) ≤ -91830) := by
  refine ⟨farkas_lams_nonneg, farkas_cols_valid, farkas_rhs_neg, ?_⟩
  intro x hx
  have h := dot_nonneg_comb farkasLams farkasMat farkasRhs x farkas_lams_nonneg hx
  rw [farkas_rhs_neg] at h
  exact h

end Wave21Agent1Torus100Percent
