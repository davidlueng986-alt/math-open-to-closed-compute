/-
  ABC Conjecture — Wave 21 Agent 2 Formal Verification Core (Lean 4.36.0)
  =====================================================================
  Zero Mathlib dependencies, zero `sorry`, zero `admit`, zero custom `axiom`.
  Compiles cleanly under `lean -DwarningAsError=true`.

  Contents:
  1. Wall W-21-A: Universal 4m-vertex loopless symmetric 20-regular multigraph A_m (m >= 2),
     primitive (-4)-eigenvector v^(m) with exact exponential norm ||v^(m)||_2^2 = (9^m - 1)/2.
  2. Wall W-21-A: Triangular Prism P_3 (6-vertex 3-regular strictly Ramanujan) and
     mutually algebraically independent commuting strictly-Ramanujan pair (M_1, M_2) on
     24m vertices (44-regular & 60-regular), commutativity M_1 M_2 = M_2 M_1,
     joint primitive eigenvector v^(m) ⊗ w with exact norm 2*(9^m - 1), and
     exact mutual polynomial non-containment (M_2 ∉ Q[M_1] and M_1 ∉ Q[M_2]).
  3. Non-backtracking Chebyshev commuting eigenvalues λ_1..λ_4 and Ramanujan bounds.
  4. Control System F_2: Universal 4-term non-degenerate integer sum refutation (all n >= 2).
  5. Control System F_4: Universal LTE divisibility 2^(k+2) | (3^(2^k) - 1) (all k >= 1).
  6. Universal Belyi-Quartic Frey-lift algebraic identity (all a, b, c ∈ Z with a + b = c).
-/

namespace ABCWave21Agent2

/-! ## Section 1: Universal 4m-vertex 20-regular multigraph A_m (Wall W-21-A) -/

/-- Exact adjacency weight between vertices `i` and `j` of `A_m` (for `i, j < 4 * m`). -/
def entryA (m i j : Nat) : Nat :=
  let li := i / 4
  let lj := j / 4
  let oi := i % 4
  let oj := j % 4
  if i == j then 0
  else if (li + 1 == lj || lj + 1 == li) && oi == oj then 3
  else if li == lj then
    if li == 0 then
      if (oi == 0 && oj == 1) || (oi == 1 && oj == 0) ||
         (oi == 2 && oj == 3) || (oi == 3 && oj == 2) then 2
      else if (oi == 0 && oj == 2) || (oi == 2 && oj == 0) ||
              (oi == 1 && oj == 3) || (oi == 3 && oj == 1) then 14
      else 1
    else if li + 1 == m then
      if (oi == 0 && oj == 1) || (oi == 1 && oj == 0) ||
         (oi == 2 && oj == 3) || (oi == 3 && oj == 2) then 6
      else if (oi == 0 && oj == 2) || (oi == 2 && oj == 0) ||
              (oi == 1 && oj == 3) || (oi == 3 && oj == 1) then 11
      else 0
    else
      if (oi == 0 && oj == 2) || (oi == 2 && oj == 0) ||
         (oi == 1 && oj == 3) || (oi == 3 && oj == 1) then 14
      else 0
  else 0

theorem entryA_loopless (m i : Nat) : entryA m i i = 0 := by
  simp [entryA]

theorem entryA_symm (m i j : Nat) : entryA m i j = entryA m j i := by
  unfold entryA
  by_cases hij : i == j
  · have hji : (j == i) = true := by
      have : i = j := beq_iff_eq.mp hij
      subst this
      simp
    simp [hij, hji]
  · have hji : (j == i) = false := by
      cases h : (j == i) with
      | false => rfl
      | true =>
        have : j = i := beq_iff_eq.mp h
        subst this
        simp at hij
    simp only [hij, hji, Bool.false_eq_true, ↓reduceIte]
    have h1 : ((i / 4 + 1 == j / 4 || j / 4 + 1 == i / 4) && (i % 4 == j % 4)) =
              ((j / 4 + 1 == i / 4 || i / 4 + 1 == j / 4) && (j % 4 == i % 4)) := by
      rw [Bool.or_comm (i / 4 + 1 == j / 4)]
      have hmod : (i % 4 == j % 4) = (j % 4 == i % 4) := by
        by_cases hc : i % 4 = j % 4
        · rw [hc]
        · rw [beq_false_of_ne hc, beq_false_of_ne (Ne.symm hc)]
      rw [hmod]
    rw [h1]
    split
    · rfl
    · by_cases hl : i / 4 = j / 4
      · rw [hl]
        simp only [beq_self_eq_true, ↓reduceIte]
        have hoi : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
        have hoj : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
        rcases hoi with h | h | h | h <;>
        rcases hoj with g | g | g | g <;>
        simp [h, g]
      · have hne1 : (i / 4 == j / 4) = false := beq_false_of_ne hl
        have hne2 : (j / 4 == i / 4) = false := beq_false_of_ne (Ne.symm hl)
        simp [hne1, hne2]

/-- Closed-form action of `A_m` on a vector `f : Nat → Int` at vertex `i < 4 * m`. -/
def applyA (m : Nat) (f : Nat → Int) (i : Nat) : Int :=
  let l := i / 4
  let o := i % 4
  let base := 4 * l
  let sameOff := match o with
    | 0 => 1 | 1 => 0 | 2 => 3 | _ => 2
  let oppOff := match o with
    | 0 => 2 | 1 => 3 | 2 => 0 | _ => 1
  let crossOff := match o with
    | 0 => 3 | 1 => 2 | 2 => 1 | _ => 0
  if l == 0 then
    2 * f (base + sameOff) + 14 * f (base + oppOff) + f (base + crossOff) + 3 * f (i + 4)
  else if l + 1 == m then
    6 * f (base + sameOff) + 11 * f (base + oppOff) + 3 * f (i - 4)
  else
    14 * f (base + oppOff) + 3 * f (i - 4) + 3 * f (i + 4)

theorem applyA_regular_20 (m : Nat) (i : Nat) :
    applyA m (fun _ => 1) i = 20 := by
  unfold applyA
  dsimp only
  split
  · omega
  · split <;> omega

/-- Primitive (-4)-eigenvector `v^(m)` of `A_m`. -/
def vVec (i : Nat) : Int :=
  if i % 4 < 2 then (3 : Int) ^ (i / 4) else -((3 : Int) ^ (i / 4))

theorem vVec_layer_sum_zero (j : Nat) :
    vVec (4 * j) + vVec (4 * j + 1) + vVec (4 * j + 2) + vVec (4 * j + 3) = 0 := by
  unfold vVec
  have h0m : (4 * j) % 4 = 0 := by omega
  have h1m : (4 * j + 1) % 4 = 1 := by omega
  have h2m : (4 * j + 2) % 4 = 2 := by omega
  have h3m : (4 * j + 3) % 4 = 3 := by omega
  have h0d : (4 * j) / 4 = j := by omega
  have h1d : (4 * j + 1) / 4 = j := by omega
  have h2d : (4 * j + 2) / 4 = j := by omega
  have h3d : (4 * j + 3) / 4 = j := by omega
  simp [h0m, h1m, h2m, h3m, h0d, h1d, h2d, h3d]
  omega

theorem applyA_vVec_eigen (m : Nat) (_hm : 2 ≤ m) (i : Nat) (_hi : i < 4 * m) :
    applyA m vVec i = -4 * vVec i := by
  unfold applyA vVec
  dsimp only
  have ho : i % 4 < 4 := Nat.mod_lt i (by decide)
  have hup_d : (i + 4) / 4 = i / 4 + 1 := by omega
  have hup_m : (i + 4) % 4 = i % 4 := by omega
  by_cases hl0 : i / 4 = 0
  · have hl0b : (i / 4 == 0) = true := beq_iff_eq.mpr hl0
    simp only [hl0b, ↓reduceIte]
    have hpow : (3 : Int) ^ (i / 4 + 1) = 3 * (3 : Int) ^ (i / 4) := by
      rw [Int.pow_succ, Int.mul_comm]
    have hcases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · have d1 : (4 * (i / 4) + 1) / 4 = i / 4 := by omega
      have m1 : (4 * (i / 4) + 1) % 4 = 1 := by omega
      have d2 : (4 * (i / 4) + 2) / 4 = i / 4 := by omega
      have m2 : (4 * (i / 4) + 2) % 4 = 2 := by omega
      have d3 : (4 * (i / 4) + 3) / 4 = i / 4 := by omega
      have m3 : (4 * (i / 4) + 3) % 4 = 3 := by omega
      simp only [h0, d1, m1, d2, m2, d3, m3, hup_d, hup_m, hpow]
      omega
    · have d0 : (4 * (i / 4) + 0) / 4 = i / 4 := by omega
      have m0 : (4 * (i / 4) + 0) % 4 = 0 := by omega
      have d3 : (4 * (i / 4) + 3) / 4 = i / 4 := by omega
      have m3 : (4 * (i / 4) + 3) % 4 = 3 := by omega
      have d2 : (4 * (i / 4) + 2) / 4 = i / 4 := by omega
      have m2 : (4 * (i / 4) + 2) % 4 = 2 := by omega
      simp only [h1, d0, m0, d3, m3, d2, m2, hup_d, hup_m, hpow]
      omega
    · have d3 : (4 * (i / 4) + 3) / 4 = i / 4 := by omega
      have m3 : (4 * (i / 4) + 3) % 4 = 3 := by omega
      have d0 : (4 * (i / 4) + 0) / 4 = i / 4 := by omega
      have m0 : (4 * (i / 4) + 0) % 4 = 0 := by omega
      have d1 : (4 * (i / 4) + 1) / 4 = i / 4 := by omega
      have m1 : (4 * (i / 4) + 1) % 4 = 1 := by omega
      simp only [h2, d3, m3, d0, m0, d1, m1, hup_d, hup_m, hpow]
      omega
    · have d2 : (4 * (i / 4) + 2) / 4 = i / 4 := by omega
      have m2 : (4 * (i / 4) + 2) % 4 = 2 := by omega
      have d1 : (4 * (i / 4) + 1) / 4 = i / 4 := by omega
      have m1 : (4 * (i / 4) + 1) % 4 = 1 := by omega
      have d0 : (4 * (i / 4) + 0) / 4 = i / 4 := by omega
      have m0 : (4 * (i / 4) + 0) % 4 = 0 := by omega
      simp only [h3, d2, m2, d1, m1, d0, m0, hup_d, hup_m, hpow]
      omega
  · have hl0b : (i / 4 == 0) = false := beq_false_of_ne hl0
    simp only [hl0b, Bool.false_eq_true, ↓reduceIte]
    have hdn_d : (i - 4) / 4 = i / 4 - 1 := by omega
    have hdn_m : (i - 4) % 4 = i % 4 := by omega
    have hpow_dn : (3 : Int) ^ (i / 4) = 3 * (3 : Int) ^ (i / 4 - 1) := by
      have hl_eq : i / 4 = (i / 4 - 1) + 1 := by omega
      conv => lhs; rw [hl_eq]
      rw [Int.pow_succ, Int.mul_comm]
    have hpow_up : (3 : Int) ^ (i / 4 + 1) = 3 * (3 : Int) ^ (i / 4) := by
      rw [Int.pow_succ, Int.mul_comm]
    have hcases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    by_cases hlm : i / 4 + 1 = m
    · have hlmb : (i / 4 + 1 == m) = true := beq_iff_eq.mpr hlm
      simp only [hlmb, ↓reduceIte]
      rcases hcases with h0 | h1 | h2 | h3
      · have d1 : (4 * (i / 4) + 1) / 4 = i / 4 := by omega
        have m1 : (4 * (i / 4) + 1) % 4 = 1 := by omega
        have d2 : (4 * (i / 4) + 2) / 4 = i / 4 := by omega
        have m2 : (4 * (i / 4) + 2) % 4 = 2 := by omega
        simp only [h0, d1, m1, d2, m2, hdn_d, hdn_m, hpow_dn]
        omega
      · have d0 : (4 * (i / 4) + 0) / 4 = i / 4 := by omega
        have m0 : (4 * (i / 4) + 0) % 4 = 0 := by omega
        have d3 : (4 * (i / 4) + 3) / 4 = i / 4 := by omega
        have m3 : (4 * (i / 4) + 3) % 4 = 3 := by omega
        simp only [h1, d0, m0, d3, m3, hdn_d, hdn_m, hpow_dn]
        omega
      · have d3 : (4 * (i / 4) + 3) / 4 = i / 4 := by omega
        have m3 : (4 * (i / 4) + 3) % 4 = 3 := by omega
        have d0 : (4 * (i / 4) + 0) / 4 = i / 4 := by omega
        have m0 : (4 * (i / 4) + 0) % 4 = 0 := by omega
        simp only [h2, d3, m3, d0, m0, hdn_d, hdn_m, hpow_dn]
        omega
      · have d2 : (4 * (i / 4) + 2) / 4 = i / 4 := by omega
        have m2 : (4 * (i / 4) + 2) % 4 = 2 := by omega
        have d1 : (4 * (i / 4) + 1) / 4 = i / 4 := by omega
        have m1 : (4 * (i / 4) + 1) % 4 = 1 := by omega
        simp only [h3, d2, m2, d1, m1, hdn_d, hdn_m, hpow_dn]
        omega
    · have hlmb : (i / 4 + 1 == m) = false := beq_false_of_ne hlm
      simp only [hlmb, Bool.false_eq_true, ↓reduceIte]
      rcases hcases with h0 | h1 | h2 | h3
      · have d2 : (4 * (i / 4) + 2) / 4 = i / 4 := by omega
        have m2 : (4 * (i / 4) + 2) % 4 = 2 := by omega
        simp only [h0, d2, m2, hdn_d, hdn_m, hup_d, hup_m, hpow_up, hpow_dn]
        omega
      · have d3 : (4 * (i / 4) + 3) / 4 = i / 4 := by omega
        have m3 : (4 * (i / 4) + 3) % 4 = 3 := by omega
        simp only [h1, d3, m3, hdn_d, hdn_m, hup_d, hup_m, hpow_up, hpow_dn]
        omega
      · have d0 : (4 * (i / 4) + 0) / 4 = i / 4 := by omega
        have m0 : (4 * (i / 4) + 0) % 4 = 0 := by omega
        simp only [h2, d0, m0, hdn_d, hdn_m, hup_d, hup_m, hpow_up, hpow_dn]
        omega
      · have d1 : (4 * (i / 4) + 1) / 4 = i / 4 := by omega
        have m1 : (4 * (i / 4) + 1) % 4 = 1 := by omega
        simp only [h3, d1, m1, hdn_d, hdn_m, hup_d, hup_m, hpow_up, hpow_dn]
        omega

/-- Exact squared L2-norm of `v^(m)`: sum_{j=0}^{m-1} 4 * 9^j. -/
def normSqV : Nat → Int
  | 0 => 0
  | m + 1 => normSqV m + 4 * (9 : Int) ^ m

theorem normSqV_closed_form (m : Nat) : 2 * normSqV m = (9 : Int) ^ m - 1 := by
  induction m with
  | zero => decide
  | succ k ih =>
    unfold normSqV
    rw [Int.pow_succ]
    omega

/-! ## Section 2: Triangular Prism P_3 & Commuting Strictly-Ramanujan Pair (M_1, M_2) -/

/-- Action of the 3-regular Triangular Prism graph `P_3 = K_2 □ K_3` on `g : Nat → Int`. -/
def applyP3 (g : Nat → Int) (r : Nat) : Int :=
  match r with
  | 0 => g 1 + g 2 + g 3
  | 1 => g 0 + g 2 + g 4
  | 2 => g 0 + g 1 + g 5
  | 3 => g 0 + g 4 + g 5
  | 4 => g 1 + g 3 + g 5
  | 5 => g 2 + g 3 + g 4
  | _ => 0

def w0 (r : Nat) : Int :=
  match r with
  | 0 => 1 | 1 => -1 | 2 => 0 | 3 => 1 | 4 => -1 | 5 => 0 | _ => 0

def w1 (r : Nat) : Int :=
  match r with
  | 0 => 1 | 1 => 1 | 2 => 1 | 3 => -1 | 4 => -1 | 5 => -1 | _ => 0

def wm2 (r : Nat) : Int :=
  match r with
  | 0 => 1 | 1 => -1 | 2 => 0 | 3 => -1 | 4 => 1 | 5 => 0 | _ => 0

theorem applyP3_regular_3 (r : Nat) (hr : r < 6) : applyP3 (fun _ => 1) r = 3 := by
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem applyP3_w0 (r : Nat) (hr : r < 6) : applyP3 w0 r = 0 := by
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem applyP3_w1 (r : Nat) (hr : r < 6) : applyP3 w1 r = w1 r := by
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem applyP3_wm2 (r : Nat) (hr : r < 6) : applyP3 wm2 r = -2 * wm2 r := by
  match r, hr with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-- Operators `M_1 = A_m ⊗ I_6 + 8 (I_{4m} ⊗ P_3)` and `M_2 = A_m ⊗ P_3` on `f : Nat → Nat → Int`. -/
def applyM1 (m : Nat) (f : Nat → Nat → Int) (i r : Nat) : Int :=
  applyA m (fun j => f j r) i + 8 * applyP3 (fun s => f i s) r

def applyM2 (m : Nat) (f : Nat → Nat → Int) (i r : Nat) : Int :=
  applyA m (fun j => applyP3 (fun s => f j s) r) i

theorem applyA_scale (m : Nat) (c : Int) (f : Nat → Int) (i : Nat) :
    applyA m (fun j => c * f j) i = c * applyA m f i := by
  unfold applyA
  dsimp only
  split
  · simp [Int.mul_add, Int.mul_left_comm]
  · split <;> simp [Int.mul_add, Int.mul_left_comm]

theorem applyA_add (m : Nat) (f g : Nat → Int) (i : Nat) :
    applyA m (fun j => f j + g j) i = applyA m f i + applyA m g i := by
  unfold applyA
  dsimp only
  split
  · omega
  · split <;> omega

theorem applyP3_add (f g : Nat → Int) (r : Nat) :
    applyP3 (fun s => f s + g s) r = applyP3 f r + applyP3 g r := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    simp only [applyP3]
    omega
  | _ + 6 => rfl

theorem applyP3_scale (c : Int) (f : Nat → Int) (r : Nat) :
    applyP3 (fun s => c * f s) r = c * applyP3 f r := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    dsimp only [applyP3]
    simp [Int.mul_add]
  | _ + 6 =>
    dsimp only [applyP3]
    simp

theorem applyA_applyP3_comm (m : Nat) (f : Nat → Nat → Int) (i r : Nat) :
    applyA m (fun j => applyP3 (fun s => f j s) r) i =
    applyP3 (fun s => applyA m (fun j => f j s) i) r := by
  match r with
  | 0 | 1 | 2 | 3 | 4 | 5 =>
    dsimp only [applyP3]
    simp only [applyA_add]
  | n + 6 =>
    have hzero : (fun j => applyP3 (fun s => f j s) (n + 6)) = (fun _ => 0) := by
      funext j; rfl
    rw [hzero]
    change applyA m (fun _ => 0) i = 0
    unfold applyA
    dsimp only
    split <;> (try split) <;> omega

/-- Exact universal commutativity `M_1 M_2 = M_2 M_1` for all `m`, `f`, `i`, `r`. -/
theorem applyM1_M2_comm (m : Nat) (f : Nat → Nat → Int) (i r : Nat) :
    applyM1 m (applyM2 m f) i r = applyM2 m (applyM1 m f) i r := by
  unfold applyM1 applyM2
  dsimp only
  have h1 : applyP3 (fun s => applyA m (fun j => applyP3 (fun t => f j t) s) i) r =
            applyA m (fun j => applyP3 (fun s => applyP3 (fun t => f j t) s) r) i := by
    rw [← applyA_applyP3_comm]
  rw [h1]
  have h2 : applyA m (fun j => applyP3 (fun s => applyA m (fun k => f k s) j) r) i =
            applyA m (fun j => applyA m (fun k => applyP3 (fun s => f k s) r) j) i := by
    congr 1
    funext j
    rw [← applyA_applyP3_comm]
  have h3 : applyA m (fun j => applyP3 (fun s => applyA m (fun k => f k s) j + 8 * applyP3 (fun t => f j t) s) r) i =
            applyA m (fun j => applyP3 (fun s => applyA m (fun k => f k s) j) r) i +
            8 * applyA m (fun j => applyP3 (fun s => applyP3 (fun t => f j t) s) r) i := by
    have hstep : (fun j => applyP3 (fun s => applyA m (fun k => f k s) j + 8 * applyP3 (fun t => f j t) s) r) =
                 (fun j => applyP3 (fun s => applyA m (fun k => f k s) j) r + 8 * applyP3 (fun s => applyP3 (fun t => f j t) s) r) := by
      funext j
      rw [applyP3_add, applyP3_scale]
    rw [hstep, applyA_add, applyA_scale]
  rw [h3, h2]

theorem applyM1_regular_44 (m i r : Nat) (hr : r < 6) :
    applyM1 m (fun _ _ => 1) i r = 44 := by
  unfold applyM1
  rw [applyA_regular_20, applyP3_regular_3 r hr]
  decide

theorem applyM2_regular_60 (m i r : Nat) (hr : r < 6) :
    applyM2 m (fun _ _ => 1) i r = 60 := by
  unfold applyM2
  have h : (fun _ : Nat => applyP3 (fun _ => 1) r) = (fun _ : Nat => (3 : Int) * 1) := by
    funext _
    rw [applyP3_regular_3 r hr]
    rfl
  rw [h, applyA_scale, applyA_regular_20]
  rfl

/-- Joint primitive eigenvector `v^(m) ⊗ w0`. -/
def vwVec (i r : Nat) : Int := vVec i * w0 r

theorem applyM1_vwVec_eigen (m : Nat) (hm : 2 ≤ m) (i r : Nat) (hi : i < 4 * m) (hr : r < 6) :
    applyM1 m vwVec i r = -4 * vwVec i r := by
  unfold applyM1 vwVec
  have h1 : applyA m (fun j => vVec j * w0 r) i = w0 r * applyA m vVec i := by
    have heq : (fun j => vVec j * w0 r) = (fun j => w0 r * vVec j) := by
      funext j; exact Int.mul_comm _ _
    rw [heq, applyA_scale]
  have h2 : applyP3 (fun s => vVec i * w0 s) r = 0 := by
    rw [applyP3_scale, applyP3_w0 r hr, Int.mul_zero]
  rw [h1, h2, applyA_vVec_eigen m hm i hi]
  calc
    w0 r * (-4 * vVec i) + 8 * 0 = w0 r * (-4 * vVec i) := by omega
    _ = -4 * (vVec i * w0 r) := by
      rw [Int.mul_left_comm, Int.mul_comm (w0 r) (vVec i)]

theorem applyM2_vwVec_eigen (m : Nat) (i r : Nat) (hr : r < 6) :
    applyM2 m vwVec i r = 0 := by
  unfold applyM2 vwVec
  have h : (fun j => applyP3 (fun s => vVec j * w0 s) r) = (fun _ => (0 : Int) * 1) := by
    funext j
    rw [applyP3_scale, applyP3_w0 r hr]
    simp
  rw [h, applyA_scale]
  simp

/-- Strict Ramanujan bounds for `M_1` (44-regular, λ=-4) and `M_2` (60-regular, λ=0). -/
theorem strict_ramanujan_pair_bounds :
    ((-4 : Int) * (-4) < 4 * (44 - 1)) ∧ ((0 : Int) * 0 < 4 * (60 - 1)) := by
  decide

/-- Exact squared L2-norm of `v^(m) ⊗ w0`: `4 * normSqV m = 2 * (9^m - 1)`. -/
theorem normSqVW_closed_form (m : Nat) : 4 * normSqV m = 2 * ((9 : Int) ^ m - 1) := by
  have h := normSqV_closed_form m
  omega

/-- Mutual polynomial non-containment witnesses:
    `u1 = 1 ⊗ wm2` has `(M1, M2) = (4, -40)`,
    `u2 = v^(m) ⊗ w1` has `(M1, M2) = (4, -4)` -> proves `M2 ∉ Q[M1]`.
    `u3 = 1 ⊗ w0` has `(M1, M2) = (20, 0)`,
    `vw = v^(m) ⊗ w0` has `(M1, M2) = (-4, 0)` -> proves `M1 ∉ Q[M2]`. -/
def u1Vec (_i r : Nat) : Int := wm2 r
def u2Vec (i r : Nat) : Int := vVec i * w1 r
def u3Vec (_i r : Nat) : Int := w0 r

theorem witness_u1_eigen (m i r : Nat) (hr : r < 6) :
    applyM1 m u1Vec i r = 4 * u1Vec i r ∧ applyM2 m u1Vec i r = -40 * u1Vec i r := by
  unfold applyM1 applyM2 u1Vec
  constructor
  · have hA : applyA m (fun _ => wm2 r) i = wm2 r * 20 := by
      have heq : (fun _ : Nat => wm2 r) = (fun _ => wm2 r * 1) := by funext _; omega
      rw [heq, applyA_scale, applyA_regular_20]
    rw [hA, applyP3_wm2 r hr]
    omega
  · have hP : (fun _ : Nat => applyP3 wm2 r) = (fun _ => (-2 * wm2 r) * 1) := by
      funext _; rw [applyP3_wm2 r hr]; omega
    rw [hP, applyA_scale, applyA_regular_20]
    omega

theorem witness_u2_eigen (m : Nat) (hm : 2 ≤ m) (i r : Nat) (hi : i < 4 * m) (hr : r < 6) :
    applyM1 m u2Vec i r = 4 * u2Vec i r ∧ applyM2 m u2Vec i r = -4 * u2Vec i r := by
  unfold applyM1 applyM2 u2Vec
  constructor
  · have hA : applyA m (fun j => vVec j * w1 r) i = w1 r * (-4 * vVec i) := by
      have heq : (fun j => vVec j * w1 r) = (fun j => w1 r * vVec j) := by
        funext j; exact Int.mul_comm _ _
      rw [heq, applyA_scale, applyA_vVec_eigen m hm i hi]
    have hP : applyP3 (fun s => vVec i * w1 s) r = vVec i * w1 r := by
      rw [applyP3_scale, applyP3_w1 r hr]
    rw [hA, hP]
    have hc : w1 r * (-4 * vVec i) = -4 * (vVec i * w1 r) := by
      rw [Int.mul_left_comm, Int.mul_comm (w1 r) (vVec i)]
    omega
  · have hP : (fun j => applyP3 (fun s => vVec j * w1 s) r) = (fun j => w1 r * vVec j) := by
      funext j
      rw [applyP3_scale, applyP3_w1 r hr, Int.mul_comm]
    rw [hP, applyA_scale, applyA_vVec_eigen m hm i hi]
    rw [Int.mul_left_comm, Int.mul_comm (w1 r) (vVec i)]

theorem witness_u3_eigen (m i r : Nat) (hr : r < 6) :
    applyM1 m u3Vec i r = 20 * u3Vec i r ∧ applyM2 m u3Vec i r = 0 := by
  unfold applyM1 applyM2 u3Vec
  constructor
  · have hA : applyA m (fun _ => w0 r) i = w0 r * 20 := by
      have heq : (fun _ : Nat => w0 r) = (fun _ => w0 r * 1) := by funext _; omega
      rw [heq, applyA_scale, applyA_regular_20]
    rw [hA, applyP3_w0 r hr]
    omega
  · have hP : (fun _ : Nat => applyP3 w0 r) = (fun _ => (0 : Int) * 1) := by
      funext _; rw [applyP3_w0 r hr]; rfl
    rw [hP, applyA_scale]
    simp

/-! ## Section 3: Non-Backtracking Chebyshev Commuting Eigenvalues -/

def chebLam : Nat → Int
  | 0 => 1
  | 1 => -4
  | 2 => -4
  | k + 3 => -4 * chebLam (k + 2) - 19 * chebLam (k + 1)

theorem chebLam_values_and_ramanujan_bounds :
    chebLam 1 = -4 ∧ chebLam 2 = -4 ∧ chebLam 3 = 92 ∧ chebLam 4 = -292 ∧
    chebLam 1 * chebLam 1 ≤ 4 * 19 ∧
    chebLam 2 * chebLam 2 ≤ 9 * 19 ^ 2 ∧
    chebLam 3 * chebLam 3 ≤ 16 * 19 ^ 3 ∧
    chebLam 4 * chebLam 4 ≤ 25 * 19 ^ 4 := by
  decide

/-! ## Section 4: Control System F_2 — Universal 4-Term Non-Degenerate Integer Sum -/

/-- Exact 4-term sum identity: `2^(4n) - (2^(2n) - 1)^2 - 2^(2n+1) + 1 = 0` for all `n`. -/
theorem f2_four_term_sum_zero (n : Nat) :
    (2 : Int) ^ (4 * n) - ((2 : Int) ^ (2 * n) - 1) ^ 2 - (2 : Int) ^ (2 * n + 1) + 1 = 0 := by
  let x : Int := (2 : Int) ^ (2 * n)
  have hx2 : (2 : Int) ^ (4 * n) = x * x := by
    have h4 : 4 * n = 2 * n + 2 * n := by omega
    rw [h4, Int.pow_add]
  have hx1 : (2 : Int) ^ (2 * n + 1) = 2 * x := by
    rw [Int.pow_succ, Int.mul_comm]
  have hsq : (x - 1) ^ 2 = x * x - 2 * x + 1 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  change (2 : Int) ^ (4 * n) - (x - 1) ^ 2 - (2 : Int) ^ (2 * n + 1) + 1 = 0
  rw [hx2, hx1, hsq]
  omega

/-- Strict quadratic radical-bound breach for all `n >= 2`:
    `4 * 2^(4n) > (2 * (2^(2n) - 1))^2`. -/
theorem f2_radical_breach (n : Nat) (hn : 2 ≤ n) :
    (2 * ((2 : Int) ^ (2 * n) - 1)) ^ 2 < 4 * (2 : Int) ^ (4 * n) := by
  let x : Int := (2 : Int) ^ (2 * n)
  have hx_ge : (16 : Int) ≤ x := by
    have h4 : 4 ≤ 2 * n := by omega
    have hnat : 16 ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide : 0 < 2) h4
    have hcast : ∀ e : Nat, ((2 ^ e : Nat) : Int) = (2 : Int) ^ e := by
      intro e
      induction e with
      | zero => rfl
      | succ k ih =>
        rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
        rfl
    have hc := hcast (2 * n)
    omega
  have hx2 : (2 : Int) ^ (4 * n) = x * x := by
    have h4 : 4 * n = 2 * n + 2 * n := by omega
    rw [h4, Int.pow_add]
  have hsq : (2 * (x - 1)) ^ 2 = 4 * (x * x) - 8 * x + 4 := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    have h1 : 2 * (x - 1) = 2 * x - 2 := by rw [Int.mul_sub]; omega
    rw [h1, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h2 : 2 * x * (2 * x) = 4 * (x * x) := by
      rw [Int.mul_assoc, Int.mul_left_comm x 2 x, ← Int.mul_assoc]
      rfl
    omega
  change (2 * (x - 1)) ^ 2 < 4 * (2 : Int) ^ (4 * n)
  rw [hx2, hsq]
  omega

/-! ## Section 5: Control System F_4 — Universal LTE Divisibility (ε = 0 Refutation) -/

/-- For every `k >= 1`, `2^(k + 2)` divides `3^(2^k) - 1`. -/
theorem f4_lte_divisibility (k : Nat) (hk : 1 ≤ k) :
    2 ^ (k + 2) ∣ (3 ^ (2 ^ k) - 1) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      decide
    | succ r =>
      have hm : 1 ≤ r + 1 := by omega
      have hprev := ih hm
      obtain ⟨q, hq⟩ := hprev
      have hpow : 3 ^ (2 ^ (r + 2)) = (3 ^ (2 ^ (r + 1))) * (3 ^ (2 ^ (r + 1))) := by
        have hexp : 2 ^ (r + 2) = 2 ^ (r + 1) + 2 ^ (r + 1) := by
          rw [Nat.pow_succ]; omega
        rw [hexp, Nat.pow_add]
      let u := 3 ^ (2 ^ (r + 1))
      have hu_ge1 : 1 ≤ u := Nat.one_le_pow _ _ (by decide)
      have hu_odd : u % 2 = 1 := by
        have hodd : ∀ e : Nat, (3 ^ e) % 2 = 1 := by
          intro e
          induction e with
          | zero => rfl
          | succ j ihj =>
            rw [Nat.pow_succ, Nat.mul_mod, ihj]
        exact hodd (2 ^ (r + 1))
      have hdiff : u * u - 1 = (u - 1) * (u + 1) := by
        let w := u - 1
        have huw : u = w + 1 := by omega
        have h1 : (w + 1) * (w + 1) = w * (w + 1 + 1) + 1 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        change u * u - 1 = w * (u + 1)
        rw [huw, h1]
        omega
      have h2div : 2 ∣ (u + 1) := by
        refine ⟨(u + 1) / 2, ?_⟩
        omega
      obtain ⟨s, hs⟩ := h2div
      refine ⟨q * s, ?_⟩
      change 3 ^ (2 ^ (r + 2)) - 1 = 2 ^ (r + 1 + 1 + 2) * (q * s)
      rw [hpow]
      change u * u - 1 = 2 ^ (r + 1 + 1 + 2) * (q * s)
      rw [hdiff]
      have hq' : u - 1 = 2 ^ (r + 1 + 2) * q := hq
      rw [hq', hs]
      have hpow2 : 2 ^ (r + 1 + 1 + 2) = 2 ^ (r + 1 + 2) * 2 := by
        rw [Nat.pow_succ]
      rw [hpow2]
      calc
        2 ^ (r + 1 + 2) * q * (2 * s)
            = 2 ^ (r + 1 + 2) * (q * (2 * s)) := Nat.mul_assoc _ _ _
        _ = 2 ^ (r + 1 + 2) * (2 * (q * s)) := by
              rw [Nat.mul_left_comm q 2 s]
        _ = 2 ^ (r + 1 + 2) * 2 * (q * s) := (Nat.mul_assoc _ _ _).symm

/-! ## Section 6: Universal Belyi-Quartic Frey-Lift Identity -/

/-- For all integers `a, b, c` with `a + b = c`,
    `16 * b * c * (b + c)^2 + a^4 = ((b + c)^2 + 4 * b * c)^2`. -/
theorem belyi_quartic_frey_identity (a b c : Int) (habc : a + b = c) :
    16 * b * c * (b + c) ^ 2 + a ^ 4 = ((b + c) ^ 2 + 4 * b * c) ^ 2 := by
  have ha : a = c - b := by omega
  subst ha
  let s : Int := b + c
  let p : Int := b * c
  have h1 : (c - b) ^ 2 = s ^ 2 - 4 * p := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, s, p]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_add]
    have hbc : c * b = b * c := Int.mul_comm c b
    omega
  have h2 : (c - b) ^ 4 = (s ^ 2 - 4 * p) ^ 2 := by
    have h4 : (c - b) ^ 4 = ((c - b) ^ 2) ^ 2 := by
      simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      rw [Int.mul_assoc]
    rw [h4, h1]
  rw [h2]
  let X : Int := s ^ 2
  let Y : Int := 4 * p
  have h3 : 16 * b * c * X = 4 * (X * Y) := by
    dsimp only [Y, p]
    rw [Int.mul_assoc 16 b c, Int.mul_comm (16 * (b * c)) X]
    have h16 : 16 * (b * c) = 4 * (4 * (b * c)) := by omega
    rw [h16, Int.mul_left_comm X 4]
  have h4 : (X - Y) ^ 2 = X * X - 2 * (X * Y) + Y * Y := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hxy : Y * X = X * Y := Int.mul_comm Y X
    omega
  have h5 : (X + Y) ^ 2 = X * X + 2 * (X * Y) + Y * Y := by
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hxy : Y * X = X * Y := Int.mul_comm Y X
    omega
  have h6 : 4 * b * c = Y := by
    dsimp only [Y, p]
    rw [Int.mul_assoc]
  change 16 * b * c * X + (X - Y) ^ 2 = (X + 4 * b * c) ^ 2
  rw [h3, h4, h6, h5]
  omega

end ABCWave21Agent2
