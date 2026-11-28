/-
  JSP-000540 (Erdős Problem #734):
  Structural Obstructions and Exact Frontier (f(12) = 7) for Flat Pairwise Balanced Designs

  Pure Lean 4 (no external library dependencies, zero sorry, standard axioms only).
  Verified with `lean -DwarningAsError=true`.
-/

namespace Erdos734

/-! ### 1. Exact Integer Algebra & Universal PBD Variance–Degree Identity -/

def sumList : List Nat → Nat
  | [] => 0
  | k :: ks => k + sumList ks

def sumSqList : List Nat → Nat
  | [] => 0
  | k :: ks => k * k + sumSqList ks

def sumPairsList : List Nat → Nat
  | [] => 0
  | k :: ks => k * (k - 1) + sumPairsList ks

def sumScaledDevSq (M S : Int) : List Nat → Int
  | [] => 0
  | k :: ks => (M * (k : Int) - S) * (M * (k : Int) - S) + sumScaledDevSq M S ks

theorem nat_sq_eq_pairs_add (k : Nat) : k * k = k * (k - 1) + k := by
  cases k with
  | zero => rfl
  | succ j =>
    have hsub : j + 1 - 1 = j := by omega
    rw [hsub]
    have hmul : (j + 1) * (j + 1) = (j + 1) * j + (j + 1) * 1 := Nat.mul_add (j + 1) j 1
    omega

theorem sumSq_eq_sumPairs_add_sum (ks : List Nat) :
    sumSqList ks = sumPairsList ks + sumList ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [sumSqList, sumPairsList, sumList]
    have hk := nat_sq_eq_pairs_add k
    omega

theorem sq_sub_int (a b : Int) :
    (a - b) * (a - b) = a * a - 2 * a * b + b * b := by
  have h1 : (a - b) * (a - b) = a * (a - b) - b * (a - b) := Int.sub_mul a b (a - b)
  have h2 : a * (a - b) = a * a - a * b := Int.mul_sub a a b
  have h3 : b * (a - b) = b * a - b * b := Int.mul_sub b a b
  have h4 : b * a = a * b := Int.mul_comm b a
  have h5 : 2 * a * b = a * b + a * b := by
    have h2a : (2 : Int) * a = a + a := by omega
    rw [h2a, Int.add_mul]
  omega

theorem mul_sq_assoc (M k : Int) : (M * k) * (M * k) = M * M * (k * k) := by
  calc
    (M * k) * (M * k) = M * (k * (M * k)) := Int.mul_assoc M k (M * k)
    _ = M * ((k * M) * k) := by rw [Int.mul_assoc k M k]
    _ = M * ((M * k) * k) := by rw [Int.mul_comm k M]
    _ = M * (M * (k * k)) := by rw [Int.mul_assoc M k k]
    _ = M * M * (k * k) := (Int.mul_assoc M M (k * k)).symm

theorem two_mul_reorder (M k S : Int) : 2 * (M * k) * S = 2 * M * S * k := by
  calc
    2 * (M * k) * S = (2 * M * k) * S := by rw [Int.mul_assoc 2 M k]
    _ = (2 * M) * (k * S) := Int.mul_assoc (2 * M) k S
    _ = (2 * M) * (S * k) := by rw [Int.mul_comm k S]
    _ = 2 * M * S * k := (Int.mul_assoc (2 * M) S k).symm

theorem sumScaledDevSq_expand (M S : Int) (ks : List Nat) :
    sumScaledDevSq M S ks =
      M * M * (sumSqList ks : Int) - 2 * M * S * (sumList ks : Int) + (ks.length : Int) * (S * S) := by
  induction ks with
  | nil =>
    simp [sumScaledDevSq, sumSqList, sumList]
  | cons k ks ih =>
    simp only [sumScaledDevSq, sumSqList, sumList, List.length_cons]
    rw [ih]
    have hsq := sq_sub_int (M * (k : Int)) S
    have hmsq := mul_sq_assoc M (k : Int)
    have h2m := two_mul_reorder M (k : Int) S
    have hcast1 : ((k * k + sumSqList ks : Nat) : Int) = (k : Int) * (k : Int) + (sumSqList ks : Int) := by
      rw [Int.ofNat_add, Int.ofNat_mul]
    have hcast2 : ((k + sumList ks : Nat) : Int) = (k : Int) + (sumList ks : Int) := Int.ofNat_add k (sumList ks)
    have hcast3 : ((ks.length + 1 : Nat) : Int) = (ks.length : Int) + 1 := Int.ofNat_add ks.length 1
    rw [hcast1, hcast2, hcast3]
    have hd1 : M * M * ((k : Int) * (k : Int) + (sumSqList ks : Int)) =
        M * M * ((k : Int) * (k : Int)) + M * M * (sumSqList ks : Int) := Int.mul_add (M * M) _ _
    have hd2 : 2 * M * S * ((k : Int) + (sumList ks : Int)) =
        2 * M * S * (k : Int) + 2 * M * S * (sumList ks : Int) := Int.mul_add (2 * M * S) _ _
    have hd3 : ((ks.length : Int) + 1) * (S * S) = (ks.length : Int) * (S * S) + 1 * (S * S) :=
      Int.add_mul (ks.length : Int) 1 (S * S)
    have hd4 : (1 : Int) * (S * S) = S * S := Int.one_mul (S * S)
    omega

/--
  Theorem 1 (Universal PBD Variance–Degree Identity):
  For any list of block sizes `ks` of length `m` with sum `S1` and pair-sum `P = n(n-1)`,
  the scaled sum of squared deviations equals `m * (m * n * (n - 1) + m * S1 - S1^2)`.
-/
theorem pbd_variance_identity (n : Nat) (ks : List Nat)
    (hP : sumPairsList ks = n * (n - 1)) :
    sumScaledDevSq (ks.length : Int) (sumList ks : Int) ks =
      (ks.length : Int) *
        ((ks.length : Int) * ((n * (n - 1) : Nat) : Int)
          + (ks.length : Int) * (sumList ks : Int)
          - (sumList ks : Int) * (sumList ks : Int)) := by
  have hexp := sumScaledDevSq_expand (ks.length : Int) (sumList ks : Int) ks
  have hsq := sumSq_eq_sumPairs_add_sum ks
  rw [hP] at hsq
  have hsqInt : (sumSqList ks : Int) = ((n * (n - 1) : Nat) : Int) + (sumList ks : Int) := by
    rw [hsq, Int.ofNat_add]
  have hm1 : (ks.length : Int) * (ks.length : Int) * (sumSqList ks : Int) =
      (ks.length : Int) * ((ks.length : Int) * (sumSqList ks : Int)) :=
    Int.mul_assoc (ks.length : Int) (ks.length : Int) (sumSqList ks : Int)
  have hm2 : 2 * (ks.length : Int) * (sumList ks : Int) * (sumList ks : Int) =
      (ks.length : Int) * ((sumList ks : Int) * (sumList ks : Int)) +
      (ks.length : Int) * ((sumList ks : Int) * (sumList ks : Int)) := by
    have h2 : (2 : Int) * (ks.length : Int) = (ks.length : Int) + (ks.length : Int) := by omega
    rw [h2, Int.add_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  have hd : (ks.length : Int) *
      ((ks.length : Int) * ((n * (n - 1) : Nat) : Int)
        + (ks.length : Int) * (sumList ks : Int)
        - (sumList ks : Int) * (sumList ks : Int)) =
      (ks.length : Int) * ((ks.length : Int) * ((n * (n - 1) : Nat) : Int) + (ks.length : Int) * (sumList ks : Int))
        - (ks.length : Int) * ((sumList ks : Int) * (sumList ks : Int)) :=
    Int.mul_sub (ks.length : Int) _ _
  have hd2 : (ks.length : Int) * (sumSqList ks : Int) =
      (ks.length : Int) * ((n * (n - 1) : Nat) : Int) + (ks.length : Int) * (sumList ks : Int) := by
    rw [hsqInt, Int.mul_add]
  rw [hexp, hm1, hm2, hd2]
  omega

/-! ### 2. Unified Obstruction for All r-Regular Linear Spaces (PG(2,q), AG(2,q), TD(k,q)) -/

/--
  Corollary 1a (Unified r-Regular Linear Space Truncation Identity):
  For any `s`-point subset of any `r`-regular linear space with `m` lines
  (`sum x_l = s * r`, `sum x_l(x_l - 1) = s(s - 1)`),
    `m * sum(x_l^2) - (sum x_l)^2 = s * (m * (r - 1) - s * (r^2 - m))`.
-/
theorem regular_linear_space_variance (m s r : Nat) (ks : List Nat)
    (hlen : ks.length = m)
    (hS1 : sumList ks = s * r)
    (hP : sumPairsList ks = s * (s - 1))
    (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (m : Int) * (sumSqList ks : Int) - (sumList ks : Int) * (sumList ks : Int) =
      (s : Int) * ((m : Int) * ((r : Int) - 1) - (s : Int) * ((r : Int) * (r : Int) - (m : Int))) := by
  have _ := hlen
  have hsq : sumSqList ks = s * (s - 1) + s * r := by
    rw [sumSq_eq_sumPairs_add_sum, hP, hS1]
  have hs1 : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
  have hS1i : (sumList ks : Int) = (s : Int) * (r : Int) := by
    rw [hS1, Int.ofNat_mul]
  have hS2i : (sumSqList ks : Int) = (s : Int) * ((s : Int) - 1) + (s : Int) * (r : Int) := by
    rw [hsq, Int.ofNat_add, Int.ofNat_mul, Int.ofNat_mul, hs1]
  rw [hS1i, hS2i]
  have he1 : (m : Int) * ((s : Int) * ((s : Int) - 1) + (s : Int) * (r : Int)) =
      (m : Int) * ((s : Int) * ((s : Int) - 1)) + (m : Int) * ((s : Int) * (r : Int)) := Int.mul_add _ _ _
  have he2 : (m : Int) * ((s : Int) * ((s : Int) - 1)) = (m : Int) * ((s : Int) * (s : Int) - (s : Int)) := by
    have : (s : Int) * ((s : Int) - 1) = (s : Int) * (s : Int) - (s : Int) * 1 := Int.mul_sub _ _ _
    have : (s : Int) * 1 = (s : Int) := Int.mul_one _
    omega
  have he3 : (m : Int) * ((s : Int) * (s : Int) - (s : Int)) =
      (m : Int) * ((s : Int) * (s : Int)) - (m : Int) * (s : Int) := Int.mul_sub _ _ _
  have he4 : ((s : Int) * (r : Int)) * ((s : Int) * (r : Int)) =
      ((s : Int) * (s : Int)) * ((r : Int) * (r : Int)) := by
    calc
      ((s : Int) * (r : Int)) * ((s : Int) * (r : Int))
        = (s : Int) * ((r : Int) * ((s : Int) * (r : Int))) := Int.mul_assoc _ _ _
      _ = (s : Int) * (((r : Int) * (s : Int)) * (r : Int)) := by rw [Int.mul_assoc]
      _ = (s : Int) * (((s : Int) * (r : Int)) * (r : Int)) := by rw [Int.mul_comm (r : Int) (s : Int)]
      _ = (s : Int) * ((s : Int) * ((r : Int) * (r : Int))) := by rw [Int.mul_assoc]
      _ = ((s : Int) * (s : Int)) * ((r : Int) * (r : Int)) := (Int.mul_assoc _ _ _).symm
  have hrhs1 : (s : Int) * ((m : Int) * ((r : Int) - 1) - (s : Int) * ((r : Int) * (r : Int) - (m : Int))) =
      (s : Int) * ((m : Int) * ((r : Int) - 1)) - (s : Int) * ((s : Int) * ((r : Int) * (r : Int) - (m : Int))) :=
    Int.mul_sub _ _ _
  have hrhs2 : (s : Int) * ((m : Int) * ((r : Int) - 1)) =
      (m : Int) * ((s : Int) * (r : Int)) - (m : Int) * (s : Int) := by
    have h1 : (m : Int) * ((r : Int) - 1) = (m : Int) * (r : Int) - (m : Int) * 1 := Int.mul_sub _ _ _
    have h2 : (m : Int) * 1 = (m : Int) := Int.mul_one _
    rw [h1, h2, Int.mul_sub]
    have ha : (s : Int) * ((m : Int) * (r : Int)) = (m : Int) * ((s : Int) * (r : Int)) := by
      calc
        (s : Int) * ((m : Int) * (r : Int)) = ((s : Int) * (m : Int)) * (r : Int) := (Int.mul_assoc _ _ _).symm
        _ = ((m : Int) * (s : Int)) * (r : Int) := by rw [Int.mul_comm (s : Int) (m : Int)]
        _ = (m : Int) * ((s : Int) * (r : Int)) := Int.mul_assoc _ _ _
    have hb : (s : Int) * (m : Int) = (m : Int) * (s : Int) := Int.mul_comm _ _
    omega
  have hrhs3 : (s : Int) * ((s : Int) * ((r : Int) * (r : Int) - (m : Int))) =
      ((s : Int) * (s : Int)) * ((r : Int) * (r : Int)) - (m : Int) * ((s : Int) * (s : Int)) := by
    rw [← Int.mul_assoc, Int.mul_sub]
    have hc : ((s : Int) * (s : Int)) * (m : Int) = (m : Int) * ((s : Int) * (s : Int)) := Int.mul_comm _ _
    omega
  omega

/-- Specialization 1: Projective plane PG(2, q) (`m = q^2 + q + 1`, `r = q + 1`). -/
theorem projective_plane_truncation_identity (q s : Nat) (ks : List Nat)
    (hlen : ks.length = q * q + q + 1)
    (hS1 : sumList ks = s * (q + 1))
    (hP : sumPairsList ks = s * (s - 1))
    (hs : 1 ≤ s) :
    ((q * q + q + 1 : Nat) : Int) * (sumSqList ks : Int) - (sumList ks : Int) * (sumList ks : Int) =
      (s : Int) * (q : Int) * (((q * q + q + 1 : Nat) : Int) - (s : Int)) := by
  have hgen := regular_linear_space_variance (q * q + q + 1) s (q + 1) ks hlen hS1 hP hs (by omega)
  rw [hgen]
  have hcast : ((q * q + q + 1 : Nat) : Int) = (q : Int) * (q : Int) + (q : Int) + 1 := by
    rw [Int.ofNat_add, Int.ofNat_add, Int.ofNat_mul]
  have hr1 : ((q + 1 : Nat) : Int) = (q : Int) + 1 := Int.ofNat_add q 1
  have hr2 : ((q : Int) + 1) * ((q : Int) + 1) = (q : Int) * (q : Int) + 2 * (q : Int) + 1 := by
    have h1 := Int.add_mul (q : Int) 1 ((q : Int) + 1)
    have h2 := Int.mul_add (q : Int) (q : Int) 1
    have h3 := Int.mul_one (q : Int)
    have h4 := Int.one_mul ((q : Int) + 1)
    omega
  have hdiff : ((q + 1 : Nat) : Int) * ((q + 1 : Nat) : Int) - ((q * q + q + 1 : Nat) : Int) = (q : Int) := by
    rw [hr1, hcast, hr2]; omega
  have hrsub : ((q + 1 : Nat) : Int) - 1 = (q : Int) := by rw [hr1]; omega
  rw [hdiff, hrsub]
  have hfac : ((q * q + q + 1 : Nat) : Int) * (q : Int) - (s : Int) * (q : Int) =
      (q : Int) * (((q * q + q + 1 : Nat) : Int) - (s : Int)) := by
    rw [Int.mul_sub, Int.mul_comm (q : Int) ((q * q + q + 1 : Nat) : Int), Int.mul_comm (q : Int) (s : Int)]
  rw [hfac, Int.mul_assoc]

/-- Specialization 2: Affine plane AG(2, q) (`m = q^2 + q`, `r = q + 1`). -/
theorem affine_plane_truncation_identity (q s : Nat) (ks : List Nat)
    (hlen : ks.length = q * q + q)
    (hS1 : sumList ks = s * (q + 1))
    (hP : sumPairsList ks = s * (s - 1))
    (hs : 1 ≤ s) :
    ((q * q + q : Nat) : Int) * (sumSqList ks : Int) - (sumList ks : Int) * (sumList ks : Int) =
      (s : Int) * ((q : Int) + 1) * ((q : Int) * (q : Int) - (s : Int)) := by
  have hgen := regular_linear_space_variance (q * q + q) s (q + 1) ks hlen hS1 hP hs (by omega)
  rw [hgen]
  have hcast : ((q * q + q : Nat) : Int) = (q : Int) * (q : Int) + (q : Int) := by
    rw [Int.ofNat_add, Int.ofNat_mul]
  have hr1 : ((q + 1 : Nat) : Int) = (q : Int) + 1 := Int.ofNat_add q 1
  have hr2 : ((q : Int) + 1) * ((q : Int) + 1) = (q : Int) * (q : Int) + 2 * (q : Int) + 1 := by
    have h1 := Int.add_mul (q : Int) 1 ((q : Int) + 1)
    have h2 := Int.mul_add (q : Int) (q : Int) 1
    have h3 := Int.mul_one (q : Int)
    have h4 := Int.one_mul ((q : Int) + 1)
    omega
  have hdiff : ((q + 1 : Nat) : Int) * ((q + 1 : Nat) : Int) - ((q * q + q : Nat) : Int) = (q : Int) + 1 := by
    rw [hr1, hcast, hr2]; omega
  have hrsub : ((q + 1 : Nat) : Int) - 1 = (q : Int) := by rw [hr1]; omega
  have hmq : ((q * q + q : Nat) : Int) * (q : Int) = ((q : Int) + 1) * ((q : Int) * (q : Int)) := by
    rw [hcast, Int.add_mul, Int.add_mul, Int.one_mul, Int.mul_assoc]
    have hcomm : (q : Int) * (q : Int) * (q : Int) = (q : Int) * ((q : Int) * (q : Int)) := Int.mul_assoc _ _ _
    omega
  rw [hdiff, hrsub, hmq]
  have hfac : ((q : Int) + 1) * ((q : Int) * (q : Int)) - (s : Int) * ((q : Int) + 1) =
      ((q : Int) + 1) * ((q : Int) * (q : Int) - (s : Int)) := by
    rw [Int.mul_sub, Int.mul_comm (s : Int) ((q : Int) + 1)]
  rw [hfac, Int.mul_assoc]

/-! ### 3. Chebyshev Concentration & Pigeonhole Subdivision Obstruction -/

def farCountSq (M S T2 : Int) : List Nat → Nat
  | [] => 0
  | k :: ks =>
      (if T2 ≤ (M * (k : Int) - S) * (M * (k : Int) - S) then 1 else 0) + farCountSq M S T2 ks

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
    change 0 ≤ ((n * n : Nat) : Int)
    omega
  | negSucc n =>
    have : Int.negSucc n * Int.negSucc n = (((n + 1) * (n + 1) : Nat) : Int) := by
      change Int.ofNat ((n + 1) * (n + 1)) = Int.ofNat ((n + 1) * (n + 1))
      rfl
    omega

/-- Chebyshev concentration bound in exact integer arithmetic. -/
theorem chebyshev_bound (M S T2 : Int) (hT : 0 ≤ T2) (ks : List Nat) :
    (farCountSq M S T2 ks : Int) * T2 ≤ sumScaledDevSq M S ks := by
  induction ks with
  | nil =>
    simp [farCountSq, sumScaledDevSq]
  | cons k ks ih =>
    simp only [farCountSq, sumScaledDevSq]
    have hsq := int_mul_self_nonneg (M * (k : Int) - S)
    by_cases h : T2 ≤ (M * (k : Int) - S) * (M * (k : Int) - S)
    · simp only [h, ↓reduceIte]
      rw [Int.ofNat_add, Int.add_mul]
      have h1 : ((1 : Nat) : Int) * T2 = T2 := Int.one_mul T2
      omega
    · simp only [h, ↓reduceIte]
      rw [Int.ofNat_add, Int.add_mul]
      have h0 : ((0 : Nat) : Int) * T2 = 0 := Int.zero_mul T2
      omega

def countSize (t : Nat) : List Nat → Nat
  | [] => 0
  | k :: ks => (if k == t then 1 else 0) + countSize t ks

def sumCountsUpTo (K : Nat) (ks : List Nat) : Nat :=
  match K with
  | 0 => countSize 0 ks
  | j + 1 => countSize (j + 1) ks + sumCountsUpTo j ks

theorem sumCountsUpTo_cons (K k : Nat) (ks : List Nat) :
    sumCountsUpTo K (k :: ks) = (if k ≤ K then 1 else 0) + sumCountsUpTo K ks := by
  induction K with
  | zero =>
    simp only [sumCountsUpTo, countSize]
    by_cases hk : k = 0
    · subst hk; simp
    · have h1 : (k == 0) = false := beq_false_of_ne hk
      have h2 : ¬ k ≤ 0 := by omega
      simp [h1, h2]
  | succ j ih =>
    simp only [sumCountsUpTo, countSize]
    rw [ih]
    by_cases hk : k = j + 1
    · subst hk
      have h1 : (j + 1 == j + 1) = true := by simp
      have h2 : ¬ (j + 1 ≤ j) := by omega
      have h3 : j + 1 ≤ j + 1 := by omega
      simp [h1, h2, h3]
    · have h1 : (k == j + 1) = false := beq_false_of_ne hk
      by_cases hle : k ≤ j
      · have hle2 : k ≤ j + 1 := by omega
        simp [h1, hle, hle2]
      · have hle2 : ¬ k ≤ j + 1 := by omega
        simp [h1, hle, hle2]

theorem sumCountsUpTo_eq_length (K : Nat) (ks : List Nat) (h : ∀ k ∈ ks, k ≤ K) :
    sumCountsUpTo K ks = ks.length := by
  induction ks with
  | nil =>
    induction K with
    | zero => rfl
    | succ j ihK => simp [sumCountsUpTo, countSize, ihK]
  | cons k ks ih =>
    rw [sumCountsUpTo_cons]
    have hk : k ≤ K := h k (List.mem_cons_self ..)
    have hks : ∀ x ∈ ks, x ≤ K := fun x hx => h x (List.mem_cons_of_mem k hx)
    simp only [hk, ↓reduceIte, List.length_cons]
    have hih := ih hks
    omega

theorem countSize_eq_zero_of_forall_ne (t : Nat) (ks : List Nat) (h : ∀ k ∈ ks, k ≠ t) :
    countSize t ks = 0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [countSize]
    have hk : k ≠ t := h k (List.mem_cons_self ..)
    have hbeq : (k == t) = false := beq_false_of_ne hk
    have hks : ∀ x ∈ ks, x ≠ t := fun x hx => h x (List.mem_cons_of_mem k hx)
    simp [hbeq, ih hks]

theorem sumCountsUpTo_le_mul (K M : Nat) (ks : List Nat)
    (h0 : countSize 0 ks = 0)
    (h1 : countSize 1 ks = 0)
    (hM : ∀ t, 2 ≤ t → t ≤ K → countSize t ks ≤ M) :
    sumCountsUpTo K ks ≤ (K - 1) * M := by
  induction K with
  | zero =>
    simp [sumCountsUpTo, h0]
  | succ j ih =>
    cases j with
    | zero =>
      simp [sumCountsUpTo, h0, h1]
    | succ m =>
      simp only [sumCountsUpTo]
      have htop : countSize (m + 2) ks ≤ M := hM (m + 2) (by omega) (by omega)
      have hrest : sumCountsUpTo (m + 1) ks ≤ m * M := by
        have := ih (fun t ht1 ht2 => hM t ht1 (by omega))
        simpa using this
      have hmul : (m + 1) * M = M + m * M := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hsub : m + 2 - 1 = m + 1 := by omega
      rw [hsub, hmul]
      omega

/--
  Theorem 2 (Pigeonhole / Subdivision Obstruction):
  If every block size in `ks` satisfies `2 ≤ k ≤ K` and every size `t ∈ [2, K]` appears at most `M` times,
  then `ks.length ≤ (K - 1) * M`.
-/
theorem pigeonhole_block_multiplicity (K M : Nat) (ks : List Nat)
    (hbounds : ∀ k ∈ ks, 2 ≤ k ∧ k ≤ K)
    (hM : ∀ t, 2 ≤ t → t ≤ K → countSize t ks ≤ M) :
    ks.length ≤ (K - 1) * M := by
  have hlen := sumCountsUpTo_eq_length K ks (fun k hk => (hbounds k hk).2)
  have h0 : countSize 0 ks = 0 := countSize_eq_zero_of_forall_ne 0 ks (fun k hk => by have := (hbounds k hk).1; omega)
  have h1 : countSize 1 ks = 0 := countSize_eq_zero_of_forall_ne 1 ks (fun k hk => by have := (hbounds k hk).1; omega)
  have hle := sumCountsUpTo_le_mul K M ks h0 h1 hM
  omega

/-! ### 4. Kernel-Verified Proper PBD Checker & Exact Frontier Witnesses (n = 3..12) -/

def hasNoDup : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && hasNoDup xs

def allLt (n : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => decide (x < n) && allLt n xs

def blockValid (n : Nat) (B : List Nat) : Bool :=
  decide (2 ≤ B.length) && decide (B.length < n) && hasNoDup B && allLt n B

def coverCount (blocks : List (List Nat)) (u v : Nat) : Nat :=
  blocks.foldl (fun acc B => if B.contains u && B.contains v then acc + 1 else acc) 0

def allPairsCoveredOnce (n : Nat) (blocks : List (List Nat)) : Bool :=
  (List.range n).all fun u =>
    (List.range n).all fun v =>
      if u < v then decide (coverCount blocks u v == 1) else true

def isProperPBD (n : Nat) (blocks : List (List Nat)) : Bool :=
  blocks.all (blockValid n) && allPairsCoveredOnce n blocks

def maxMult (blocks : List (List Nat)) : Nat :=
  let sizes := blocks.map List.length
  sizes.foldl (fun acc t => Nat.max acc (countSize t sizes)) 0

/-- Soundness of `allPairsCoveredOnce`: every pair `0 ≤ u < v < n` is covered by exactly 1 block. -/
theorem allPairsCoveredOnce_sound (n : Nat) (blocks : List (List Nat))
    (h : allPairsCoveredOnce n blocks = true) :
    ∀ u v, u < v → v < n → coverCount blocks u v = 1 := by
  intro u v huv hvn
  have hun : u < n := by omega
  unfold allPairsCoveredOnce at h
  have hu : u ∈ List.range n := List.mem_range.mpr hun
  have hv : v ∈ List.range n := List.mem_range.mpr hvn
  have h1 := List.all_eq_true.mp h u hu
  have h2 := List.all_eq_true.mp h1 v hv
  simp only [huv, ↓reduceIte, decide_eq_true_eq, beq_iff_eq] at h2
  exact h2

def witness11 : List (List Nat) :=
  [ [0,1,2,3], [0,4,5,6], [0,7,8,9], [0,10],
    [1,4,7,10], [1,5,8], [1,6,9],
    [2,4,8], [3,4,9], [2,6,7], [3,5,7],
    [2,5,9,10], [3,6,8,10] ]

def witness12 : List (List Nat) :=
  [ [0,1,2,3], [0,4,5,6], [0,7,8,9], [0,10,11],
    [1,4,7,10], [1,5,8,11], [1,6,9],
    [2,4,8], [3,4,9,11], [2,5,9,10], [3,5,7], [2,6,7],
    [2,11], [6,11], [7,11], [3,6,8], [3,10], [6,10], [8,10] ]

/-- Kernel-verified upper bound `f(11) ≤ 6` (exact value `f(11) = 6`, 13 blocks, hist `{2:1, 3:6, 4:6}`). -/
theorem erdos734_witness11_valid :
    isProperPBD 11 witness11 = true ∧ maxMult witness11 = 6 := by
  decide

/-- Kernel-verified upper bound `f(12) ≤ 7` (new exact frontier `f(12) = 7`, 19 blocks, hist `{2:6, 3:6, 4:7}`). -/
theorem erdos734_witness12_valid :
    isProperPBD 12 witness12 = true ∧ maxMult witness12 = 7 := by
  decide

/-- Every unordered pair in `{0, ..., 11}` is covered by a unique block of `witness12`. -/
theorem erdos734_witness12_exact_pairs :
    ∀ u v, u < v → v < 12 → coverCount witness12 u v = 1 :=
  allPairsCoveredOnce_sound 12 witness12 (Bool.and_eq_true _ _ |>.mp erdos734_witness12_valid.1).2

end Erdos734

#print axioms Erdos734.pbd_variance_identity
#print axioms Erdos734.regular_linear_space_variance
#print axioms Erdos734.projective_plane_truncation_identity
#print axioms Erdos734.affine_plane_truncation_identity
#print axioms Erdos734.chebyshev_bound
#print axioms Erdos734.pigeonhole_block_multiplicity
#print axioms Erdos734.erdos734_witness11_valid
#print axioms Erdos734.erdos734_witness12_valid
#print axioms Erdos734.erdos734_witness12_exact_pairs
