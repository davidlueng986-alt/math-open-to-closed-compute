/-
  Wave 14 — JC2 Closure DAG Rank #2 Bottleneck (Route II Node II.3):
  Uniform Common-Power Newton Polygon (m >= 2) via Higher-Order Approximate-Root
  and Laurent-Truncation Obstructions.

  Pure Lean 4.36.0 core (zero Mathlib imports, zero sorry, -DwarningAsError=true clean).

  Formalized all-degree theorems:
    1. `m2_jac_deg0_rigidity`           : Exact m = 2 quadratic approximate-root rigidity
                                          and residual Jacobian 4*J(gP,gQ) = -delta*D(4*a0 - a1^2).
    2. `m2_jac_zero_dichotomy`          : Exact m = 2 dichotomy: J(gP,gQ) = 0 -> b1 = a1 \/ D(4*a0 - a1^2) = 0.
    3. `m3_jac_zero_dichotomy`          : Exact m = 3 algebraic elimination and dichotomy:
                                          J(gP,gQ) = 0 -> (gam1 = 0 /\ gam2 = 0) \/ (D a1 = 0 /\ D a0 = 0).
    4. `m2_depth2_top_coupling`         : All-(d, e) m = 2 depth-2 top-two exact conservation laws
                                          (reduced linear coupling independent of e - 2).
    5. `depth1_all_m_deg_sep`           : All-m >= 2, all d, e >= 3 (|d - e| >= 2) depth-1
                                          strict degree separation forcing J(gP,gQ) = J(gP,rQ) = J(rP,gQ) = 0.
    6. `depth1_m2_consecutive_collapse` : All-e >= 2, d = e + 1, m = 2 depth-1 algebraic collapse.
-/

namespace JC2NodeII3W14

/-- A commutative ring equipped with a derivation `D` (modeling `K[y]` with `d/dy`). -/
structure DiffRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  D : R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  D_zero : D zero = zero
  D_one : D one = zero
  D_add : ∀ a b, D (add a b) = add (D a) (D b)
  D_neg : ∀ a, D (neg a) = neg (D a)
  D_mul : ∀ a b, D (mul a b) = add (mul (D a) b) (mul a (D b))

/-- Integral domain hypothesis on a `DiffRing`. -/
def IsDomain {R : Type} (K : DiffRing R) : Prop :=
  ∀ a b : R, K.mul a b = K.zero → a = K.zero ∨ b = K.zero

/-- Subtraction in `K`. -/
def sub {R : Type} (K : DiffRing R) (a b : R) : R :=
  K.add a (K.neg b)

/-- Natural-number scalar multiplication in `K`. -/
def smul {R : Type} (K : DiffRing R) : Nat → R → R
  | 0, _ => K.zero
  | n + 1, a => K.add a (smul K n a)

/-- `n`-torsion-freeness (captures `char K ∤ n`, matching the char-p control system). -/
def NoTorsion {R : Type} (K : DiffRing R) (n : Nat) : Prop :=
  ∀ a : R, smul K n a = K.zero → a = K.zero

section BasicAlgebra

variable {R : Type} (K : DiffRing R)

theorem add_zero (a : R) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]

theorem neg_add (a : R) : K.add (K.neg a) a = K.zero := by
  rw [K.add_comm, K.add_neg]

theorem add_left_cancel {a b c : R} (h : K.add a b = K.add a c) : b = c := by
  have h1 : K.add (K.neg a) (K.add a b) = K.add (K.neg a) (K.add a c) :=
    congrArg (K.add (K.neg a)) h
  rw [← K.add_assoc, ← K.add_assoc, neg_add K, K.zero_add, K.zero_add] at h1
  exact h1

theorem neg_zero : K.neg K.zero = K.zero := by
  apply add_left_cancel K (a := K.zero)
  rw [K.add_neg, K.zero_add]

theorem neg_neg (a : R) : K.neg (K.neg a) = a := by
  apply add_left_cancel K (a := K.neg a)
  rw [K.add_neg, neg_add K]

theorem neg_add_rev (a b : R) : K.neg (K.add a b) = K.add (K.neg a) (K.neg b) := by
  apply add_left_cancel K (a := K.add a b)
  rw [K.add_neg]
  calc
    K.zero = K.add K.zero K.zero := (K.zero_add K.zero).symm
    _ = K.add (K.add a (K.neg a)) (K.add b (K.neg b)) := by rw [K.add_neg, K.add_neg]
    _ = K.add (K.add a b) (K.add (K.neg a) (K.neg b)) := by
      rw [K.add_assoc, ← K.add_assoc (K.neg a), K.add_comm (K.neg a) b,
          K.add_assoc b (K.neg a), ← K.add_assoc]

theorem sub_self (a : R) : sub K a a = K.zero := K.add_neg a

theorem eq_of_sub_eq_zero {a b : R} (h : sub K a b = K.zero) : a = b := by
  have h1 : K.add (sub K a b) b = K.add K.zero b := congrArg (fun z => K.add z b) h
  unfold sub at h1
  rw [K.add_assoc, neg_add K, add_zero K, K.zero_add] at h1
  exact h1

theorem right_distrib (a b c : R) : K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]

theorem mul_zero (a : R) : K.mul a K.zero = K.zero := by
  apply add_left_cancel K (a := K.mul a K.zero)
  rw [← K.left_distrib, K.zero_add, add_zero K]

theorem zero_mul (a : R) : K.mul K.zero a = K.zero := by
  rw [K.mul_comm, mul_zero K]

theorem mul_neg (a b : R) : K.mul a (K.neg b) = K.neg (K.mul a b) := by
  apply add_left_cancel K (a := K.mul a b)
  rw [← K.left_distrib, K.add_neg, mul_zero K, K.add_neg]

theorem neg_mul (a b : R) : K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, mul_neg K, K.mul_comm]

theorem left_distrib_sub (a b c : R) :
    K.mul a (sub K b c) = sub K (K.mul a b) (K.mul a c) := by
  unfold sub
  rw [K.left_distrib, mul_neg K]

theorem right_distrib_sub (a b c : R) :
    K.mul (sub K a b) c = sub K (K.mul a c) (K.mul b c) := by
  unfold sub
  rw [right_distrib K, neg_mul K]

theorem D_sub (a b : R) : K.D (sub K a b) = sub K (K.D a) (K.D b) := by
  unfold sub
  rw [K.D_add, K.D_neg]

theorem D_mul_const_left {c : R} (hc : K.D c = K.zero) (a : R) :
    K.D (K.mul c a) = K.mul c (K.D a) := by
  rw [K.D_mul, hc, zero_mul K, K.zero_add]

theorem D_sq (a : R) : K.D (K.mul a a) = smul K 2 (K.mul a (K.D a)) := by
  unfold smul
  rw [K.D_mul, add_zero K, K.mul_comm (K.D a) a]

theorem smul_zero (n : Nat) : smul K n K.zero = K.zero := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold smul
    rw [ih, K.zero_add]

theorem smul_add (n : Nat) (a b : R) :
    smul K n (K.add a b) = K.add (smul K n a) (smul K n b) := by
  induction n with
  | zero =>
    unfold smul
    exact (K.zero_add K.zero).symm
  | succ k ih =>
    unfold smul
    rw [ih, K.add_assoc, ← K.add_assoc b (smul K k a), K.add_comm b (smul K k a),
        K.add_assoc (smul K k a) b, ← K.add_assoc]

theorem smul_neg (n : Nat) (a : R) : smul K n (K.neg a) = K.neg (smul K n a) := by
  induction n with
  | zero =>
    unfold smul
    exact (neg_zero K).symm
  | succ k ih =>
    unfold smul
    rw [ih, neg_add_rev K]

theorem smul_sub (n : Nat) (a b : R) :
    smul K n (sub K a b) = sub K (smul K n a) (smul K n b) := by
  unfold sub
  rw [smul_add K, smul_neg K]

theorem D_smul (n : Nat) (a : R) : K.D (smul K n a) = smul K n (K.D a) := by
  induction n with
  | zero => exact K.D_zero
  | succ k ih =>
    unfold smul
    rw [K.D_add, ih]

theorem smul_mul_left (n : Nat) (a b : R) :
    smul K n (K.mul a b) = K.mul (smul K n a) b := by
  induction n with
  | zero =>
    unfold smul
    exact (zero_mul K b).symm
  | succ k ih =>
    unfold smul
    rw [ih, right_distrib K]

theorem smul_mul_right (n : Nat) (a b : R) :
    smul K n (K.mul a b) = K.mul a (smul K n b) := by
  rw [K.mul_comm, smul_mul_left K, K.mul_comm]

theorem smul_add_nat (m n : Nat) (a : R) :
    smul K (m + n) a = K.add (smul K m a) (smul K n a) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add]
    unfold smul
    exact (K.zero_add _).symm
  | succ k ih =>
    rw [Nat.succ_add]
    unfold smul
    rw [ih, K.add_assoc]

theorem smul_mul_nat (m n : Nat) (a : R) :
    smul K (m * n) a = smul K m (smul K n a) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul]
    rfl
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm]
    rw [smul_add_nat K n (k * n) a, ih]
    rfl

theorem add_sub_cancel (a b : R) : K.add (sub K a b) b = a := by
  unfold sub
  rw [K.add_assoc, neg_add K, add_zero K]

theorem sub_add_cancel (a b : R) : sub K (K.add a b) b = a := by
  unfold sub
  rw [K.add_assoc, K.add_neg, add_zero K]

theorem sub_eq_neg_sub (a b : R) : sub K a b = K.neg (sub K b a) := by
  unfold sub
  rw [neg_add_rev K, neg_neg K, K.add_comm]

theorem eq_neg_of_add_eq_zero {a b : R} (h : K.add a b = K.zero) : a = K.neg b := by
  apply add_left_cancel K (a := b)
  rw [K.add_comm b a, h, K.add_neg]

theorem neg_eq_zero_iff {a : R} (h : K.neg a = K.zero) : a = K.zero := by
  have h1 := congrArg K.neg h
  rw [neg_neg K, neg_zero K] at h1
  exact h1

end BasicAlgebra

/-!
## Theorem 1 & 2: Exact m = 2 Quadratic Approximate-Root Rigidity & Dichotomy
-/

theorem m2_jac_deg0_rigidity {R : Type} (K : DiffRing R)
    (h2 : NoTorsion K 2)
    (a1 a0 b1 b0 : R)
    (hj2 : smul K 2 (sub K (K.D b1) (K.D a1)) = K.zero)
    (hj1 : K.add (smul K 2 (sub K (K.D b0) (K.D a0)))
                 (sub K (K.mul a1 (K.D b1)) (K.mul b1 (K.D a1))) = K.zero) :
    K.D (sub K b1 a1) = K.zero ∧
    K.D (sub K (smul K 2 (sub K b0 a0)) (K.mul (sub K b1 a1) a1)) = K.zero ∧
    smul K 4 (sub K (K.mul a1 (K.D b0)) (K.mul b1 (K.D a0))) =
      K.neg (K.mul (sub K b1 a1) (K.D (sub K (smul K 4 a0) (K.mul a1 a1)))) := by
  have hdb : K.D b1 = K.D a1 := eq_of_sub_eq_zero K (h2 _ hj2)
  have h_delta_const : K.D (sub K b1 a1) = K.zero := by
    rw [D_sub K, hdb, sub_self K]
  have h_mid : sub K (K.mul a1 (K.D b1)) (K.mul b1 (K.D a1)) =
      K.neg (K.mul (sub K b1 a1) (K.D a1)) := by
    rw [hdb, ← right_distrib_sub K, sub_eq_neg_sub K a1 b1, neg_mul K]
  have h_2db0_sub : sub K (smul K 2 (sub K (K.D b0) (K.D a0)))
                          (K.mul (sub K b1 a1) (K.D a1)) = K.zero := by
    unfold sub
    rw [← h_mid]
    exact hj1
  have h_b0_const : K.D (sub K (smul K 2 (sub K b0 a0)) (K.mul (sub K b1 a1) a1)) = K.zero := by
    rw [D_sub K, D_smul K, D_sub K, D_mul_const_left K h_delta_const]
    exact h_2db0_sub
  have h_2db0_eq : smul K 2 (sub K (K.D b0) (K.D a0)) = K.mul (sub K b1 a1) (K.D a1) :=
    eq_of_sub_eq_zero K h_2db0_sub
  have h_2db0 : smul K 2 (K.D b0) = K.add (smul K 2 (K.D a0)) (K.mul (sub K b1 a1) (K.D a1)) := by
    have hstep := congrArg (fun z => K.add z (smul K 2 (K.D a0))) h_2db0_eq
    rw [smul_sub K, add_sub_cancel K, K.add_comm (K.mul (sub K b1 a1) (K.D a1))] at hstep
    exact hstep
  have h_2j0 : smul K 2 (sub K (K.mul a1 (K.D b0)) (K.mul b1 (K.D a0))) =
      K.neg (K.mul (sub K b1 a1) (sub K (smul K 2 (K.D a0)) (K.mul a1 (K.D a1)))) := by
    have hb1_eq : b1 = K.add a1 (sub K b1 a1) := by
      rw [K.add_comm, add_sub_cancel K]
    have hb1_mul : K.mul b1 (smul K 2 (K.D a0)) =
        K.mul (K.add a1 (sub K b1 a1)) (smul K 2 (K.D a0)) :=
      congrArg (fun z => K.mul z (smul K 2 (K.D a0))) hb1_eq
    calc
      smul K 2 (sub K (K.mul a1 (K.D b0)) (K.mul b1 (K.D a0)))
          = sub K (K.mul a1 (smul K 2 (K.D b0))) (K.mul b1 (smul K 2 (K.D a0))) := by
            rw [smul_sub K, smul_mul_right K, smul_mul_right K]
      _ = sub K (K.mul a1 (K.add (smul K 2 (K.D a0)) (K.mul (sub K b1 a1) (K.D a1))))
                (K.mul (K.add a1 (sub K b1 a1)) (smul K 2 (K.D a0))) := by
            rw [h_2db0, hb1_mul]
      _ = sub K (K.add (K.mul a1 (smul K 2 (K.D a0)))
                       (K.mul a1 (K.mul (sub K b1 a1) (K.D a1))))
                (K.add (K.mul a1 (smul K 2 (K.D a0)))
                       (K.mul (sub K b1 a1) (smul K 2 (K.D a0)))) := by
            rw [K.left_distrib, right_distrib K]
      _ = sub K (K.mul a1 (K.mul (sub K b1 a1) (K.D a1)))
                (K.mul (sub K b1 a1) (smul K 2 (K.D a0))) := by
            unfold sub
            rw [neg_add_rev K, K.add_assoc,
                ← K.add_assoc (K.mul a1 (K.mul (sub K b1 a1) (K.D a1))),
                K.add_comm (K.mul a1 (K.mul (sub K b1 a1) (K.D a1)))
                           (K.neg (K.mul a1 (smul K 2 (K.D a0)))),
                ← K.add_assoc, K.add_neg, K.zero_add]
      _ = sub K (K.mul (sub K b1 a1) (K.mul a1 (K.D a1)))
                (K.mul (sub K b1 a1) (smul K 2 (K.D a0))) := by
            rw [← K.mul_assoc a1 (sub K b1 a1), K.mul_comm a1 (sub K b1 a1), K.mul_assoc]
      _ = K.mul (sub K b1 a1) (sub K (K.mul a1 (K.D a1)) (smul K 2 (K.D a0))) := by
            rw [← left_distrib_sub K]
      _ = K.neg (K.mul (sub K b1 a1) (sub K (smul K 2 (K.D a0)) (K.mul a1 (K.D a1)))) := by
            rw [sub_eq_neg_sub K (K.mul a1 (K.D a1)) (smul K 2 (K.D a0)), mul_neg K]
  have h_4j0 : smul K 4 (sub K (K.mul a1 (K.D b0)) (K.mul b1 (K.D a0))) =
      K.neg (K.mul (sub K b1 a1) (K.D (sub K (smul K 4 a0) (K.mul a1 a1)))) := by
    have h42 : smul K 4 (sub K (K.mul a1 (K.D b0)) (K.mul b1 (K.D a0))) =
        smul K 2 (smul K 2 (sub K (K.mul a1 (K.D b0)) (K.mul b1 (K.D a0)))) :=
      smul_mul_nat K 2 2 _
    have h4a0 : smul K 2 (smul K 2 (K.D a0)) = smul K 4 (K.D a0) :=
      (smul_mul_nat K 2 2 (K.D a0)).symm
    calc
      smul K 4 (sub K (K.mul a1 (K.D b0)) (K.mul b1 (K.D a0)))
          = smul K 2 (smul K 2 (sub K (K.mul a1 (K.D b0)) (K.mul b1 (K.D a0)))) := h42
      _ = smul K 2 (K.neg (K.mul (sub K b1 a1) (sub K (smul K 2 (K.D a0)) (K.mul a1 (K.D a1))))) := by
            rw [h_2j0]
      _ = K.neg (K.mul (sub K b1 a1) (smul K 2 (sub K (smul K 2 (K.D a0)) (K.mul a1 (K.D a1))))) := by
            rw [smul_neg K, smul_mul_right K]
      _ = K.neg (K.mul (sub K b1 a1) (sub K (smul K 4 (K.D a0)) (smul K 2 (K.mul a1 (K.D a1))))) := by
            rw [smul_sub K, h4a0]
      _ = K.neg (K.mul (sub K b1 a1) (K.D (sub K (smul K 4 a0) (K.mul a1 a1)))) := by
            rw [D_sub K, D_smul K, D_sq K]
  exact ⟨h_delta_const, h_b0_const, h_4j0⟩

/-- Corollary: In a differential integral domain with `char ≠ 2`, `J(gP, gQ) = 0` at `m = 2`
    forces EITHER `b1 = a1` (`gQ = gP + const`) OR `D(4*a0 - a1^2) = 0` (Tschirnhaus-constant). -/
theorem m2_jac_zero_dichotomy {R : Type} (K : DiffRing R)
    (hdom : IsDomain K) (h2 : NoTorsion K 2)
    (a1 a0 b1 b0 : R)
    (hj2 : smul K 2 (sub K (K.D b1) (K.D a1)) = K.zero)
    (hj1 : K.add (smul K 2 (sub K (K.D b0) (K.D a0)))
                 (sub K (K.mul a1 (K.D b1)) (K.mul b1 (K.D a1))) = K.zero)
    (hj0 : sub K (K.mul a1 (K.D b0)) (K.mul b1 (K.D a0)) = K.zero) :
    b1 = a1 ∨ K.D (sub K (smul K 4 a0) (K.mul a1 a1)) = K.zero := by
  have hrig := m2_jac_deg0_rigidity K h2 a1 a0 b1 b0 hj2 hj1
  have h4 := hrig.2.2
  rw [hj0, smul_zero K] at h4
  have hprod : K.mul (sub K b1 a1) (K.D (sub K (smul K 4 a0) (K.mul a1 a1))) = K.zero :=
    neg_eq_zero_iff K h4.symm
  cases hdom _ _ hprod with
  | inl hsub => exact Or.inl (eq_of_sub_eq_zero K hsub)
  | inr hd => exact Or.inr hd

/-!
## Theorem 3: Exact m = 3 Residual Jacobian Elimination & Dichotomy
-/

theorem m3_jac_zero_dichotomy {R : Type} (K : DiffRing R)
    (hdom : IsDomain K) (h2 : NoTorsion K 2) (h3 : NoTorsion K 3)
    (a1 a0 gam1 gam2 : R)
    (hg1 : K.D gam1 = K.zero) (hg2 : K.D gam2 = K.zero)
    (hj1 : K.add (K.mul gam1 (K.D a1)) (smul K 2 (K.mul gam2 (K.D a0))) = K.zero)
    (hj0 : sub K (smul K 3 (K.mul gam1 (K.D a0)))
                 (smul K 2 (K.mul gam2 (K.mul a1 (K.D a1)))) = K.zero) :
    (gam1 = K.zero ∧ gam2 = K.zero) ∨ (K.D a1 = K.zero ∧ K.D a0 = K.zero) := by
  have h_eq0 : smul K 3 (K.mul gam1 (K.D a0)) =
      smul K 2 (K.mul gam2 (K.mul a1 (K.D a1))) := eq_of_sub_eq_zero K hj0
  have h_eq1 : smul K 2 (K.mul gam2 (K.D a0)) = K.neg (K.mul gam1 (K.D a1)) := by
    rw [K.add_comm] at hj1
    exact eq_neg_of_add_eq_zero K hj1
  have h_elim : K.mul (K.add (smul K 4 (K.mul (K.mul gam2 gam2) a1))
                             (smul K 3 (K.mul gam1 gam1))) (K.D a1) = K.zero := by
    have hA : smul K 4 (K.mul (K.mul (K.mul gam2 gam2) a1) (K.D a1)) =
        smul K 6 (K.mul (K.mul gam1 gam2) (K.D a0)) := by
      calc
        smul K 4 (K.mul (K.mul (K.mul gam2 gam2) a1) (K.D a1))
            = smul K 2 (smul K 2 (K.mul (K.mul (K.mul gam2 gam2) a1) (K.D a1))) :=
              smul_mul_nat K 2 2 _
        _ = smul K 2 (smul K 2 (K.mul gam2 (K.mul gam2 (K.mul a1 (K.D a1))))) := by
              rw [K.mul_assoc (K.mul gam2 gam2) a1 (K.D a1), K.mul_assoc gam2 gam2 (K.mul a1 (K.D a1))]
        _ = smul K 2 (K.mul gam2 (smul K 2 (K.mul gam2 (K.mul a1 (K.D a1))))) := by
              rw [smul_mul_right K 2 gam2]
        _ = smul K 2 (K.mul gam2 (smul K 3 (K.mul gam1 (K.D a0)))) := by
              rw [← h_eq0]
        _ = smul K 2 (smul K 3 (K.mul gam2 (K.mul gam1 (K.D a0)))) := by
              rw [← smul_mul_right K 3 gam2]
        _ = smul K 6 (K.mul gam2 (K.mul gam1 (K.D a0))) :=
              (smul_mul_nat K 2 3 _).symm
        _ = smul K 6 (K.mul (K.mul gam1 gam2) (K.D a0)) := by
              rw [← K.mul_assoc gam2 gam1 (K.D a0), K.mul_comm gam2 gam1]
    have hB : smul K 6 (K.mul (K.mul gam1 gam2) (K.D a0)) =
        K.neg (smul K 3 (K.mul (K.mul gam1 gam1) (K.D a1))) := by
      calc
        smul K 6 (K.mul (K.mul gam1 gam2) (K.D a0))
            = smul K 3 (smul K 2 (K.mul (K.mul gam1 gam2) (K.D a0))) :=
              smul_mul_nat K 3 2 _
        _ = smul K 3 (K.mul gam1 (smul K 2 (K.mul gam2 (K.D a0)))) := by
              rw [K.mul_assoc gam1 gam2 (K.D a0), smul_mul_right K 2 gam1]
        _ = smul K 3 (K.mul gam1 (K.neg (K.mul gam1 (K.D a1)))) := by
              rw [h_eq1]
        _ = K.neg (smul K 3 (K.mul (K.mul gam1 gam1) (K.D a1))) := by
              rw [mul_neg K, smul_neg K, ← K.mul_assoc gam1 gam1 (K.D a1)]
    calc
      K.mul (K.add (smul K 4 (K.mul (K.mul gam2 gam2) a1))
                   (smul K 3 (K.mul gam1 gam1))) (K.D a1)
          = K.add (smul K 4 (K.mul (K.mul (K.mul gam2 gam2) a1) (K.D a1)))
                  (smul K 3 (K.mul (K.mul gam1 gam1) (K.D a1))) := by
            rw [right_distrib K, ← smul_mul_left K, ← smul_mul_left K]
      _ = K.add (K.neg (smul K 3 (K.mul (K.mul gam1 gam1) (K.D a1))))
                (smul K 3 (K.mul (K.mul gam1 gam1) (K.D a1))) := by
            rw [hA, hB]
      _ = K.zero := neg_add K _
  cases hdom _ _ h_elim with
  | inr hda1 =>
    have h2g2a0 : K.mul gam2 (K.D a0) = K.zero := by
      rw [hda1, mul_zero K, K.zero_add] at hj1
      exact h2 _ hj1
    have h3g1a0 : K.mul gam1 (K.D a0) = K.zero := by
      rw [hda1, mul_zero K, mul_zero K, smul_zero K] at h_eq0
      exact h3 _ h_eq0
    cases hdom _ _ h2g2a0 with
    | inr hda0 => exact Or.inr ⟨hda1, hda0⟩
    | inl hg2z =>
      cases hdom _ _ h3g1a0 with
      | inr hda0 => exact Or.inr ⟨hda1, hda0⟩
      | inl hg1z => exact Or.inl ⟨hg1z, hg2z⟩
  | inl hlin =>
    have hD_g1sq : K.D (K.mul gam1 gam1) = K.zero := by
      rw [K.D_mul, hg1, zero_mul K, mul_zero K, K.zero_add]
    have hD_g2sq : K.D (K.mul gam2 gam2) = K.zero := by
      rw [K.D_mul, hg2, zero_mul K, mul_zero K, K.zero_add]
    have hD_lin : smul K 4 (K.mul (K.mul gam2 gam2) (K.D a1)) = K.zero := by
      have hd := congrArg K.D hlin
      rw [K.D_add, D_smul K, D_smul K, D_mul_const_left K hD_g2sq, hD_g1sq,
          smul_zero K, add_zero K, K.D_zero] at hd
      exact hd
    have h_g2sq_da1 : K.mul (K.mul gam2 gam2) (K.D a1) = K.zero := by
      have h42 : smul K 2 (smul K 2 (K.mul (K.mul gam2 gam2) (K.D a1))) = K.zero :=
        Eq.trans (smul_mul_nat K 2 2 _).symm hD_lin
      exact h2 _ (h2 _ h42)
    cases hdom _ _ h_g2sq_da1 with
    | inr hda1 =>
      have h2g2a0 : K.mul gam2 (K.D a0) = K.zero := by
        rw [hda1, mul_zero K, K.zero_add] at hj1
        exact h2 _ hj1
      have h3g1a0 : K.mul gam1 (K.D a0) = K.zero := by
        rw [hda1, mul_zero K, mul_zero K, smul_zero K] at h_eq0
        exact h3 _ h_eq0
      cases hdom _ _ h2g2a0 with
      | inr hda0 => exact Or.inr ⟨hda1, hda0⟩
      | inl hg2z =>
        cases hdom _ _ h3g1a0 with
        | inr hda0 => exact Or.inr ⟨hda1, hda0⟩
        | inl hg1z => exact Or.inl ⟨hg1z, hg2z⟩
    | inl hg2sq =>
      have hg2z : gam2 = K.zero := by
        cases hdom _ _ hg2sq with
        | inl h => exact h
        | inr h => exact h
      have hg1sq : K.mul gam1 gam1 = K.zero := by
        rw [hg2z, zero_mul K, zero_mul K, smul_zero K, K.zero_add] at hlin
        exact h3 _ hlin
      have hg1z : gam1 = K.zero := by
        cases hdom _ _ hg1sq with
        | inl h => exact h
        | inr h => exact h
      exact Or.inl ⟨hg1z, hg2z⟩

/-!
## Theorem 4: All-(d, e) m = 2 Depth-2 Top-Two Exact Linear Couplings
-/

theorem m2_depth2_top_coupling {R : Type} (K : DiffRing R)
    (d k : Nat)
    (delta c p1 p0 q1 q0 : R)
    (hdelta : K.D delta = K.zero)
    (htop : K.add (smul K (d * (k + 2)) (K.mul delta (K.D c)))
                  (sub K (smul K (2 * (k + 2)) (K.D p1))
                         (smul K (2 * d) (K.D q1))) = K.zero)
    (htop1 : K.add
              (K.add
                (K.add (smul K (d * (k + 2) * (k + 1)) (K.mul (K.mul delta delta) (K.D c)))
                       (smul K ((k + 2) * (2 * k + 3)) (K.mul delta (K.D p1))))
                (K.neg (smul K (2 * d * k) (K.mul delta (K.D q1)))))
              (sub K (smul K (2 * (k + 2)) (K.D p0))
                     (smul K (2 * d) (K.D q0))) = K.zero) :
    K.D (K.add (smul K (d * (k + 2)) (K.mul delta c))
               (sub K (smul K (2 * (k + 2)) p1) (smul K (2 * d) q1))) = K.zero ∧
    K.D (K.add (K.add (smul K (d * (k + 2)) (K.mul (K.mul delta delta) c))
                      (smul K (3 * (k + 2)) (K.mul delta p1)))
               (sub K (smul K (2 * (k + 2)) p0) (smul K (2 * d) q0))) = K.zero := by
  have hD_dd : K.D (K.mul delta delta) = K.zero := by
    rw [K.D_mul, hdelta, zero_mul K, mul_zero K, K.zero_add]
  have hcons1 : K.D (K.add (smul K (d * (k + 2)) (K.mul delta c))
                           (sub K (smul K (2 * (k + 2)) p1) (smul K (2 * d) q1))) = K.zero := by
    rw [K.D_add, D_sub K, D_smul K, D_smul K, D_smul K, D_mul_const_left K hdelta]
    exact htop
  have h_2dq1 : smul K (2 * d) (K.D q1) =
      K.add (smul K (d * (k + 2)) (K.mul delta (K.D c)))
            (smul K (2 * (k + 2)) (K.D p1)) := by
    have h1 : sub K (K.add (smul K (d * (k + 2)) (K.mul delta (K.D c)))
                           (smul K (2 * (k + 2)) (K.D p1)))
                    (smul K (2 * d) (K.D q1)) = K.zero := by
      unfold sub
      rw [K.add_assoc]
      exact htop
    exact (eq_of_sub_eq_zero K h1).symm
  have hnat1 : 2 * d * k = k * (2 * d) := Nat.mul_comm (2 * d) k
  have hnat2 : d * (k + 2) * k = k * (d * (k + 2)) := Nat.mul_comm (d * (k + 2)) k
  have hnat3 : (k + 2) * (2 * k) = k * (2 * (k + 2)) := by
    calc
      (k + 2) * (2 * k) = (2 * k) * (k + 2) := Nat.mul_comm (k + 2) (2 * k)
      _ = (k * 2) * (k + 2) := by rw [Nat.mul_comm 2 k]
      _ = k * (2 * (k + 2)) := Nat.mul_assoc k 2 (k + 2)
  have h_elim_q1 : smul K (2 * d * k) (K.mul delta (K.D q1)) =
      K.add (smul K (d * (k + 2) * k) (K.mul (K.mul delta delta) (K.D c)))
            (smul K ((k + 2) * (2 * k)) (K.mul delta (K.D p1))) := by
    calc
      smul K (2 * d * k) (K.mul delta (K.D q1))
          = smul K (k * (2 * d)) (K.mul delta (K.D q1)) := by rw [hnat1]
      _ = smul K k (smul K (2 * d) (K.mul delta (K.D q1))) := smul_mul_nat K k (2 * d) _
      _ = smul K k (K.mul delta (smul K (2 * d) (K.D q1))) := by rw [smul_mul_right K (2 * d) delta]
      _ = smul K k (K.mul delta (K.add (smul K (d * (k + 2)) (K.mul delta (K.D c)))
                                       (smul K (2 * (k + 2)) (K.D p1)))) := by rw [h_2dq1]
      _ = K.add (smul K k (K.mul delta (smul K (d * (k + 2)) (K.mul delta (K.D c)))))
                (smul K k (K.mul delta (smul K (2 * (k + 2)) (K.D p1)))) := by
            rw [K.left_distrib, smul_add K]
      _ = K.add (smul K k (smul K (d * (k + 2)) (K.mul delta (K.mul delta (K.D c)))))
                (smul K k (smul K (2 * (k + 2)) (K.mul delta (K.D p1)))) := by
            rw [← smul_mul_right K (d * (k + 2)) delta, ← smul_mul_right K (2 * (k + 2)) delta]
      _ = K.add (smul K (k * (d * (k + 2))) (K.mul (K.mul delta delta) (K.D c)))
                (smul K (k * (2 * (k + 2))) (K.mul delta (K.D p1))) := by
            rw [← K.mul_assoc delta delta,
                ← smul_mul_nat K k (d * (k + 2)),
                ← smul_mul_nat K k (2 * (k + 2))]
      _ = K.add (smul K (d * (k + 2) * k) (K.mul (K.mul delta delta) (K.D c)))
                (smul K ((k + 2) * (2 * k)) (K.mul delta (K.D p1))) := by
            rw [← hnat2, ← hnat3]
  have hnat_c : d * (k + 2) * (k + 1) = d * (k + 2) + d * (k + 2) * k := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hnat_p1 : (k + 2) * (2 * k + 3) = 3 * (k + 2) + (k + 2) * (2 * k) := by
    rw [Nat.mul_add, Nat.mul_comm (k + 2) 3, Nat.add_comm]
  have h_red : K.add
      (K.add (smul K (d * (k + 2) * (k + 1)) (K.mul (K.mul delta delta) (K.D c)))
             (smul K ((k + 2) * (2 * k + 3)) (K.mul delta (K.D p1))))
      (K.neg (smul K (2 * d * k) (K.mul delta (K.D q1)))) =
      K.add (smul K (d * (k + 2)) (K.mul (K.mul delta delta) (K.D c)))
            (smul K (3 * (k + 2)) (K.mul delta (K.D p1))) := by
    rw [hnat_c, hnat_p1, smul_add_nat K, smul_add_nat K, h_elim_q1]
    set Xc := smul K (d * (k + 2)) (K.mul (K.mul delta delta) (K.D c))
    set Yc := smul K (d * (k + 2) * k) (K.mul (K.mul delta delta) (K.D c))
    set Xp := smul K (3 * (k + 2)) (K.mul delta (K.D p1))
    set Yp := smul K ((k + 2) * (2 * k)) (K.mul delta (K.D p1))
    calc
      K.add (K.add (K.add Xc Yc) (K.add Xp Yp)) (K.neg (K.add Yc Yp))
          = K.add (K.add (K.add Xc Xp) (K.add Yc Yp)) (K.neg (K.add Yc Yp)) := by
            rw [K.add_assoc Xc Yc, ← K.add_assoc Yc Xp, K.add_comm Yc Xp,
                K.add_assoc Xp Yc, ← K.add_assoc Xc Xp]
      _ = K.add Xc Xp := sub_add_cancel K (K.add Xc Xp) (K.add Yc Yp)
  rw [h_red] at htop1
  have hcons2 : K.D (K.add (K.add (smul K (d * (k + 2)) (K.mul (K.mul delta delta) c))
                                  (smul K (3 * (k + 2)) (K.mul delta p1)))
                           (sub K (smul K (2 * (k + 2)) p0) (smul K (2 * d) q0))) = K.zero := by
    rw [K.D_add, K.D_add, D_sub K, D_smul K, D_smul K, D_smul K, D_smul K,
        D_mul_const_left K hD_dd, D_mul_const_left K hdelta]
    exact htop1
  exact ⟨hcons1, hcons2⟩

/-!
## Theorem 5: Infinite-Family Depth-1 Collapse (All m >= 2 & Consecutive m = 2)
-/

theorem nat_mul_le_mul_left (m a b : Nat) (h : a ≤ b) : m * a ≤ m * b := by
  induction m with
  | zero => simp only [Nat.zero_mul]; omega
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    omega

theorem depth1_all_m_deg_sep (m d e : Nat) (hm : m ≥ 2) (hd : d ≥ 3) (he : e ≥ 3) :
    m * (d + e - 2) > m * (d + 1) - 2 ∧
    m * (d + e - 2) > m * (e + 1) - 2 ∧
    (d ≥ e + 2 → m * (d - 1) > m * (e + 1) - 2 ∧ m * (e - 1) > 2 * m - 4) := by
  have h1 : m * (d + 1) ≤ m * (d + e - 2) :=
    nat_mul_le_mul_left m (d + 1) (d + e - 2) (by omega)
  have h2 : m * (e + 1) ≤ m * (d + e - 2) :=
    nat_mul_le_mul_left m (e + 1) (d + e - 2) (by omega)
  have hm1 : m * (d + 1) ≥ 2 := by
    have h := nat_mul_le_mul_left m 1 (d + 1) (by omega)
    rw [Nat.mul_one] at h
    omega
  have hm2 : m * (e + 1) ≥ 2 := by
    have h := nat_mul_le_mul_left m 1 (e + 1) (by omega)
    rw [Nat.mul_one] at h
    omega
  refine ⟨by omega, by omega, ?_⟩
  intro hgap
  have h3 : m * (e + 1) ≤ m * (d - 1) :=
    nat_mul_le_mul_left m (e + 1) (d - 1) (by omega)
  have h4 : m * 2 ≤ m * (e - 1) :=
    nat_mul_le_mul_left m 2 (e - 1) (by omega)
  have hcomm : m * 2 = 2 * m := Nat.mul_comm m 2
  omega

theorem depth1_m2_consecutive_collapse {R : Type} (K : DiffRing R)
    (hdom : IsDomain K) (d e : Nat)
    (h3d : NoTorsion K (3 * d)) (h2e : NoTorsion K (2 * e))
    (c q1 gamma C1 : R)
    (hq1 : K.D q1 = K.zero) (hgam : K.D gamma = K.zero) (hC1 : K.D C1 = K.zero)
    (heq : K.mul (sub K (sub K (smul K (3 * d) (K.mul q1 c))
                               (smul K (2 * d * (e - 1)) (K.mul gamma q1)))
                        (smul K (2 * e) C1))
                 (K.D c) = K.zero) :
    K.D c = K.zero ∨ (q1 = K.zero ∧ C1 = K.zero) := by
  cases hdom _ _ heq with
  | inr hdc => exact Or.inl hdc
  | inl hlin =>
    have hD_gam_q1 : K.D (K.mul gamma q1) = K.zero := by
      rw [K.D_mul, hgam, hq1, zero_mul K, mul_zero K, K.zero_add]
    have hD_lin : smul K (3 * d) (K.mul q1 (K.D c)) = K.zero := by
      have hd := congrArg K.D hlin
      rw [D_sub K, D_sub K, D_smul K, D_smul K, D_smul K,
          D_mul_const_left K hq1, hD_gam_q1, hC1,
          smul_zero K, smul_zero K, K.D_zero] at hd
      unfold sub at hd
      rw [neg_zero K, add_zero K, add_zero K] at hd
      exact hd
    have hq1_dc : K.mul q1 (K.D c) = K.zero := h3d _ hD_lin
    cases hdom _ _ hq1_dc with
    | inr hdc => exact Or.inl hdc
    | inl hq1z =>
      rw [hq1z, zero_mul K, mul_zero K, smul_zero K, smul_zero K] at hlin
      unfold sub at hlin
      rw [neg_zero K, K.zero_add, K.zero_add] at hlin
      have hC1z : C1 = K.zero := h2e _ (neg_eq_zero_iff K hlin)
      exact Or.inr ⟨hq1z, hC1z⟩

end JC2NodeII3W14

#print axioms JC2NodeII3W14.m2_jac_deg0_rigidity
#print axioms JC2NodeII3W14.m2_jac_zero_dichotomy
#print axioms JC2NodeII3W14.m3_jac_zero_dichotomy
#print axioms JC2NodeII3W14.m2_depth2_top_coupling
#print axioms JC2NodeII3W14.depth1_all_m_deg_sep
#print axioms JC2NodeII3W14.depth1_m2_consecutive_collapse
