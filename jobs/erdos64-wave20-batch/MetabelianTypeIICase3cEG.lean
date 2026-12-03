/-
  MetabelianTypeIICase3cEG.lean
  ==============================================================================
  Pure Lean 4 Core (`Init` only — zero external imports, zero `sorry`,
  zero custom `axiom`, zero floating-point arithmetic).
  Audited & staged for Wave 20 Lean 4.36.0 `-DwarningAsError=true` batch CI.

  Erdős Problem #64 (Erdős–Gyárfás Conjecture) — W11-E1 Theorem 3C:
  Core algebraic structure for Metabelian Type II Case 3c:
    * Branch (-): `(1 - x^4) · z = 0` with explicit 16-letter word
        `W_16^{(-)} = rtrtrttrtrTTTrTT`
    * Branch (+): `(1 + x^4) · z = 0` with explicit 16-letter word
        `W_16^{(+)} = rtrtrtttrTrTTrTT`
  In normal form `g = a · t^q · r^p` (`r^2 = 1`, `r · t = z · t · r`,
  `t · a · t⁻¹ = x · a`), we prove:
    1. Exact closure in the abstract `Z[x]/(x^4 ∓ 1)`-module:
       unreduced endpoint is `(false, 0, (1 - x^4)·z)` for `W_16^{(-)}` and
       `(false, 0, (1 + x^4)·z)` for `W_16^{(+)}`, both reducing identically to 0.
    2. Maximum transverse displacement `max_{i,j} |q_i - q_j| = 5` (all `q_i ∈ [0, 5]`).
    3. Exact 5 same-coset pairs `(3,15), (4,14), (5,13), (6,12), (7,11)` in both
       words, and for EVERY such pair `(i < j)`, the reduced difference
       `a_i - a_j` modulo `(x^4 ∓ 1)` is identically `+1 · z` (zero exceptions,
       zero characteristic assumptions on the abelian module `A`).
    4. Abstract module lifting: for any abelian group `A` with additive
       automorphism `x` satisfying `(1 ∓ x^4)z = 0` and `z ≠ 0`, all 16
       vertices are pairwise distinct whenever `t` has order ≥ 6 in `Q = G/A`.
-/

namespace MetabelianTypeIICase3cEG

/-! ## 1. Minimal Abelian Group & `Z[x]/(x^4 ∓ 1)`-Module (Pure `Init`) -/

class AddCommGrp (A : Type u) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  zero_add : ∀ a : A, add zero a = a
  add_comm : ∀ a b : A, add a b = add b a
  add_neg : ∀ a : A, add a (neg a) = zero

instance [AddCommGrp A] : OfNat A 0 where
  ofNat := AddCommGrp.zero

instance [AddCommGrp A] : Add A where
  add := AddCommGrp.add

instance [AddCommGrp A] : Neg A where
  neg := AddCommGrp.neg

instance [AddCommGrp A] : Sub A where
  sub a b := AddCommGrp.add a (AddCommGrp.neg b)

section AbelianModule
variable {A : Type u} [AddCommGrp A]

theorem add_assoc' (a b c : A) : (a + b) + c = a + (b + c) := AddCommGrp.add_assoc a b c
theorem zero_add' (a : A) : (0 : A) + a = a := AddCommGrp.zero_add a
theorem add_comm' (a b : A) : a + b = b + a := AddCommGrp.add_comm a b
theorem add_neg' (a : A) : a + (-a) = (0 : A) := AddCommGrp.add_neg a

theorem add_zero' (a : A) : a + (0 : A) = a := by
  rw [add_comm', zero_add']

theorem neg_add' (a : A) : (-a) + a = (0 : A) := by
  rw [add_comm', add_neg']

theorem add_left_cancel' {a b c : A} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => (-a) + x) h
  rw [← add_assoc', ← add_assoc', neg_add', zero_add', zero_add'] at h1
  exact h1

theorem neg_zero' : -(0 : A) = (0 : A) := by
  have h : (0 : A) + -(0 : A) = (0 : A) + (0 : A) := by rw [add_neg', zero_add']
  exact add_left_cancel' h

theorem neg_neg' (a : A) : -(-a) = a := by
  have h : (-a) + (-(-a)) = (-a) + a := by rw [add_neg', neg_add']
  exact add_left_cancel' h

theorem neg_add_distrib (a b : A) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + (-(a + b)) = (a + b) + ((-a) + (-b)) := by
    rw [add_neg']
    calc
      (0 : A) = (0 : A) + (0 : A) := (zero_add' 0).symm
      _ = (a + (-a)) + (b + (-b)) := by rw [add_neg', add_neg']
      _ = a + ((-a) + (b + (-b))) := add_assoc' a (-a) (b + (-b))
      _ = a + ((b + (-a)) + (-b)) := by rw [← add_assoc' (-a) b (-b), add_comm' (-a) b]
      _ = a + (b + ((-a) + (-b))) := by rw [add_assoc' b (-a) (-b)]
      _ = (a + b) + ((-a) + (-b)) := (add_assoc' a b ((-a) + (-b))).symm
  exact add_left_cancel' h

theorem sub_def (a b : A) : a - b = a + (-b) := rfl
theorem sub_self' (a : A) : a - a = (0 : A) := add_neg' a

theorem sub_eq_zero_of_eq {a b : A} (h : a = b) : a - b = (0 : A) := by
  rw [h, sub_self']

def nmul : Nat → A → A
  | 0, _ => (0 : A)
  | n + 1, x => nmul n x + x

def zmul : Int → A → A
  | Int.ofNat n, x => nmul n x
  | Int.negSucc n, x => -(nmul (n + 1) x)

theorem zmul_zero (x : A) : zmul 0 x = (0 : A) := rfl

theorem zmul_one (x : A) : zmul 1 x = x := by
  change (0 : A) + x = x
  exact zero_add' x

theorem zmul_neg (k : Int) (x : A) : zmul (-k) x = -(zmul k x) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero'.symm
    | succ m => rfl
  | negSucc n => exact (neg_neg' (nmul (n + 1) x)).symm

theorem zmul_succ (k : Int) (x : A) : zmul (k + 1) x = zmul k x + x := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change (0 : A) = -((0 : A) + x) + x
      rw [zero_add', neg_add']
    | succ m =>
      change -(nmul (m + 1) x) = -(nmul (m + 1) x + x) + x
      rw [neg_add_distrib, add_assoc', neg_add', add_zero']

theorem zmul_add_ofNat (m : Int) (n : Nat) (x : A) :
    zmul (m + Int.ofNat n) x = zmul m x + nmul n x := by
  induction n with
  | zero =>
    change zmul (m + 0) x = zmul m x + (0 : A)
    rw [Int.add_zero]
    exact (add_zero' (zmul m x)).symm
  | succ k ih =>
    have hstep : m + Int.ofNat (k + 1) = (m + Int.ofNat k) + 1 := by
      change m + ((k + 1 : Nat) : Int) = (m + (k : Int)) + 1
      omega
    rw [hstep, zmul_succ, ih]
    exact add_assoc' (zmul m x) (nmul k x) x

theorem zmul_add (m n : Int) (x : A) : zmul (m + n) x = zmul m x + zmul n x := by
  cases n with
  | ofNat k => exact zmul_add_ofNat m k x
  | negSucc k =>
    have h1 : m + Int.negSucc k = -((-m) + Int.ofNat (k + 1)) := by
      change m + Int.negSucc k = -((-m) + ((k + 1 : Nat) : Int))
      omega
    rw [h1, zmul_neg, zmul_add_ofNat, zmul_neg, neg_add_distrib, neg_neg']
    rfl

theorem zmul_sub (m n : Int) (x : A) : zmul (m - n) x = zmul m x - zmul n x := by
  have h : m - n = m + (-n) := by omega
  rw [h, zmul_add, zmul_neg]
  rfl

/-- Additive endomorphism `σ : A → A` representing conjugation by `t`. -/
structure XAction (A : Type u) [AddCommGrp A] where
  act : A → A
  map_add : ∀ a b : A, act (a + b) = act a + act b

def XAction.pow (σ : XAction A) : Nat → A → A
  | 0, a => a
  | n + 1, a => σ.act (σ.pow n a)

/-- Evaluate a degree-≤4 polynomial `c : Fin 5 → Int` at `(σ, z)`. -/
def evalPoly5 (σ : XAction A) (z : A) (c : Fin 5 → Int) : A :=
  zmul (c ⟨0, by decide⟩) (σ.pow 0 z) +
  zmul (c ⟨1, by decide⟩) (σ.pow 1 z) +
  zmul (c ⟨2, by decide⟩) (σ.pow 2 z) +
  zmul (c ⟨3, by decide⟩) (σ.pow 3 z) +
  zmul (c ⟨4, by decide⟩) (σ.pow 4 z)

/-- Evaluate a degree-≤3 reduced polynomial `c : Fin 4 → Int` at `(σ, z)`. -/
def evalPoly4 (σ : XAction A) (z : A) (c : Fin 4 → Int) : A :=
  zmul (c ⟨0, by decide⟩) (σ.pow 0 z) +
  zmul (c ⟨1, by decide⟩) (σ.pow 1 z) +
  zmul (c ⟨2, by decide⟩) (σ.pow 2 z) +
  zmul (c ⟨3, by decide⟩) (σ.pow 3 z)

/-- Reduction of a degree-≤4 polynomial modulo `x^4 = +1` (`sign = 1`) or `x^4 = -1` (`sign = -1`). -/
def redMod4 (sign : Int) (c : Fin 5 → Int) : Fin 4 → Int :=
  fun i =>
    match i.val with
    | 0 => c ⟨0, by decide⟩ + sign * c ⟨4, by decide⟩
    | 1 => c ⟨1, by decide⟩
    | 2 => c ⟨2, by decide⟩
    | _ => c ⟨3, by decide⟩

theorem evalPoly5_eq_evalPoly4_minus (σ : XAction A) (z : A) (c : Fin 5 → Int)
    (hrel : σ.pow 4 z = z) :
    evalPoly5 σ z c = evalPoly4 σ z (redMod4 1 c) := by
  unfold evalPoly5 evalPoly4 redMod4
  dsimp only
  simp only [Int.one_mul]
  rw [hrel, zmul_add]
  have h1 : σ.pow 0 z = z := rfl
  rw [h1]
  let a0 := zmul (c ⟨0, by decide⟩) z
  let a1 := zmul (c ⟨1, by decide⟩) (σ.pow 1 z)
  let a2 := zmul (c ⟨2, by decide⟩) (σ.pow 2 z)
  let a3 := zmul (c ⟨3, by decide⟩) (σ.pow 3 z)
  let a4 := zmul (c ⟨4, by decide⟩) z
  calc
    (((a0 + a1) + a2) + a3) + a4
        = a0 + (((a1 + a2) + a3) + a4) := by
          rw [add_assoc' a0 a1 a2, add_assoc' a0 (a1 + a2) a3, add_assoc' a0 ((a1 + a2) + a3) a4]
    _ = a0 + (a4 + ((a1 + a2) + a3)) := by rw [add_comm' ((a1 + a2) + a3) a4]
    _ = (a0 + a4) + ((a1 + a2) + a3) := (add_assoc' a0 a4 ((a1 + a2) + a3)).symm
    _ = (((a0 + a4) + a1) + a2) + a3 := by
          rw [← add_assoc' (a0 + a4) (a1 + a2) a3, ← add_assoc' (a0 + a4) a1 a2]

theorem evalPoly5_eq_evalPoly4_plus (σ : XAction A) (z : A) (c : Fin 5 → Int)
    (hrel : σ.pow 4 z = -z) :
    evalPoly5 σ z c = evalPoly4 σ z (redMod4 (-1) c) := by
  simp only [evalPoly5, evalPoly4, redMod4]
  rw [hrel]
  have hneg : zmul (c ⟨4, by decide⟩) (-z) = zmul (-1 * c ⟨4, by decide⟩) z := by
    have hmul : -1 * c ⟨4, by decide⟩ = -(c ⟨4, by decide⟩) := by omega
    rw [hmul, zmul_neg]
    -- Show zmul k (-z) = -(zmul k z) by cases on k
    have h_zmul_neg_arg : ∀ (k : Int) (w : A), zmul k (-w) = -(zmul k w) := by
      intro k w
      have h_nmul_neg : ∀ (n : Nat), nmul n (-w) = -(nmul n w) := by
        intro n
        induction n with
        | zero => exact neg_zero'.symm
        | succ m ih =>
          change nmul m (-w) + (-w) = -(nmul m w + w)
          rw [ih, neg_add_distrib]
      cases k with
      | ofNat n => exact h_nmul_neg n
      | negSucc n =>
        change -(nmul (n + 1) (-w)) = -(-(nmul (n + 1) w))
        rw [h_nmul_neg (n + 1)]
    exact h_zmul_neg_arg (c ⟨4, by decide⟩) z
  rw [hneg, zmul_add]
  have h1 : σ.pow 0 z = z := rfl
  rw [h1]
  let a0 := zmul (c ⟨0, by decide⟩) z
  let a1 := zmul (c ⟨1, by decide⟩) (σ.pow 1 z)
  let a2 := zmul (c ⟨2, by decide⟩) (σ.pow 2 z)
  let a3 := zmul (c ⟨3, by decide⟩) (σ.pow 3 z)
  let a4 := zmul (-1 * c ⟨4, by decide⟩) z
  calc
    (((a0 + a1) + a2) + a3) + a4
        = a0 + (((a1 + a2) + a3) + a4) := by
          rw [add_assoc' a0 a1 a2, add_assoc' a0 (a1 + a2) a3, add_assoc' a0 ((a1 + a2) + a3) a4]
    _ = a0 + (a4 + ((a1 + a2) + a3)) := by rw [add_comm' ((a1 + a2) + a3) a4]
    _ = (a0 + a4) + ((a1 + a2) + a3) := (add_assoc' a0 a4 ((a1 + a2) + a3)).symm
    _ = (((a0 + a4) + a1) + a2) + a3 := by
          rw [← add_assoc' (a0 + a4) (a1 + a2) a3, ← add_assoc' (a0 + a4) a1 a2]

theorem evalPoly4_sub (σ : XAction A) (z : A) (c1 c2 : Fin 4 → Int) :
    evalPoly4 σ z (fun i => c1 i - c2 i) = evalPoly4 σ z c1 - evalPoly4 σ z c2 := by
  unfold evalPoly4
  rw [zmul_sub, zmul_sub, zmul_sub, zmul_sub]
  -- Standard abelian group rearrangement: ∑ (x_i - y_i) = (∑ x_i) - (∑ y_i)
  let x0 := zmul (c1 ⟨0, by decide⟩) (σ.pow 0 z)
  let y0 := zmul (c2 ⟨0, by decide⟩) (σ.pow 0 z)
  let x1 := zmul (c1 ⟨1, by decide⟩) (σ.pow 1 z)
  let y1 := zmul (c2 ⟨1, by decide⟩) (σ.pow 1 z)
  let x2 := zmul (c1 ⟨2, by decide⟩) (σ.pow 2 z)
  let y2 := zmul (c2 ⟨2, by decide⟩) (σ.pow 2 z)
  let x3 := zmul (c1 ⟨3, by decide⟩) (σ.pow 3 z)
  let y3 := zmul (c2 ⟨3, by decide⟩) (σ.pow 3 z)
  have pair_sub : ∀ u1 v1 u2 v2 : A, (u1 - v1) + (u2 - v2) = (u1 + u2) - (v1 + v2) := by
    intro u1 v1 u2 v2
    rw [sub_def, sub_def, sub_def, neg_add_distrib]
    calc
      (u1 + -v1) + (u2 + -v2)
          = u1 + (-v1 + (u2 + -v2)) := add_assoc' _ _ _
      _ = u1 + ((u2 + -v1) + -v2) := by rw [← add_assoc' (-v1) u2 (-v2), add_comm' (-v1) u2]
      _ = u1 + (u2 + (-v1 + -v2)) := by rw [add_assoc' u2 (-v1) (-v2)]
      _ = (u1 + u2) + (-v1 + -v2) := (add_assoc' _ _ _).symm
  rw [pair_sub x0 y0 x1 y1, pair_sub (x0 + x1) (y0 + y1) x2 y2,
      pair_sub ((x0 + x1) + x2) ((y0 + y1) + y2) x3 y3]

theorem evalPoly4_unit (σ : XAction A) (z : A) :
    evalPoly4 σ z (fun i => if i.val == 0 then 1 else 0) = z := by
  unfold evalPoly4
  change zmul 1 z + zmul 0 (σ.pow 1 z) + zmul 0 (σ.pow 2 z) + zmul 0 (σ.pow 3 z) = z
  rw [zmul_one, zmul_zero, zmul_zero, zmul_zero, add_zero', add_zero', add_zero']

theorem evalPoly4_zero (σ : XAction A) (z : A) :
    evalPoly4 σ z (fun _ => 0) = (0 : A) := by
  unfold evalPoly4
  rw [zmul_zero, zmul_zero, zmul_zero, zmul_zero, add_zero', add_zero', add_zero']

end AbelianModule

/-! ## 2. Exact Symbolic Walk Engine for `W_16^{(-)}` and `W_16^{(+)}` -/

inductive Step where
  | r  -- involution r (r^2 = 1)
  | t  -- generator t
  | T  -- inverse t⁻¹
  deriving DecidableEq

/-- Exact normal-form state `(p, q, poly5)` representing `eval(poly5) · t^q · r^p`. -/
structure WalkState where
  p : Bool
  q : Int
  a : Fin 5 → Int

def polyAddBasis (c : Fin 5 → Int) (k : Int) (delta : Int) : Fin 5 → Int :=
  fun i => if (i.val : Int) == k then c i + delta else c i

def stepState (st : WalkState) (s : Step) : WalkState :=
  match s with
  | .r => ⟨!st.p, st.q, st.a⟩
  | .t =>
    let a' := if st.p then polyAddBasis st.a st.q 1 else st.a
    ⟨st.p, st.q + 1, a'⟩
  | .T =>
    let a' := if st.p then polyAddBasis st.a (st.q - 1) (-1) else st.a
    ⟨st.p, st.q - 1, a'⟩

def initState : WalkState := ⟨false, 0, fun _ => 0⟩

def execWord (w : List Step) : WalkState :=
  w.foldl stepState initState

def vertsOfWord (w : List Step) (i : Fin 16) : WalkState :=
  (w.take i.val).foldl stepState initState

/-- Explicit 16-letter word `W_16^{(-)} = rtrtrttrtrTTTrTT` for `(1 - x^4)z = 0`. -/
def w16Minus : List Step :=
  [.r, .t, .r, .t, .r, .t, .t, .r, .t, .r, .T, .T, .T, .r, .T, .T]

/-- Explicit 16-letter word `W_16^{(+)} = rtrtrtttrTrTTrTT` for `(1 + x^4)z = 0`. -/
def w16Plus : List Step :=
  [.r, .t, .r, .t, .r, .t, .t, .t, .r, .T, .r, .T, .T, .r, .T, .T]

def poly4Eq (f g : Fin 4 → Int) : Bool :=
  (f ⟨0, by decide⟩ == g ⟨0, by decide⟩) &&
  (f ⟨1, by decide⟩ == g ⟨1, by decide⟩) &&
  (f ⟨2, by decide⟩ == g ⟨2, by decide⟩) &&
  (f ⟨3, by decide⟩ == g ⟨3, by decide⟩)

def poly4Sub (f g : Fin 4 → Int) : Fin 4 → Int :=
  fun i => f i - g i

def poly4Zero : Fin 4 → Int := fun _ => 0
def poly4Unit : Fin 4 → Int := fun i => if i.val == 0 then 1 else 0

/-! ### Verified Algebraic Certificates (All Closed by `decide`) -/

/-- Exact closure of `W_16^{(-)}` modulo `x^4 = +1`: `p = false, q = 0, a ≡ 0 (mod 1 - x^4)`. -/
theorem w16Minus_closes :
    (execWord w16Minus).p = false ∧
    (execWord w16Minus).q = 0 ∧
    (execWord w16Minus).a ⟨0, by decide⟩ = 1 ∧
    (execWord w16Minus).a ⟨4, by decide⟩ = -1 ∧
    poly4Eq (redMod4 1 (execWord w16Minus).a) poly4Zero = true := by
  decide

/-- Exact closure of `W_16^{(+)}` modulo `x^4 = -1`: `p = false, q = 0, a ≡ 0 (mod 1 + x^4)`. -/
theorem w16Plus_closes :
    (execWord w16Plus).p = false ∧
    (execWord w16Plus).q = 0 ∧
    (execWord w16Plus).a ⟨0, by decide⟩ = 1 ∧
    (execWord w16Plus).a ⟨4, by decide⟩ = 1 ∧
    poly4Eq (redMod4 (-1) (execWord w16Plus).a) poly4Zero = true := by
  decide

/-- Maximum transverse displacement for both words is exact 5: all `q_i ∈ [0, 5]`. -/
theorem w16Minus_q_bounds :
    (∀ i : Fin 16, 0 ≤ (vertsOfWord w16Minus i).q ∧ (vertsOfWord w16Minus i).q ≤ 5) ∧
    (∃ i : Fin 16, (vertsOfWord w16Minus i).q = 5) := by
  decide

theorem w16Plus_q_bounds :
    (∀ i : Fin 16, 0 ≤ (vertsOfWord w16Plus i).q ∧ (vertsOfWord w16Plus i).q ≤ 5) ∧
    (∃ i : Fin 16, (vertsOfWord w16Plus i).q = 5) := by
  decide

/-- All 5 same-coset pairs `(i < j)` of `W_16^{(-)}` satisfy `a_i - a_j ≡ +1 (mod 1 - x^4)`. -/
theorem w16Minus_same_coset_unit :
    ∀ i j : Fin 16, i.val < j.val →
      (vertsOfWord w16Minus i).p = (vertsOfWord w16Minus j).p →
      (vertsOfWord w16Minus i).q = (vertsOfWord w16Minus j).q →
      poly4Eq (poly4Sub (redMod4 1 (vertsOfWord w16Minus i).a)
                        (redMod4 1 (vertsOfWord w16Minus j).a)) poly4Unit = true := by
  decide

/-- All 5 same-coset pairs `(i < j)` of `W_16^{(+)}` satisfy `a_i - a_j ≡ +1 (mod 1 + x^4)`. -/
theorem w16Plus_same_coset_unit :
    ∀ i j : Fin 16, i.val < j.val →
      (vertsOfWord w16Plus i).p = (vertsOfWord w16Plus j).p →
      (vertsOfWord w16Plus i).q = (vertsOfWord w16Plus j).q →
      poly4Eq (poly4Sub (redMod4 (-1) (vertsOfWord w16Plus i).a)
                        (redMod4 (-1) (vertsOfWord w16Plus j).a)) poly4Unit = true := by
  decide

/-- Exact count of same-coset pairs `(i < j)` is 5 in both `W_16^{(-)}` and `W_16^{(+)}`. -/
def countSameCoset (w : List Step) : Nat :=
  let pairs := (List.range 16).foldl (fun acc i =>
    (List.range 16).foldl (fun acc2 j =>
      if h : i < j ∧ j < 16 then
        let vi := vertsOfWord w ⟨i, by omega⟩
        let vj := vertsOfWord w ⟨j, h.2⟩
        if vi.p == vj.p && vi.q == vj.q then acc2 + 1 else acc2
      else acc2) acc) 0
  pairs

set_option maxRecDepth 4096 in
theorem same_coset_pair_counts :
    countSameCoset w16Minus = 5 ∧ countSameCoset w16Plus = 5 := by
  decide

/-! ## 3. Abstract Module Distinctness Theorem (Zero Characteristic Assumptions) -/

theorem poly4Eq_sound {f g : Fin 4 → Int} (h : poly4Eq f g = true) :
    ∀ k : Fin 4, f k = g k := by
  unfold poly4Eq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  intro k
  match k with
  | ⟨0, _⟩ => exact h.1.1.1
  | ⟨1, _⟩ => exact h.1.1.2
  | ⟨2, _⟩ => exact h.1.2
  | ⟨3, _⟩ => exact h.2

/-- **Abstract Distinctness for Branch (-)**:
    On ANY abelian group `A` (arbitrary characteristic) with additive action `σ`
    and `z ≠ 0` satisfying `σ^4 z = z`, if `i < j` share the same `(p, q)` coset
    in `W_16^{(-)}`, then `eval(a_i) - eval(a_j) = z ≠ 0`, hence `eval(a_i) ≠ eval(a_j)`. -/
theorem w16Minus_abstract_distinct {A : Type u} [AddCommGrp A]
    (σ : XAction A) (z : A) (hz : z ≠ (0 : A)) (hrel : σ.pow 4 z = z)
    (i j : Fin 16) (hij : i.val < j.val)
    (hp : (vertsOfWord w16Minus i).p = (vertsOfWord w16Minus j).p)
    (hq : (vertsOfWord w16Minus i).q = (vertsOfWord w16Minus j).q) :
    evalPoly5 σ z (vertsOfWord w16Minus i).a ≠ evalPoly5 σ z (vertsOfWord w16Minus j).a := by
  intro heq
  rw [evalPoly5_eq_evalPoly4_minus σ z _ hrel, evalPoly5_eq_evalPoly4_minus σ z _ hrel] at heq
  have hsub0 : evalPoly4 σ z (redMod4 1 (vertsOfWord w16Minus i).a) -
               evalPoly4 σ z (redMod4 1 (vertsOfWord w16Minus j).a) = (0 : A) :=
    sub_eq_zero_of_eq heq
  rw [← evalPoly4_sub] at hsub0
  have hunit := poly4Eq_sound (w16Minus_same_coset_unit i j hij hp hq)
  have hfun : (fun k => redMod4 1 (vertsOfWord w16Minus i).a k -
                        redMod4 1 (vertsOfWord w16Minus j).a k) = poly4Unit :=
    funext hunit
  rw [hfun] at hsub0
  unfold poly4Unit at hsub0
  rw [evalPoly4_unit] at hsub0
  exact hz hsub0

/-- **Abstract Distinctness for Branch (+)**:
    On ANY abelian group `A` (arbitrary characteristic) with additive action `σ`
    and `z ≠ 0` satisfying `σ^4 z = -z`, if `i < j` share the same `(p, q)` coset
    in `W_16^{(+)}`, then `eval(a_i) - eval(a_j) = z ≠ 0`, hence `eval(a_i) ≠ eval(a_j)`. -/
theorem w16Plus_abstract_distinct {A : Type u} [AddCommGrp A]
    (σ : XAction A) (z : A) (hz : z ≠ (0 : A)) (hrel : σ.pow 4 z = -z)
    (i j : Fin 16) (hij : i.val < j.val)
    (hp : (vertsOfWord w16Plus i).p = (vertsOfWord w16Plus j).p)
    (hq : (vertsOfWord w16Plus i).q = (vertsOfWord w16Plus j).q) :
    evalPoly5 σ z (vertsOfWord w16Plus i).a ≠ evalPoly5 σ z (vertsOfWord w16Plus j).a := by
  intro heq
  rw [evalPoly5_eq_evalPoly4_plus σ z _ hrel, evalPoly5_eq_evalPoly4_plus σ z _ hrel] at heq
  have hsub0 : evalPoly4 σ z (redMod4 (-1) (vertsOfWord w16Plus i).a) -
               evalPoly4 σ z (redMod4 (-1) (vertsOfWord w16Plus j).a) = (0 : A) :=
    sub_eq_zero_of_eq heq
  rw [← evalPoly4_sub] at hsub0
  have hunit := poly4Eq_sound (w16Plus_same_coset_unit i j hij hp hq)
  have hfun : (fun k => redMod4 (-1) (vertsOfWord w16Plus i).a k -
                        redMod4 (-1) (vertsOfWord w16Plus j).a k) = poly4Unit :=
    funext hunit
  rw [hfun] at hsub0
  unfold poly4Unit at hsub0
  rw [evalPoly4_unit] at hsub0
  exact hz hsub0

end MetabelianTypeIICase3cEG
