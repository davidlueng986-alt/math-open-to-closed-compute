/-
  MetabelianTypeIIIBezoutEG.lean
  ==============================================================================
  Pure Lean 4 Core (`Init` only — zero external imports, zero `sorry`,
  zero custom `axiom`, zero floating-point arithmetic).
  Audited & staged for Wave 20 Lean 4.36.0 `-DwarningAsError=true` batch CI.

  Erdős Problem #64 (Erdős–Gyárfás Conjecture) — Wave 9 Theorem 3A:
  1. C_5-Module Bézout Killer Lemma:
     On any abelian group A equipped with an additive automorphism σ (action of
     x ∈ Q ≅ C_5 with σ^5 = id), if c ∈ A satisfies
       (x + x^2)·c = 0   and   (1 - x - x^4)·c = 0,
     then c = 0.
     Proved both directly on an abstract C_5-module (2-step algebraic closure:
     σ(c) = -c ⟹ σ^4(c) = c ⟹ c = 0) and as an explicit polynomial Bézout
     identity in Z[x]/(x^5 - 1):
       (1 - x + x^3 - x^4)·(x + x^2) + (-x^4)·(1 - x - x^4) = 1.
  2. Degenerate Cases of W_16^{III} in Metabelian Cayley Graphs:
     Let G be a metabelian group with normal abelian subgroup A ◁ G, and let
     S ⊆ G \ {1} be a symmetric subset. For distinct s, t ∈ S with s·t ≠ 1:
       * [s, t] = 1 (commuting):            explicit simple C_4
       * s ∈ A (normal abelian generator):  explicit simple C_4 ∨ C_8
       * s·t⁻¹ ∈ A (same coset sA = tA,
         with s² ≠ 1, t² ≠ 1):              explicit simple C_4 ∨ C_8.
-/

namespace MetabelianTypeIIIBezoutEG

/-! ## 1. C_5-Module Bézout Killer Lemma (`(x + x^2)c = 0 ∧ (1 - x - x^4)c = 0 ⟹ c = 0`) -/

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

section C5Bezout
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
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun x => (-a) + x) h
  rw [← add_assoc', ← add_assoc', neg_add', zero_add', zero_add'] at h1
  exact h1

theorem neg_neg' (a : A) : -(-a) = a := by
  have h : (-a) + (-(-a)) = (-a) + a := by rw [add_neg', neg_add']
  exact add_left_cancel' h

theorem eq_neg_of_add_eq_zero {a b : A} (h : a + b = (0 : A)) : b = -a := by
  have h1 : a + b = a + (-a) := by rw [h, add_neg']
  exact add_left_cancel' h1

/-- Additive `C_5`-action `σ : A → A` satisfying `σ(a + b) = σ(a) + σ(b)` and `σ^5 = id`. -/
structure C5Action (A : Type u) [AddCommGrp A] where
  act : A → A
  map_add : ∀ a b : A, act (a + b) = act a + act b
  act_five : ∀ a : A, act (act (act (act (act a)))) = a

theorem C5Action.map_zero (σ : C5Action A) : σ.act (0 : A) = (0 : A) := by
  have h : σ.act (0 : A) + (0 : A) = σ.act (0 : A) + σ.act (0 : A) := by
    rw [add_zero', ← σ.map_add, zero_add']
  exact (add_left_cancel' h).symm

theorem C5Action.map_neg (σ : C5Action A) (a : A) : σ.act (-a) = -(σ.act a) := by
  have h : σ.act a + σ.act (-a) = (0 : A) := by
    rw [← σ.map_add, add_neg', σ.map_zero]
  exact eq_neg_of_add_eq_zero h

/-- **Bézout Killer Lemma (Abstract `C_5`-Module Form)**:
    If `(x + x^2) · c = 0` and `(1 - x - x^4) · c = 0` with `x^5 = 1`, then `c = 0`. -/
theorem c5_bezout_killer (σ : C5Action A) (c : A)
    (h1 : σ.act c + σ.act (σ.act c) = (0 : A))
    (h2 : (c - σ.act c) - σ.act (σ.act (σ.act (σ.act c))) = (0 : A)) :
    c = (0 : A) := by
  -- Step 1: Apply σ^4 to (σ c + σ^2 c = 0) using σ^5 = id to get c + σ c = 0, hence σ c = -c
  have h_apply4 : σ.act (σ.act (σ.act (σ.act (σ.act c + σ.act (σ.act c))))) = (0 : A) := by
    rw [h1, σ.map_zero, σ.map_zero, σ.map_zero, σ.map_zero]
  rw [σ.map_add, σ.map_add, σ.map_add, σ.map_add, σ.act_five] at h_apply4
  have hsc : σ.act c = -c := eq_neg_of_add_eq_zero h_apply4
  -- Step 2: Iterate σ c = -c three times to obtain σ^4 c = c
  have hs2 : σ.act (σ.act c) = c := by
    rw [hsc, σ.map_neg, hsc, neg_neg']
  have hs4 : σ.act (σ.act (σ.act (σ.act c))) = c := by
    rw [hs2, hs2]
  -- Step 3: Substitute σ^4 c = c then σ c = -c into (c - σ c) - σ^4 c = 0
  rw [hs4, hsc] at h2
  change (c + -(-c)) + (-c) = (0 : A) at h2
  rw [neg_neg', add_assoc', add_neg', add_zero'] at h2
  exact h2

end C5Bezout

/-! ### Explicit Polynomial Bézout Identity in `Z[x] / (x^5 - 1)` -/

/-- Multiplication in `Z[x] / (x^5 - 1)` represented by coefficient functions `Fin 5 → Int`. -/
def polyMul5 (f g : Fin 5 → Int) (k : Fin 5) : Int :=
  f ⟨0, by decide⟩ * g ⟨(k.val + 5 - 0) % 5, Nat.mod_lt _ (by decide)⟩ +
  f ⟨1, by decide⟩ * g ⟨(k.val + 5 - 1) % 5, Nat.mod_lt _ (by decide)⟩ +
  f ⟨2, by decide⟩ * g ⟨(k.val + 5 - 2) % 5, Nat.mod_lt _ (by decide)⟩ +
  f ⟨3, by decide⟩ * g ⟨(k.val + 5 - 3) % 5, Nat.mod_lt _ (by decide)⟩ +
  f ⟨4, by decide⟩ * g ⟨(k.val + 5 - 4) % 5, Nat.mod_lt _ (by decide)⟩

def polyP : Fin 5 → Int := fun i => match i.val with | 1 => 1 | 2 => 1 | _ => 0
def polyQ : Fin 5 → Int := fun i => match i.val with | 0 => 1 | 1 => -1 | 4 => -1 | _ => 0
def polyU : Fin 5 → Int := fun i => match i.val with | 0 => 1 | 1 => -1 | 3 => 1 | 4 => -1 | _ => 0
def polyV : Fin 5 → Int := fun i => match i.val with | 4 => -1 | _ => 0
def polyOne : Fin 5 → Int := fun i => match i.val with | 0 => 1 | _ => 0

/-- Exact Bézout polynomial identity in `Z[x] / (x^5 - 1)`:
    `(1 - x + x^3 - x^4)(x + x^2) + (-x^4)(1 - x - x^4) = 1`. -/
theorem c5_poly_bezout_identity :
    ∀ k : Fin 5, polyMul5 polyU polyP k + polyMul5 polyV polyQ k = polyOne k := by
  decide

/-! ## 2. Metabelian Group & Degenerate `W_16^{III}` Closure (`C_4 ∨ C_8`) -/

class MetabelianGrp (G : Type u) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_inv : ∀ a : G, mul a (inv a) = one
  inv_mul : ∀ a : G, mul (inv a) a = one
  -- Normal abelian subgroup A ◁ G
  inA : G → Prop
  A_one : inA one
  A_mul : ∀ {a b : G}, inA a → inA b → inA (mul a b)
  A_inv : ∀ {a : G}, inA a → inA (inv a)
  A_conj : ∀ (g : G) {a : G}, inA a → inA (mul (mul g a) (inv g))
  A_comm : ∀ {a b : G}, inA a → inA b → mul a b = mul b a

section MetabelianCayley
variable {G : Type u} [MetabelianGrp G]

local notation "e" => (MetabelianGrp.one : G)
local infixl:70 " ⋆ " => MetabelianGrp.mul
local prefix:100 "ι " => MetabelianGrp.inv

theorem mul_assoc' (a b c : G) : (a ⋆ b) ⋆ c = a ⋆ (b ⋆ c) := MetabelianGrp.mul_assoc a b c
theorem one_mul' (a : G) : e ⋆ a = a := MetabelianGrp.one_mul a
theorem mul_one' (a : G) : a ⋆ e = a := MetabelianGrp.mul_one a
theorem mul_inv' (a : G) : a ⋆ (ι a) = e := MetabelianGrp.mul_inv a
theorem inv_mul' (a : G) : (ι a) ⋆ a = e := MetabelianGrp.inv_mul a

theorem mul_left_cancel' {a b c : G} (h : a ⋆ b = a ⋆ c) : b = c := by
  have h1 := congrArg (fun x => (ι a) ⋆ x) h
  rw [← mul_assoc', ← mul_assoc', inv_mul', one_mul', one_mul'] at h1
  exact h1

theorem mul_right_cancel' {a b c : G} (h : a ⋆ c = b ⋆ c) : a = b := by
  have h1 := congrArg (fun x => x ⋆ (ι c)) h
  rw [mul_assoc', mul_assoc', mul_inv', mul_one', mul_one'] at h1
  exact h1

theorem inv_inv' (a : G) : ι (ι a) = a := by
  have h : (ι a) ⋆ (ι (ι a)) = (ι a) ⋆ a := by rw [mul_inv', inv_mul']
  exact mul_left_cancel' h

theorem mul_inv_cancel_right' (a b : G) : (a ⋆ b) ⋆ (ι b) = a := by
  rw [mul_assoc', mul_inv', mul_one']

theorem inv_mul_cancel_right' (a b : G) : (a ⋆ (ι b)) ⋆ b = a := by
  rw [mul_assoc', inv_mul', mul_one']

theorem inv_mul_rev' (a b : G) : ι (a ⋆ b) = (ι b) ⋆ (ι a) := by
  have h : (a ⋆ b) ⋆ (ι (a ⋆ b)) = (a ⋆ b) ⋆ ((ι b) ⋆ (ι a)) := by
    rw [mul_inv', ← mul_assoc', mul_inv_cancel_right', mul_inv']
  exact mul_left_cancel' h

theorem A_conj_inv (g : G) {a : G} (ha : MetabelianGrp.inA a) :
    MetabelianGrp.inA (((ι g) ⋆ a) ⋆ g) := by
  have h := MetabelianGrp.A_conj (ι g) ha
  rw [inv_inv'] at h
  exact h

/-- Symmetric generating subset `S ⊆ G \ {1}`. -/
structure SymGenSet (G : Type u) [MetabelianGrp G] where
  mem : G → Prop
  no_one : ¬ mem (@MetabelianGrp.one G _)
  symm : ∀ s, mem s → mem (ι s)

/-- Adjacency in `Cay(G, S)`. -/
def CayAdj (S : SymGenSet G) (x y : G) : Prop :=
  ∃ s : G, S.mem s ∧ x ⋆ s = y

/-- Next cyclic index in `Fin k` (pure `Init`). -/
def nextIdx {k : Nat} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Simple cycle of length `k` in `Cay(G, S)`. -/
structure SimpleCycle (S : SymGenSet G) (k : Nat) (hk : 0 < k) where
  verts : Fin k → G
  inj : ∀ i j : Fin k, verts i = verts j → i = j
  adj : ∀ i : Fin k, CayAdj S (verts i) (verts (nextIdx hk i))

/-- Target predicate: `Cay(G, S)` contains a simple `C_4` or `C_8`. -/
def HasC4OrC8 (S : SymGenSet G) : Prop :=
  Nonempty (SimpleCycle S 4 (by decide)) ∨ Nonempty (SimpleCycle S 8 (by decide))

/-! ### Degenerate Case 1: `[s, t] = 1` (Commuting Generators ⟹ Explicit `C_4`) -/

def cycle4_commuting (S : SymGenSet G) (s t : G)
    (hs : S.mem s) (ht : S.mem t)
    (hst_ne : s ≠ t) (hst_ne1 : s ⋆ t ≠ e) (hcomm : s ⋆ t = t ⋆ s) :
    SimpleCycle S 4 (by decide) where
  verts := fun i =>
    match i.val with
    | 0 => e
    | 1 => s
    | 2 => s ⋆ t
    | _ => t
  inj := by
    have hs1 : s ≠ e := fun h => S.no_one (h ▸ hs)
    have ht1 : t ≠ e := fun h => S.no_one (h ▸ ht)
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (hs1 hij.symm)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (hs1 hij)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (hst_ne1 hij.symm)
    | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (hst_ne1 hij)
    | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (ht1 hij.symm)
    | ⟨3, _⟩, ⟨0, _⟩ => exact False.elim (ht1 hij)
    | ⟨1, _⟩, ⟨2, _⟩ =>
      have h : s ⋆ e = s ⋆ t := by rw [mul_one']; exact hij
      exact False.elim (ht1 (mul_left_cancel' h).symm)
    | ⟨2, _⟩, ⟨1, _⟩ =>
      have h : s ⋆ t = s ⋆ e := by rw [mul_one']; exact hij
      exact False.elim (ht1 (mul_left_cancel' h))
    | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (hst_ne hij)
    | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (hst_ne hij.symm)
    | ⟨2, _⟩, ⟨3, _⟩ =>
      have h : s ⋆ t = e ⋆ t := by rw [one_mul']; exact hij
      exact False.elim (hs1 (mul_right_cancel' h))
    | ⟨3, _⟩, ⟨2, _⟩ =>
      have h : e ⋆ t = s ⋆ t := by rw [one_mul']; exact hij
      exact False.elim (hs1 (mul_right_cancel' h).symm)
  adj := by
    intro i
    match i with
    | ⟨0, _⟩ => exact ⟨s, hs, one_mul' s⟩
    | ⟨1, _⟩ => exact ⟨t, ht, rfl⟩
    | ⟨2, _⟩ =>
      refine ⟨ι s, S.symm s hs, ?_⟩
      change (s ⋆ t) ⋆ (ι s) = t
      rw [hcomm, mul_inv_cancel_right']
    | ⟨3, _⟩ =>
      refine ⟨ι t, S.symm t ht, ?_⟩
      dsimp only [nextIdx]
      exact mul_inv' t

/-- Helper `C_4` when `s ⋆ (t ⋆ s ⋆ ι t) = e` (i.e. `s ⋆ t ⋆ s = t`). -/
def cycle4_of_sts_eq_t (S : SymGenSet G) (s t : G)
    (hs : S.mem s) (ht : S.mem t)
    (hst_ne : s ≠ t) (hst_ne1 : s ⋆ t ≠ e) (hsts : (s ⋆ t) ⋆ s = t) :
    SimpleCycle S 4 (by decide) where
  verts := fun i =>
    match i.val with
    | 0 => e
    | 1 => s
    | 2 => s ⋆ t
    | _ => t
  inj := by
    have hs1 : s ≠ e := fun h => S.no_one (h ▸ hs)
    have ht1 : t ≠ e := fun h => S.no_one (h ▸ ht)
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
    | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (hs1 hij.symm)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (hs1 hij)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (hst_ne1 hij.symm)
    | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (hst_ne1 hij)
    | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (ht1 hij.symm)
    | ⟨3, _⟩, ⟨0, _⟩ => exact False.elim (ht1 hij)
    | ⟨1, _⟩, ⟨2, _⟩ =>
      have h : s ⋆ e = s ⋆ t := by rw [mul_one']; exact hij
      exact False.elim (ht1 (mul_left_cancel' h).symm)
    | ⟨2, _⟩, ⟨1, _⟩ =>
      have h : s ⋆ t = s ⋆ e := by rw [mul_one']; exact hij
      exact False.elim (ht1 (mul_left_cancel' h))
    | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (hst_ne hij)
    | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (hst_ne hij.symm)
    | ⟨2, _⟩, ⟨3, _⟩ =>
      have h : s ⋆ t = e ⋆ t := by rw [one_mul']; exact hij
      exact False.elim (hs1 (mul_right_cancel' h))
    | ⟨3, _⟩, ⟨2, _⟩ =>
      have h : e ⋆ t = s ⋆ t := by rw [one_mul']; exact hij
      exact False.elim (hs1 (mul_right_cancel' h).symm)
  adj := by
    intro i
    match i with
    | ⟨0, _⟩ => exact ⟨s, hs, one_mul' s⟩
    | ⟨1, _⟩ => exact ⟨t, ht, rfl⟩
    | ⟨2, _⟩ => exact ⟨s, hs, hsts⟩
    | ⟨3, _⟩ =>
      refine ⟨ι t, S.symm t ht, ?_⟩
      dsimp only [nextIdx]
      exact mul_inv' t

/-! ### Degenerate Case 2: `s ∈ A` (Normal Abelian Generator ⟹ Explicit `C_4 ∨ C_8`) -/

/-- Helper: if `x ∈ A` and `y ∈ A` and `t ∉ A`, then `x ≠ y ⋆ t`. -/
theorem coset_disjoint {x y t : G}
    (hx : MetabelianGrp.inA x) (hy : MetabelianGrp.inA y) (ht : ¬ MetabelianGrp.inA t) :
    x ≠ y ⋆ t := by
  intro heq
  apply ht
  have h1 : (ι y) ⋆ x = t := by
    have := congrArg (fun z => (ι y) ⋆ z) heq
    rw [← mul_assoc', inv_mul', one_mul'] at this
    exact this
  rw [← h1]
  exact MetabelianGrp.A_mul (MetabelianGrp.A_inv hy) hx

/-- Degenerate Case 2: If `s ∈ A`, `s, t ∈ S`, `s ≠ t`, `s ⋆ t ≠ e`, then `Cay(G, S)` has `C_4 ∨ C_8`. -/
theorem degenerate_in_A (S : SymGenSet G) (s t : G)
    (hs : S.mem s) (ht : S.mem t) (hsA : MetabelianGrp.inA s)
    (hst_ne : s ≠ t) (hst_ne1 : s ⋆ t ≠ e) :
    HasC4OrC8 S := by
  have hs1 : s ≠ e := fun h => S.no_one (h ▸ hs)
  cases Classical.em (s ⋆ t = t ⋆ s) with
  | inl hcomm =>
    exact Or.inl ⟨cycle4_commuting S s t hs ht hst_ne hst_ne1 hcomm⟩
  | inr hnc =>
    have htA : ¬ MetabelianGrp.inA t := fun htA' => hnc (MetabelianGrp.A_comm hsA htA')
    let u : G := (t ⋆ s) ⋆ (ι t)
    have huA : MetabelianGrp.inA u := MetabelianGrp.A_conj t hsA
    have hu1 : u ≠ e := by
      intro hu0
      apply hs1
      have h1 : t ⋆ s = t := by
        have := congrArg (fun x => x ⋆ t) hu0
        rw [inv_mul_cancel_right', one_mul'] at this
        exact this
      have h2 : t ⋆ s = t ⋆ e := by rw [mul_one']; exact h1
      exact mul_left_cancel' h2
    have hsu_ne : s ≠ u := by
      intro hEq
      apply hnc
      have := congrArg (fun x => x ⋆ t) hEq
      rw [inv_mul_cancel_right'] at this
      exact this
    cases Classical.em (s ⋆ u = e) with
    | inl hsu1 =>
      have hsts : (s ⋆ t) ⋆ s = t := by
        have h1 := congrArg (fun x => x ⋆ t) hsu1
        rw [one_mul', mul_assoc', inv_mul_cancel_right', ← mul_assoc'] at h1
        exact h1
      exact Or.inl ⟨cycle4_of_sts_eq_t S s t hs ht hst_ne hst_ne1 hsts⟩
    | inr hsu_ne1 =>
      -- Explicit C_8: [e, s, s⋆t, (s⋆u)⋆t, s⋆u, u, u⋆t, t]
      -- with steps s, t, s, ι t, ι s, t, ι s, ι t
      have h_pair4 : ∀ {x : G},
          (x = e ∨ x = s ∨ x = s ⋆ u ∨ x = u) →
          MetabelianGrp.inA x := by
        intro x hx
        cases hx with
        | inl h => rw [h]; exact MetabelianGrp.A_one
        | inr hx =>
          cases hx with
          | inl h => rw [h]; exact hsA
          | inr hx =>
            cases hx with
            | inl h => rw [h]; exact MetabelianGrp.A_mul hsA huA
            | inr h => rw [h]; exact huA
      have h_ut : u ⋆ t = t ⋆ s := inv_mul_cancel_right' (t ⋆ s) t
      have h_sut : (s ⋆ u) ⋆ t = (s ⋆ t) ⋆ s := by
        rw [mul_assoc', h_ut, ← mul_assoc']
      have h_distinct4 :
          e ≠ s ∧ e ≠ s ⋆ u ∧ e ≠ u ∧ s ≠ s ⋆ u ∧ s ≠ u ∧ s ⋆ u ≠ u := by
        refine ⟨hs1.symm, Ne.symm hsu_ne1, hu1.symm, ?_, hsu_ne, ?_⟩
        · intro h
          have h1 : s ⋆ e = s ⋆ u := by rw [mul_one']; exact h
          exact hu1 (mul_left_cancel' h1).symm
        · intro h
          have h1 : s ⋆ u = e ⋆ u := by rw [one_mul']; exact h
          exact hs1 (mul_right_cancel' h1)
      refine Or.inr ⟨{
        verts := fun i =>
          match i.val with
          | 0 => e
          | 1 => s
          | 2 => s ⋆ t
          | 3 => (s ⋆ u) ⋆ t
          | 4 => s ⋆ u
          | 5 => u
          | 6 => u ⋆ t
          | _ => t
        inj := by
          -- Map each vertex to (inA_part, is_in_tA_coset)
          have h1A := h_pair4 (Or.inl rfl)
          have hsA' := h_pair4 (Or.inr (Or.inl rfl))
          have hsuA' := h_pair4 (Or.inr (Or.inr (Or.inl rfl)))
          have huA' := h_pair4 (Or.inr (Or.inr (Or.inr rfl)))
          have ht_eq : t = e ⋆ t := (one_mul' t).symm
          intro i j hij
          match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
          | ⟨4, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨6, _⟩ | ⟨7, _⟩, ⟨7, _⟩ => rfl
          -- Same coset A: {0, 1, 4, 5}
          | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (h_distinct4.1 hij)
          | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (h_distinct4.1 hij.symm)
          | ⟨0, _⟩, ⟨4, _⟩ => exact False.elim (h_distinct4.2.1 hij)
          | ⟨4, _⟩, ⟨0, _⟩ => exact False.elim (h_distinct4.2.1 hij.symm)
          | ⟨0, _⟩, ⟨5, _⟩ => exact False.elim (h_distinct4.2.2.1 hij)
          | ⟨5, _⟩, ⟨0, _⟩ => exact False.elim (h_distinct4.2.2.1 hij.symm)
          | ⟨1, _⟩, ⟨4, _⟩ => exact False.elim (h_distinct4.2.2.2.1 hij)
          | ⟨4, _⟩, ⟨1, _⟩ => exact False.elim (h_distinct4.2.2.2.1 hij.symm)
          | ⟨1, _⟩, ⟨5, _⟩ => exact False.elim (h_distinct4.2.2.2.2.1 hij)
          | ⟨5, _⟩, ⟨1, _⟩ => exact False.elim (h_distinct4.2.2.2.2.1 hij.symm)
          | ⟨4, _⟩, ⟨5, _⟩ => exact False.elim (h_distinct4.2.2.2.2.2 hij)
          | ⟨5, _⟩, ⟨4, _⟩ => exact False.elim (h_distinct4.2.2.2.2.2 hij.symm)
          -- Same coset A⋆t: {2=s⋆t, 3=(s⋆u)⋆t, 6=u⋆t, 7=e⋆t}
          | ⟨2, _⟩, ⟨3, _⟩ => exact False.elim (h_distinct4.2.2.2.1 (mul_right_cancel' hij))
          | ⟨3, _⟩, ⟨2, _⟩ => exact False.elim (h_distinct4.2.2.2.1 (mul_right_cancel' hij.symm))
          | ⟨2, _⟩, ⟨6, _⟩ => exact False.elim (h_distinct4.2.2.2.2.1 (mul_right_cancel' hij))
          | ⟨6, _⟩, ⟨2, _⟩ => exact False.elim (h_distinct4.2.2.2.2.1 (mul_right_cancel' hij.symm))
          | ⟨2, _⟩, ⟨7, _⟩ => exact False.elim (h_distinct4.1 (mul_right_cancel' (hij.trans ht_eq)).symm)
          | ⟨7, _⟩, ⟨2, _⟩ => exact False.elim (h_distinct4.1 (mul_right_cancel' (ht_eq.symm.trans hij)))
          | ⟨3, _⟩, ⟨6, _⟩ => exact False.elim (h_distinct4.2.2.2.2.2 (mul_right_cancel' hij))
          | ⟨6, _⟩, ⟨3, _⟩ => exact False.elim (h_distinct4.2.2.2.2.2 (mul_right_cancel' hij.symm))
          | ⟨3, _⟩, ⟨7, _⟩ => exact False.elim (h_distinct4.2.1 (mul_right_cancel' (hij.trans ht_eq)).symm)
          | ⟨7, _⟩, ⟨3, _⟩ => exact False.elim (h_distinct4.2.1 (mul_right_cancel' (ht_eq.symm.trans hij)))
          | ⟨6, _⟩, ⟨7, _⟩ => exact False.elim (h_distinct4.2.2.1 (mul_right_cancel' (hij.trans ht_eq)).symm)
          | ⟨7, _⟩, ⟨6, _⟩ => exact False.elim (h_distinct4.2.2.1 (mul_right_cancel' (ht_eq.symm.trans hij)))
          -- Cross coset A vs A⋆t: impossible since t ∉ A
          | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (coset_disjoint h1A hsA' htA hij)
          | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (coset_disjoint h1A hsA' htA hij.symm)
          | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (coset_disjoint h1A hsuA' htA hij)
          | ⟨3, _⟩, ⟨0, _⟩ => exact False.elim (coset_disjoint h1A hsuA' htA hij.symm)
          | ⟨0, _⟩, ⟨6, _⟩ => exact False.elim (coset_disjoint h1A huA' htA hij)
          | ⟨6, _⟩, ⟨0, _⟩ => exact False.elim (coset_disjoint h1A huA' htA hij.symm)
          | ⟨0, _⟩, ⟨7, _⟩ => exact False.elim (coset_disjoint h1A h1A htA (hij.trans ht_eq))
          | ⟨7, _⟩, ⟨0, _⟩ => exact False.elim (coset_disjoint h1A h1A htA (hij.symm.trans ht_eq))
          | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (coset_disjoint hsA' hsA' htA hij)
          | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (coset_disjoint hsA' hsA' htA hij.symm)
          | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (coset_disjoint hsA' hsuA' htA hij)
          | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (coset_disjoint hsA' hsuA' htA hij.symm)
          | ⟨1, _⟩, ⟨6, _⟩ => exact False.elim (coset_disjoint hsA' huA' htA hij)
          | ⟨6, _⟩, ⟨1, _⟩ => exact False.elim (coset_disjoint hsA' huA' htA hij.symm)
          | ⟨1, _⟩, ⟨7, _⟩ => exact False.elim (coset_disjoint hsA' h1A htA (hij.trans ht_eq))
          | ⟨7, _⟩, ⟨1, _⟩ => exact False.elim (coset_disjoint hsA' h1A htA (hij.symm.trans ht_eq))
          | ⟨4, _⟩, ⟨2, _⟩ => exact False.elim (coset_disjoint hsuA' hsA' htA hij)
          | ⟨2, _⟩, ⟨4, _⟩ => exact False.elim (coset_disjoint hsuA' hsA' htA hij.symm)
          | ⟨4, _⟩, ⟨3, _⟩ => exact False.elim (coset_disjoint hsuA' hsuA' htA hij)
          | ⟨3, _⟩, ⟨4, _⟩ => exact False.elim (coset_disjoint hsuA' hsuA' htA hij.symm)
          | ⟨4, _⟩, ⟨6, _⟩ => exact False.elim (coset_disjoint hsuA' huA' htA hij)
          | ⟨6, _⟩, ⟨4, _⟩ => exact False.elim (coset_disjoint hsuA' huA' htA hij.symm)
          | ⟨4, _⟩, ⟨7, _⟩ => exact False.elim (coset_disjoint hsuA' h1A htA (hij.trans ht_eq))
          | ⟨7, _⟩, ⟨4, _⟩ => exact False.elim (coset_disjoint hsuA' h1A htA (hij.symm.trans ht_eq))
          | ⟨5, _⟩, ⟨2, _⟩ => exact False.elim (coset_disjoint huA' hsA' htA hij)
          | ⟨2, _⟩, ⟨5, _⟩ => exact False.elim (coset_disjoint huA' hsA' htA hij.symm)
          | ⟨5, _⟩, ⟨3, _⟩ => exact False.elim (coset_disjoint huA' hsuA' htA hij)
          | ⟨3, _⟩, ⟨5, _⟩ => exact False.elim (coset_disjoint huA' hsuA' htA hij.symm)
          | ⟨5, _⟩, ⟨6, _⟩ => exact False.elim (coset_disjoint huA' huA' htA hij)
          | ⟨6, _⟩, ⟨5, _⟩ => exact False.elim (coset_disjoint huA' huA' htA hij.symm)
          | ⟨5, _⟩, ⟨7, _⟩ => exact False.elim (coset_disjoint huA' h1A htA (hij.trans ht_eq))
          | ⟨7, _⟩, ⟨5, _⟩ => exact False.elim (coset_disjoint huA' h1A htA (hij.symm.trans ht_eq))
        adj := by
          intro i
          match i with
          | ⟨0, _⟩ => exact ⟨s, hs, one_mul' s⟩
          | ⟨1, _⟩ => exact ⟨t, ht, rfl⟩
          | ⟨2, _⟩ => exact ⟨s, hs, h_sut.symm⟩
          | ⟨3, _⟩ => exact ⟨ι t, S.symm t ht, mul_inv_cancel_right' (s ⋆ u) t⟩
          | ⟨4, _⟩ =>
            refine ⟨ι s, S.symm s hs, ?_⟩
            change (s ⋆ u) ⋆ (ι s) = u
            rw [MetabelianGrp.A_comm hsA huA, mul_inv_cancel_right']
          | ⟨5, _⟩ => exact ⟨t, ht, rfl⟩
          | ⟨6, _⟩ =>
            refine ⟨ι s, S.symm s hs, ?_⟩
            change (u ⋆ t) ⋆ (ι s) = t
            rw [h_ut, mul_inv_cancel_right']
          | ⟨7, _⟩ =>
            refine ⟨ι t, S.symm t ht, ?_⟩
            dsimp only [nextIdx]
            exact mul_inv' t
      }⟩

/-! ### Degenerate Case 3: `s A = t A` (Same Coset, `s² ≠ 1, t² ≠ 1` ⟹ Explicit `C_4 ∨ C_8`) -/

/-- Helper `C_4` when `s² = t²` and `s² ≠ e`, `s ≠ t`. -/
def cycle4_of_sq_eq (S : SymGenSet G) (s t : G)
    (hs : S.mem s) (ht : S.mem t)
    (hst_ne : s ≠ t) (hs2 : s ⋆ s ≠ e) (hsq : s ⋆ s = t ⋆ t) :
    SimpleCycle S 4 (by decide) where
  verts := fun i =>
    match i.val with
    | 0 => e
    | 1 => s
    | 2 => s ⋆ s
    | _ => t
  inj := by
    have hs1 : s ≠ e := fun h => S.no_one (h ▸ hs)
    have ht1 : t ≠ e := fun h => S.no_one (h ▸ ht)
    intro i j hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (hs1 hij.symm)
    | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (hs1 hij)
    | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (hs2 hij.symm)
    | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (hs2 hij)
    | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (ht1 hij.symm)
    | ⟨3, _⟩, ⟨0, _⟩ => exact False.elim (ht1 hij)
    | ⟨1, _⟩, ⟨2, _⟩ =>
      have h : s ⋆ e = s ⋆ s := by rw [mul_one']; exact hij
      exact False.elim (hs1 (mul_left_cancel' h).symm)
    | ⟨2, _⟩, ⟨1, _⟩ =>
      have h : s ⋆ s = s ⋆ e := by rw [mul_one']; exact hij
      exact False.elim (hs1 (mul_left_cancel' h))
    | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (hst_ne hij)
    | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (hst_ne hij.symm)
    | ⟨2, _⟩, ⟨3, _⟩ =>
      have h : t ⋆ t = e ⋆ t := by rw [← hsq, one_mul']; exact hij
      exact False.elim (ht1 (mul_right_cancel' h))
    | ⟨3, _⟩, ⟨2, _⟩ =>
      have h : e ⋆ t = t ⋆ t := by rw [← hsq, one_mul']; exact hij
      exact False.elim (ht1 (mul_right_cancel' h).symm)
  adj := by
    intro i
    match i with
    | ⟨0, _⟩ => exact ⟨s, hs, one_mul' s⟩
    | ⟨1, _⟩ => exact ⟨s, hs, rfl⟩
    | ⟨2, _⟩ =>
      refine ⟨ι t, S.symm t ht, ?_⟩
      change (s ⋆ s) ⋆ (ι t) = t
      rw [hsq, mul_inv_cancel_right']
    | ⟨3, _⟩ =>
      refine ⟨ι t, S.symm t ht, ?_⟩
      dsimp only [nextIdx]
      exact mul_inv' t

/-- Degenerate Case 3: If `s A = t A` (i.e. `s ⋆ ι t ∈ A`), with `s, t ∈ S`,
    `s ≠ t`, `s ⋆ t ≠ e`, `s² ≠ e`, `t² ≠ e`, then `Cay(G, S)` contains `C_4 ∨ C_8`. -/
theorem degenerate_same_coset (S : SymGenSet G) (s t : G)
    (hs : S.mem s) (ht : S.mem t)
    (hcoset : MetabelianGrp.inA (s ⋆ (ι t)))
    (hst_ne : s ≠ t) (hst_ne1 : s ⋆ t ≠ e)
    (hs2 : s ⋆ s ≠ e) (ht2 : t ⋆ t ≠ e) :
    HasC4OrC8 S := by
  cases Classical.em (MetabelianGrp.inA s) with
  | inl hsA => exact degenerate_in_A S s t hs ht hsA hst_ne hst_ne1
  | inr hs_notA =>
  cases Classical.em (s ⋆ t = t ⋆ s) with
  | inl hcomm => exact Or.inl ⟨cycle4_commuting S s t hs ht hst_ne hst_ne1 hcomm⟩
  | inr hnc =>
  cases Classical.em (s ⋆ s = t ⋆ t) with
  | inl hsq => exact Or.inl ⟨cycle4_of_sq_eq S s t hs ht hst_ne hs2 hsq⟩
  | inr hsq_ne =>
    let a : G := s ⋆ (ι t)
    let b : G := (ι s) ⋆ t
    have haA : MetabelianGrp.inA a := hcoset
    -- b = ι s ⋆ (ι a) ⋆ s ∈ A since A is normal and a = s ⋆ ι t ∈ A
    have hbA : MetabelianGrp.inA b := by
      have hconj : ((ι s) ⋆ (ι a)) ⋆ s = b := by
        show ((ι s) ⋆ (ι (s ⋆ (ι t)))) ⋆ s = (ι s) ⋆ t
        rw [inv_mul_rev', inv_inv', mul_assoc' (ι s) (t ⋆ ι s) s,
            mul_assoc' t (ι s) s, inv_mul', mul_one']
      rw [← hconj]
      exact A_conj_inv s (MetabelianGrp.A_inv haA)
    have habA : MetabelianGrp.inA (a ⋆ b) := MetabelianGrp.A_mul haA hbA
    have ha1 : a ≠ e := by
      intro h
      apply hst_ne
      have h1 := congrArg (fun x => x ⋆ t) h
      rw [inv_mul_cancel_right', one_mul'] at h1
      exact h1
    have hb1 : b ≠ e := by
      intro h
      apply hst_ne
      have h1 := congrArg (fun x => s ⋆ x) h
      rw [← mul_assoc', mul_inv', one_mul', mul_one'] at h1
      exact h1.symm
    have hab_ne : a ≠ b := by
      intro h
      apply hsq_ne
      -- s ⋆ ι t = ι s ⋆ t  ⟹  s ⋆ s = t ⋆ t (multiply left by s, right by t)
      have h1 : s ⋆ (s ⋆ (ι t)) ⋆ t = s ⋆ ((ι s) ⋆ t) ⋆ t :=
        congrArg (fun x => (s ⋆ x) ⋆ t) h
      rw [mul_assoc' s (s ⋆ (ι t)) t, inv_mul_cancel_right',
          ← mul_assoc' s (ι s) t, mul_inv', one_mul'] at h1
      exact h1
    have hab1 : a ⋆ b ≠ e := by
      intro h
      apply hnc
      -- (s ⋆ ι t) ⋆ (ι s ⋆ t) = e  ⟹  s ⋆ ι t = ι t ⋆ s  ⟹  t ⋆ s = s ⋆ t
      have h1 : (s ⋆ (ι t)) ⋆ (ι s) = ι t := by
        have := congrArg (fun x => x ⋆ (ι t)) h
        rw [mul_assoc', mul_inv_cancel_right', one_mul'] at this
        exact this
      have h2 : s ⋆ (ι t) = (ι t) ⋆ s := by
        have := congrArg (fun x => x ⋆ s) h1
        rw [inv_mul_cancel_right'] at this
        exact this
      have h3 : t ⋆ s = s ⋆ t := by
        have := congrArg (fun x => (t ⋆ x) ⋆ t) h2
        rw [mul_assoc' t (s ⋆ (ι t)) t, inv_mul_cancel_right',
            ← mul_assoc' t (ι t) s, mul_inv', one_mul'] at this
        exact this
      exact h3.symm
    have h_inv_s_notA : ¬ MetabelianGrp.inA (ι s) := fun h => by
      apply hs_notA
      have := MetabelianGrp.A_inv h
      rw [inv_inv'] at this
      exact this
    have hts_ne1 : t ⋆ s ≠ e := by
      intro h
      apply hst_ne1
      have h1 : s = ι t := by
        have := congrArg (fun x => (ι t) ⋆ x) h
        rw [← mul_assoc', inv_mul', one_mul', mul_one'] at this
        exact this
      rw [h1, inv_mul']
    -- Explicit C_8: [e, s, a, a ⋆ ι s, a ⋆ b, b ⋆ s, b, ι s]
    -- Steps: s, ι t, ι s, t, t, ι s, ι t, s
    have h_v4_t : (a ⋆ b) ⋆ t = b ⋆ s := by
      rw [MetabelianGrp.A_comm haA hbA, mul_assoc']
      congr 1
      exact inv_mul_cancel_right' s t
    have h_v3_t : (a ⋆ (ι s)) ⋆ t = a ⋆ b := by
      rw [mul_assoc']
    have h_v6_invt : b ⋆ (ι t) = ι s := mul_inv_cancel_right' (ι s) t
    have h_even_distinct :
        e ≠ a ∧ e ≠ a ⋆ b ∧ e ≠ b ∧ a ≠ a ⋆ b ∧ a ≠ b ∧ a ⋆ b ≠ b := by
      refine ⟨ha1.symm, hab1.symm, hb1.symm, ?_, hab_ne, ?_⟩
      · intro h
        have h1 : a ⋆ e = a ⋆ b := by rw [mul_one']; exact h
        exact hb1 (mul_left_cancel' h1).symm
      · intro h
        have h1 : a ⋆ b = e ⋆ b := by rw [one_mul']; exact h
        exact ha1 (mul_right_cancel' h1)
    have h_v1_v3 : s ≠ a ⋆ (ι s) := by
      intro h
      apply hts_ne1
      -- s = (s ⋆ ι t) ⋆ ι s  ⟹  s ⋆ s = s ⋆ ι t  ⟹  s = ι t  ⟹  t ⋆ s = e
      have h1 : s ⋆ s = s ⋆ (ι t) := by
        have := congrArg (fun x => x ⋆ s) h
        rw [inv_mul_cancel_right'] at this
        exact this
      have h2 : s = ι t := mul_left_cancel' h1
      rw [h2, mul_inv']
    have h_v1_v5 : s ≠ b ⋆ s := by
      intro h
      have h1 : e ⋆ s = b ⋆ s := by rw [one_mul']; exact h
      exact hb1 (mul_right_cancel' h1).symm
    have h_v1_v7 : s ≠ ι s := by
      intro h
      apply hs2
      have := congrArg (fun x => x ⋆ s) h
      rw [inv_mul'] at this
      exact this
    have h_v3_v5 : a ⋆ (ι s) ≠ b ⋆ s := by
      intro h
      apply ht2
      have h1 : (a ⋆ (ι s)) ⋆ (t ⋆ t) = b ⋆ s := by
        rw [← mul_assoc', h_v3_t, h_v4_t]
      have h2 : (a ⋆ (ι s)) ⋆ (t ⋆ t) = (a ⋆ (ι s)) ⋆ e := by
        rw [mul_one', h1, ← h]
      exact mul_left_cancel' h2
    have h_v3_v7 : a ⋆ (ι s) ≠ ι s := by
      intro h
      have h1 : a ⋆ (ι s) = e ⋆ (ι s) := by rw [one_mul']; exact h
      exact ha1 (mul_right_cancel' h1)
    have h_v5_v7 : b ⋆ s ≠ ι s := by
      intro h
      apply hts_ne1
      -- ((ι s) ⋆ t) ⋆ s = ι s  ⟹  (ι s) ⋆ (t ⋆ s) = (ι s) ⋆ e  ⟹  t ⋆ s = e
      have h1 : (ι s) ⋆ (t ⋆ s) = (ι s) ⋆ e := by
        rw [mul_one', ← mul_assoc']
        exact h
      exact mul_left_cancel' h1
    have h1A : MetabelianGrp.inA e := MetabelianGrp.A_one
    have hs_eq : s = e ⋆ s := (one_mul' s).symm
    have hinvs_eq : ι s = e ⋆ (ι s) := (one_mul' (ι s)).symm
    refine Or.inr ⟨{
      verts := fun i =>
        match i.val with
        | 0 => e
        | 1 => s
        | 2 => a
        | 3 => a ⋆ (ι s)
        | 4 => a ⋆ b
        | 5 => b ⋆ s
        | 6 => b
        | _ => ι s
      inj := by
        intro i j hij
        match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩
        | ⟨4, _⟩, ⟨4, _⟩ | ⟨5, _⟩, ⟨5, _⟩ | ⟨6, _⟩, ⟨6, _⟩ | ⟨7, _⟩, ⟨7, _⟩ => rfl
        -- Even vs Even: {0=e, 2=a, 4=a⋆b, 6=b}
        | ⟨0, _⟩, ⟨2, _⟩ => exact False.elim (h_even_distinct.1 hij)
        | ⟨2, _⟩, ⟨0, _⟩ => exact False.elim (h_even_distinct.1 hij.symm)
        | ⟨0, _⟩, ⟨4, _⟩ => exact False.elim (h_even_distinct.2.1 hij)
        | ⟨4, _⟩, ⟨0, _⟩ => exact False.elim (h_even_distinct.2.1 hij.symm)
        | ⟨0, _⟩, ⟨6, _⟩ => exact False.elim (h_even_distinct.2.2.1 hij)
        | ⟨6, _⟩, ⟨0, _⟩ => exact False.elim (h_even_distinct.2.2.1 hij.symm)
        | ⟨2, _⟩, ⟨4, _⟩ => exact False.elim (h_even_distinct.2.2.2.1 hij)
        | ⟨4, _⟩, ⟨2, _⟩ => exact False.elim (h_even_distinct.2.2.2.1 hij.symm)
        | ⟨2, _⟩, ⟨6, _⟩ => exact False.elim (h_even_distinct.2.2.2.2.1 hij)
        | ⟨6, _⟩, ⟨2, _⟩ => exact False.elim (h_even_distinct.2.2.2.2.1 hij.symm)
        | ⟨4, _⟩, ⟨6, _⟩ => exact False.elim (h_even_distinct.2.2.2.2.2 hij)
        | ⟨6, _⟩, ⟨4, _⟩ => exact False.elim (h_even_distinct.2.2.2.2.2 hij.symm)
        -- Odd vs Odd: {1=s, 3=a⋆ιs, 5=b⋆s, 7=ιs}
        | ⟨1, _⟩, ⟨3, _⟩ => exact False.elim (h_v1_v3 hij)
        | ⟨3, _⟩, ⟨1, _⟩ => exact False.elim (h_v1_v3 hij.symm)
        | ⟨1, _⟩, ⟨5, _⟩ => exact False.elim (h_v1_v5 hij)
        | ⟨5, _⟩, ⟨1, _⟩ => exact False.elim (h_v1_v5 hij.symm)
        | ⟨1, _⟩, ⟨7, _⟩ => exact False.elim (h_v1_v7 hij)
        | ⟨7, _⟩, ⟨1, _⟩ => exact False.elim (h_v1_v7 hij.symm)
        | ⟨3, _⟩, ⟨5, _⟩ => exact False.elim (h_v3_v5 hij)
        | ⟨5, _⟩, ⟨3, _⟩ => exact False.elim (h_v3_v5 hij.symm)
        | ⟨3, _⟩, ⟨7, _⟩ => exact False.elim (h_v3_v7 hij)
        | ⟨7, _⟩, ⟨3, _⟩ => exact False.elim (h_v3_v7 hij.symm)
        | ⟨5, _⟩, ⟨7, _⟩ => exact False.elim (h_v5_v7 hij)
        | ⟨7, _⟩, ⟨5, _⟩ => exact False.elim (h_v5_v7 hij.symm)
        -- Even (in A) vs Odd (in A⋆s or A⋆ιs): disjoint since s ∉ A and ι s ∉ A
        | ⟨0, _⟩, ⟨1, _⟩ => exact False.elim (coset_disjoint h1A h1A hs_notA (hij.trans hs_eq))
        | ⟨1, _⟩, ⟨0, _⟩ => exact False.elim (coset_disjoint h1A h1A hs_notA (hij.symm.trans hs_eq))
        | ⟨0, _⟩, ⟨3, _⟩ => exact False.elim (coset_disjoint h1A haA h_inv_s_notA hij)
        | ⟨3, _⟩, ⟨0, _⟩ => exact False.elim (coset_disjoint h1A haA h_inv_s_notA hij.symm)
        | ⟨0, _⟩, ⟨5, _⟩ => exact False.elim (coset_disjoint h1A hbA hs_notA hij)
        | ⟨5, _⟩, ⟨0, _⟩ => exact False.elim (coset_disjoint h1A hbA hs_notA hij.symm)
        | ⟨0, _⟩, ⟨7, _⟩ => exact False.elim (coset_disjoint h1A h1A h_inv_s_notA (hij.trans hinvs_eq))
        | ⟨7, _⟩, ⟨0, _⟩ => exact False.elim (coset_disjoint h1A h1A h_inv_s_notA (hij.symm.trans hinvs_eq))
        | ⟨2, _⟩, ⟨1, _⟩ => exact False.elim (coset_disjoint haA h1A hs_notA (hij.trans hs_eq))
        | ⟨1, _⟩, ⟨2, _⟩ => exact False.elim (coset_disjoint haA h1A hs_notA (hij.symm.trans hs_eq))
        | ⟨2, _⟩, ⟨3, _⟩ => exact False.elim (coset_disjoint haA haA h_inv_s_notA hij)
        | ⟨3, _⟩, ⟨2, _⟩ => exact False.elim (coset_disjoint haA haA h_inv_s_notA hij.symm)
        | ⟨2, _⟩, ⟨5, _⟩ => exact False.elim (coset_disjoint haA hbA hs_notA hij)
        | ⟨5, _⟩, ⟨2, _⟩ => exact False.elim (coset_disjoint haA hbA hs_notA hij.symm)
        | ⟨2, _⟩, ⟨7, _⟩ => exact False.elim (coset_disjoint haA h1A h_inv_s_notA (hij.trans hinvs_eq))
        | ⟨7, _⟩, ⟨2, _⟩ => exact False.elim (coset_disjoint haA h1A h_inv_s_notA (hij.symm.trans hinvs_eq))
        | ⟨4, _⟩, ⟨1, _⟩ => exact False.elim (coset_disjoint habA h1A hs_notA (hij.trans hs_eq))
        | ⟨1, _⟩, ⟨4, _⟩ => exact False.elim (coset_disjoint habA h1A hs_notA (hij.symm.trans hs_eq))
        | ⟨4, _⟩, ⟨3, _⟩ => exact False.elim (coset_disjoint habA haA h_inv_s_notA hij)
        | ⟨3, _⟩, ⟨4, _⟩ => exact False.elim (coset_disjoint habA haA h_inv_s_notA hij.symm)
        | ⟨4, _⟩, ⟨5, _⟩ => exact False.elim (coset_disjoint habA hbA hs_notA hij)
        | ⟨5, _⟩, ⟨4, _⟩ => exact False.elim (coset_disjoint habA hbA hs_notA hij.symm)
        | ⟨4, _⟩, ⟨7, _⟩ => exact False.elim (coset_disjoint habA h1A h_inv_s_notA (hij.trans hinvs_eq))
        | ⟨7, _⟩, ⟨4, _⟩ => exact False.elim (coset_disjoint habA h1A h_inv_s_notA (hij.symm.trans hinvs_eq))
        | ⟨6, _⟩, ⟨1, _⟩ => exact False.elim (coset_disjoint hbA h1A hs_notA (hij.trans hs_eq))
        | ⟨1, _⟩, ⟨6, _⟩ => exact False.elim (coset_disjoint hbA h1A hs_notA (hij.symm.trans hs_eq))
        | ⟨6, _⟩, ⟨3, _⟩ => exact False.elim (coset_disjoint hbA haA h_inv_s_notA hij)
        | ⟨3, _⟩, ⟨6, _⟩ => exact False.elim (coset_disjoint hbA haA h_inv_s_notA hij.symm)
        | ⟨6, _⟩, ⟨5, _⟩ => exact False.elim (coset_disjoint hbA hbA hs_notA hij)
        | ⟨5, _⟩, ⟨6, _⟩ => exact False.elim (coset_disjoint hbA hbA hs_notA hij.symm)
        | ⟨6, _⟩, ⟨7, _⟩ => exact False.elim (coset_disjoint hbA h1A h_inv_s_notA (hij.trans hinvs_eq))
        | ⟨7, _⟩, ⟨6, _⟩ => exact False.elim (coset_disjoint hbA h1A h_inv_s_notA (hij.symm.trans hinvs_eq))
      adj := by
        intro i
        match i with
        | ⟨0, _⟩ => exact ⟨s, hs, one_mul' s⟩
        | ⟨1, _⟩ => exact ⟨ι t, S.symm t ht, rfl⟩
        | ⟨2, _⟩ => exact ⟨ι s, S.symm s hs, rfl⟩
        | ⟨3, _⟩ => exact ⟨t, ht, h_v3_t⟩
        | ⟨4, _⟩ => exact ⟨t, ht, h_v4_t⟩
        | ⟨5, _⟩ => exact ⟨ι s, S.symm s hs, mul_inv_cancel_right' b s⟩
        | ⟨6, _⟩ => exact ⟨ι t, S.symm t ht, h_v6_invt⟩
        | ⟨7, _⟩ =>
          refine ⟨s, hs, ?_⟩
          dsimp only [nextIdx]
          exact inv_mul' s
    }⟩

end MetabelianCayley
end MetabelianTypeIIIBezoutEG
