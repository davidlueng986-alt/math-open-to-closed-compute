import Wave9Agent3Core

/-!
# Wave 9 Free Agent #3 — Non-Abelian Covering Theory & Arbitrary-Graph Figure-Eight Lifting

Pillar 2 unconditional all-order (`unbounded-n`) theorems:
1. `GroupVoltageLift G α` over ANY non-abelian group `[Group Γ]` (finite or infinite).
2. `group_cover_zero_voltage_cycle_lifts`: trivial-voltage simple cycle lifts identically.
3. `group_cover_involution_cycle_doubles`: ANY order-2 voltage simple cycle of length `L` lifts
   to a simple cycle of length `2*L` in `GroupVoltageLift G α`.
4. `GenDih A`: Generalized dihedral group `A ⋊ ℤ₂` for ANY abelian group `[AddCommGroup A]`.
5. `dihedral_cover_odd_c8_hasPower`: ANY generalized dihedral cover `GenDih A` of ANY graph
   containing a `C₈` of odd reflection parity unconditionally has a simple `C₁₆`.
6. `dihedral_cover_same_coset_theta_commutator`: ANY generalized dihedral cover `GenDih A` of
   ANY graph containing `Θ(a, b, c)` with three pairwise-distinct same-coset path voltages
   unconditionally has a simple cycle of length `2*(a + b + c)`.
7. `abelian_cover_figure_eight_simple` & `abelian_cover_figure_eight_pow2`: For ANY simple graph
   `G` containing a `(2^k, 2^k)` figure-eight (`k ≥ 2`) and ANY abelian group `Γ` (even or odd,
   finite or infinite), `GroupVoltageLift G α` unconditionally has a simple cycle of length
   `2^k`, `2^(k+1)`, or `2^(k+2)` — generalizing Burkhart (Nov 2026) Lemma 1.2 to arbitrary
   graphs and arbitrary abelian groups.

Zero `sorry`, zero `native_decide`, standard Lean axioms only.
-/

namespace E64Wave9Agent3
open SimpleGraph

set_option maxHeartbeats 800000

private lemma eq_of_nodup_map {α β : Type*} {f : α → β} {l : List α}
    (hnd : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (heq : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact (hnd.1 ⟨y, hy, heq.symm⟩).elim
    · exact (hnd.1 ⟨x, hx, heq⟩).elim
    · exact ih hnd.2 hx hy

private lemma nodup_append_of_disj {α : Type*} {l1 l2 : List α}
    (h1 : l1.Nodup) (h2 : l2.Nodup) (d12 : ∀ x ∈ l1, x ∉ l2) : (l1 ++ l2).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun a ha _b hb hab => d12 a ha (hab ▸ hb)⟩

private lemma end_mem_support_tail_of_pos {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : 0 < p.length) : v ∈ p.support.tail := by
  cases p with
  | nil => simp at hp
  | cons _ q => simp only [Walk.support_cons, List.tail_cons]; exact q.end_mem_support

private lemma mem_support_tail_of_ne_start {V : Type*} {G : SimpleGraph V} {u v x : V}
    (p : G.Walk u v) (hx : x ∈ p.support) (hne : x ≠ u) : x ∈ p.support.tail := by
  cases p with
  | nil => simp at hx; exact (hne hx).elim
  | cons _ q =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | ht
    · exact (hne rfl).elim
    · exact ht

/-- A skew-symmetric voltage assignment `α : V × V → Γ` into ANY (possibly non-abelian) group `Γ`. -/
structure GroupVoltage (V : Type*) (Γ : Type*) [Group Γ] where
  val : V → V → Γ
  skew : ∀ u v, val v u = (val u v)⁻¹

/-- Regular `Γ`-covering lift `GroupVoltageLift G α` on `V × Γ` for ANY group `Γ`. -/
def GroupVoltageLift {V Γ : Type*} [Group Γ] (G : SimpleGraph V) (α : GroupVoltage V Γ) :
    SimpleGraph (V × Γ) where
  Adj x y := G.Adj x.1 y.1 ∧ y.2 = x.2 * α.val x.1 y.1
  symm := ⟨by
    rintro ⟨u, g⟩ ⟨v, h⟩ ⟨hadj, heq⟩
    simp only at hadj heq ⊢
    refine ⟨hadj.symm, ?_⟩
    rw [heq, α.skew u v]
    group⟩
  loopless := ⟨by rintro ⟨u, g⟩ ⟨hadj, _⟩; exact G.loopless.irrefl u hadj⟩

/-- Total multiplicative voltage accumulated along a walk in `G`. -/
def walkVol {V Γ : Type*} [Group Γ] {G : SimpleGraph V}
    (α : GroupVoltage V Γ) : ∀ {u v : V}, G.Walk u v → Γ
  | _, _, .nil => 1
  | u, _, .cons (v := v) _ q => α.val u v * walkVol α q

lemma walkVol_append {V Γ : Type*} [Group Γ] {G : SimpleGraph V}
    (α : GroupVoltage V Γ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkVol α (p.append q) = walkVol α p * walkVol α q := by
  induction p with
  | nil => simp [walkVol]
  | cons _ p ih => simp only [Walk.cons_append, walkVol, ih, mul_assoc]

/-- Lift a base walk `p : G.Walk u v` starting at sheet `g : Γ`. -/
def liftGroupWalk {V Γ : Type*} [Group Γ] {G : SimpleGraph V}
    (α : GroupVoltage V Γ) : ∀ {u v : V} (p : G.Walk u v) (g : Γ),
    (GroupVoltageLift G α).Walk (u, g) (v, g * walkVol α p)
  | u, _, .nil, g =>
    Walk.copy Walk.nil rfl (show (u, g) = (u, g * walkVol α (Walk.nil : G.Walk u u)) by simp [walkVol])
  | u, _, .cons (v := v) h q, g =>
    Walk.copy
      (Walk.cons (show (GroupVoltageLift G α).Adj (u, g) (v, g * α.val u v) from ⟨h, rfl⟩)
        (liftGroupWalk α q (g * α.val u v)))
      rfl
      (show (_, g * α.val u v * walkVol α q) = (_, g * walkVol α (Walk.cons h q)) by
        simp only [walkVol, mul_assoc])

lemma liftGroupWalk_length {V Γ : Type*} [Group Γ] {G : SimpleGraph V}
    (α : GroupVoltage V Γ) {u v : V} (p : G.Walk u v) (g : Γ) :
    (liftGroupWalk α p g).length = p.length := by
  induction p generalizing g with
  | nil => unfold liftGroupWalk; rw [Walk.length_copy, Walk.length_nil, Walk.length_nil]
  | cons _ q ih => unfold liftGroupWalk; rw [Walk.length_copy, Walk.length_cons, Walk.length_cons, ih]

lemma liftGroupWalk_support_map_fst {V Γ : Type*} [Group Γ] {G : SimpleGraph V}
    (α : GroupVoltage V Γ) {u v : V} (p : G.Walk u v) (g : Γ) :
    (liftGroupWalk α p g).support.map Prod.fst = p.support := by
  induction p generalizing g with
  | nil => unfold liftGroupWalk; rw [Walk.support_copy, Walk.support_nil, Walk.support_nil, List.map_cons, List.map_nil]
  | cons _ q ih => unfold liftGroupWalk; rw [Walk.support_copy, Walk.support_cons, List.map_cons, Walk.support_cons, ih]

lemma liftGroupWalk_support_tail_map_fst {V Γ : Type*} [Group Γ] {G : SimpleGraph V}
    (α : GroupVoltage V Γ) {u v : V} (p : G.Walk u v) (g : Γ) :
    (liftGroupWalk α p g).support.tail.map Prod.fst = p.support.tail := by
  rw [List.map_tail, liftGroupWalk_support_map_fst]

/-- Left-multiplication deck transformation on lifted walk supports. -/
lemma liftGroupWalk_support_shift {V Γ : Type*} [Group Γ] {G : SimpleGraph V}
    (α : GroupVoltage V Γ) {u v : V} (p : G.Walk u v) (δ g : Γ) :
    (liftGroupWalk α p (δ * g)).support =
      (liftGroupWalk α p g).support.map (fun x => (x.1, δ * x.2)) := by
  induction p generalizing g with
  | nil => unfold liftGroupWalk; rw [Walk.support_copy, Walk.support_copy, Walk.support_nil, Walk.support_nil, List.map_cons, List.map_nil]
  | cons _ q ih =>
    unfold liftGroupWalk
    rw [Walk.support_copy, Walk.support_copy, Walk.support_cons, Walk.support_cons, List.map_cons]
    congr 1
    rw [mul_assoc, ih]

lemma liftGroupWalk_isPath {V Γ : Type*} [Group Γ] {G : SimpleGraph V}
    (α : GroupVoltage V Γ) {u v : V} {p : G.Walk u v} (hp : p.IsPath) (g : Γ) :
    (liftGroupWalk α p g).IsPath := by
  apply Walk.IsPath.mk'
  have hmap : ((liftGroupWalk α p g).support.map Prod.fst).Nodup := by
    rw [liftGroupWalk_support_map_fst]; exact hp.support_nodup
  exact List.Nodup.of_map Prod.fst hmap

lemma liftGroupWalk_support_disjoint_of_ne {V Γ : Type*} [Group Γ] {G : SimpleGraph V}
    (α : GroupVoltage V Γ) {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    {g₁ g₂ : Γ} (hne : g₁ ≠ g₂) :
    ∀ x, x ∈ (liftGroupWalk α p g₁).support → x ∉ (liftGroupWalk α p g₂).support := by
  rintro ⟨z, s⟩ hx1 hx2
  have h1 : (z, s) ∈ (liftGroupWalk α p (g₁ * 1)).support := by rw [mul_one]; exact hx1
  have h2 : (z, s) ∈ (liftGroupWalk α p (g₂ * 1)).support := by rw [mul_one]; exact hx2
  rw [liftGroupWalk_support_shift, List.mem_map] at h1 h2
  rcases h1 with ⟨⟨z₁, t₁⟩, hm1, heq1⟩
  rcases h2 with ⟨⟨z₂, t₂⟩, hm2, heq2⟩
  have hz1 : z₁ = z := congrArg Prod.fst heq1
  have hz2 : z₂ = z := congrArg Prod.fst heq2
  have hs1 : g₁ * t₁ = s := congrArg Prod.snd heq1
  have hs2 : g₂ * t₂ = s := congrArg Prod.snd heq2
  have hnodup : ((liftGroupWalk α p 1).support.map Prod.fst).Nodup := by
    rw [liftGroupWalk_support_map_fst]; exact hp.support_nodup
  have ht : (z₁, t₁) = (z₂, t₂) := eq_of_nodup_map hnodup hm1 hm2 (hz1.trans hz2.symm)
  have ht_eq : t₁ = t₂ := congrArg Prod.snd ht
  subst ht_eq
  exact hne (mul_right_cancel (hs1.trans hs2.symm))

lemma liftGroupWalk_cycle_tail_disjoint_of_ne {V Γ : Type*} [Group Γ] {G : SimpleGraph V}
    (α : GroupVoltage V Γ) {u : V} (c : G.Walk u u) (hc : c.IsCycle)
    {g₁ g₂ : Γ} (hne : g₁ ≠ g₂) :
    ∀ x, x ∈ (liftGroupWalk α c g₁).support.tail → x ∉ (liftGroupWalk α c g₂).support.tail := by
  rintro ⟨z, s⟩ hx1 hx2
  have hshift1 : (liftGroupWalk α c (g₁ * 1)).support.tail =
      (liftGroupWalk α c 1).support.tail.map (fun x => (x.1, g₁ * x.2)) := by
    rw [liftGroupWalk_support_shift, List.map_tail]
  have hshift2 : (liftGroupWalk α c (g₂ * 1)).support.tail =
      (liftGroupWalk α c 1).support.tail.map (fun x => (x.1, g₂ * x.2)) := by
    rw [liftGroupWalk_support_shift, List.map_tail]
  have h1 : (z, s) ∈ (liftGroupWalk α c (g₁ * 1)).support.tail := by rw [mul_one]; exact hx1
  have h2 : (z, s) ∈ (liftGroupWalk α c (g₂ * 1)).support.tail := by rw [mul_one]; exact hx2
  rw [hshift1, List.mem_map] at h1
  rw [hshift2, List.mem_map] at h2
  rcases h1 with ⟨⟨z₁, t₁⟩, hm1, heq1⟩
  rcases h2 with ⟨⟨z₂, t₂⟩, hm2, heq2⟩
  have hz1 : z₁ = z := congrArg Prod.fst heq1
  have hz2 : z₂ = z := congrArg Prod.fst heq2
  have hs1 : g₁ * t₁ = s := congrArg Prod.snd heq1
  have hs2 : g₂ * t₂ = s := congrArg Prod.snd heq2
  have hnodup : ((liftGroupWalk α c 1).support.tail.map Prod.fst).Nodup := by
    rw [liftGroupWalk_support_tail_map_fst]; exact hc.support_nodup
  have ht : (z₁, t₁) = (z₂, t₂) := eq_of_nodup_map hnodup hm1 hm2 (hz1.trans hz2.symm)
  have ht_eq : t₁ = t₂ := congrArg Prod.snd ht
  subst ht_eq
  exact hne (mul_right_cancel (hs1.trans hs2.symm))

/-- Theorem 8: Any trivial-voltage simple cycle lifts to a simple cycle of the same length
in any (non-abelian) regular cover `GroupVoltageLift G α`. -/
theorem group_cover_zero_voltage_cycle_lifts {V Γ : Type*} [Group Γ]
    (G : SimpleGraph V) (α : GroupVoltage V Γ) {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) (hzero : walkVol α c = 1) :
    ∃ w : (GroupVoltageLift G α).Walk (u, 1) (u, 1), w.IsCycle ∧ w.length = c.length := by
  let w : (GroupVoltageLift G α).Walk (u, 1) (u, 1) :=
    Walk.copy (liftGroupWalk α c 1) rfl (by simp [hzero])
  refine ⟨w, ?_, ?_⟩
  · apply isCycle_of_length_ge_three_nodup
    · simp only [w, Walk.length_copy, liftGroupWalk_length]; exact hc.three_le_length
    · simp only [w, Walk.support_copy]
      have hmap : ((liftGroupWalk α c 1).support.tail.map Prod.fst).Nodup := by
        rw [liftGroupWalk_support_tail_map_fst]; exact hc.support_nodup
      exact List.Nodup.of_map Prod.fst hmap
  · simp [w, liftGroupWalk_length]

/-- Theorem 9 (Non-Abelian Involution-Doubling Theorem):
In ANY regular cover `GroupVoltageLift G α` over ANY group `Γ`, if a simple base cycle `c`
has order-2 voltage (`walkVol α c ≠ 1` and `walkVol α c * walkVol α c = 1`), then `c²` lifts
to a SIMPLE CYCLE of length `2 * c.length`. -/
theorem group_cover_involution_cycle_doubles {V Γ : Type*} [Group Γ]
    (G : SimpleGraph V) (α : GroupVoltage V Γ) {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) (hne : walkVol α c ≠ 1) (hsq : walkVol α c * walkVol α c = 1) :
    ∃ w : (GroupVoltageLift G α).Walk (u, 1) (u, 1), w.IsCycle ∧ w.length = 2 * c.length := by
  let g := walkVol α c
  let s1 : (GroupVoltageLift G α).Walk (u, 1) (u, g) :=
    Walk.copy (liftGroupWalk α c 1) rfl (by simp [g])
  let s2 : (GroupVoltageLift G α).Walk (u, g) (u, 1) :=
    Walk.copy (liftGroupWalk α c g) rfl (by simp [g, hsq])
  let w : (GroupVoltageLift G α).Walk (u, 1) (u, 1) := s1.append s2
  have hlen : w.length = 2 * c.length := by
    simp only [w, s1, s2, Walk.length_append, Walk.length_copy, liftGroupWalk_length]; omega
  refine ⟨w, ?_, hlen⟩
  have hc3 := hc.three_le_length
  apply isCycle_of_length_ge_three_nodup (by omega)
  rw [walk_append_support_tail]
  simp only [s1, s2, Walk.support_copy]
  have hn1 : (liftGroupWalk α c 1).support.tail.Nodup := by
    have hmap : ((liftGroupWalk α c 1).support.tail.map Prod.fst).Nodup := by
      rw [liftGroupWalk_support_tail_map_fst]; exact hc.support_nodup
    exact List.Nodup.of_map Prod.fst hmap
  have hn2 : (liftGroupWalk α c g).support.tail.Nodup := by
    have hmap : ((liftGroupWalk α c g).support.tail.map Prod.fst).Nodup := by
      rw [liftGroupWalk_support_tail_map_fst]; exact hc.support_nodup
    exact List.Nodup.of_map Prod.fst hmap
  exact nodup_append_of_disj hn1 hn2 (liftGroupWalk_cycle_tail_disjoint_of_ne α c hc hne.symm)

/-! ### Generalized Dihedral Groups `GenDih A = A ⋊ ℤ₂` -/

/-- Generalized dihedral group `A ⋊ ℤ₂` for ANY abelian group `[AddCommGroup A]`.
Elements are `(a, false)` (rotations) and `(a, true)` (reflections). -/
@[ext]
structure GenDih (A : Type*) where
  rot : A
  flip : Bool
  deriving DecidableEq

def GenDih.mul {A : Type*} [AddCommGroup A] (x y : GenDih A) : GenDih A :=
  ⟨if x.flip then x.rot - y.rot else x.rot + y.rot, xor x.flip y.flip⟩

def GenDih.one {A : Type*} [AddCommGroup A] : GenDih A := ⟨0, false⟩

def GenDih.inv {A : Type*} [AddCommGroup A] (x : GenDih A) : GenDih A :=
  ⟨if x.flip then x.rot else -x.rot, x.flip⟩

private lemma GenDih.mul_assoc {A : Type*} [AddCommGroup A] (x y z : GenDih A) :
    GenDih.mul (GenDih.mul x y) z = GenDih.mul x (GenDih.mul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  cases b <;> cases d <;> cases f <;> ext <;> simp [GenDih.mul] <;> abel

private lemma GenDih.one_mul {A : Type*} [AddCommGroup A] (x : GenDih A) :
    GenDih.mul GenDih.one x = x := by
  rcases x with ⟨a, b⟩; cases b <;> ext <;> simp [GenDih.mul, GenDih.one]

private lemma GenDih.mul_one {A : Type*} [AddCommGroup A] (x : GenDih A) :
    GenDih.mul x GenDih.one = x := by
  rcases x with ⟨a, b⟩; cases b <;> ext <;> simp [GenDih.mul, GenDih.one]

private lemma GenDih.inv_mul_cancel {A : Type*} [AddCommGroup A] (x : GenDih A) :
    GenDih.mul (GenDih.inv x) x = GenDih.one := by
  rcases x with ⟨a, b⟩; cases b <;> ext <;> simp [GenDih.mul, GenDih.one, GenDih.inv]

instance {A : Type*} [AddCommGroup A] : Group (GenDih A) where
  mul := GenDih.mul
  one := GenDih.one
  inv := GenDih.inv
  mul_assoc := GenDih.mul_assoc
  one_mul := GenDih.one_mul
  mul_one := GenDih.mul_one
  inv_mul_cancel := GenDih.inv_mul_cancel

lemma genDih_reflection_sq {A : Type*} [AddCommGroup A] (x : GenDih A) (hf : x.flip = true) :
    x * x = 1 := by
  rcases x with ⟨a, b⟩; simp at hf; subst hf
  change GenDih.mul ⟨a, true⟩ ⟨a, true⟩ = GenDih.one
  ext <;> simp [GenDih.mul, GenDih.one]

lemma genDih_reflection_ne_one {A : Type*} [AddCommGroup A] (x : GenDih A) (hf : x.flip = true) :
    x ≠ 1 := by
  intro h
  have := congrArg GenDih.flip h
  change x.flip = GenDih.one.flip at this
  simp [hf, GenDih.one] at this

/-- Theorem 10 (Generalized Dihedral Odd-Parity `C₈` Closure — Unbounded `n`):
For ANY abelian group `A` (finite or infinite, arbitrary order), ANY base graph `G` containing
a simple `C₈` whose voltage in `GenDih A` is a reflection (`flip = true`) unconditionally lifts
to a simple `C₁₆` in `GroupVoltageLift G α`. -/
theorem dihedral_cover_odd_c8_hasPower {V A : Type*} [AddCommGroup A]
    (G : SimpleGraph V) (α : GroupVoltage V (GenDih A)) {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) (hcl : c.length = 8) (hflip : (walkVol α c).flip = true) :
    HasPower (GroupVoltageLift G α) := by
  obtain ⟨w, hwc, hwl⟩ := group_cover_involution_cycle_doubles G α c hc
    (genDih_reflection_ne_one _ hflip) (genDih_reflection_sq _ hflip)
  exact ⟨4, (u, 1), w, by omega, hwc, by omega⟩

/-- Key non-abelian commutator identity in `GenDih A`: any three elements `a, b, c : GenDih A`
in the SAME coset (`a.flip = b.flip = c.flip`) satisfy `a * b⁻¹ * c * a⁻¹ * b * c⁻¹ = 1`! -/
lemma genDih_same_coset_theta_identity {A : Type*} [AddCommGroup A]
    (a b c : GenDih A) (hab : a.flip = b.flip) (hbc : b.flip = c.flip) :
    a * b⁻¹ * c * a⁻¹ * b * c⁻¹ = 1 := by
  rcases a with ⟨a0, fa⟩; rcases b with ⟨b0, fb⟩; rcases c with ⟨c0, fc⟩
  simp at hab hbc; subst hab; subst hbc
  change GenDih.mul (GenDih.mul (GenDih.mul (GenDih.mul (GenDih.mul ⟨a0, fa⟩ (GenDih.inv ⟨b0, fa⟩)) ⟨c0, fa⟩) (GenDih.inv ⟨a0, fa⟩)) ⟨b0, fa⟩) (GenDih.inv ⟨c0, fa⟩) = GenDih.one
  cases fa <;> ext <;> simp [GenDih.mul, GenDih.inv, GenDih.one] <;> abel

/-- Theorem 11 (Universal Generalized-Dihedral Same-Coset Theta Commutator):
In ANY generalized dihedral cover `GroupVoltageLift G α` over `GenDih A` (for ANY abelian group `A`),
if a theta subgraph `Θ(a, b, c)` has three pairwise-distinct path voltages in the SAME coset
(all rotations OR all reflections), then `p1 · p2⁻¹ · p3 · p1⁻¹ · p2 · p3⁻¹` lifts to a
SIMPLE CYCLE of length `2 * (p1.length + p2.length + p3.length)`. -/
theorem dihedral_cover_same_coset_theta_commutator {V A : Type*} [AddCommGroup A]
    (G : SimpleGraph V) (α : GroupVoltage V (GenDih A)) {u v : V}
    (p1 p2 p3 : G.Walk u v)
    (hp1 : p1.IsPath) (hp2 : p2.IsPath) (hp3 : p3.IsPath)
    (hl1 : 1 ≤ p1.length) (hl2 : 1 ≤ p2.length) (hl3 : 1 ≤ p3.length)
    (hd12 : ∀ x, x ∈ p1.support → x ∈ p2.support → x = u ∨ x = v)
    (hd23 : ∀ x, x ∈ p2.support → x ∈ p3.support → x = u ∨ x = v)
    (hd13 : ∀ x, x ∈ p1.support → x ∈ p3.support → x = u ∨ x = v)
    (h12 : walkVol α p1 ≠ walkVol α p2)
    (h23 : walkVol α p2 ≠ walkVol α p3)
    (h13 : walkVol α p1 ≠ walkVol α p3)
    (hf12 : (walkVol α p1).flip = (walkVol α p2).flip)
    (hf23 : (walkVol α p2).flip = (walkVol α p3).flip) :
    ∃ w : (GroupVoltageLift G α).Walk (u, 1) (u, 1),
      w.IsCycle ∧ w.length = 2 * (p1.length + p2.length + p3.length) := by
  let a := walkVol α p1
  let b := walkVol α p2
  let c := walkVol α p3
  have hid : a * b⁻¹ * c * a⁻¹ * b * c⁻¹ = 1 :=
    genDih_same_coset_theta_identity a b c hf12 hf23
  have h4end : (c * b⁻¹) * a = a * b⁻¹ * c := by
    have h1 := congrArg (fun x => x * c * b⁻¹ * a) hid
    simpa [mul_assoc] using h1.symm
  let s1 : (GroupVoltageLift G α).Walk (u, 1) (v, a) :=
    Walk.copy (liftGroupWalk α p1 1) rfl (by simp [a])
  let s2 : (GroupVoltageLift G α).Walk (v, a) (u, a * b⁻¹) :=
    Walk.copy (liftGroupWalk α p2 (a * b⁻¹)).reverse (by simp [b, mul_assoc]) rfl
  let s3 : (GroupVoltageLift G α).Walk (u, a * b⁻¹) (v, a * b⁻¹ * c) :=
    Walk.copy (liftGroupWalk α p3 (a * b⁻¹)) rfl (by simp [c])
  let s4 : (GroupVoltageLift G α).Walk (v, a * b⁻¹ * c) (u, c * b⁻¹) :=
    Walk.copy (liftGroupWalk α p1 (c * b⁻¹)).reverse (by simp [a, h4end]) rfl
  let s5 : (GroupVoltageLift G α).Walk (u, c * b⁻¹) (v, c) :=
    Walk.copy (liftGroupWalk α p2 (c * b⁻¹)) rfl (by simp [b, mul_assoc])
  let s6 : (GroupVoltageLift G α).Walk (v, c) (u, 1) :=
    Walk.copy (liftGroupWalk α p3 1).reverse (by simp [c]) rfl
  let w : (GroupVoltageLift G α).Walk (u, 1) (u, 1) :=
    s1.append (s2.append (s3.append (s4.append (s5.append s6))))
  have hlen : w.length = 2 * (p1.length + p2.length + p3.length) := by
    simp only [w, s1, s2, s3, s4, s5, s6, Walk.length_append, Walk.length_copy,
      Walk.length_reverse, liftGroupWalk_length]; omega
  refine ⟨w, ?_, hlen⟩
  apply isCycle_of_length_ge_three_nodup (by omega)
  have htail : w.support.tail =
      (liftGroupWalk α p1 1).support.tail ++
      (liftGroupWalk α p2 (a * b⁻¹)).reverse.support.tail ++
      (liftGroupWalk α p3 (a * b⁻¹)).support.tail ++
      (liftGroupWalk α p1 (c * b⁻¹)).reverse.support.tail ++
      (liftGroupWalk α p2 (c * b⁻¹)).support.tail ++
      (liftGroupWalk α p3 1).reverse.support.tail := by
    simp only [w, s1, s2, s3, s4, s5, s6, walk_append_support_tail, Walk.support_copy,
      List.append_assoc]
  rw [htail]
  have fst_supp : ∀ {z1 z2 : V} (p : G.Walk z1 z2) (g : GenDih A) {x},
      x ∈ (liftGroupWalk α p g).support → x.1 ∈ p.support := by
    intro z1 z2 p g x hx
    rw [← liftGroupWalk_support_map_fst α p g]
    exact List.mem_map_of_mem hx
  have fst_ne_start : ∀ {z1 z2 : V} (p : G.Walk z1 z2) (hp : p.IsPath) (g : GenDih A) {x},
      x ∈ (liftGroupWalk α p g).support.tail → x.1 ≠ z1 := by
    intro z1 z2 p hp g x hx h
    have hm : x.1 ∈ p.support.tail := by
      rw [← liftGroupWalk_support_tail_map_fst α p g]; exact List.mem_map_of_mem hx
    rw [h] at hm
    exact start_not_mem_support_tail_of_isPath hp hm
  have snd_start : ∀ {z1 z2 : V} (p : G.Walk z1 z2) (hp : p.IsPath) (g : GenDih A) {x},
      x ∈ (liftGroupWalk α p g).support → x.1 = z1 → x.2 = g := by
    intro z1 z2 p hp g x hx hxf
    have hnd : ((liftGroupWalk α p g).support.map Prod.fst).Nodup := by
      rw [liftGroupWalk_support_map_fst]; exact hp.support_nodup
    exact congrArg Prod.snd (eq_of_nodup_map hnd hx (Walk.start_mem_support _) hxf)
  have snd_end : ∀ {z1 z2 : V} (p : G.Walk z1 z2) (hp : p.IsPath) (g : GenDih A) {x},
      x ∈ (liftGroupWalk α p g).support → x.1 = z2 → x.2 = g * walkVol α p := by
    intro z1 z2 p hp g x hx hxf
    have hnd : ((liftGroupWalk α p g).support.map Prod.fst).Nodup := by
      rw [liftGroupWalk_support_map_fst]; exact hp.support_nodup
    exact congrArg Prod.snd (eq_of_nodup_map hnd hx (Walk.end_mem_support _) hxf)
  have fst_ne_end : ∀ {z1 z2 : V} (p : G.Walk z1 z2) (hp : p.IsPath) (g : GenDih A) {x},
      x ∈ (liftGroupWalk α p g).reverse.support.tail → x.1 ≠ z2 := by
    intro z1 z2 p hp g x hx h
    have hm := mem_support_of_mem_reverse_tail hx
    have hs := snd_end p hp g hm h
    have hxeq : x = (z2, g * walkVol α p) := Prod.ext h hs
    rw [hxeq] at hx
    exact end_not_mem_reverse_support_tail_of_isPath (liftGroupWalk_isPath α hp g) hx
  have hn1 := (liftGroupWalk_isPath α hp1 1).support_nodup.tail
  have hn2 := (liftGroupWalk_isPath α hp2 (a * b⁻¹)).reverse.support_nodup.tail
  have hn3 := (liftGroupWalk_isPath α hp3 (a * b⁻¹)).support_nodup.tail
  have hn4 := (liftGroupWalk_isPath α hp1 (c * b⁻¹)).reverse.support_nodup.tail
  have hn5 := (liftGroupWalk_isPath α hp2 (c * b⁻¹)).support_nodup.tail
  have hn6 := (liftGroupWalk_isPath α hp3 1).reverse.support_nodup.tail
  have d12 : ∀ x ∈ (liftGroupWalk α p1 1).support.tail,
      x ∉ (liftGroupWalk α p2 (a * b⁻¹)).reverse.support.tail := by
    intro x h1 h2
    rcases hd12 x.1 (fst_supp p1 1 (mem_support_of_mem_tail h1))
        (fst_supp p2 (a * b⁻¹) (mem_support_of_mem_reverse_tail h2)) with hxu | hxv
    · exact fst_ne_start p1 hp1 1 h1 hxu
    · exact fst_ne_end p2 hp2 (a * b⁻¹) h2 hxv
  have d13 : ∀ x ∈ (liftGroupWalk α p1 1).support.tail,
      x ∉ (liftGroupWalk α p3 (a * b⁻¹)).support.tail := by
    intro x h1 h3
    rcases hd13 x.1 (fst_supp p1 1 (mem_support_of_mem_tail h1))
        (fst_supp p3 (a * b⁻¹) (mem_support_of_mem_tail h3)) with hxu | hxv
    · exact fst_ne_start p1 hp1 1 h1 hxu
    · have s1e := snd_end p1 hp1 1 (mem_support_of_mem_tail h1) hxv
      have s3e := snd_end p3 hp3 (a * b⁻¹) (mem_support_of_mem_tail h3) hxv
      have heq : 1 * a = a * b⁻¹ * c := s1e.symm.trans s3e
      have hbc1 : b⁻¹ * c = 1 := left_eq_mul.mp (by simpa [mul_assoc] using heq)
      exact h23 (eq_of_inv_mul_eq_one hbc1)
  have d14 : ∀ x ∈ (liftGroupWalk α p1 1).support.tail,
      x ∉ (liftGroupWalk α p1 (c * b⁻¹)).reverse.support.tail := by
    intro x h1 h4
    have hne : (1 : GenDih A) ≠ c * b⁻¹ := fun h => h23 (eq_of_mul_inv_eq_one h.symm).symm
    exact liftGroupWalk_support_disjoint_of_ne α p1 hp1 hne x
      (mem_support_of_mem_tail h1) (mem_support_of_mem_reverse_tail h4)
  have d15 : ∀ x ∈ (liftGroupWalk α p1 1).support.tail,
      x ∉ (liftGroupWalk α p2 (c * b⁻¹)).support.tail := by
    intro x h1 h5
    rcases hd12 x.1 (fst_supp p1 1 (mem_support_of_mem_tail h1))
        (fst_supp p2 (c * b⁻¹) (mem_support_of_mem_tail h5)) with hxu | hxv
    · exact fst_ne_start p1 hp1 1 h1 hxu
    · have s1e := snd_end p1 hp1 1 (mem_support_of_mem_tail h1) hxv
      have s5e := snd_end p2 hp2 (c * b⁻¹) (mem_support_of_mem_tail h5) hxv
      have heq : 1 * a = c * b⁻¹ * b := s1e.symm.trans s5e
      exact h13 (by simpa [a, b, c] using heq)
  have d16 : ∀ x ∈ (liftGroupWalk α p1 1).support.tail,
      x ∉ (liftGroupWalk α p3 1).reverse.support.tail := by
    intro x h1 h6
    rcases hd13 x.1 (fst_supp p1 1 (mem_support_of_mem_tail h1))
        (fst_supp p3 1 (mem_support_of_mem_reverse_tail h6)) with hxu | hxv
    · exact fst_ne_start p1 hp1 1 h1 hxu
    · exact fst_ne_end p3 hp3 1 h6 hxv
  have d23 : ∀ x ∈ (liftGroupWalk α p2 (a * b⁻¹)).reverse.support.tail,
      x ∉ (liftGroupWalk α p3 (a * b⁻¹)).support.tail := by
    intro x h2 h3
    rcases hd23 x.1 (fst_supp p2 (a * b⁻¹) (mem_support_of_mem_reverse_tail h2))
        (fst_supp p3 (a * b⁻¹) (mem_support_of_mem_tail h3)) with hxu | hxv
    · exact fst_ne_start p3 hp3 (a * b⁻¹) h3 hxu
    · exact fst_ne_end p2 hp2 (a * b⁻¹) h2 hxv
  have d24 : ∀ x ∈ (liftGroupWalk α p2 (a * b⁻¹)).reverse.support.tail,
      x ∉ (liftGroupWalk α p1 (c * b⁻¹)).reverse.support.tail := by
    intro x h2 h4
    rcases hd12 x.1 (fst_supp p1 (c * b⁻¹) (mem_support_of_mem_reverse_tail h4))
        (fst_supp p2 (a * b⁻¹) (mem_support_of_mem_reverse_tail h2)) with hxu | hxv
    · have s2s := snd_start p2 hp2 (a * b⁻¹) (mem_support_of_mem_reverse_tail h2) hxu
      have s4s := snd_start p1 hp1 (c * b⁻¹) (mem_support_of_mem_reverse_tail h4) hxu
      exact h13 (mul_right_cancel (s2s.symm.trans s4s))
    · exact fst_ne_end p2 hp2 (a * b⁻¹) h2 hxv
  have d25 : ∀ x ∈ (liftGroupWalk α p2 (a * b⁻¹)).reverse.support.tail,
      x ∉ (liftGroupWalk α p2 (c * b⁻¹)).support.tail := by
    intro x h2 h5
    have hne : a * b⁻¹ ≠ c * b⁻¹ := fun h => h13 (mul_right_cancel h)
    exact liftGroupWalk_support_disjoint_of_ne α p2 hp2 hne x
      (mem_support_of_mem_reverse_tail h2) (mem_support_of_mem_tail h5)
  have d26 : ∀ x ∈ (liftGroupWalk α p2 (a * b⁻¹)).reverse.support.tail,
      x ∉ (liftGroupWalk α p3 1).reverse.support.tail := by
    intro x h2 h6
    rcases hd23 x.1 (fst_supp p2 (a * b⁻¹) (mem_support_of_mem_reverse_tail h2))
        (fst_supp p3 1 (mem_support_of_mem_reverse_tail h6)) with hxu | hxv
    · have s2s := snd_start p2 hp2 (a * b⁻¹) (mem_support_of_mem_reverse_tail h2) hxu
      have s6s := snd_start p3 hp3 1 (mem_support_of_mem_reverse_tail h6) hxu
      exact h12 (eq_of_mul_inv_eq_one (s2s.symm.trans s6s))
    · exact fst_ne_end p2 hp2 (a * b⁻¹) h2 hxv
  have d34 : ∀ x ∈ (liftGroupWalk α p3 (a * b⁻¹)).support.tail,
      x ∉ (liftGroupWalk α p1 (c * b⁻¹)).reverse.support.tail := by
    intro x h3 h4
    rcases hd13 x.1 (fst_supp p1 (c * b⁻¹) (mem_support_of_mem_reverse_tail h4))
        (fst_supp p3 (a * b⁻¹) (mem_support_of_mem_tail h3)) with hxu | hxv
    · exact fst_ne_start p3 hp3 (a * b⁻¹) h3 hxu
    · exact fst_ne_end p1 hp1 (c * b⁻¹) h4 hxv
  have d35 : ∀ x ∈ (liftGroupWalk α p3 (a * b⁻¹)).support.tail,
      x ∉ (liftGroupWalk α p2 (c * b⁻¹)).support.tail := by
    intro x h3 h5
    rcases hd23 x.1 (fst_supp p2 (c * b⁻¹) (mem_support_of_mem_tail h5))
        (fst_supp p3 (a * b⁻¹) (mem_support_of_mem_tail h3)) with hxu | hxv
    · exact fst_ne_start p3 hp3 (a * b⁻¹) h3 hxu
    · have s3e := snd_end p3 hp3 (a * b⁻¹) (mem_support_of_mem_tail h3) hxv
      have s5e := snd_end p2 hp2 (c * b⁻¹) (mem_support_of_mem_tail h5) hxv
      have heq : a * b⁻¹ * c = c * b⁻¹ * b := s3e.symm.trans s5e
      have h1 : a * b⁻¹ * c = c := by simpa [a, b, c] using heq
      exact h12 (eq_of_mul_inv_eq_one (mul_right_cancel (by simpa using h1)))
  have d36 : ∀ x ∈ (liftGroupWalk α p3 (a * b⁻¹)).support.tail,
      x ∉ (liftGroupWalk α p3 1).reverse.support.tail := by
    intro x h3 h6
    have hne : a * b⁻¹ ≠ 1 := fun h => h12 (eq_of_mul_inv_eq_one h)
    exact liftGroupWalk_support_disjoint_of_ne α p3 hp3 hne x
      (mem_support_of_mem_tail h3) (mem_support_of_mem_reverse_tail h6)
  have d45 : ∀ x ∈ (liftGroupWalk α p1 (c * b⁻¹)).reverse.support.tail,
      x ∉ (liftGroupWalk α p2 (c * b⁻¹)).support.tail := by
    intro x h4 h5
    rcases hd12 x.1 (fst_supp p1 (c * b⁻¹) (mem_support_of_mem_reverse_tail h4))
        (fst_supp p2 (c * b⁻¹) (mem_support_of_mem_tail h5)) with hxu | hxv
    · exact fst_ne_start p2 hp2 (c * b⁻¹) h5 hxu
    · exact fst_ne_end p1 hp1 (c * b⁻¹) h4 hxv
  have d46 : ∀ x ∈ (liftGroupWalk α p1 (c * b⁻¹)).reverse.support.tail,
      x ∉ (liftGroupWalk α p3 1).reverse.support.tail := by
    intro x h4 h6
    rcases hd13 x.1 (fst_supp p1 (c * b⁻¹) (mem_support_of_mem_reverse_tail h4))
        (fst_supp p3 1 (mem_support_of_mem_reverse_tail h6)) with hxu | hxv
    · have s4s := snd_start p1 hp1 (c * b⁻¹) (mem_support_of_mem_reverse_tail h4) hxu
      have s6s := snd_start p3 hp3 1 (mem_support_of_mem_reverse_tail h6) hxu
      exact h23 (eq_of_mul_inv_eq_one (s4s.symm.trans s6s)).symm
    · exact fst_ne_end p1 hp1 (c * b⁻¹) h4 hxv
  have d56 : ∀ x ∈ (liftGroupWalk α p2 (c * b⁻¹)).support.tail,
      x ∉ (liftGroupWalk α p3 1).reverse.support.tail := by
    intro x h5 h6
    rcases hd23 x.1 (fst_supp p2 (c * b⁻¹) (mem_support_of_mem_tail h5))
        (fst_supp p3 1 (mem_support_of_mem_reverse_tail h6)) with hxu | hxv
    · exact fst_ne_start p2 hp2 (c * b⁻¹) h5 hxu
    · exact fst_ne_end p3 hp3 1 h6 hxv
  have h12_nd := nodup_append_of_disj hn1 hn2 d12
  have h123_nd := nodup_append_of_disj h12_nd hn3 (by
    intro x hx h3; simp only [List.mem_append] at hx
    rcases hx with h1 | h2
    · exact d13 x h1 h3
    · exact d23 x h2 h3)
  have h1234_nd := nodup_append_of_disj h123_nd hn4 (by
    intro x hx h4; simp only [List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · exact d14 x h1 h4
    · exact d24 x h2 h4
    · exact d34 x h3 h4)
  have h12345_nd := nodup_append_of_disj h1234_nd hn5 (by
    intro x hx h5; simp only [List.mem_append] at hx
    rcases hx with ((h1 | h2) | h3) | h4
    · exact d15 x h1 h5
    · exact d25 x h2 h5
    · exact d35 x h3 h5
    · exact d45 x h4 h5)
  exact nodup_append_of_disj h12345_nd hn6 (by
    intro x hx h6; simp only [List.mem_append] at hx
    rcases hx with (((h1 | h2) | h3) | h4) | h5
    · exact d16 x h1 h6
    · exact d26 x h2 h6
    · exact d36 x h3 h6
    · exact d46 x h4 h6
    · exact d56 x h5 h6)

/-! ### Universal Arbitrary-Graph Figure-Eight Abelian-Cover Lifting -/

/-- Theorem 12 (Universal Figure-Eight Abelian-Cover Dichotomy):
For ANY simple graph `G`, ANY abelian group `[CommGroup Γ]`, and ANY figure-eight consisting of
two simple cycles `c1, c2 : G.Walk u u` intersecting ONLY at `u`, the regular abelian cover
`GroupVoltageLift G α` unconditionally contains a simple cycle of length
`c1.length`, `c2.length`, `c1.length + c2.length`, OR `2 * (c1.length + c2.length)`. -/
theorem abelian_cover_figure_eight_dichotomy {V Γ : Type*} [CommGroup Γ]
    (G : SimpleGraph V) (α : GroupVoltage V Γ) {u : V}
    (c1 c2 : G.Walk u u) (hc1 : c1.IsCycle) (hc2 : c2.IsCycle)
    (hdisj : ∀ x, x ∈ c1.support → x ∈ c2.support → x = u) :
    ∃ w : (GroupVoltageLift G α).Walk (u, 1) (u, 1), w.IsCycle ∧
      (w.length = c1.length ∨ w.length = c2.length ∨
       w.length = c1.length + c2.length ∨ w.length = 2 * (c1.length + c2.length)) := by
  let w1 := walkVol α c1
  let w2 := walkVol α c2
  have hc1_3 := hc1.three_le_length
  have hc2_3 := hc2.three_le_length
  have cycle_tail_nodup : ∀ (c : G.Walk u u) (hc : c.IsCycle) (g : Γ),
      (liftGroupWalk α c g).support.tail.Nodup := by
    intro c hc g
    have hmap : ((liftGroupWalk α c g).support.tail.map Prod.fst).Nodup := by
      rw [liftGroupWalk_support_tail_map_fst]; exact hc.support_nodup
    exact List.Nodup.of_map Prod.fst hmap
  have cycle_rev_tail_nodup : ∀ (c : G.Walk u u) (hc : c.IsCycle) (g : Γ),
      (liftGroupWalk α c g).reverse.support.tail.Nodup := by
    intro c hc g
    have h2 : (liftGroupWalk α c g).support.dropLast.Nodup := by
      have hmap : ((liftGroupWalk α c g).support.dropLast.map Prod.fst).Nodup := by
        rw [List.map_dropLast, liftGroupWalk_support_map_fst]
        have hc_rev := hc.reverse.support_nodup
        rw [Walk.support_reverse] at hc_rev
        have htr : c.support.reverse.tail = c.support.dropLast.reverse := by
          cases hs : c.support using List.reverseRecOn with
          | nil => exact (Walk.support_ne_nil c hs).elim
          | append_singleton l a => simp
        rw [htr, List.nodup_reverse] at hc_rev
        exact hc_rev
      exact List.Nodup.of_map Prod.fst hmap
    rw [Walk.support_reverse]
    have htr : (liftGroupWalk α c g).support.reverse.tail =
        (liftGroupWalk α c g).support.dropLast.reverse := by
      cases hs : (liftGroupWalk α c g).support using List.reverseRecOn with
      | nil => exact (Walk.support_ne_nil _ hs).elim
      | append_singleton l a => simp
    rw [htr, List.nodup_reverse]; exact h2
  have cycle_tail_at_u : ∀ (c : G.Walk u u) (hc : c.IsCycle) (g : Γ) {x : V × Γ},
      x ∈ (liftGroupWalk α c g).support.tail → x.1 = u → x.2 = g * walkVol α c := by
    intro c hc g x hx hxu
    have hnd : ((liftGroupWalk α c g).support.tail.map Prod.fst).Nodup := by
      rw [liftGroupWalk_support_tail_map_fst]; exact hc.support_nodup
    have hend : (u, g * walkVol α c) ∈ (liftGroupWalk α c g).support.tail :=
      end_mem_support_tail_of_pos (liftGroupWalk α c g) (by rw [liftGroupWalk_length]; have := hc.three_le_length; omega)
    exact congrArg Prod.snd (eq_of_nodup_map hnd hx hend hxu)
  have cycle_rev_tail_at_u : ∀ (c : G.Walk u u) (hc : c.IsCycle) (g : Γ) {x : V × Γ},
      x ∈ (liftGroupWalk α c g).reverse.support.tail → x.1 = u → x.2 = g := by
    intro c hc g x hx hxu
    have hnd : ((liftGroupWalk α c g).reverse.support.tail.map Prod.fst).Nodup := by
      rw [List.map_tail, Walk.support_reverse, List.map_reverse, liftGroupWalk_support_map_fst,
        ← Walk.support_reverse]
      exact hc.reverse.support_nodup
    have hend : (u, g) ∈ (liftGroupWalk α c g).reverse.support.tail :=
      end_mem_support_tail_of_pos (liftGroupWalk α c g).reverse (by rw [Walk.length_reverse, liftGroupWalk_length]; have := hc.three_le_length; omega)
    exact congrArg Prod.snd (eq_of_nodup_map hnd hx hend hxu)
  have cycle_tail_rev_disj : ∀ (c : G.Walk u u) (hc : c.IsCycle) {g₁ g₂ : Γ},
      g₁ ≠ g₂ → g₁ * walkVol α c ≠ g₂ →
      ∀ x ∈ (liftGroupWalk α c g₁).support.tail, x ∉ (liftGroupWalk α c g₂).reverse.support.tail := by
    intro c hc g₁ g₂ hne1 hne2 x hx1 hx2
    by_cases hxu : x.1 = u
    · exact hne2 ((cycle_tail_at_u c hc g₁ hx1 hxu).symm.trans (cycle_rev_tail_at_u c hc g₂ hx2 hxu))
    · have hx2_supp := mem_support_of_mem_reverse_tail hx2
      have hx2_tail : x ∈ (liftGroupWalk α c g₂).support.tail :=
        mem_support_tail_of_ne_start (liftGroupWalk α c g₂) hx2_supp (fun h => hxu (congrArg Prod.fst h))
      exact liftGroupWalk_cycle_tail_disjoint_of_ne α c hc hne1 x hx1 hx2_tail
  have fst_supp : ∀ (c : G.Walk u u) (g : Γ) {x},
      x ∈ (liftGroupWalk α c g).support → x.1 ∈ c.support := by
    intro c g x hx
    rw [← liftGroupWalk_support_map_fst α c g]; exact List.mem_map_of_mem hx
  by_cases hw1 : w1 = 1
  · obtain ⟨w, hwc, hwl⟩ := group_cover_zero_voltage_cycle_lifts G α c1 hc1 hw1
    exact ⟨w, hwc, Or.inl hwl⟩
  · by_cases hw2 : w2 = 1
    · obtain ⟨w, hwc, hwl⟩ := group_cover_zero_voltage_cycle_lifts G α c2 hc2 hw2
      exact ⟨w, hwc, Or.inr (Or.inl hwl)⟩
    · by_cases hw12 : w1 = w2
      · -- c1 · c2⁻¹ has voltage w1 * w2⁻¹ = 1
        let s1 : (GroupVoltageLift G α).Walk (u, 1) (u, w1) :=
          Walk.copy (liftGroupWalk α c1 1) rfl (by simp [w1])
        let s2 : (GroupVoltageLift G α).Walk (u, w1) (u, 1) :=
          Walk.copy (liftGroupWalk α c2 1).reverse (by simp [w2, hw12]) rfl
        let w : (GroupVoltageLift G α).Walk (u, 1) (u, 1) := s1.append s2
        refine ⟨w, ?_, Or.inr (Or.inr (Or.inl (by
          simp only [w, s1, s2, Walk.length_append, Walk.length_copy, Walk.length_reverse,
            liftGroupWalk_length])))⟩
        apply isCycle_of_length_ge_three_nodup (by
          simp only [w, s1, s2, Walk.length_append, Walk.length_copy, Walk.length_reverse,
            liftGroupWalk_length]; omega)
        rw [walk_append_support_tail]
        simp only [s1, s2, Walk.support_copy]
        apply nodup_append_of_disj (cycle_tail_nodup c1 hc1 1) (cycle_rev_tail_nodup c2 hc2 1)
        intro x h1 h2
        have hxu := hdisj x.1 (fst_supp c1 1 (mem_support_of_mem_tail h1))
          (fst_supp c2 1 (mem_support_of_mem_reverse_tail h2))
        have e1 := cycle_tail_at_u c1 hc1 1 h1 hxu
        have e2 := cycle_rev_tail_at_u c2 hc2 1 h2 hxu
        exact hw1 (by simpa [w1] using e1.symm.trans e2)
      · by_cases hwprod : w1 * w2 = 1
        · -- c1 · c2 has voltage w1 * w2 = 1
          let s1 : (GroupVoltageLift G α).Walk (u, 1) (u, w1) :=
            Walk.copy (liftGroupWalk α c1 1) rfl (by simp [w1])
          let s2 : (GroupVoltageLift G α).Walk (u, w1) (u, 1) :=
            Walk.copy (liftGroupWalk α c2 w1) rfl (by simp [w2, hwprod])
          let w : (GroupVoltageLift G α).Walk (u, 1) (u, 1) := s1.append s2
          refine ⟨w, ?_, Or.inr (Or.inr (Or.inl (by
            simp only [w, s1, s2, Walk.length_append, Walk.length_copy, liftGroupWalk_length])))⟩
          apply isCycle_of_length_ge_three_nodup (by
            simp only [w, s1, s2, Walk.length_append, Walk.length_copy, liftGroupWalk_length]; omega)
          rw [walk_append_support_tail]
          simp only [s1, s2, Walk.support_copy]
          apply nodup_append_of_disj (cycle_tail_nodup c1 hc1 1) (cycle_tail_nodup c2 hc2 w1)
          intro x h1 h2
          have hxu := hdisj x.1 (fst_supp c1 1 (mem_support_of_mem_tail h1))
            (fst_supp c2 w1 (mem_support_of_mem_tail h2))
          have e1 := cycle_tail_at_u c1 hc1 1 h1 hxu
          have e2 := cycle_tail_at_u c2 hc2 w1 h2 hxu
          exact hw1 (by simpa [w1, w2, hwprod] using e1.symm.trans e2)
        · -- Commutator c1 · c2 · c1⁻¹ · c2⁻¹ lifts to a simple cycle of length 2*(L1+L2)!
          let s1 : (GroupVoltageLift G α).Walk (u, 1) (u, w1) :=
            Walk.copy (liftGroupWalk α c1 1) rfl (by simp [w1])
          let s2 : (GroupVoltageLift G α).Walk (u, w1) (u, w1 * w2) :=
            Walk.copy (liftGroupWalk α c2 w1) rfl (by simp [w2])
          let s3 : (GroupVoltageLift G α).Walk (u, w1 * w2) (u, w2) :=
            Walk.copy (liftGroupWalk α c1 w2).reverse (by simp [w1, mul_comm]) rfl
          let s4 : (GroupVoltageLift G α).Walk (u, w2) (u, 1) :=
            Walk.copy (liftGroupWalk α c2 1).reverse (by simp [w2]) rfl
          let w : (GroupVoltageLift G α).Walk (u, 1) (u, 1) :=
            s1.append (s2.append (s3.append s4))
          have hlen : w.length = 2 * (c1.length + c2.length) := by
            simp only [w, s1, s2, s3, s4, Walk.length_append, Walk.length_copy,
              Walk.length_reverse, liftGroupWalk_length]; omega
          refine ⟨w, ?_, Or.inr (Or.inr (Or.inr hlen))⟩
          apply isCycle_of_length_ge_three_nodup (by omega)
          have htail : w.support.tail =
              (liftGroupWalk α c1 1).support.tail ++
              (liftGroupWalk α c2 w1).support.tail ++
              (liftGroupWalk α c1 w2).reverse.support.tail ++
              (liftGroupWalk α c2 1).reverse.support.tail := by
            simp only [w, s1, s2, s3, s4, walk_append_support_tail, Walk.support_copy,
              List.append_assoc]
          rw [htail]
          have h12_nd := nodup_append_of_disj (cycle_tail_nodup c1 hc1 1) (cycle_tail_nodup c2 hc2 w1) (by
            intro x h1 h2
            have hxu := hdisj x.1 (fst_supp c1 1 (mem_support_of_mem_tail h1))
              (fst_supp c2 w1 (mem_support_of_mem_tail h2))
            have e1 := cycle_tail_at_u c1 hc1 1 h1 hxu
            have e2 := cycle_tail_at_u c2 hc2 w1 h2 hxu
            exact hw2 (left_eq_mul.mp (by simpa [w1, w2] using e1.symm.trans e2)))
          have h123_nd := nodup_append_of_disj h12_nd (cycle_rev_tail_nodup c1 hc1 w2) (by
            intro x hx h3; simp only [List.mem_append] at hx
            rcases hx with h1 | h2
            · exact cycle_tail_rev_disj c1 hc1 (Ne.symm hw2) (by simpa [w1] using hw12) x h1 h3
            · have hxu := hdisj x.1 (fst_supp c1 w2 (mem_support_of_mem_reverse_tail h3))
                (fst_supp c2 w1 (mem_support_of_mem_tail h2))
              have e2 := cycle_tail_at_u c2 hc2 w1 h2 hxu
              have e3 := cycle_rev_tail_at_u c1 hc1 w2 h3 hxu
              exact hw1 (mul_right_cancel (by simpa [w2] using e2.symm.trans e3)))
          exact nodup_append_of_disj h123_nd (cycle_rev_tail_nodup c2 hc2 1) (by
            intro x hx h4; simp only [List.mem_append] at hx
            rcases hx with (h1 | h2) | h3
            · have hxu := hdisj x.1 (fst_supp c1 1 (mem_support_of_mem_tail h1))
                (fst_supp c2 1 (mem_support_of_mem_reverse_tail h4))
              have e1 := cycle_tail_at_u c1 hc1 1 h1 hxu
              have e4 := cycle_rev_tail_at_u c2 hc2 1 h4 hxu
              exact hw1 (by simpa [w1] using e1.symm.trans e4)
            · exact cycle_tail_rev_disj c2 hc2 hw1 hwprod x h2 h4
            · have hxu := hdisj x.1 (fst_supp c1 w2 (mem_support_of_mem_reverse_tail h3))
                (fst_supp c2 1 (mem_support_of_mem_reverse_tail h4))
              exact hw2 ((cycle_rev_tail_at_u c1 hc1 w2 h3 hxu).symm.trans
                (cycle_rev_tail_at_u c2 hc2 1 h4 hxu)))

/-- Theorem 13 (Universal Arbitrary-Graph Power-of-Two Figure-Eight Lifting):
For ANY simple graph `G` with a `(2^k, 2^k)` figure-eight (`k ≥ 2`) and ANY abelian group `Γ`
(finite or infinite, even or odd), `GroupVoltageLift G α` unconditionally satisfies `HasPower`. -/
theorem abelian_cover_figure_eight_pow2 {V Γ : Type*} [CommGroup Γ]
    (G : SimpleGraph V) (α : GroupVoltage V Γ) {u : V} (k : ℕ) (hk : 2 ≤ k)
    (c1 c2 : G.Walk u u) (hc1 : c1.IsCycle) (hc2 : c2.IsCycle)
    (hl1 : c1.length = 2 ^ k) (hl2 : c2.length = 2 ^ k)
    (hdisj : ∀ x, x ∈ c1.support → x ∈ c2.support → x = u) :
    HasPower (GroupVoltageLift G α) := by
  obtain ⟨w, hwc, hwl⟩ := abelian_cover_figure_eight_dichotomy G α c1 c2 hc1 hc2 hdisj
  rcases hwl with h | h | h | h
  · exact ⟨k, (u, 1), w, hk, hwc, h.trans hl1⟩
  · exact ⟨k, (u, 1), w, hk, hwc, h.trans hl2⟩
  · refine ⟨k + 1, (u, 1), w, by omega, hwc, ?_⟩
    rw [h, hl1, hl2, pow_succ]; ring
  · refine ⟨k + 2, (u, 1), w, by omega, hwc, ?_⟩
    rw [h, hl1, hl2, pow_add]; norm_num; ring

end E64Wave9Agent3
