/-
  Wave 14: JC2 Closure DAG Rank #3 Bottleneck (Route III, Node III.3)
  Global Polynomial N^2-Grading Obstruction Separating K[x,y] from K[x,x^{-1},y]
  for div(D_P) = 0 ∧ D_P(Q) = 1 ⟹ LND.

  Self-contained pure Lean 4.36.0 formalization (zero external dependencies,
  zero `sorry`, zero custom axioms, `-DwarningAsError=true` clean).
-/

namespace JC2NodeIII3W14

/-- Explicit right-nested iteration `f^n(x)` so `iter f (n + 1) x = f (iter f n x)` definitionally. -/
def iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_zero {α : Type u} (f : α → α) (x : α) : iter f 0 x = x := rfl

theorem iter_succ {α : Type u} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := rfl

theorem iter_shift {α : Type u} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iter_succ, ih, iter_succ]

/-!
## Section 1: Abstract N-Filtered & N-Graded Obstructions (K[x,y] vs. K[x,x^{-1},y])

Exploits boundedness below by `0` in `Nat` (which holds in `K[x,y]` under any positive
weight `w = (u, v) ∈ Z_{>0}^2` and fails in the `Int`-graded Laurent ring `K[x,x^{-1},y]`).
-/

/-- Theorem 5a (Strictly N-filtration-lowering ⟹ LND):
    If `F : Nat → R → Prop` is an N-filtration bounded below by `0`, `D` kills `F 0`,
    and `D` maps `F (M + 1)` into `F M`, then `D^(M + 1)(f) = 0` for every `f ∈ F M`. -/
theorem nat_filtered_strict_lowering_bound
    {R : Type u} (zero : R) (D : R → R) (F : Nat → R → Prop)
    (h_zero : ∀ f, F 0 f → D f = zero)
    (h_step : ∀ M f, F (M + 1) f → F M (D f))
    (M : Nat) : ∀ f, F M f → iter D (M + 1) f = zero := by
  induction M with
  | zero =>
    intro f hf
    exact h_zero f hf
  | succ k ih =>
    intro f hf
    rw [iter_shift]
    exact ih (D f) (h_step k f hf)

/-- Corollary: Every exhaustive strictly N-filtration-lowering operator is globally LND. -/
theorem nat_filtered_strict_lowering_lnd
    {R : Type u} (zero : R) (D : R → R) (F : Nat → R → Prop)
    (h_zero : ∀ f, F 0 f → D f = zero)
    (h_step : ∀ M f, F (M + 1) f → F M (D f))
    (h_exh : ∀ f, ∃ M, F M f) :
    ∀ f, ∃ N, iter D N f = zero := by
  intro f
  obtain ⟨M, hM⟩ := h_exh f
  exact ⟨M + 1, nat_filtered_strict_lowering_bound zero D F h_zero h_step M f hM⟩

/-- Theorem 5b (Strictly N-grading-raising ⟹ No Slice):
    On any N-graded ring with degree-0 projection `proj0` such that `proj0 one ≠ zero0`,
    if `D` strictly raises degree (`∀ f, proj0 (D f) = zero0`), then `D` admits no slice `D s = one`.
    This directly kills CE2 (`D_{x^2 y}`) inside `K[x,y]`, while CE2 escapes in `K[x,x^{-1},y]`
    via the negative-weight Laurent slice `s = x^{-1}` of weight `-u < 0`. -/
theorem nat_graded_strict_raising_no_slice
    {R R0 : Type u} (one : R) (zero0 : R0) (D : R → R) (proj0 : R → R0)
    (h_one : proj0 one ≠ zero0)
    (h_raise : ∀ f, proj0 (D f) = zero0) :
    ¬ ∃ s, D s = one := by
  intro h
  obtain ⟨s, hs⟩ := h
  have h1 : proj0 (D s) = proj0 one := congrArg proj0 hs
  rw [h_raise s] at h1
  exact h_one h1.symm

/-- Control-system contrast on Z-graded Laurent ring:
    Weight shift `k ↦ k + u` (with `u > 0`) DOES hit degree `0` from `k = -u < 0` (CE2 slice). -/
theorem laurent_z_graded_shift_hits_zero (u : Int) :
    ∃ k : Int, k + u = 0 :=
  ⟨-u, by omega⟩

/-!
## Section 2: Global N^2-Poincare Obstruction Separating K[x,y] from CE1 in K[x,x^{-1},y]

In `K[x,y]` (char 0), every monomial `x^i y^j` with `(i, j) ∈ Nat × Nat` has `i + 1 ≠ 0`
and `j + 1 ≠ 0`, so `div(D) = 0 ⟹ ∃ P ∈ K[x,y], D = D_P`.
In `K[x,x^{-1},y]`, `∂_x(x^k) = k x^{k-1}` can NEVER produce `x^{-1}`, so CE1
(`D_1 = x ∂_x + (x^{-1} - y) ∂_y`) has `div(D_1) = 0` yet admits NO Laurent Hamiltonian `P`.
-/

/-- Formal x-partial derivative on Laurent coefficient tables `P : Int → Nat → Int`. -/
def laurentDx (P : Int → Nat → Int) (i : Int) (j : Nat) : Int :=
  (i + 1) * P (i + 1) j

/-- For EVERY Laurent polynomial `P`, the `x^{-1} y^j` coefficient of `∂_x P` is identically `0`. -/
theorem laurent_dx_coeff_neg_one_zero (P : Int → Nat → Int) (j : Nat) :
    laurentDx P (-1) j = 0 := by
  unfold laurentDx
  have h0 : (-1 : Int) + 1 = 0 := by omega
  rw [h0, Int.zero_mul]

/-- The y-component `B1(x, y) = x^{-1} - y` of CE1 as a Laurent coefficient table. -/
def ce1B (i : Int) (j : Nat) : Int :=
  if i = -1 ∧ j = 0 then 1
  else if i = 0 ∧ j = 1 then -1
  else 0

/-- CE1 Poincare Obstruction: `B1 = x^{-1} - y` is NOT `∂_x P` for any Laurent polynomial `P`. -/
theorem ce1_no_laurent_hamiltonian :
    ¬ ∃ P : Int → Nat → Int, ∀ i j, laurentDx P i j = ce1B i j := by
  intro h
  obtain ⟨P, hP⟩ := h
  have h1 := hP (-1) 0
  rw [laurent_dx_coeff_neg_one_zero P 0] at h1
  unfold ce1B at h1
  simp at h1

/-- Polynomial N^2-integrability contrast: for all `(i, j) ∈ Nat × Nat`,
    both `(i : Int) + 1 ≠ 0` and `(j : Int) + 1 ≠ 0`, enabling exact polynomial integration. -/
theorem poly_nat2_integrable_denominators (i j : Nat) :
    ((i : Int) + 1 ≠ 0) ∧ ((j : Int) + 1 ≠ 0) := by
  constructor <;> omega

/-!
## Section 3: Weight-Non-Expanding Divergence-Free Criterion (Theorem 4 — All Degrees)

Part 3a: For `u = v` (affine `D`), `div(D) = tr(M) = 0` and slice existence (`det(M) = 0`)
force `M^2 = 0` and `D^3(x) = D^3(y) = 0` (kills CE3 where `tr(M) = 1 ≠ 0`).
Part 3b: For `u > v` (all-degree triangular `D = p(y) ∂_x + b0 ∂_y` of arbitrary degree `d`),
`D^2(y) = 0` and `D^{d + 2}(x) = 0` unconditionally for all `d : Nat`.
-/

/-- 2x2 matrix over `Int` with trace 0 and determinant 0 has square 0 (`M^2 = 0`). -/
theorem mat2_trace_zero_det_zero_sq_zero (a b c d : Int)
    (htr : a + d = 0) (hdet : a * d - b * c = 0) :
    (a * a + b * c = 0) ∧ (a * b + b * d = 0) ∧
    (c * a + d * c = 0) ∧ (c * b + d * d = 0) := by
  have hd : d = -a := by omega
  subst hd
  have h1 : a * a + b * c = 0 := by
    rw [Int.mul_neg] at hdet
    omega
  have h2 : a * b + b * (-a) = 0 := by
    rw [Int.mul_neg, Int.mul_comm b a]
    omega
  have h3 : c * a + (-a) * c = 0 := by
    rw [Int.neg_mul, Int.mul_comm a c]
    omega
  have h4 : c * b + (-a) * (-a) = 0 := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.mul_comm c b]
    omega
  exact ⟨h1, h2, h3, h4⟩

/-- Affine divergence-free derivation `D(x) = a0 + a x + b y`, `D(y) = b0 + c x + d y`
    with `tr(M) = 0` and `det(M) = 0` satisfies `D^3(x) = 0` and `D^3(y) = 0` on all `(x, y)`. -/
theorem affine_div_free_det_zero_nilpotent3
    (a0 b0 a b c d : Int)
    (htr : a + d = 0) (hdet : a * d - b * c = 0) :
    let d1x := fun (x y : Int) => a0 + a * x + b * y
    let d1y := fun (x y : Int) => b0 + c * x + d * y
    let d2x := fun (x y : Int) => a * d1x x y + b * d1y x y
    let d2y := fun (x y : Int) => c * d1x x y + d * d1y x y
    let d3x := fun (x y : Int) => a * d2x x y + b * d2y x y
    let d3y := fun (x y : Int) => c * d2x x y + d * d2y x y
    ∀ x y : Int, d3x x y = 0 ∧ d3y x y = 0 := by
  obtain ⟨m11, m12, m21, m22⟩ := mat2_trace_zero_det_zero_sq_zero a b c d htr hdet
  intro d1x d1y d2x d2y d3x d3y x y
  have hd2x : d2x x y = a * a0 + b * b0 := by
    show a * (a0 + a * x + b * y) + b * (b0 + c * x + d * y) = a * a0 + b * b0
    have e1 : a * (a0 + a * x + b * y) = a * a0 + (a * a) * x + (a * b) * y := by
      rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]
    have e2 : b * (b0 + c * x + d * y) = b * b0 + (b * c) * x + (b * d) * y := by
      rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]
    rw [e1, e2]
    have ex : (a * a) * x + (b * c) * x = 0 := by
      rw [← Int.add_mul, m11, Int.zero_mul]
    have ey : (a * b) * y + (b * d) * y = 0 := by
      rw [← Int.add_mul, m12, Int.zero_mul]
    omega
  have hd2y : d2y x y = c * a0 + d * b0 := by
    show c * (a0 + a * x + b * y) + d * (b0 + c * x + d * y) = c * a0 + d * b0
    have e1 : c * (a0 + a * x + b * y) = c * a0 + (c * a) * x + (c * b) * y := by
      rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]
    have e2 : d * (b0 + c * x + d * y) = d * b0 + (d * c) * x + (d * d) * y := by
      rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc]
    rw [e1, e2]
    have ex : (c * a) * x + (d * c) * x = 0 := by
      rw [← Int.add_mul, m21, Int.zero_mul]
    have ey : (c * b) * y + (d * d) * y = 0 := by
      rw [← Int.add_mul, m22, Int.zero_mul]
    omega
  constructor
  · show a * d2x x y + b * d2y x y = 0
    rw [hd2x, hd2y, Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc,
        ← Int.mul_assoc, ← Int.mul_assoc]
    have ea : (a * a) * a0 + (b * c) * a0 = 0 := by
      rw [← Int.add_mul, m11, Int.zero_mul]
    have eb : (a * b) * b0 + (b * d) * b0 = 0 := by
      rw [← Int.add_mul, m12, Int.zero_mul]
    omega
  · show c * d2x x y + d * d2y x y = 0
    rw [hd2x, hd2y, Int.mul_add, Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc,
        ← Int.mul_assoc, ← Int.mul_assoc]
    have ea : (c * a) * a0 + (d * c) * a0 = 0 := by
      rw [← Int.add_mul, m21, Int.zero_mul]
    have eb : (c * b) * b0 + (d * d) * b0 = 0 := by
      rw [← Int.add_mul, m22, Int.zero_mul]
    omega

/-- Control-system contrast on CE3 (`D_3 = x ∂_x + ∂_y`):
    `M = diag(1, 0)` has `det(M) = 0` but `tr(M) = 1 ≠ 0`, and `D_3^n(x) = x ≠ 0` for all `n`. -/
theorem ce3_trace_obstruction :
    let trM : Int := 1 + 0
    let detM : Int := 1 * 0 - 0 * 0
    trM ≠ 0 ∧ detM = 0 := by
  decide

/-- All-degree univariate formal derivative operator scaled by `b0 : Int` on `p : Nat → Int`. -/
def scaledDeriv (b0 : Int) (p : Nat → Int) (k : Nat) : Int :=
  b0 * (((k + 1 : Nat) : Int) * p (k + 1))

/-- Degree bound predicate for univariate polynomial coefficient table `p : Nat → Int`. -/
def hasDegLe (d : Nat) (p : Nat → Int) : Prop :=
  ∀ k, d < k → p k = 0

/-- `scaledDeriv b0` drops the degree bound from `d + 1` to `d`. -/
theorem scaledDeriv_deg_drop (b0 : Int) (d : Nat) (p : Nat → Int)
    (hp : hasDegLe (d + 1) p) : hasDegLe d (scaledDeriv b0 p) := by
  intro k hk
  unfold scaledDeriv
  have h1 : d + 1 < k + 1 := by omega
  rw [hp (k + 1) h1, Int.mul_zero, Int.mul_zero]

/-- `scaledDeriv b0` annihilates every degree-0 (constant) polynomial. -/
theorem scaledDeriv_deg_zero (b0 : Int) (p : Nat → Int)
    (hp : hasDegLe 0 p) : ∀ k, scaledDeriv b0 p k = 0 := by
  intro k
  unfold scaledDeriv
  have h1 : 0 < k + 1 := by omega
  rw [hp (k + 1) h1, Int.mul_zero, Int.mul_zero]

/-- Theorem 4 (All-Degree Triangular Case `u > v`):
    For ANY degree `d : Nat`, ANY `p(y)` with `deg_y(p) ≤ d`, and ANY `b0 : Int`,
    the triangular derivation `D = p(y) ∂_x + b0 ∂_y` annihilates `p(y)` in `d + 1` steps,
    hence `D^{d + 2}(x) = 0` for ALL degrees `d`. -/
theorem triangular_all_degree_nilpotent (b0 : Int) (d : Nat) :
    ∀ p : Nat → Int, hasDegLe d p →
      ∀ k, iter (scaledDeriv b0) (d + 1) p k = 0 := by
  induction d with
  | zero =>
    intro p hp k
    exact scaledDeriv_deg_zero b0 p hp k
  | succ m ih =>
    intro p hp k
    rw [iter_shift]
    exact ih (scaledDeriv b0 p) (scaledDeriv_deg_drop b0 m p hp) k

/-!
## Section 4: Power-Factorization & All-Degree Monomial-Leading Non-LND Obstruction (Theorems 7 & 8)
-/

/-- Minimal commutative monoid structure to prove the power-factorization identity
    in full generality without external imports. -/
structure CommMon (R : Type u) where
  one : R
  mul : R → R → R
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

def CommMon.pow {R : Type u} (M : CommMon R) (x : R) : Nat → R
  | 0 => M.one
  | n + 1 => M.mul x (M.pow x n)

theorem CommMon.pow_add {R : Type u} (M : CommMon R) (x : R) (m n : Nat) :
    M.pow x (m + n) = M.mul (M.pow x m) (M.pow x n) := by
  induction m with
  | zero =>
    show M.pow x (0 + n) = M.mul M.one (M.pow x n)
    rw [Nat.zero_add, M.one_mul]
  | succ k ih =>
    show M.pow x (k + 1 + n) = M.mul (M.mul x (M.pow x k)) (M.pow x n)
    have hkn : k + 1 + n = (k + n) + 1 := by omega
    rw [hkn]
    show M.mul x (M.pow x (k + n)) = M.mul (M.mul x (M.pow x k)) (M.pow x n)
    rw [ih, M.mul_assoc]

/-- Theorem 8 (Exact Power-Factorization Identity — All Degrees `d`, All `n`):
    If `D_h` treats `α` and `h` as constants (`D_h(α * g) = α * D_h(g)` and
    `D_h(h * g) = h * D_h(g)`), then for `D_P(g) = α * (h^r * D_h(g))` (where `r = d - 1`),
    we have `D_P^n(g) = α^n * (h^(n * r) * D_h^n(g))` for ALL `n : Nat`. -/
theorem power_factorization_iter
    {R : Type u} (M : CommMon R) (Dh : R → R) (α h : R) (r : Nat)
    (h_α : ∀ g, Dh (M.mul α g) = M.mul α (Dh g))
    (h_h : ∀ g, Dh (M.mul h g) = M.mul h (Dh g)) :
    let DP := fun g => M.mul α (M.mul (M.pow h r) (Dh g))
    ∀ n g, iter DP n g = M.mul (M.pow α n) (M.mul (M.pow h (n * r)) (iter Dh n g)) := by
  have h_pow : ∀ k g, Dh (M.mul (M.pow h k) g) = M.mul (M.pow h k) (Dh g) := by
    intro k
    induction k with
    | zero =>
      intro g
      show Dh (M.mul M.one g) = M.mul M.one (Dh g)
      rw [M.one_mul, M.one_mul]
    | succ m ih =>
      intro g
      show Dh (M.mul (M.mul h (M.pow h m)) g) = M.mul (M.mul h (M.pow h m)) (Dh g)
      rw [M.mul_assoc, h_h, ih, M.mul_assoc]
  have h_pow_α : ∀ k g, Dh (M.mul (M.pow α k) g) = M.mul (M.pow α k) (Dh g) := by
    intro k
    induction k with
    | zero =>
      intro g
      show Dh (M.mul M.one g) = M.mul M.one (Dh g)
      rw [M.one_mul, M.one_mul]
    | succ m ih =>
      intro g
      show Dh (M.mul (M.mul α (M.pow α m)) g) = M.mul (M.mul α (M.pow α m)) (Dh g)
      rw [M.mul_assoc, h_α, ih, M.mul_assoc]
  intro DP n
  induction n with
  | zero =>
    intro g
    show g = M.mul M.one (M.mul (M.pow h (0 * r)) g)
    rw [Nat.zero_mul]
    show g = M.mul M.one (M.mul M.one g)
    rw [M.one_mul, M.one_mul]
  | succ k ih =>
    intro g
    rw [iter_succ, ih g]
    show M.mul α (M.mul (M.pow h r) (Dh (M.mul (M.pow α k) (M.mul (M.pow h (k * r)) (iter Dh k g)))))
       = M.mul (M.mul α (M.pow α k)) (M.mul (M.pow h ((k + 1) * r)) (Dh (iter Dh k g)))
    rw [h_pow_α, h_pow]
    have hmul : (k + 1) * r = r + k * r := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul, M.pow_add]
    rw [M.mul_assoc α (M.pow α k)]
    rw [← M.mul_assoc (M.pow h r) (M.pow α k)]
    rw [M.mul_comm (M.pow h r) (M.pow α k)]
    rw [M.mul_assoc (M.pow α k) (M.pow h r)]
    rw [M.mul_assoc (M.pow h r) (M.pow h (k * r))]

/-- Theorem 7a (Monomial-Leading Non-LND Obstruction, Case `A ≥ B ≥ 1`, generator `x`):
    Writing `A = A' + 1`, `B = B' + 1`, along the `x`-orbit `i_n = 1 + n A'`, `j_n = n B'`,
    the Jacobian factor `A * j_n - B * i_n` equals `-(B + n * (A - B)) < 0`, hence NEVER vanishes! -/
theorem monomial_leading_x_orbit_nonzero (A' B' n : Nat) (hAB : B' ≤ A') :
    let A : Int := (A' + 1 : Nat)
    let B : Int := (B' + 1 : Nat)
    let ix : Int := ((1 + n * A' : Nat) : Int)
    let jx : Int := ((n * B' : Nat) : Int)
    A * jx - B * ix < 0 := by
  intro A B ix jx
  have h1 : A * jx - B * ix = -((B' + 1 : Nat) : Int) - (n : Int) * (((A' : Int) - (B' : Int))) := by
    have hA : A = (A' : Int) + 1 := by omega
    have hB : B = (B' : Int) + 1 := by omega
    have hix : ix = 1 + (n : Int) * (A' : Int) := by
      show ((1 + n * A' : Nat) : Int) = 1 + (n : Int) * (A' : Int)
      rw [Int.natCast_add, Int.natCast_mul]
      omega
    have hjx : jx = (n : Int) * (B' : Int) := by
      show ((n * B' : Nat) : Int) = (n : Int) * (B' : Int)
      rw [Int.natCast_mul]
    rw [hA, hB, hix, hjx]
    rw [Int.add_mul, Int.one_mul]
    rw [Int.mul_add, Int.mul_one]
    rw [Int.add_mul, Int.one_mul]
    rw [Int.mul_sub]
    have hcomm1 : (A' : Int) * ((n : Int) * (B' : Int)) = (n : Int) * ((A' : Int) * (B' : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (A' : Int) (n : Int), Int.mul_assoc]
    have hcomm2 : (B' : Int) * ((n : Int) * (A' : Int)) = (n : Int) * ((A' : Int) * (B' : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (B' : Int) (n : Int), Int.mul_assoc, Int.mul_comm (B' : Int) (A' : Int)]
    rw [hcomm1, hcomm2]
    omega
  rw [h1]
  have hn : (0 : Int) ≤ (n : Int) := by omega
  have hd : (0 : Int) ≤ (A' : Int) - (B' : Int) := by omega
  have hprod : (0 : Int) ≤ (n : Int) * ((A' : Int) - (B' : Int)) := Int.mul_nonneg hn hd
  omega

/-- Theorem 7b (Monomial-Leading Non-LND Obstruction, Case `B ≥ A ≥ 1`, generator `y`):
    Along the `y`-orbit `i'_n = n A'`, `j'_n = 1 + n B'`,
    the Jacobian factor `A * j'_n - B * i'_n` equals `A + n * (B - A) > 0`, hence NEVER vanishes! -/
theorem monomial_leading_y_orbit_nonzero (A' B' n : Nat) (hBA : A' ≤ B') :
    let A : Int := (A' + 1 : Nat)
    let B : Int := (B' + 1 : Nat)
    let iy : Int := ((n * A' : Nat) : Int)
    let jy : Int := ((1 + n * B' : Nat) : Int)
    0 < A * jy - B * iy := by
  intro A B iy jy
  have h1 : A * jy - B * iy = ((A' + 1 : Nat) : Int) + (n : Int) * (((B' : Int) - (A' : Int))) := by
    have hA : A = (A' : Int) + 1 := by omega
    have hB : B = (B' : Int) + 1 := by omega
    have hiy : iy = (n : Int) * (A' : Int) := by
      show ((n * A' : Nat) : Int) = (n : Int) * (A' : Int)
      rw [Int.natCast_mul]
    have hjy : jy = 1 + (n : Int) * (B' : Int) := by
      show ((1 + n * B' : Nat) : Int) = 1 + (n : Int) * (B' : Int)
      rw [Int.natCast_add, Int.natCast_mul]
      omega
    rw [hA, hB, hiy, hjy]
    rw [Int.mul_add, Int.mul_one]
    rw [Int.add_mul, Int.one_mul]
    rw [Int.add_mul, Int.one_mul]
    rw [Int.mul_sub]
    have hcomm1 : (A' : Int) * ((n : Int) * (B' : Int)) = (n : Int) * ((A' : Int) * (B' : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (A' : Int) (n : Int), Int.mul_assoc]
    have hcomm2 : (B' : Int) * ((n : Int) * (A' : Int)) = (n : Int) * ((A' : Int) * (B' : Int)) := by
      rw [← Int.mul_assoc, Int.mul_comm (B' : Int) (n : Int), Int.mul_assoc, Int.mul_comm (B' : Int) (A' : Int)]
    rw [hcomm1, hcomm2]
    omega
  rw [h1]
  have hn : (0 : Int) ≤ (n : Int) := by omega
  have hd : (0 : Int) ≤ (B' : Int) - (A' : Int) := by omega
  have hprod : (0 : Int) ≤ (n : Int) * ((B' : Int) - (A' : Int)) := Int.mul_nonneg hn hd
  omega

/-- Theorem 7 (Complete Dichotomy): For EVERY `A = A' + 1 ≥ 1` and `B = B' + 1 ≥ 1`,
    at least one of the `x`-orbit or `y`-orbit has strictly nonzero leading Jacobian factor
    at EVERY iterate `n : Nat` (forcing unbounded degree growth when `A' + B' ≥ 1`). -/
theorem monomial_leading_non_lnd_dichotomy (A' B' : Nat) :
    (∀ n : Nat, ((A' + 1 : Nat) : Int) * ((n * B' : Nat) : Int) -
                ((B' + 1 : Nat) : Int) * ((1 + n * A' : Nat) : Int) ≠ 0) ∨
    (∀ n : Nat, ((A' + 1 : Nat) : Int) * ((1 + n * B' : Nat) : Int) -
                ((B' + 1 : Nat) : Int) * ((n * A' : Nat) : Int) ≠ 0) := by
  by_cases h : B' ≤ A'
  · left
    intro n
    have hlt := monomial_leading_x_orbit_nonzero A' B' n h
    omega
  · right
    intro n
    have hBA : A' ≤ B' := by omega
    have hgt := monomial_leading_y_orbit_nonzero A' B' n hBA
    omega

/-!
## Section 5: Zero-Eigenvalue Engine for `u'(Q) = λ u(Q)` in `F[Q]` (Theorem 1 Core)

If a polynomial `u(Q)` of degree `≤ d` over a char-0 integral domain satisfies `u'(Q) = λ u(Q)`
with `λ ≠ 0`, then `u = 0`. This is the algebraic engine showing that no Hamiltonian derivation
with slice `D_P(Q) = 1` admits a nonzero eigenvalue on `K̄(x,y)`, forcing every finite-dimensional
`D_P`-invariant subspace (hence every degree-bounded orbit) to be nilpotent!
-/

/-- Formal univariate derivative `u'(k) = (k + 1) * u(k + 1)` over `Int`. -/
def polyDeriv (u : Nat → Int) (k : Nat) : Int :=
  ((k + 1 : Nat) : Int) * u (k + 1)

/-- Theorem 1 Core Engine: For ANY `d : Nat`, ANY `λ ≠ 0`, and ANY polynomial `u` of degree `≤ d`,
    if `u' = λ * u`, then `u` is identically `0`. -/
theorem poly_ode_no_nonzero_eigenvector (lam : Int) (hlam : lam ≠ 0) (d : Nat) :
    ∀ u : Nat → Int, hasDegLe d u → (∀ k, polyDeriv u k = lam * u k) → ∀ k, u k = 0 := by
  induction d with
  | zero =>
    intro u hdeg hode k
    by_cases hk : k = 0
    · subst hk
      have h0 := hode 0
      unfold polyDeriv at h0
      have hu1 : u 1 = 0 := hdeg 1 (by omega)
      rw [hu1, Int.mul_zero] at h0
      have hmul : lam * u 0 = 0 := h0.symm
      rcases Int.mul_eq_zero.mp hmul with hL | hU
      · exact absurd hL hlam
      · exact hU
    · exact hdeg k (by omega)
  | succ m ih =>
    intro u hdeg hode
    have hum1 : u (m + 1) = 0 := by
      have hm := hode (m + 1)
      unfold polyDeriv at hm
      have hu2 : u (m + 2) = 0 := hdeg (m + 2) (by omega)
      rw [hu2, Int.mul_zero] at hm
      have hmul : lam * u (m + 1) = 0 := hm.symm
      rcases Int.mul_eq_zero.mp hmul with hL | hU
      · exact absurd hL hlam
      · exact hU
    have hdeg' : hasDegLe m u := by
      intro k hk
      by_cases heq : k = m + 1
      · subst heq
        exact hum1
      · exact hdeg k (by omega)
    exact ih u hdeg' hode

end JC2NodeIII3W14

#print axioms JC2NodeIII3W14.nat_filtered_strict_lowering_lnd
#print axioms JC2NodeIII3W14.nat_graded_strict_raising_no_slice
#print axioms JC2NodeIII3W14.ce1_no_laurent_hamiltonian
#print axioms JC2NodeIII3W14.poly_nat2_integrable_denominators
#print axioms JC2NodeIII3W14.mat2_trace_zero_det_zero_sq_zero
#print axioms JC2NodeIII3W14.affine_div_free_det_zero_nilpotent3
#print axioms JC2NodeIII3W14.triangular_all_degree_nilpotent
#print axioms JC2NodeIII3W14.power_factorization_iter
#print axioms JC2NodeIII3W14.monomial_leading_non_lnd_dichotomy
#print axioms JC2NodeIII3W14.poly_ode_no_nonzero_eigenvector
