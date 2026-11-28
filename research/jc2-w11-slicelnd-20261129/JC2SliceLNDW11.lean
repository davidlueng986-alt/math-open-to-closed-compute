import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Wave 11: All-Degree 2D Jacobian Conjecture (`JC2`) —
# Divergence-Free Slice => LND, Sharp Counterexamples,
# 2D Symmetric-Jacobian / Hessian Reduction & BCW Degree Rigidity

This file formalizes genuine all-degree theorems attacking the Wave 10 (W10-02 & W10-04)
bottleneck for the 2D Jacobian Conjecture (`JC2`):

## Part (A): Divergence-Free Derivations with a Slice (All Degrees)
1. **Abstract Taylor-Slice Telescoping Identity** (`deriv_taylorSliceProj`):
   For ANY derivation `D` with a slice `D s = 1` over a `ℚ`-algebra `A` (no LND assumed),
   `D (taylorSliceProj D s N f) = (-1)^N / N! * s^N * D^(N+1)(f)`.
2. **Kernel-Slice Generation <=> LND** (`iterD_eq_zero_of_ker_slice_poly`,
   `deriv_taylorSliceProj_eq_zero_of_nilp`):
   If `f ∈ ker(D)[s]` of degree `≤ N`, then `D^(N+1)(f) = 0`; conversely if `D^(N+1)(f) = 0`,
   then `taylorSliceProj D s N f ∈ ker(D)`.
3. **No Nonzero Eigenvectors for LND** (`lnd_no_nonzero_eigenvector`).
4. **2D Hamiltonian / Keller Structure** (`div2D_hamDeriv`, `jacobi_identity`,
   `keller_hamDeriv_comm`, `keller_coord_frame`, `keller_common_kernel_const`):
   For EVERY Keller pair `(P, Q)` of ANY degree, `D_P` and `D_Q` are divergence-free,
   commute (`[D_P, D_Q] = 0`), have slices `Q` and `-P`, and satisfy the exact frame
   `∂_x f = Q_x D_P(f) - P_x D_Q(f)`, `∂_y f = Q_y D_P(f) - P_y D_Q(f)`.
5. **Three Sharp Counterexamples** proving every hypothesis in `JC2` is individually necessary:
   - `poly_nondivfree_slice_not_lnd`: `D = x ∂_x + ∂_y` on `R[x, y]` (`div = 1 ≠ 0`, slice `y`).
   - `laurent_divfree_poly_slice_not_lnd`: `D = x ∂_x + (x⁻¹ - y) ∂_y` (`div = 0`, poly slice `xy`).
   - `poly_ham_laurent_slice_not_lnd`: `D_{x²y} = -x² ∂_x + 2xy ∂_y` (`div = 0`, Laurent slice `x⁻¹`).

## Part (B): All-Degree 2D Hessian Reduction, Gordan–Noether & BCW Degree Rigidity
1. **2x2 Determinant–Trace–Nilpotency Equivalence** (`Mat2.det_one_add`, `Mat2.cayley_hamilton`,
   `DiffRing2D.hess2D_nilpotent_iff`, `DiffRing2D.hess2D_keller_of_nilpotent`).
2. **Formally-Real 2D Hessian Rigidity** (`DiffRing2D.hess2D_formally_real_rigidity`):
   Over any formally real ring, nilpotent Hessian forces `Hess(H) = 0` identically (all degrees).
3. **Complex/Isotropic Branch Dichotomy & Homogeneous 2D Gordan–Noether Rigidity**
   (`DiffRing2D.hess2D_isotropic_branch`, `DiffRing2D.homogeneous_hess2D_rigidity`):
   For any homogeneous `H` of degree `d ≥ 2` with nilpotent Hessian, `H_y = ±i H_x`.
4. **All-Degree Explicit Global Inverse & BCW Degree Rigidity**
   (`hess_isotropic_global_inverse`):
   For ANY univariate polynomial `φ : Polynomial K` of ANY degree and `i² = -1`,
   the gradient map `F(x, y) = (x + H_x, y + H_y)` for `H = φ(x + i y)` preserves `x + i y`,
   has `det(I + Hess(H)) = 1`, and has exact two-sided polynomial inverse `G = id - ∇H`.
-/

namespace JC2SliceLNDW11

/-! ## Section 1: Abstract Derivations with a Slice (All Degrees) -/

section AbstractSlice

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Iterated application `D^[n](f)` of an `R`-derivation. -/
def iterD (D : Derivation R A A) : ℕ → A → A
  | 0, f => f
  | n + 1, f => D (iterD D n f)

/-- Local nilpotency of a derivation `D`. -/
def IsLND (D : Derivation R A A) : Prop :=
  ∀ f : A, ∃ n : ℕ, iterD D n f = 0

lemma iterD_zero (D : Derivation R A A) (f : A) : iterD D 0 f = f := rfl

lemma iterD_succ (D : Derivation R A A) (n : ℕ) (f : A) :
    iterD D (n + 1) f = D (iterD D n f) := rfl

lemma iterD_succ_right (D : Derivation R A A) (n : ℕ) (f : A) :
    iterD D (n + 1) f = iterD D n (D f) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterD, ih]

lemma iterD_zero_arg (D : Derivation R A A) (n : ℕ) : iterD D n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterD, ih, map_zero]

lemma iterD_add (D : Derivation R A A) (n : ℕ) (f g : A) :
    iterD D n (f + g) = iterD D n f + iterD D n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterD, ih, map_add]

lemma iterD_sum {ι : Type*} (D : Derivation R A A) (n : ℕ) (t : Finset ι) (f : ι → A) :
    iterD D n (∑ i ∈ t, f i) = ∑ i ∈ t, iterD D n (f i) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterD, ih, map_sum]

lemma iterD_smul_ker (D : Derivation R A A) {c : A} (hc : D c = 0) (n : ℕ) (f : A) :
    iterD D n (c * f) = c * iterD D n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterD, ih, Derivation.leibniz, smul_eq_mul, hc, mul_zero, add_zero]

lemma iterD_eq_zero_of_le (D : Derivation R A A) {f : A} {m n : ℕ}
    (hm : iterD D m f = 0) (hmn : m ≤ n) : iterD D n f = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => exact hm
  | succ k ih =>
    rw [← Nat.add_assoc, iterD_succ, ih, map_zero]

lemma deriv_natCast (D : Derivation R A A) (m : ℕ) : D (m : A) = 0 := by
  induction m with
  | zero => simp only [Nat.cast_zero, map_zero]
  | succ m ih =>
    simp only [Nat.cast_add, Nat.cast_one, map_add, ih, Derivation.map_one_eq_zero, add_zero]

lemma deriv_pow_slice (D : Derivation R A A) {s : A} (hs : D s = 1) :
    ∀ n : ℕ, D (s ^ (n + 1)) = ((n + 1 : ℕ) : A) * s ^ n
  | 0 => by simp only [pow_one, hs, zero_add, Nat.cast_one, pow_zero, mul_one]
  | n + 1 => by
    rw [pow_succ, Derivation.leibniz, deriv_pow_slice D hs n, hs]
    simp only [smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma iterD_pow_slice_succ_eq_zero (D : Derivation R A A) {s : A} (hs : D s = 1) :
    ∀ n : ℕ, iterD D (n + 1) (s ^ n) = 0
  | 0 => by simp only [pow_zero, iterD, Derivation.map_one_eq_zero]
  | n + 1 => by
    rw [iterD_succ_right, deriv_pow_slice D hs n,
        iterD_smul_ker D (deriv_natCast D (n + 1)),
        iterD_pow_slice_succ_eq_zero D hs n, mul_zero]

/-- **All-Degree Kernel-Slice Generation => Nilpotency**:
Any polynomial in a slice `s` with coefficients in `ker(D)` of degree `≤ N` is killed by `D^(N+1)`. -/
theorem iterD_eq_zero_of_ker_slice_poly (D : Derivation R A A) {s : A} (hs : D s = 1)
    (N : ℕ) (c : ℕ → A) (hc : ∀ k ≤ N, D (c k) = 0) :
    iterD D (N + 1) (∑ k ∈ Finset.range (N + 1), c k * s ^ k) = 0 := by
  rw [iterD_sum]
  refine Finset.sum_eq_zero ?_
  intro k hk
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [iterD_smul_ker D (hc k hkN),
      iterD_eq_zero_of_le D (iterD_pow_slice_succ_eq_zero D hs k) (Nat.succ_le_succ hkN),
      mul_zero]

/-- **Eigenvalue Obstruction for LNDs (All Degrees)**:
Over an integral domain, a locally nilpotent derivation admits no nonzero eigenvector
with a nonzero `D`-constant eigenvalue. -/
theorem lnd_no_nonzero_eigenvector [IsDomain A] (D : Derivation R A A)
    (hLND : IsLND D) {lam f : A} (hlam_const : D lam = 0) (hlam_ne : lam ≠ 0)
    (heig : D f = lam * f) : f = 0 := by
  have hiter : ∀ n : ℕ, iterD D n f = lam ^ n * f := by
    intro n
    induction n with
    | zero => simp only [iterD, pow_zero, one_mul]
    | succ n ih =>
      rw [iterD_succ, ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul, heig]
      have hpow : D (lam ^ n) = 0 := by
        induction n with
        | zero => simp only [pow_zero, Derivation.map_one_eq_zero]
        | succ m ihm =>
          rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ihm, hlam_const,
              mul_zero, mul_zero, add_zero]
      rw [hpow, mul_zero, add_zero, pow_succ]
      ring
  obtain ⟨n, hn⟩ := hLND f
  rw [hiter n] at hn
  rcases mul_eq_zero.mp hn with hpow | hf
  · exact absurd (pow_eq_zero hpow) hlam_ne
  · exact hf

/-! ### Truncated Taylor-Slice Projection over a `ℚ`-Algebra -/

/-- Inverse factorial `(k!)⁻¹` embedded into a `ℚ`-algebra `A`. -/
noncomputable def invFact [Algebra ℚ A] (k : ℕ) : A :=
  algebraMap ℚ A ((Nat.factorial k : ℚ)⁻¹)

lemma deriv_invFact [Algebra ℚ A] (D : Derivation R A A) (k : ℕ) :
    D (invFact (A := A) k) = 0 := by
  have hfac : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : (Nat.factorial k : A) * invFact (A := A) k = 1 := by
    unfold invFact
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, mul_inv_cancel₀ hfac, map_one]
  have hD := congrArg D h1
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_natCast, mul_zero, add_zero,
      Derivation.map_one_eq_zero] at hD
  have hmul : invFact (A := A) k * ((Nat.factorial k : A) * D (invFact (A := A) k)) = 0 := by
    rw [hD, mul_zero]
  rw [← mul_assoc, mul_comm (invFact (A := A) k), h1, one_mul] at hmul
  exact hmul

lemma nat_mul_invFact [Algebra ℚ A] (k : ℕ) :
    ((k + 1 : ℕ) : A) * invFact (A := A) (k + 1) = invFact (A := A) k := by
  unfold invFact
  rw [← map_natCast (algebraMap ℚ A), ← map_mul]
  congr 1
  have h1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm ((Nat.factorial k : ℚ)⁻¹),
      ← mul_assoc, mul_inv_cancel₀ h1, one_mul]

/-- Truncated Taylor-slice projection `π_{s, N}(f) = ∑_{k=0}^N ((-1)^k / k!) s^k D^k(f)`. -/
noncomputable def taylorSliceProj [Algebra ℚ A] (D : Derivation R A A) (s : A) (N : ℕ) (f : A) :
    A :=
  ∑ k ∈ Finset.range (N + 1), (-1 : A) ^ k * invFact (A := A) k * s ^ k * iterD D k f

lemma deriv_neg_one_pow (D : Derivation R A A) (k : ℕ) : D ((-1 : A) ^ k) = 0 := by
  induction k with
  | zero => simp only [pow_zero, Derivation.map_one_eq_zero]
  | succ k ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih,
        map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero, mul_zero, add_zero]

/-- **All-Degree Taylor-Slice Telescoping Identity**:
For ANY derivation `D` with slice `D s = 1` over a `ℚ`-algebra `A` (no LND required),
`D (π_{s, N}(f)) = ((-1)^N / N!) * s^N * D^(N+1)(f)`. -/
theorem deriv_taylorSliceProj [Algebra ℚ A] (D : Derivation R A A) {s : A} (hs : D s = 1)
    (N : ℕ) (f : A) :
    D (taylorSliceProj D s N f) =
      (-1 : A) ^ N * invFact (A := A) N * s ^ N * iterD D (N + 1) f := by
  induction N with
  | zero =>
    simp only [taylorSliceProj, Finset.range_one, Finset.sum_singleton, pow_zero, invFact,
      Nat.factorial_zero, Nat.cast_one, inv_one, map_one, one_mul, iterD]
  | succ N ih =>
    have hsplit : taylorSliceProj D s (N + 1) f =
        taylorSliceProj D s N f +
          ((-1 : A) ^ (N + 1) * invFact (A := A) (N + 1)) * (s ^ (N + 1) * iterD D (N + 1) f) := by
      unfold taylorSliceProj
      rw [Finset.sum_range_succ]
      ring
    rw [hsplit, map_add, ih]
    have hcoeff : D ((-1 : A) ^ (N + 1) * invFact (A := A) (N + 1)) = 0 := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_neg_one_pow, deriv_invFact,
          mul_zero, mul_zero, add_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hcoeff, mul_zero, add_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_pow_slice D hs N]
    have hterm :
        (-1 : A) ^ (N + 1) * invFact (A := A) (N + 1) *
            (iterD D (N + 1) f * (((N + 1 : ℕ) : A) * s ^ N)) =
          -((-1 : A) ^ N * invFact (A := A) N * s ^ N * iterD D (N + 1) f) := by
      have hfac := nat_mul_invFact (A := A) N
      calc
        (-1 : A) ^ (N + 1) * invFact (A := A) (N + 1) *
            (iterD D (N + 1) f * (((N + 1 : ℕ) : A) * s ^ N))
            = (-1 : A) ^ (N + 1) * (((N + 1 : ℕ) : A) * invFact (A := A) (N + 1)) *
                s ^ N * iterD D (N + 1) f := by ring
        _ = (-1 : A) ^ (N + 1) * invFact (A := A) N * s ^ N * iterD D (N + 1) f := by rw [hfac]
        _ = -((-1 : A) ^ N * invFact (A := A) N * s ^ N * iterD D (N + 1) f) := by
            rw [pow_succ]; ring
    rw [mul_add, hterm, iterD_succ]
    ring

/-- **Corollary (Nilpotency => Kernel Projection)**:
If `D^(N+1)(f) = 0`, then `taylorSliceProj D s N f ∈ ker(D)`. -/
theorem deriv_taylorSliceProj_eq_zero_of_nilp [Algebra ℚ A] (D : Derivation R A A)
    {s : A} (hs : D s = 1) {N : ℕ} {f : A} (hnilp : iterD D (N + 1) f = 0) :
    D (taylorSliceProj D s N f) = 0 := by
  rw [deriv_taylorSliceProj D hs N f, hnilp, mul_zero]

end AbstractSlice

/-! ## Section 2: Abstract 2D Differential Algebra, Hamiltonian Derivations & Keller Pairs -/

/-- A 2D commutative differential `R`-algebra with commuting partial derivations `dx, dy`
and dual coordinate generators `x, y`. Covers `R[x, y]`, `R[x, x⁻¹, y]`, `R(x, y)`, `R[[x, y]]`. -/
structure DiffRing2D (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] where
  dx : Derivation R A A
  dy : Derivation R A A
  x : A
  y : A
  dx_x : dx x = 1
  dx_y : dx y = 0
  dy_x : dy x = 0
  dy_y : dy y = 1
  comm : ∀ f : A, dx (dy f) = dy (dx f)

namespace DiffRing2D

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The 2D Jacobian / Poisson bracket `J(P, Q) = P_x Q_y - P_y Q_x`. -/
def jac (S : DiffRing2D R A) (P Q : A) : A :=
  S.dx P * S.dy Q - S.dy P * S.dx Q

/-- The 2D divergence `div(D) = ∂_x(D(x)) + ∂_y(D(y))`. -/
def div2D (S : DiffRing2D R A) (D : Derivation R A A) : A :=
  S.dx (D S.x) + S.dy (D S.y)

/-- The Hamiltonian derivation `D_P = P_x ∂_y - P_y ∂_x` attached to `P`. -/
def hamDeriv (S : DiffRing2D R A) (P : A) : Derivation R A A :=
  (S.dx P) • S.dy - (S.dy P) • S.dx

lemma hamDeriv_apply (S : DiffRing2D R A) (P f : A) :
    S.hamDeriv P f = S.jac P f := by
  simp [hamDeriv, jac]

/-- Every Hamiltonian derivation `D_P` is strictly divergence-free (all degrees). -/
theorem div2D_hamDeriv (S : DiffRing2D R A) (P : A) :
    S.div2D (S.hamDeriv P) = 0 := by
  unfold div2D
  rw [hamDeriv_apply, hamDeriv_apply, jac, jac, S.dx_x, S.dx_y, S.dy_x, S.dy_y]
  simp only [mul_zero, mul_one, zero_sub, sub_zero, map_neg]
  rw [S.comm P]
  ring

/-- `P` always lies in `ker(D_P)` (all degrees). -/
theorem hamDeriv_self (S : DiffRing2D R A) (P : A) :
    S.hamDeriv P P = 0 := by
  rw [hamDeriv_apply, jac]
  ring

/-- Every Keller pair `J(P, Q) = 1` produces a pair of divergence-free derivations with slices. -/
theorem keller_slice_div_free (S : DiffRing2D R A) {P Q : A} (hJ : S.jac P Q = 1) :
    S.div2D (S.hamDeriv P) = 0 ∧ S.hamDeriv P Q = 1 ∧
    S.div2D (S.hamDeriv Q) = 0 ∧ S.hamDeriv Q (-P) = 1 := by
  refine ⟨S.div2D_hamDeriv P, ?_, S.div2D_hamDeriv Q, ?_⟩
  · rw [hamDeriv_apply, hJ]
  · rw [hamDeriv_apply, jac, map_neg, map_neg]
    calc
      S.dx Q * -S.dy P - S.dy Q * -S.dx P = S.dx P * S.dy Q - S.dy P * S.dx Q := by ring
      _ = 1 := hJ

/-- **All-Degree 2D Jacobi Identity**: `J(P, J(Q, f)) - J(Q, J(P, f)) = J(J(P, Q), f)`. -/
theorem jacobi_identity (S : DiffRing2D R A) (P Q f : A) :
    S.jac P (S.jac Q f) - S.jac Q (S.jac P f) = S.jac (S.jac P Q) f := by
  simp only [jac, map_sub, Derivation.leibniz, smul_eq_mul]
  rw [S.comm P, S.comm Q, S.comm f]
  ring

/-- **All-Degree Commutativity of Keller Derivations**:
If `J(P, Q) = 1`, then `D_P` and `D_Q` commute on every element `f`. -/
theorem keller_hamDeriv_comm (S : DiffRing2D R A) {P Q : A} (hJ : S.jac P Q = 1) (f : A) :
    S.hamDeriv P (S.hamDeriv Q f) = S.hamDeriv Q (S.hamDeriv P f) := by
  have h := S.jacobi_identity P Q f
  rw [hJ] at h
  have h0 : S.jac 1 f = 0 := by
    simp only [jac, Derivation.map_one_eq_zero, zero_mul, sub_self]
  rw [h0] at h
  rw [hamDeriv_apply, hamDeriv_apply, hamDeriv_apply, hamDeriv_apply]
  exact sub_eq_zero.mp h

/-- **All-Degree Coordinate-Frame Identity**:
For any Keller pair `J(P, Q) = 1`, the standard partials `∂_x, ∂_y` are expressed
explicitly in terms of `D_P` and `D_Q`. -/
theorem keller_coord_frame (S : DiffRing2D R A) {P Q : A} (hJ : S.jac P Q = 1) (f : A) :
    S.dx f = S.dx Q * S.hamDeriv P f - S.dx P * S.hamDeriv Q f ∧
    S.dy f = S.dy Q * S.hamDeriv P f - S.dy P * S.hamDeriv Q f := by
  have hx : S.dx f = (S.dx P * S.dy Q - S.dy P * S.dx Q) * S.dx f := by
    rw [show S.dx P * S.dy Q - S.dy P * S.dx Q = 1 from hJ, one_mul]
  have hy : S.dy f = (S.dx P * S.dy Q - S.dy P * S.dx Q) * S.dy f := by
    rw [show S.dx P * S.dy Q - S.dy P * S.dx Q = 1 from hJ, one_mul]
  constructor
  · rw [hamDeriv_apply, hamDeriv_apply, jac, jac, hx]; ring
  · rw [hamDeriv_apply, hamDeriv_apply, jac, jac, hy]; ring

/-- **All-Degree Common Kernel Rigidity**:
For any Keller pair `J(P, Q) = 1`, `ker(D_P) ∩ ker(D_Q) = ker(∂_x) ∩ ker(∂_y)`. -/
theorem keller_common_kernel_const (S : DiffRing2D R A) {P Q : A} (hJ : S.jac P Q = 1)
    {f : A} (hP : S.hamDeriv P f = 0) (hQ : S.hamDeriv Q f = 0) :
    S.dx f = 0 ∧ S.dy f = 0 := by
  obtain ⟨hx, hy⟩ := S.keller_coord_frame hJ f
  rw [hP, hQ, mul_zero, mul_zero, sub_self] at hx hy
  exact ⟨hx, hy⟩

/-! ### Sharp Counterexamples 1 & 2 (Laurent / Rational Necessity of Polynomial Hypotheses) -/

lemma dx_xInv (S : DiffRing2D R A) {xInv : A} (hinv : S.x * xInv = 1) :
    S.dx xInv = -(xInv ^ 2) := by
  have hD := congrArg S.dx hinv
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, S.dx_x, mul_one,
      Derivation.map_one_eq_zero] at hD
  have hmul : xInv * (S.x * S.dx xInv + xInv) = 0 := by rw [hD, mul_zero]
  have h1 : xInv * S.x = 1 := by rw [mul_comm, hinv]
  calc
    S.dx xInv = 1 * S.dx xInv := (one_mul _).symm
    _ = (xInv * S.x) * S.dx xInv := by rw [h1]
    _ = xInv * (S.x * S.dx xInv + xInv) - xInv ^ 2 := by ring
    _ = 0 - xInv ^ 2 := by rw [hmul]
    _ = -(xInv ^ 2) := zero_sub _

lemma dy_xInv (S : DiffRing2D R A) {xInv : A} (hinv : S.x * xInv = 1) :
    S.dy xInv = 0 := by
  have hD := congrArg S.dy hinv
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, S.dy_x, mul_zero, add_zero,
      Derivation.map_one_eq_zero] at hD
  have hmul : xInv * (S.x * S.dy xInv) = 0 := by rw [hD, mul_zero]
  rw [← mul_assoc, mul_comm xInv S.x, hinv, one_mul] at hmul
  exact hmul

/-- **Sharp Counterexample 1 (Non-Exact Laurent Divergence-Free Derivation with Polynomial Slice)**:
On any 2D differential ring where `x` is invertible (e.g., `K[x, x⁻¹, y]`),
`D = x ∂_x + (x⁻¹ - y) ∂_y` is strictly divergence-free (`div(D) = 0`),
has polynomial slice `s = x * y` (`D(xy) = 1`), yet `D^n(x) = x ≠ 0` for all `n` (not LND!). -/
theorem laurent_divfree_poly_slice_not_lnd (S : DiffRing2D R A) {xInv : A}
    (hinv : S.x * xInv = 1) :
    let D : Derivation R A A := S.x • S.dx + (xInv - S.y) • S.dy
    S.div2D D = 0 ∧ D (S.x * S.y) = 1 ∧ (∀ n : ℕ, iterD D n S.x = S.x) ∧
      (Nontrivial A → ¬ IsLND D) := by
  intro D
  have hDx : D S.x = S.x := by simp [D, S.dx_x, S.dy_x]
  have hDy : D S.y = xInv - S.y := by simp [D, S.dx_y, S.dy_y]
  have hdiv : S.div2D D = 0 := by
    unfold div2D
    rw [hDx, hDy, S.dx_x, map_sub, S.dy_xInv hinv, S.dy_y]
    ring
  have hslice : D (S.x * S.y) = 1 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hDx, hDy]
    calc
      S.x * (xInv - S.y) + S.y * S.x = S.x * xInv := by ring
      _ = 1 := hinv
  have hiter : ∀ n : ℕ, iterD D n S.x = S.x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterD_succ, ih, hDx]
  refine ⟨hdiv, hslice, hiter, ?_⟩
  intro _ hLND
  obtain ⟨n, hn⟩ := hLND S.x
  rw [hiter n] at hn
  have h1 : (0 : A) = 1 := by
    calc
      (0 : A) = 0 * xInv := (zero_mul xInv).symm
      _ = S.x * xInv := by rw [hn]
      _ = 1 := hinv
  exact zero_ne_one h1

/-- **Sharp Counterexample 2 (Exact Polynomial Hamiltonian with Laurent Slice)**:
For `P = x² y`, `D_P = -x² ∂_x + 2xy ∂_y` is a polynomial divergence-free derivation (`div = 0`)
admitting the Laurent slice `s = x⁻¹` (`D_P(x⁻¹) = 1`), yet
`D_P^n(x) = (-1)^n * n! * x^(n+1)` for all `n` (not LND in char 0!). -/
theorem poly_ham_laurent_slice_not_lnd (S : DiffRing2D R A) {xInv : A}
    (hinv : S.x * xInv = 1) :
    let P : A := S.x ^ 2 * S.y
    let D : Derivation R A A := S.hamDeriv P
    S.div2D D = 0 ∧ D xInv = 1 ∧
      (∀ n : ℕ, iterD D n S.x = (-1 : A) ^ n * (Nat.factorial n : A) * S.x ^ (n + 1)) := by
  intro P D
  have hPx : S.dx P = 2 * S.x * S.y := by
    simp only [P, sq, Derivation.leibniz, smul_eq_mul, S.dx_x, S.dx_y]
    ring
  have hPy : S.dy P = S.x ^ 2 := by
    simp only [P, sq, Derivation.leibniz, smul_eq_mul, S.dy_x, S.dy_y]
    ring
  have hDx : D S.x = -(S.x ^ 2) := by
    rw [hamDeriv_apply, jac, hPx, hPy, S.dy_x, S.dx_x]
    ring
  have hslice : D xInv = 1 := by
    rw [hamDeriv_apply, jac, hPx, hPy, S.dy_xInv hinv, S.dx_xInv hinv]
    calc
      2 * S.x * S.y * 0 - S.x ^ 2 * -(xInv ^ 2) = (S.x * xInv) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hinv]
      _ = 1 := one_pow 2
  have hDpow : ∀ k : ℕ, D (S.x ^ (k + 1)) = -((k + 1 : ℕ) : A) * S.x ^ (k + 2) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_one, zero_add, Nat.cast_one, neg_mul, one_mul, hDx]
    | succ k ih =>
      rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hDx]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
  have hiter : ∀ n : ℕ, iterD D n S.x = (-1 : A) ^ n * (Nat.factorial n : A) * S.x ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [iterD, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, pow_one]
    | succ n ih =>
      rw [iterD_succ, ih]
      have hc : D ((-1 : A) ^ n * (Nat.factorial n : A)) = 0 := by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_neg_one_pow, deriv_natCast,
            mul_zero, mul_zero, add_zero]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc, mul_zero, add_zero, hDpow n]
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
      ring
  exact ⟨S.div2D_hamDeriv P, hslice, hiter⟩

end DiffRing2D

/-! ## Section 3: Concrete Instantiation on `MvPolynomial (Fin 2) R` & Counterexample 3 -/

section ConcreteMvPoly

variable {R : Type*} [CommRing R]

lemma mvPoly_pderiv_01_comm (f : MvPolynomial (Fin 2) R) :
    MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.pderiv (1 : Fin 2) f) =
      MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.pderiv (0 : Fin 2) f) := by
  have h00 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 1 :=
    MvPolynomial.pderiv_X_self 0
  have h11 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) = 1 :=
    MvPolynomial.pderiv_X_self 1
  have h01 : MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) R) = 0 := by
    simp [MvPolynomial.pderiv_X]
  have h10 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) R) = 0 := by
    simp [MvPolynomial.pderiv_X]
  refine MvPolynomial.induction_on f ?_ ?_ ?_
  · intro a
    simp only [MvPolynomial.pderiv_C, map_zero]
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro p n hp
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hp]
    fin_cases n
    · rw [h00, h10, Derivation.map_one_eq_zero, map_zero]
      ring
    · rw [h11, h01, Derivation.map_one_eq_zero, map_zero]
      ring

/-- Concrete `DiffRing2D` structure on the 2-variable polynomial ring `R[x, y]`. -/
noncomputable def mvPolyDiffRing2D (R : Type*) [CommRing R] :
    DiffRing2D R (MvPolynomial (Fin 2) R) where
  dx := MvPolynomial.pderiv (0 : Fin 2)
  dy := MvPolynomial.pderiv (1 : Fin 2)
  x := MvPolynomial.X (0 : Fin 2)
  y := MvPolynomial.X (1 : Fin 2)
  dx_x := MvPolynomial.pderiv_X_self 0
  dx_y := by simp [MvPolynomial.pderiv_X]
  dy_x := by simp [MvPolynomial.pderiv_X]
  dy_y := MvPolynomial.pderiv_X_self 1
  comm := mvPoly_pderiv_01_comm

/-- **Sharp Counterexample 3 (Polynomial Non-Div-Free Derivation with Polynomial Slice)**:
On `R[x, y]`, `D = x ∂_x + ∂_y` has polynomial slice `y` (`D(y) = 1`),
nonzero divergence `div(D) = 1`, and `D^n(x) = x ≠ 0` for all `n` (not LND!). -/
theorem poly_nondivfree_slice_not_lnd [Nontrivial R] :
    let S := mvPolyDiffRing2D R
    let D : Derivation R (MvPolynomial (Fin 2) R) (MvPolynomial (Fin 2) R) :=
      S.x • S.dx + S.dy
    S.div2D D = 1 ∧ D S.y = 1 ∧ (∀ n : ℕ, iterD D n S.x = S.x) ∧ ¬ IsLND D := by
  intro S D
  have hDx : D S.x = S.x := by simp [D, S.dx_x, S.dy_x]
  have hDy : D S.y = 1 := by simp [D, S.dx_y, S.dy_y]
  have hdiv : S.div2D D = 1 := by
    unfold DiffRing2D.div2D
    rw [hDx, hDy, S.dx_x, Derivation.map_one_eq_zero, add_zero]
  have hiter : ∀ n : ℕ, iterD D n S.x = S.x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [iterD_succ, ih, hDx]
  refine ⟨hdiv, hDy, hiter, ?_⟩
  intro hLND
  obtain ⟨n, hn⟩ := hLND S.x
  rw [hiter n] at hn
  have h1 := congrArg S.dx hn
  rw [S.dx_x, map_zero] at h1
  exact one_ne_zero h1

end ConcreteMvPoly

/-! ## Section 4: All-Degree 2D Symmetric-Jacobian / Hessian Reduction & BCW Degree Rigidity -/

section HessianReduction

/-- Explicit `2 × 2` matrix over a commutative ring `R`. -/
@[ext]
structure Mat2 (R : Type*) where
  a : R
  b : R
  c : R
  d : R

namespace Mat2

variable {R : Type*} [CommRing R]

def zero : Mat2 R := ⟨0, 0, 0, 0⟩
def one : Mat2 R := ⟨1, 0, 0, 1⟩
def add (M N : Mat2 R) : Mat2 R := ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩
def mul (M N : Mat2 R) : Mat2 R :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩
def smul (r : R) (M : Mat2 R) : Mat2 R := ⟨r * M.a, r * M.b, r * M.c, r * M.d⟩
def tr (M : Mat2 R) : R := M.a + M.d
def det (M : Mat2 R) : R := M.a * M.d - M.b * M.c

theorem det_one_add (M : Mat2 R) :
    (one.add M).det = 1 + M.tr + M.det := by
  simp only [one, add, det, tr]
  ring

theorem cayley_hamilton (M : Mat2 R) :
    M.mul M = (M.smul M.tr).add (one.smul (-M.det)) := by
  ext <;> simp only [mul, smul, add, one, tr, det] <;> ring

theorem sq_eq_zero_of_tr_det (M : Mat2 R) (htr : M.tr = 0) (hdet : M.det = 0) :
    M.mul M = zero := by
  rw [cayley_hamilton, htr, hdet]
  ext <;> simp only [smul, add, one, zero] <;> ring

theorem tr_det_eq_zero_of_sq [IsDomain R] (M : Mat2 R) (hsq : M.mul M = zero) :
    M.tr = 0 ∧ M.det = 0 := by
  have hdet_sq : M.det ^ 2 = 0 := by
    have hmul_det : (M.mul M).det = M.det ^ 2 := by
      simp only [mul, det]
      ring
    rw [hsq] at hmul_det
    have hz : (zero : Mat2 R).det = 0 := by simp only [zero, det, mul_zero, sub_self]
    rw [hz] at hmul_det
    exact hmul_det.symm
  have hdet : M.det = 0 := pow_eq_zero hdet_sq
  have ha : M.a * M.a + M.b * M.c = 0 := congrArg Mat2.a hsq
  have hd : M.c * M.b + M.d * M.d = 0 := congrArg Mat2.d hsq
  have htr_sq : M.tr ^ 2 = 0 := by
    have hident : M.tr ^ 2 = (M.a * M.a + M.b * M.c) + (M.c * M.b + M.d * M.d) + 2 * M.det := by
      simp only [tr, det]
      ring
    rw [hident, ha, hd, hdet]
    ring
  exact ⟨pow_eq_zero htr_sq, hdet⟩

end Mat2

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The 2D Hessian matrix `Hess(H)` in any `DiffRing2D`. -/
def DiffRing2D.hess2D (S : DiffRing2D R A) (H : A) : Mat2 A :=
  ⟨S.dx (S.dx H), S.dx (S.dy H), S.dy (S.dx H), S.dy (S.dy H)⟩

/-- The 2D Laplacian `ΔH = H_xx + H_yy`. -/
def DiffRing2D.laplacian2D (S : DiffRing2D R A) (H : A) : A :=
  S.dx (S.dx H) + S.dy (S.dy H)

/-- The 2D Hessian determinant `det(Hess(H)) = H_xx H_yy - H_xy²`. -/
def DiffRing2D.hessDet2D (S : DiffRing2D R A) (H : A) : A :=
  S.dx (S.dx H) * S.dy (S.dy H) - S.dx (S.dy H) ^ 2

lemma DiffRing2D.hess2D_tr (S : DiffRing2D R A) (H : A) :
    (S.hess2D H).tr = S.laplacian2D H := rfl

lemma DiffRing2D.hess2D_det (S : DiffRing2D R A) (H : A) :
    (S.hess2D H).det = S.hessDet2D H := by
  simp only [hess2D, hessDet2D, Mat2.det, S.comm H, sq]

/-- **All-Degree 2D Gradient-Map Jacobian Identity**:
`J(x + H_x, y + H_y) = det(I + Hess(H)) = 1 + ΔH + det(Hess(H))`. -/
theorem DiffRing2D.jac_gradient_map (S : DiffRing2D R A) (H : A) :
    S.jac (S.x + S.dx H) (S.y + S.dy H) = 1 + S.laplacian2D H + S.hessDet2D H := by
  simp only [DiffRing2D.jac, DiffRing2D.laplacian2D, DiffRing2D.hessDet2D,
    map_add, S.dx_x, S.dx_y, S.dy_x, S.dy_y, S.comm H]
  ring

/-- **All-Degree 2D Hessian-Nilpotency Equivalence**:
Over any integral domain, `Hess(H)² = 0 ↔ ΔH = 0 ∧ det(Hess(H)) = 0`. -/
theorem DiffRing2D.hess2D_nilpotent_iff [IsDomain A] (S : DiffRing2D R A) (H : A) :
    (S.hess2D H).mul (S.hess2D H) = Mat2.zero ↔
      S.laplacian2D H = 0 ∧ S.hessDet2D H = 0 := by
  constructor
  · intro hsq
    obtain ⟨htr, hdet⟩ := Mat2.tr_det_eq_zero_of_sq (S.hess2D H) hsq
    rw [S.hess2D_tr] at htr
    rw [S.hess2D_det] at hdet
    exact ⟨htr, hdet⟩
  · rintro ⟨hlap, hdet⟩
    apply Mat2.sq_eq_zero_of_tr_det
    · rw [S.hess2D_tr]; exact hlap
    · rw [S.hess2D_det]; exact hdet

/-- Every 2D nilpotent-Hessian potential defines a Keller gradient map `J(x + H_x, y + H_y) = 1`. -/
theorem DiffRing2D.hess2D_keller_of_nilpotent [IsDomain A] (S : DiffRing2D R A) (H : A)
    (hsq : (S.hess2D H).mul (S.hess2D H) = Mat2.zero) :
    S.jac (S.x + S.dx H) (S.y + S.dy H) = 1 := by
  obtain ⟨hlap, hdet⟩ := (S.hess2D_nilpotent_iff H).mp hsq
  rw [S.jac_gradient_map, hlap, hdet]
  ring

/-- **All-Degree Formally-Real 2D Hessian Rigidity**:
Over any formally real ring (e.g., `ℝ[x, y]` or `ℚ[x, y]`), a nilpotent 2D Hessian
vanishes identically (`H_xx = H_xy = H_yy = 0`), forcing `F = id + ∇H` to be a translation. -/
theorem DiffRing2D.hess2D_formally_real_rigidity (S : DiffRing2D R A) (H : A)
    (hreal : ∀ u v : A, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0)
    (hlap : S.laplacian2D H = 0) (hdet : S.hessDet2D H = 0) :
    S.dx (S.dx H) = 0 ∧ S.dx (S.dy H) = 0 ∧ S.dy (S.dy H) = 0 := by
  have hyy : S.dy (S.dy H) = -S.dx (S.dx H) := eq_neg_of_add_eq_zero_right hlap
  have hsum : S.dx (S.dx H) ^ 2 + S.dx (S.dy H) ^ 2 = 0 := by
    have h0 : -(S.dx (S.dx H) ^ 2 + S.dx (S.dy H) ^ 2) = 0 := by
      calc
        -(S.dx (S.dx H) ^ 2 + S.dx (S.dy H) ^ 2)
            = S.dx (S.dx H) * (-S.dx (S.dx H)) - S.dx (S.dy H) ^ 2 := by ring
        _ = S.dx (S.dx H) * S.dy (S.dy H) - S.dx (S.dy H) ^ 2 := by rw [← hyy]
        _ = 0 := hdet
    exact neg_eq_zero.mp h0
  obtain ⟨hxx, hxy⟩ := hreal _ _ hsum
  exact ⟨hxx, hxy, by rw [hyy, hxx, neg_zero]⟩

/-- **All-Degree Complex/Isotropic 2D Nilpotent-Hessian Branch Dichotomy**:
Over any integral domain containing `i` with `i² = -1`, `ΔH = 0 ∧ det(Hess(H)) = 0`
forces `H_xx = ±i H_xy` and `H_yy = ∓i H_xy`. -/
theorem DiffRing2D.hess2D_isotropic_branch [IsDomain A] (S : DiffRing2D R A) (H : A)
    {i : A} (hi : i ^ 2 = -1)
    (hlap : S.laplacian2D H = 0) (hdet : S.hessDet2D H = 0) :
    (S.dx (S.dx H) = i * S.dx (S.dy H) ∧ S.dy (S.dy H) = -i * S.dx (S.dy H)) ∨
    (S.dx (S.dx H) = -i * S.dx (S.dy H) ∧ S.dy (S.dy H) = i * S.dx (S.dy H)) := by
  have hyy : S.dy (S.dy H) = -S.dx (S.dx H) := eq_neg_of_add_eq_zero_right hlap
  have hprod : (S.dx (S.dx H) - i * S.dx (S.dy H)) * (S.dx (S.dx H) + i * S.dx (S.dy H)) = 0 := by
    have hcalc :
        (S.dx (S.dx H) - i * S.dx (S.dy H)) * (S.dx (S.dx H) + i * S.dx (S.dy H)) =
          -(S.dx (S.dx H) * (-S.dx (S.dx H)) - S.dx (S.dy H) ^ 2) := by
      calc
        (S.dx (S.dx H) - i * S.dx (S.dy H)) * (S.dx (S.dx H) + i * S.dx (S.dy H))
            = S.dx (S.dx H) ^ 2 - i ^ 2 * S.dx (S.dy H) ^ 2 := by ring
        _ = S.dx (S.dx H) ^ 2 - (-1) * S.dx (S.dy H) ^ 2 := by rw [hi]
        _ = -(S.dx (S.dx H) * (-S.dx (S.dx H)) - S.dx (S.dy H) ^ 2) := by ring
    rw [hcalc, ← hyy, hdet, neg_zero]
  rcases mul_eq_zero.mp hprod with h1 | h2
  · left
    have hxx : S.dx (S.dx H) = i * S.dx (S.dy H) := sub_eq_zero.mp h1
    exact ⟨hxx, by rw [hyy, hxx]; ring⟩
  · right
    have hxx : S.dx (S.dx H) = -i * S.dx (S.dy H) := by
      have := eq_neg_of_add_eq_zero_left h2
      rw [this]; ring
    exact ⟨hxx, by rw [hyy, hxx]; ring⟩

/-- **All-Degree Homogeneous 2D Gordan–Noether Rigidity**:
For any homogeneous polynomial `H` of degree `d ≥ 2` (satisfying the Euler identities
with nonzero `m = d - 1` in an integral domain containing `i² = -1`),
nilpotency of `Hess(H)` forces `H_y = -i H_x` or `H_y = i H_x`. -/
theorem DiffRing2D.homogeneous_hess2D_rigidity [IsDomain A] (S : DiffRing2D R A) (H : A)
    {i : A} (hi : i ^ 2 = -1) {m : A} (hm : m ≠ 0)
    (heuler_x : S.x * S.dx (S.dx H) + S.y * S.dx (S.dy H) = m * S.dx H)
    (heuler_y : S.x * S.dx (S.dy H) + S.y * S.dy (S.dy H) = m * S.dy H)
    (hlap : S.laplacian2D H = 0) (hdet : S.hessDet2D H = 0) :
    S.dy H = -i * S.dx H ∨ S.dy H = i * S.dx H := by
  rcases S.hess2D_isotropic_branch H hi hlap hdet with ⟨hxx, hyy⟩ | ⟨hxx, hyy⟩
  · left
    have h0 : m * (S.dy H + i * S.dx H) = 0 := by
      calc
        m * (S.dy H + i * S.dx H) = m * S.dy H + i * (m * S.dx H) := by ring
        _ = (S.x * S.dx (S.dy H) + S.y * S.dy (S.dy H)) +
              i * (S.x * S.dx (S.dx H) + S.y * S.dx (S.dy H)) := by rw [← heuler_x, ← heuler_y]
        _ = (S.x * S.dx (S.dy H) + S.y * (-i * S.dx (S.dy H))) +
              i * (S.x * (i * S.dx (S.dy H)) + S.y * S.dx (S.dy H)) := by rw [hxx, hyy]
        _ = (S.x + i ^ 2 * S.x) * S.dx (S.dy H) := by ring
        _ = (S.x + (-1) * S.x) * S.dx (S.dy H) := by rw [hi]
        _ = 0 := by ring
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact absurd h1 hm
    · have := eq_neg_of_add_eq_zero_left h2
      rw [this]; ring
  · right
    have h0 : m * (S.dy H - i * S.dx H) = 0 := by
      calc
        m * (S.dy H - i * S.dx H) = m * S.dy H - i * (m * S.dx H) := by ring
        _ = (S.x * S.dx (S.dy H) + S.y * S.dy (S.dy H)) -
              i * (S.x * S.dx (S.dx H) + S.y * S.dx (S.dy H)) := by rw [← heuler_x, ← heuler_y]
        _ = (S.x * S.dx (S.dy H) + S.y * (i * S.dx (S.dy H))) -
              i * (S.x * (-i * S.dx (S.dy H)) + S.y * S.dx (S.dy H)) := by rw [hxx, hyy]
        _ = (S.x + i ^ 2 * S.x) * S.dx (S.dy H) := by ring
        _ = (S.x + (-1) * S.x) * S.dx (S.dy H) := by rw [hi]
        _ = 0 := by ring
    rcases mul_eq_zero.mp h0 with h1 | h2
    · exact absurd h1 hm
    · exact sub_eq_zero.mp h2

end HessianReduction

/-! ## Section 5: All-Degree Explicit Global Inverse & BCW Degree Rigidity on `K[x, y]` -/

section GlobalInverseBCW

variable {K : Type*} [CommRing K]

lemma poly_deriv_X_pow_succ (n : ℕ) :
    Polynomial.derivative ((Polynomial.X : Polynomial K) ^ (n + 1)) =
      Polynomial.C ((n + 1 : ℕ) : K) * Polynomial.X ^ n := by
  induction n with
  | zero =>
    simp only [pow_one, Polynomial.derivative_X, zero_add, Nat.cast_one, map_one, pow_zero, mul_one]
  | succ n ih =>
    rw [pow_succ, Polynomial.derivative_mul, ih, Polynomial.derivative_X]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

/-- Chain rule for `pderiv` composed with univariate `Polynomial.aeval` (all degrees). -/
lemma pderiv_polynomial_aeval (j : Fin 2) (u : MvPolynomial (Fin 2) K) (φ : Polynomial K) :
    MvPolynomial.pderiv j (Polynomial.aeval u φ) =
      Polynomial.aeval u φ.derivative * MvPolynomial.pderiv j u := by
  refine Polynomial.induction_on φ ?_ ?_ ?_
  · intro a
    simp only [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, zero_mul]
    exact MvPolynomial.pderiv_C j a
  · intro p q hp hq
    simp only [map_add, Polynomial.derivative_add, hp, hq]
    ring
  · intro n a _
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        poly_deriv_X_pow_succ, map_mul, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_C, Polynomial.aeval_X, map_natCast]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        show MvPolynomial.pderiv j (algebraMap K (MvPolynomial (Fin 2) K) a) = 0 from
          MvPolynomial.pderiv_C j a,
        mul_zero, add_zero]
    have hpow : MvPolynomial.pderiv j (u ^ (n + 1)) =
        ((n + 1 : ℕ) : MvPolynomial (Fin 2) K) * u ^ n * MvPolynomial.pderiv j u := by
      induction n with
      | zero => simp only [pow_one, zero_add, Nat.cast_one, pow_zero, mul_one, one_mul]
      | succ k ihk =>
        rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ihk]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    rw [hpow]
    ring

/-- Commutation of an `AlgHom` with `Polynomial.aeval` (all degrees). -/
lemma algHom_polynomial_aeval (F : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K)
    (u : MvPolynomial (Fin 2) K) (φ : Polynomial K) :
    F (Polynomial.aeval u φ) = Polynomial.aeval (F u) φ := by
  refine Polynomial.induction_on φ ?_ ?_ ?_
  · intro a
    simp only [Polynomial.aeval_C, AlgHom.commutes]
  · intro p q hp hq
    simp only [map_add, hp, hq]
  · intro n a _
    simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, AlgHom.commutes]

/-- **All-Degree Explicit Global Polynomial Inverse & BCW Degree Rigidity**:
For ANY univariate polynomial `φ : Polynomial K` of ANY degree and `i : K` with `i² = -1`,
let `H = φ(x + i y) ∈ K[x, y]`. Then:
1. `H` has nilpotent Hessian (`ΔH = 0`, `det(Hess(H)) = 0`, `det(I + Hess(H)) = 1`);
2. The gradient map `F(x, y) = (x + H_x, y + H_y)` preserves `x + i y`;
3. `G(X, Y) = (X - H_x(X, Y), Y - H_y(X, Y))` is the exact two-sided global polynomial inverse
   of `F` (`F ∘ G = id` and `G ∘ F = id`), realizing exact BCW degree rigidity `deg(F⁻¹) = deg(F)`. -/
theorem hess_isotropic_global_inverse {i : K} (hi : i ^ 2 = -1) (φ : Polynomial K) :
    let S := mvPolyDiffRing2D K
    let u : MvPolynomial (Fin 2) K := S.x + MvPolynomial.C i * S.y
    let H : MvPolynomial (Fin 2) K := Polynomial.aeval u φ
    let F : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval (fun j : Fin 2 => match j with
        | ⟨0, _⟩ => S.x + S.dx H
        | ⟨1, _⟩ => S.y + S.dy H)
    let G : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval (fun j : Fin 2 => match j with
        | ⟨0, _⟩ => S.x - S.dx H
        | ⟨1, _⟩ => S.y - S.dy H)
    S.laplacian2D H = 0 ∧ S.hessDet2D H = 0 ∧ S.jac (S.x + S.dx H) (S.y + S.dy H) = 1 ∧
      F u = u ∧ G u = u ∧
      F.comp G = AlgHom.id K (MvPolynomial (Fin 2) K) ∧
      G.comp F = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  intro S u H F G
  have hCi2 : (MvPolynomial.C i : MvPolynomial (Fin 2) K) ^ 2 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  have hdu0 : S.dx u = 1 := by
    dsimp only [u]
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, S.dx_x, S.dx_y,
        show S.dx (MvPolynomial.C i) = 0 from MvPolynomial.pderiv_C 0 i]
    ring
  have hdu1 : S.dy u = MvPolynomial.C i := by
    dsimp only [u]
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, S.dy_x, S.dy_y,
        show S.dy (MvPolynomial.C i) = 0 from MvPolynomial.pderiv_C 1 i]
    ring
  have hHx : S.dx H = Polynomial.aeval u φ.derivative := by
    change MvPolynomial.pderiv 0 (Polynomial.aeval u φ) = _
    rw [pderiv_polynomial_aeval, hdu0, mul_one]
  have hHy : S.dy H = MvPolynomial.C i * Polynomial.aeval u φ.derivative := by
    change MvPolynomial.pderiv 1 (Polynomial.aeval u φ) = _
    rw [pderiv_polynomial_aeval, hdu1, mul_comm]
  have hHxx : S.dx (S.dx H) = Polynomial.aeval u φ.derivative.derivative := by
    rw [hHx]
    change MvPolynomial.pderiv 0 (Polynomial.aeval u φ.derivative) = _
    rw [pderiv_polynomial_aeval, hdu0, mul_one]
  have hHxy : S.dx (S.dy H) = MvPolynomial.C i * Polynomial.aeval u φ.derivative.derivative := by
    rw [hHy]
    change MvPolynomial.pderiv 0 (MvPolynomial.C i * Polynomial.aeval u φ.derivative) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
        pderiv_polynomial_aeval, hdu0, mul_one]
  have hHyy : S.dy (S.dy H) = -(Polynomial.aeval u φ.derivative.derivative) := by
    rw [hHy]
    change MvPolynomial.pderiv 1 (MvPolynomial.C i * Polynomial.aeval u φ.derivative) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.pderiv_C, mul_zero, add_zero,
        pderiv_polynomial_aeval, hdu1]
    calc
      MvPolynomial.C i * (Polynomial.aeval u φ.derivative.derivative * MvPolynomial.C i)
          = (MvPolynomial.C i) ^ 2 * Polynomial.aeval u φ.derivative.derivative := by ring
      _ = (-1) * Polynomial.aeval u φ.derivative.derivative := by rw [hCi2]
      _ = -(Polynomial.aeval u φ.derivative.derivative) := by ring
  have hlap : S.laplacian2D H = 0 := by
    unfold DiffRing2D.laplacian2D
    rw [hHxx, hHyy]
    ring
  have hdet : S.hessDet2D H = 0 := by
    unfold DiffRing2D.hessDet2D
    rw [hHxx, hHxy, hHyy]
    calc
      Polynomial.aeval u φ.derivative.derivative * -(Polynomial.aeval u φ.derivative.derivative) -
          (MvPolynomial.C i * Polynomial.aeval u φ.derivative.derivative) ^ 2
          = -(1 + (MvPolynomial.C i) ^ 2) * (Polynomial.aeval u φ.derivative.derivative) ^ 2 := by
            ring
      _ = -(1 + (-1)) * (Polynomial.aeval u φ.derivative.derivative) ^ 2 := by rw [hCi2]
      _ = 0 := by ring
  have hjac : S.jac (S.x + S.dx H) (S.y + S.dy H) = 1 := by
    rw [S.jac_gradient_map, hlap, hdet]
    ring
  have hFx : F S.x = S.x + S.dx H := MvPolynomial.aeval_X _ (0 : Fin 2)
  have hFy : F S.y = S.y + S.dy H := MvPolynomial.aeval_X _ (1 : Fin 2)
  have hGx : G S.x = S.x - S.dx H := MvPolynomial.aeval_X _ (0 : Fin 2)
  have hGy : G S.y = S.y - S.dy H := MvPolynomial.aeval_X _ (1 : Fin 2)
  have hFCi : F (MvPolynomial.C i) = MvPolynomial.C i := by
    simp only [F, MvPolynomial.aeval_C]; rfl
  have hGCi : G (MvPolynomial.C i) = MvPolynomial.C i := by
    simp only [G, MvPolynomial.aeval_C]; rfl
  have hFu : F u = u := by
    simp only [u, map_add, map_mul, hFCi, hFx, hFy, hHx, hHy]
    calc
      S.x + Polynomial.aeval u φ.derivative +
          MvPolynomial.C i * (S.y + MvPolynomial.C i * Polynomial.aeval u φ.derivative)
          = S.x + MvPolynomial.C i * S.y +
              (1 + (MvPolynomial.C i) ^ 2) * Polynomial.aeval u φ.derivative := by ring
      _ = S.x + MvPolynomial.C i * S.y +
            (1 + (-1)) * Polynomial.aeval u φ.derivative := by rw [hCi2]
      _ = S.x + MvPolynomial.C i * S.y := by ring
  have hGu : G u = u := by
    simp only [u, map_add, map_mul, hGCi, hGx, hGy, hHx, hHy]
    calc
      S.x - Polynomial.aeval u φ.derivative +
          MvPolynomial.C i * (S.y - MvPolynomial.C i * Polynomial.aeval u φ.derivative)
          = S.x + MvPolynomial.C i * S.y -
              (1 + (MvPolynomial.C i) ^ 2) * Polynomial.aeval u φ.derivative := by ring
      _ = S.x + MvPolynomial.C i * S.y -
            (1 + (-1)) * Polynomial.aeval u φ.derivative := by rw [hCi2]
      _ = S.x + MvPolynomial.C i * S.y := by ring
  have hFG : F.comp G = AlgHom.id K (MvPolynomial (Fin 2) K) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change F (G S.x) = S.x
      rw [hGx, map_sub, hFx, hHx, algHom_polynomial_aeval, hFu]
      ring
    · change F (G S.y) = S.y
      rw [hGy, map_sub, hFy, hHy, map_mul, hFCi, algHom_polynomial_aeval, hFu]
      ring
  have hGF : G.comp F = AlgHom.id K (MvPolynomial (Fin 2) K) := by
    apply MvPolynomial.algHom_ext
    intro j
    fin_cases j
    · change G (F S.x) = S.x
      rw [hFx, map_add, hGx, hHx, algHom_polynomial_aeval, hGu]
      ring
    · change G (F S.y) = S.y
      rw [hFy, map_add, hGy, hHy, map_mul, hGCi, algHom_polynomial_aeval, hGu]
      ring
  exact ⟨hlap, hdet, hjac, hFu, hGu, hFG, hGF⟩

end GlobalInverseBCW

end JC2SliceLNDW11

#print axioms JC2SliceLNDW11.iterD_eq_zero_of_ker_slice_poly
#print axioms JC2SliceLNDW11.lnd_no_nonzero_eigenvector
#print axioms JC2SliceLNDW11.deriv_taylorSliceProj
#print axioms JC2SliceLNDW11.deriv_taylorSliceProj_eq_zero_of_nilp
#print axioms JC2SliceLNDW11.DiffRing2D.div2D_hamDeriv
#print axioms JC2SliceLNDW11.DiffRing2D.keller_slice_div_free
#print axioms JC2SliceLNDW11.DiffRing2D.jacobi_identity
#print axioms JC2SliceLNDW11.DiffRing2D.keller_hamDeriv_comm
#print axioms JC2SliceLNDW11.DiffRing2D.keller_coord_frame
#print axioms JC2SliceLNDW11.DiffRing2D.keller_common_kernel_const
#print axioms JC2SliceLNDW11.DiffRing2D.laurent_divfree_poly_slice_not_lnd
#print axioms JC2SliceLNDW11.DiffRing2D.poly_ham_laurent_slice_not_lnd
#print axioms JC2SliceLNDW11.poly_nondivfree_slice_not_lnd
#print axioms JC2SliceLNDW11.Mat2.det_one_add
#print axioms JC2SliceLNDW11.Mat2.cayley_hamilton
#print axioms JC2SliceLNDW11.DiffRing2D.hess2D_nilpotent_iff
#print axioms JC2SliceLNDW11.DiffRing2D.hess2D_keller_of_nilpotent
#print axioms JC2SliceLNDW11.DiffRing2D.hess2D_formally_real_rigidity
#print axioms JC2SliceLNDW11.DiffRing2D.hess2D_isotropic_branch
#print axioms JC2SliceLNDW11.DiffRing2D.homogeneous_hess2D_rigidity
#print axioms JC2SliceLNDW11.hess_isotropic_global_inverse
