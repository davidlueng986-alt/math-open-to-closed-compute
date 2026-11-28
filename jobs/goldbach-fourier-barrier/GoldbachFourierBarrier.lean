import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic

namespace GoldbachFourierBarrier

open scoped BigOperators

/-!
# Fourier Reflection-Asymmetry Equivalence and Zero-Goldbach Rademacher Barrier

This file formally proves five unconditional theorem groups for Binary Goldbach (JSP-000008):
1. Exact reflection-asymmetry decomposition on `ZMod N`:
   `goldbachConv f = l2Sq (reflEven f) - l2Sq (reflOdd f)`,
   and `HasPair N ↔ l2Sq (reflOdd (primeIndicator N)) < l2Sq (reflEven (primeIndicator N))`.
2. Exact transference reduction for any reflection-symmetric model `g`:
   `goldbachConv f = l2Sq g + 2 * innerProd g (f - g) + l2Sq (reflEven (f - g)) - l2Sq (reflOdd (f - g))`.
3. Exact discrete Fourier phase-asymmetry identity and Parseval identity on `ZMod N`:
   `∑ ξ, ((dft f ξ).re ^ 2 - (dft f ξ).im ^ 2) = N * goldbachConv f`,
   `∑ ξ, ((dft f ξ).re ^ 2 + (dft f ξ).im ^ 2) = N * l2Sq f`,
   and `HasPair N ↔ ∑ ξ, (dft (primeIndicator N) ξ).im ^ 2 < (N / 2) * l2Sq (primeIndicator N)`.
4. Directed Prime Cayley Graph trace equivalence:
   `HasPair N ↔ 0 < ∑ x, ∑ y, cayleyAdj (primeIndicator N) x y * cayleyAdj (primeIndicator N) y x`.
5. Deterministic Reflection-Paired Zero-Goldbach Rademacher Barrier:
   For every subset `S ⊆ {1, ..., ⌊(N-1)/2⌋}` and every orientation `σ : ℕ → Bool`,
   the oriented set `pairedSet N S σ` has cardinality `S.card`, zero Goldbach representations at `N`,
   exact reflection-energy saturation, orientation-invariant real Fourier spectrum,
   pure Rademacher imaginary Fourier spectrum, and exact second-moment average over all `2^|S|` orientations.
-/

def HasPair (N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N

noncomputable def primeIndicator (N : ℕ) [NeZero N] (x : ZMod N) : ℝ :=
  if x.val.Prime then 1 else 0

noncomputable def goldbachConv {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  ∑ x : ZMod N, f x * f (-x)

noncomputable def reflEven {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  (f x + f (-x)) / 2

noncomputable def reflOdd {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  (f x - f (-x)) / 2

noncomputable def l2Sq {N : ℕ} [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  ∑ x : ZMod N, (f x) ^ 2

noncomputable def innerProd {N : ℕ} [NeZero N] (f g : ZMod N → ℝ) : ℝ :=
  ∑ x : ZMod N, f x * g x

/-! ### Helper lemmas on `ZMod N` -/

lemma val_add_val_neg {N : ℕ} [NeZero N] (x : ZMod N) (hx : x ≠ 0) :
    x.val + (-x).val = N := by
  have h1 : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
  have h2 : x.val < N := ZMod.val_lt x
  have hneg : -x ≠ 0 := neg_ne_zero.mpr hx
  have h3 : 0 < (-x).val := Nat.pos_of_ne_zero (fun h => hneg ((ZMod.val_eq_zero (-x)).mp h))
  have h4 : (-x).val < N := ZMod.val_lt (-x)
  have hmod : (x.val + (-x).val) % N = 0 := by
    have := ZMod.val_add x (-x)
    simp only [add_neg_cancel, ZMod.val_zero] at this
    exact this.symm
  omega

def finEquivZMod (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun i := (i.val : ZMod N)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := by
    ext
    exact ZMod.val_natCast_of_lt i.isLt
  right_inv x := ZMod.natCast_zmod_val x

/-! ### Theorem Group 1: Exact Reflection-Asymmetry Equivalence -/

theorem refl_decomp {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (x : ZMod N) :
    f x = reflEven f x + reflOdd f x := by
  simp only [reflEven, reflOdd]
  ring

theorem refl_orthogonal {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    innerProd (reflEven f) (reflOdd f) = 0 := by
  have hneg : ∑ x : ZMod N, reflEven f (-x) * reflOdd f (-x) =
      ∑ x : ZMod N, reflEven f x * reflOdd f x :=
    Equiv.sum_comp (Equiv.neg (ZMod N)) (fun x => reflEven f x * reflOdd f x)
  have hanti : ∑ x : ZMod N, reflEven f (-x) * reflOdd f (-x) =
      -∑ x : ZMod N, reflEven f x * reflOdd f x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [reflEven, reflOdd, neg_neg]
    ring
  unfold innerProd
  linarith

theorem refl_pythagoras {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    l2Sq f = l2Sq (reflEven f) + l2Sq (reflOdd f) := by
  have h := refl_orthogonal f
  unfold l2Sq innerProd at *
  have hexp : ∑ x : ZMod N, (f x) ^ 2 =
      ∑ x : ZMod N, ((reflEven f x) ^ 2 + (reflOdd f x) ^ 2 + 2 * (reflEven f x * reflOdd f x)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [refl_decomp f x]
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h]
  ring

theorem goldbachConv_eq_even_sub_odd {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    goldbachConv f = l2Sq (reflEven f) - l2Sq (reflOdd f) := by
  unfold goldbachConv l2Sq
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [reflEven, reflOdd]
  ring

theorem goldbachConv_primeIndicator_pos_iff (N : ℕ) [NeZero N] :
    0 < goldbachConv (primeIndicator N) ↔ HasPair N := by
  unfold goldbachConv
  constructor
  · intro hpos
    have hex : ∃ x ∈ (Finset.univ : Finset (ZMod N)),
        0 < primeIndicator N x * primeIndicator N (-x) := by
      by_contra hall
      push_neg at hall
      have hle : ∑ x : ZMod N, primeIndicator N x * primeIndicator N (-x) ≤ 0 :=
        Finset.sum_nonpos (fun x hx => hall x hx)
      linarith
    rcases hex with ⟨x, -, hxpos⟩
    have hxne : x ≠ 0 := by
      intro h0
      subst h0
      simp [primeIndicator, Nat.not_prime_zero] at hxpos
    have hp : x.val.Prime := by
      by_contra hnp
      simp [primeIndicator, hnp] at hxpos
    have hq : (-x).val.Prime := by
      by_contra hnq
      simp [primeIndicator, hnq] at hxpos
    exact ⟨x.val, (-x).val, hp, hq, val_add_val_neg x hxne⟩
  · rintro ⟨p, q, hp, hq, hsum⟩
    have hp_lt : p < N := by
      have := hq.two_le
      omega
    have hq_lt : q < N := by
      have := hp.two_le
      omega
    let x : ZMod N := (p : ZMod N)
    have hxval : x.val = p := ZMod.val_natCast_of_lt hp_lt
    have hxne : x ≠ 0 := by
      intro h0
      have : x.val = 0 := (ZMod.val_eq_zero x).mpr h0
      have := hp.ne_zero
      omega
    have hnegval : (-x).val = q := by
      have := val_add_val_neg x hxne
      omega
    have hterm : primeIndicator N x * primeIndicator N (-x) = 1 := by
      simp [primeIndicator, hxval, hnegval, hp, hq]
    have hnonneg : ∀ y ∈ (Finset.univ : Finset (ZMod N)),
        0 ≤ primeIndicator N y * primeIndicator N (-y) := by
      intro y _
      unfold primeIndicator
      split_ifs <;> norm_num
    have hge : primeIndicator N x * primeIndicator N (-x) ≤
        ∑ y : ZMod N, primeIndicator N y * primeIndicator N (-y) :=
      Finset.single_le_sum hnonneg (Finset.mem_univ x)
    linarith

theorem hasPair_iff_even_gt_odd (N : ℕ) [NeZero N] :
    HasPair N ↔ l2Sq (reflOdd (primeIndicator N)) < l2Sq (reflEven (primeIndicator N)) := by
  rw [← goldbachConv_primeIndicator_pos_iff N, goldbachConv_eq_even_sub_odd]
  constructor <;> intro h <;> linarith

theorem hasPair_iff_odd_lt_half_l2 (N : ℕ) [NeZero N] :
    HasPair N ↔ 2 * l2Sq (reflOdd (primeIndicator N)) < l2Sq (primeIndicator N) := by
  rw [hasPair_iff_even_gt_odd N, refl_pythagoras (primeIndicator N)]
  constructor <;> intro h <;> linarith

/-! ### Theorem Group 2: Exact Transference Reduction for Reflection-Symmetric Models -/

theorem goldbachConv_transference {N : ℕ} [NeZero N] (f g : ZMod N → ℝ)
    (hg : ∀ x : ZMod N, g (-x) = g x) :
    goldbachConv f =
      l2Sq g + 2 * innerProd g (fun x => f x - g x) +
        l2Sq (reflEven (fun x => f x - g x)) - l2Sq (reflOdd (fun x => f x - g x)) := by
  rw [goldbachConv_eq_even_sub_odd]
  have hodd : reflOdd (fun x => f x - g x) = reflOdd f := by
    ext x
    simp only [reflOdd, hg x]
    ring
  rw [hodd]
  have heven : ∀ x : ZMod N, reflEven f x = g x + reflEven (fun y => f y - g y) x := by
    intro x
    simp only [reflEven, hg x]
    ring
  have hcross : innerProd g (reflEven (fun y => f y - g y)) = innerProd g (fun y => f y - g y) := by
    have hswap : ∑ x : ZMod N, g x * (f (-x) - g (-x)) = ∑ x : ZMod N, g x * (f x - g x) := by
      calc
        ∑ x : ZMod N, g x * (f (-x) - g (-x))
            = ∑ x : ZMod N, g (-x) * (f (-x) - g (-x)) := by
              refine Finset.sum_congr rfl fun x _ => by rw [hg x]
        _ = ∑ x : ZMod N, g x * (f x - g x) :=
              Equiv.sum_comp (Equiv.neg (ZMod N)) (fun x => g x * (f x - g x))
    unfold innerProd reflEven
    have : ∑ x : ZMod N, g x * ((f x - g x + (f (-x) - g (-x))) / 2) =
        (∑ x : ZMod N, g x * (f x - g x) + ∑ x : ZMod N, g x * (f (-x) - g (-x))) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [this, hswap]
    ring
  have hsq : l2Sq (reflEven f) =
      l2Sq g + 2 * innerProd g (reflEven (fun y => f y - g y)) +
        l2Sq (reflEven (fun y => f y - g y)) := by
    unfold l2Sq innerProd
    calc
      ∑ x : ZMod N, (reflEven f x) ^ 2
          = ∑ x : ZMod N, ((g x) ^ 2 + 2 * (g x * reflEven (fun y => f y - g y) x) +
              (reflEven (fun y => f y - g y) x) ^ 2) := by
            refine Finset.sum_congr rfl fun x _ => by rw [heven x]; ring
      _ = ∑ x : ZMod N, (g x) ^ 2 +
            2 * ∑ x : ZMod N, g x * reflEven (fun y => f y - g y) x +
            ∑ x : ZMod N, (reflEven (fun y => f y - g y) x) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsq, hcross]
  ring

/-! ### Theorem Group 3: Exact Discrete Fourier Phase-Asymmetry Identity -/

noncomputable def omega (N : ℕ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))

lemma omega_pow_eq_exp (N : ℕ) (k : ℕ) :
    omega N ^ k = Complex.exp ((-(2 * Real.pi * (k : ℝ) / (N : ℝ)) : ℝ) * Complex.I) := by
  unfold omega
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma omega_pow_re (N : ℕ) (k : ℕ) :
    (omega N ^ k).re = Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  rw [omega_pow_eq_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma omega_pow_im (N : ℕ) (k : ℕ) :
    (omega N ^ k).im = -Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ)) := by
  rw [omega_pow_eq_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

lemma omega_pow_N (N : ℕ) [NeZero N] : omega N ^ N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold omega
  rw [← Complex.exp_nat_mul]
  have harg : (N : ℂ) * (-2 * Real.pi * Complex.I / (N : ℂ)) = -(2 * Real.pi * Complex.I) := by
    field_simp [hN]
  rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

lemma omega_pow_eq_one_iff (N : ℕ) [NeZero N] (m : ℕ) : omega N ^ m = 1 ↔ N ∣ m := by
  have hN_ne : N ≠ 0 := NeZero.ne N
  have hN_c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne
  constructor
  · intro h
    unfold omega at h
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have hmul : (m : ℂ) * (-2 * Real.pi * Complex.I / (N : ℂ)) =
        (-(m : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) := by ring
    rw [hmul] at hk
    have hdiv : -(m : ℂ) / (N : ℂ) = (k : ℂ) := mul_right_cancel₀ h2piI hk
    have heq_c : -(m : ℂ) = (k : ℂ) * (N : ℂ) := by
      have := congrArg (fun z => z * (N : ℂ)) hdiv
      simpa [div_mul_cancel₀ _ hN_c] using this
    have heq_z : -(m : ℤ) = k * (N : ℤ) := by exact_mod_cast heq_c
    have hdvd_z : (N : ℤ) ∣ (m : ℤ) := ⟨-k, by linarith⟩
    exact Int.ofNat_dvd.mp hdvd_z
  · rintro ⟨k, rfl⟩
    rw [pow_mul, omega_pow_N, one_pow]

lemma root_of_unity_sum (N : ℕ) [NeZero N] (m : ℕ) :
    ∑ ξ : ZMod N, (omega N ^ m) ^ ξ.val = if N ∣ m then (N : ℂ) else 0 := by
  have hrew : ∑ ξ : ZMod N, (omega N ^ m) ^ ξ.val =
      ∑ i ∈ Finset.range N, (omega N ^ m) ^ i := by
    rw [← Equiv.sum_comp (finEquivZMod N)]
    rw [Fin.sum_univ_eq_sum_range (fun i => (omega N ^ m) ^ (finEquivZMod N ⟨i, by omega⟩).val)]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < N := Finset.mem_range.mp hi
      simp [finEquivZMod, ZMod.val_natCast_of_lt hilt]
  -- Wait: simpler rewrite via Finset.sum_nbij to avoid Fin proof obligation in Fin.sum_univ_eq_sum_range
  clear hrew
  have hbij : ∑ ξ : ZMod N, (omega N ^ m) ^ ξ.val =
      ∑ i ∈ Finset.range N, (omega N ^ m) ^ i := by
    symm
    refine Finset.sum_nbij (fun i => (i : ZMod N)) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro a ha b hb hab
      have ha' : a < N := Finset.mem_range.mp ha
      have hb' : b < N := Finset.mem_range.mp hb
      have := congrArg ZMod.val hab
      rw [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] at this
      exact this
    · intro ξ _
      exact ⟨ξ.val, Finset.mem_range.mpr (ZMod.val_lt ξ), ZMod.natCast_zmod_val ξ⟩
    · intro i hi
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)]
  rw [hbij]
  by_cases hdiv : N ∣ m
  · simp only [hdiv, ↓reduceIte]
    rw [(omega_pow_eq_one_iff N m).mpr hdiv]
    simp
  · simp only [hdiv, ↓reduceIte]
    have hne : omega N ^ m ≠ 1 := fun h => hdiv ((omega_pow_eq_one_iff N m).mp h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm m N, pow_mul, omega_pow_N, one_pow, sub_self, zero_div]

lemma omega_pow_conj (N : ℕ) [NeZero N] (k : ℕ) :
    starRingEnd ℂ (omega N ^ k) = (omega N ^ k)⁻¹ := by
  have hmul : omega N ^ k * starRingEnd ℂ (omega N ^ k) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_apply, omega_pow_re, omega_pow_im]
    norm_cast
    have := Real.cos_sq_add_sin_sq (2 * Real.pi * (k : ℝ) / (N : ℝ))
    linarith
  exact eq_inv_of_mul_eq_one_right hmul

lemma omega_pow_neg_val (N : ℕ) [NeZero N] (ξ y : ZMod N) :
    starRingEnd ℂ (omega N ^ (ξ.val * y.val)) = omega N ^ (ξ.val * (-y).val) := by
  rw [omega_pow_conj]
  symm
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← pow_add, ← mul_add]
  by_cases hy : y = 0
  · subst hy
    simp
  · rw [val_add_val_neg y hy, mul_comm, pow_mul, omega_pow_N, one_pow]

noncomputable def dft {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (ξ : ZMod N) : ℂ :=
  ∑ x : ZMod N, (f x : ℂ) * omega N ^ (ξ.val * x.val)

theorem dft_sq_sum {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ ξ : ZMod N, (dft f ξ) ^ 2 = (N : ℂ) * (goldbachConv f : ℂ) := by
  have h1 : ∑ ξ : ZMod N, (dft f ξ) ^ 2 =
      ∑ ξ : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
        (f x : ℂ) * (f y : ℂ) * (omega N ^ (x.val + y.val)) ^ ξ.val := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    unfold dft
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← pow_mul, mul_comm (x.val + y.val) ξ.val, mul_add, pow_add]
    ring
  rw [h1, Finset.sum_comm]
  have h2 : ∀ x : ZMod N,
      ∑ ξ : ZMod N, ∑ y : ZMod N, (f x : ℂ) * (f y : ℂ) * (omega N ^ (x.val + y.val)) ^ ξ.val =
      (N : ℂ) * ((f x : ℂ) * (f (-x) : ℂ)) := by
    intro x
    rw [Finset.sum_comm]
    have hinner : ∀ y : ZMod N,
        ∑ ξ : ZMod N, (f x : ℂ) * (f y : ℂ) * (omega N ^ (x.val + y.val)) ^ ξ.val =
        if y = -x then (N : ℂ) * ((f x : ℂ) * (f y : ℂ)) else 0 := by
      intro y
      rw [← Finset.mul_sum, root_of_unity_sum]
      have hiff : N ∣ x.val + y.val ↔ y = -x := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        constructor
        · intro h; exact eq_neg_of_add_eq_zero_right h
        · intro h; rw [h, add_neg_cancel]
      split_ifs with h1 h2
      · ring
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · ring
    simp_rw [hinner]
    simp
  simp_rw [h2]
  rw [← Finset.mul_sum]
  unfold goldbachConv
  push_cast
  rfl

theorem fourier_phase_asymmetry {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ ξ : ZMod N, ((dft f ξ).re ^ 2 - (dft f ξ).im ^ 2) = (N : ℝ) * goldbachConv f := by
  have h := congrArg Complex.re (dft_sq_sum f)
  rw [Complex.re_sum] at h
  have hlhs : ∑ ξ : ZMod N, ((dft f ξ) ^ 2).re =
      ∑ ξ : ZMod N, ((dft f ξ).re ^ 2 - (dft f ξ).im ^ 2) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [sq, Complex.mul_re]
    ring
  rw [hlhs] at h
  have hrhs : ((N : ℂ) * (goldbachConv f : ℂ)).re = (N : ℝ) * goldbachConv f := by
    norm_cast
  rw [hrhs] at h
  exact h

theorem parseval_zmod {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ ξ : ZMod N, ((dft f ξ).re ^ 2 + (dft f ξ).im ^ 2) = (N : ℝ) * l2Sq f := by
  have hC : ∑ ξ : ZMod N, dft f ξ * starRingEnd ℂ (dft f ξ) = (N : ℂ) * (l2Sq f : ℂ) := by
    have h1 : ∑ ξ : ZMod N, dft f ξ * starRingEnd ℂ (dft f ξ) =
        ∑ ξ : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
          (f x : ℂ) * (f y : ℂ) * (omega N ^ (x.val + (-y).val)) ^ ξ.val := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      unfold dft
      rw [map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, omega_pow_neg_val, ← pow_mul,
          mul_comm (x.val + (-y).val) ξ.val, mul_add, pow_add]
      ring
    rw [h1, Finset.sum_comm]
    have h2 : ∀ x : ZMod N,
        ∑ ξ : ZMod N, ∑ y : ZMod N,
          (f x : ℂ) * (f y : ℂ) * (omega N ^ (x.val + (-y).val)) ^ ξ.val =
        (N : ℂ) * ((f x : ℂ) ^ 2) := by
      intro x
      rw [Finset.sum_comm]
      have hinner : ∀ y : ZMod N,
          ∑ ξ : ZMod N, (f x : ℂ) * (f y : ℂ) * (omega N ^ (x.val + (-y).val)) ^ ξ.val =
          if y = x then (N : ℂ) * ((f x : ℂ) * (f y : ℂ)) else 0 := by
        intro y
        rw [← Finset.mul_sum, root_of_unity_sum]
        have hiff : N ∣ x.val + (-y).val ↔ y = x := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          constructor
          · intro h; exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h)).symm
          · intro h; rw [h, add_neg_cancel]
        split_ifs with h1 h2
        · ring
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · ring
      simp_rw [hinner]
      simp [sq]
    simp_rw [h2]
    rw [← Finset.mul_sum]
    unfold l2Sq
    push_cast
    rfl
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  have hlhs : ∑ ξ : ZMod N, (dft f ξ * starRingEnd ℂ (dft f ξ)).re =
      ∑ ξ : ZMod N, ((dft f ξ).re ^ 2 + (dft f ξ).im ^ 2) := by
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hlhs] at hre
  have hrhs : ((N : ℂ) * (l2Sq f : ℂ)).re = (N : ℝ) * l2Sq f := by
    norm_cast
  rw [hrhs] at hre
  exact hre

theorem hasPair_iff_fourier_im_lt_half_parseval (N : ℕ) [NeZero N] :
    HasPair N ↔
      ∑ ξ : ZMod N, (dft (primeIndicator N) ξ).im ^ 2 <
        ((N : ℝ) / 2) * l2Sq (primeIndicator N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hasym := fourier_phase_asymmetry (primeIndicator N)
  have hpars := parseval_zmod (primeIndicator N)
  have him : 2 * ∑ ξ : ZMod N, (dft (primeIndicator N) ξ).im ^ 2 =
      (N : ℝ) * l2Sq (primeIndicator N) - (N : ℝ) * goldbachConv (primeIndicator N) := by
    have hsub : ∑ ξ : ZMod N, ((dft (primeIndicator N) ξ).re ^ 2 + (dft (primeIndicator N) ξ).im ^ 2) -
        ∑ ξ : ZMod N, ((dft (primeIndicator N) ξ).re ^ 2 - (dft (primeIndicator N) ξ).im ^ 2) =
        2 * ∑ ξ : ZMod N, (dft (primeIndicator N) ξ).im ^ 2 := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => by ring
    linarith
  rw [← goldbachConv_primeIndicator_pos_iff N]
  constructor
  · intro hpos
    have hmul : 0 < (N : ℝ) * goldbachConv (primeIndicator N) := mul_pos hNpos hpos
    linarith
  · intro hlt
    have hmul : 0 < (N : ℝ) * goldbachConv (primeIndicator N) := by linarith
    exact pos_of_mul_pos_right hmul hNpos.le

/-! ### Theorem Group 4: Directed Prime Cayley Graph Trace Equivalence -/

noncomputable def cayleyAdj {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (x y : ZMod N) : ℝ :=
  f (y - x)

theorem cayley_trace_sq {N : ℕ} [NeZero N] (f : ZMod N → ℝ) :
    ∑ x : ZMod N, ∑ y : ZMod N, cayleyAdj f x y * cayleyAdj f y x =
      (N : ℝ) * goldbachConv f := by
  have hinner : ∀ x : ZMod N,
      ∑ y : ZMod N, cayleyAdj f x y * cayleyAdj f y x = goldbachConv f := by
    intro x
    unfold cayleyAdj goldbachConv
    have hshift : ∑ y : ZMod N, f (y - x) * f (x - y) =
        ∑ d : ZMod N, f d * f (-d) := by
      refine (Equiv.sum_comp (Equiv.subRight x) (fun d => f d * f (-d))).symm.trans ?_
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [neg_sub]
    exact hshift
  simp_rw [hinner]
  simp [ZMod.card N]

theorem hasPair_iff_cayley_trace_pos (N : ℕ) [NeZero N] :
    HasPair N ↔
      0 < ∑ x : ZMod N, ∑ y : ZMod N,
        cayleyAdj (primeIndicator N) x y * cayleyAdj (primeIndicator N) y x := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [cayley_trace_sq, ← goldbachConv_primeIndicator_pos_iff N]
  exact ⟨fun h => mul_pos hNpos h, fun h => pos_of_mul_pos_right h hNpos.le⟩

/-! ### Theorem Group 5: Deterministic Reflection-Paired Zero-Goldbach Rademacher Barrier -/

def orientMap (N : ℕ) (σ : ℕ → Bool) (x : ℕ) : ZMod N :=
  if σ x then (x : ZMod N) else -(x : ZMod N)

def pairedSet (N : ℕ) (S : Finset ℕ) (σ : ℕ → Bool) : Finset (ZMod N) :=
  S.image (orientMap N σ)

noncomputable def pairedInd (N : ℕ) (S : Finset ℕ) (σ : ℕ → Bool) (z : ZMod N) : ℝ :=
  if z ∈ pairedSet N S σ then 1 else 0

lemma orientMap_injOn {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ 2 * x < N) (σ : ℕ → Bool) :
    Set.InjOn (orientMap N σ) (S : Set ℕ) := by
  intro a ha b hb hab
  have ha' := hS a ha
  have hb' := hS b hb
  have ha_lt : a < N := by omega
  have hb_lt : b < N := by omega
  have ha_ne : (a : ZMod N) ≠ 0 := by
    intro h0
    have := (ZMod.val_eq_zero (a : ZMod N)).mpr h0
    rw [ZMod.val_natCast_of_lt ha_lt] at this
    omega
  have hb_ne : (b : ZMod N) ≠ 0 := by
    intro h0
    have := (ZMod.val_eq_zero (b : ZMod N)).mpr h0
    rw [ZMod.val_natCast_of_lt hb_lt] at this
    omega
  unfold orientMap at hab
  cases hσa : σ a <;> cases hσb : σ b <;> simp only [hσa, hσb, ↓reduceIte] at hab
  · have hneg : (a : ZMod N) = (b : ZMod N) := neg_inj.mp hab
    have := congrArg ZMod.val hneg
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at this
  · have hsum : (a : ZMod N) + (b : ZMod N) = 0 := by
      rw [← hab, add_neg_cancel]
    have hmod : (a + b) % N = 0 := by
      have := ZMod.val_add (a : ZMod N) (b : ZMod N)
      rw [hsum, ZMod.val_zero, ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at this
      exact this.symm
    omega
  · have hsum : (a : ZMod N) + (b : ZMod N) = 0 := by
      rw [hab, add_neg_cancel]
    have hmod : (a + b) % N = 0 := by
      have := ZMod.val_add (a : ZMod N) (b : ZMod N)
      rw [hsum, ZMod.val_zero, ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at this
      exact this.symm
    omega
  · have := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at this

theorem pairedSet_card {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ 2 * x < N) (σ : ℕ → Bool) :
    (pairedSet N S σ).card = S.card :=
  Finset.card_image_of_injOn (orientMap_injOn hS σ)

theorem pairedSet_disjoint_neg {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ 2 * x < N) (σ : ℕ → Bool) (z : ZMod N) :
    z ∈ pairedSet N S σ → -z ∉ pairedSet N S σ := by
  intro hz hnz
  rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hnz with ⟨b, hb, hbeq⟩
  have ha' := hS a ha
  have hb' := hS b hb
  have ha_lt : a < N := by omega
  have hb_lt : b < N := by omega
  unfold orientMap at hbeq
  cases hσa : σ a <;> cases hσb : σ b <;> simp only [hσa, hσb, ↓reduceIte, neg_neg] at hbeq
  · have hsum : (b : ZMod N) + (a : ZMod N) = 0 := by
      rw [eq_neg_of_eq_neg hbeq, neg_add_cancel]
    have hmod : (b + a) % N = 0 := by
      have := ZMod.val_add (b : ZMod N) (a : ZMod N)
      rw [hsum, ZMod.val_zero, ZMod.val_natCast_of_lt hb_lt, ZMod.val_natCast_of_lt ha_lt] at this
      exact this.symm
    omega
  · have : b = a := by
      have := congrArg ZMod.val hbeq
      rwa [ZMod.val_natCast_of_lt hb_lt, ZMod.val_natCast_of_lt ha_lt] at this
    subst this
    rw [hσa] at hσb
    exact Bool.false_ne_true hσb
  · have : b = a := by
      have hpos : (b : ZMod N) = (a : ZMod N) := neg_inj.mp hbeq
      have := congrArg ZMod.val hpos
      rwa [ZMod.val_natCast_of_lt hb_lt, ZMod.val_natCast_of_lt ha_lt] at this
    subst this
    rw [hσa] at hσb
    exact Bool.true_ne_false hσb
  · have hsum : (b : ZMod N) + (a : ZMod N) = 0 := by
      rw [hbeq, neg_add_cancel]
    have hmod : (b + a) % N = 0 := by
      have := ZMod.val_add (b : ZMod N) (a : ZMod N)
      rw [hsum, ZMod.val_zero, ZMod.val_natCast_of_lt hb_lt, ZMod.val_natCast_of_lt ha_lt] at this
      exact this.symm
    omega

theorem pairedSet_zero_goldbach {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ 2 * x < N) (σ : ℕ → Bool) :
    goldbachConv (pairedInd N S σ) = 0 := by
  unfold goldbachConv
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z ∈ pairedSet N S σ
  · have hnz := pairedSet_disjoint_neg hS σ z hz
    simp [pairedInd, hz, hnz]
  · simp [pairedInd, hz]

theorem pairedSet_energy_saturation {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ 2 * x < N) (σ : ℕ → Bool) :
    l2Sq (reflEven (pairedInd N S σ)) = l2Sq (reflOdd (pairedInd N S σ)) := by
  have h := pairedSet_zero_goldbach hS σ
  rw [goldbachConv_eq_even_sub_odd] at h
  linarith

theorem pairedSet_dft_eq_sum {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ 2 * x < N) (σ : ℕ → Bool) (ξ : ZMod N) :
    dft (pairedInd N S σ) ξ =
      ∑ x ∈ S, omega N ^ (ξ.val * (orientMap N σ x).val) := by
  unfold dft pairedInd
  have h1 : ∑ z : ZMod N, (if z ∈ pairedSet N S σ then (1 : ℝ) else 0 : ℂ) * omega N ^ (ξ.val * z.val) =
      ∑ z ∈ pairedSet N S σ, omega N ^ (ξ.val * z.val) := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z : ZMod N => z ∈ pairedSet N S σ) = pairedSet N S σ := by
      ext z; simp
    calc
      ∑ z : ZMod N, ((if z ∈ pairedSet N S σ then (1 : ℝ) else 0 : ℝ) : ℂ) * omega N ^ (ξ.val * z.val)
          = ∑ z : ZMod N, if z ∈ pairedSet N S σ then omega N ^ (ξ.val * z.val) else 0 := by
            refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
      _ = ∑ z ∈ Finset.univ.filter (fun z : ZMod N => z ∈ pairedSet N S σ), omega N ^ (ξ.val * z.val) := by
            rw [Finset.sum_filter]
      _ = ∑ z ∈ pairedSet N S σ, omega N ^ (ξ.val * z.val) := by rw [hfilt]
  rw [h1]
  exact Finset.sum_image (fun a ha b hb hab => orientMap_injOn hS σ ha hb hab)

theorem pairedSet_dft_re_invariant {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ 2 * x < N) (σ : ℕ → Bool) (ξ : ZMod N) :
    (dft (pairedInd N S σ) ξ).re =
      ∑ x ∈ S, Real.cos (2 * Real.pi * ((ξ.val * x : ℕ) : ℝ) / (N : ℝ)) := by
  rw [pairedSet_dft_eq_sum hS σ ξ, Complex.re_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := hS x hx
  have hxlt : x < N := by omega
  unfold orientMap
  cases hσx : σ x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← omega_pow_neg_val N ξ (x : ZMod N), Complex.conj_re,
        ZMod.val_natCast_of_lt hxlt, omega_pow_re]
  · simp only [↓reduceIte, ZMod.val_natCast_of_lt hxlt, omega_pow_re]

theorem pairedSet_dft_im_rademacher {N : ℕ} [NeZero N] {S : Finset ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ 2 * x < N) (σ : ℕ → Bool) (ξ : ZMod N) :
    (dft (pairedInd N S σ) ξ).im =
      -∑ x ∈ S, (if σ x then (1 : ℝ) else -1) *
        Real.sin (2 * Real.pi * ((ξ.val * x : ℕ) : ℝ) / (N : ℝ)) := by
  rw [pairedSet_dft_eq_sum hS σ ξ, Complex.im_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := hS x hx
  have hxlt : x < N := by omega
  unfold orientMap
  cases hσx : σ x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← omega_pow_neg_val N ξ (x : ZMod N), Complex.conj_im,
        ZMod.val_natCast_of_lt hxlt, omega_pow_im]
    ring
  · simp only [↓reduceIte, ZMod.val_natCast_of_lt hxlt, omega_pow_im]
    ring

def flipAt {α : Type*} [DecidableEq α] (a : α) : (α → Bool) ≃ (α → Bool) where
  toFun σ := Function.update σ a (!σ a)
  invFun σ := Function.update σ a (!σ a)
  left_inv σ := by
    ext x
    by_cases h : x = a <;> simp [h]
  right_inv σ := by
    ext x
    by_cases h : x = a <;> simp [h]

theorem rademacher_second_moment {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℝ) :
    ∑ σ : α → Bool, (∑ x : α, (if σ x then (1 : ℝ) else -1) * c x) ^ 2 =
      (2 : ℝ) ^ Fintype.card α * ∑ x : α, (c x) ^ 2 := by
  have hexp : ∑ σ : α → Bool, (∑ x : α, (if σ x then (1 : ℝ) else -1) * c x) ^ 2 =
      ∑ x : α, ∑ y : α, c x * c y *
        ∑ σ : α → Bool, (if σ x then (1 : ℝ) else -1) * (if σ y then (1 : ℝ) else -1) := by
    have h1 : ∀ σ : α → Bool, (∑ x : α, (if σ x then (1 : ℝ) else -1) * c x) ^ 2 =
        ∑ x : α, ∑ y : α, c x * c y *
          ((if σ x then (1 : ℝ) else -1) * (if σ y then (1 : ℝ) else -1)) := by
      intro σ
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum]
  rw [hexp]
  have hinner : ∀ x y : α,
      ∑ σ : α → Bool, (if σ x then (1 : ℝ) else -1) * (if σ y then (1 : ℝ) else -1) =
        if x = y then (2 : ℝ) ^ Fintype.card α else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have h1 : ∀ σ : α → Bool,
          (if σ x then (1 : ℝ) else -1) * (if σ x then (1 : ℝ) else -1) = 1 := by
        intro σ; cases σ x <;> norm_num
      simp_rw [h1]
      simp [Fintype.card_fun]
    · simp only [hxy, ↓reduceIte]
      have hswap : ∑ σ : α → Bool,
            (if flipAt x σ x then (1 : ℝ) else -1) * (if flipAt x σ y then (1 : ℝ) else -1) =
          ∑ σ : α → Bool, (if σ x then (1 : ℝ) else -1) * (if σ y then (1 : ℝ) else -1) :=
        Equiv.sum_comp (flipAt x) (fun σ =>
          (if σ x then (1 : ℝ) else -1) * (if σ y then (1 : ℝ) else -1))
      have hneg : ∑ σ : α → Bool,
            (if flipAt x σ x then (1 : ℝ) else -1) * (if flipAt x σ y then (1 : ℝ) else -1) =
          -∑ σ : α → Bool, (if σ x then (1 : ℝ) else -1) * (if σ y then (1 : ℝ) else -1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hfx : flipAt x σ x = !σ x := by simp [flipAt]
        have hfy : flipAt x σ y = σ y := by simp [flipAt, Ne.symm hxy]
        rw [hfx, hfy]
        cases σ x <;> cases σ y <;> norm_num
      linarith
  simp_rw [hinner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [sq, mul_comm]

end GoldbachFourierBarrier
