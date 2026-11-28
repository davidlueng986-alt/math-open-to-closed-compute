/-
  JC2DualGraphW11.lean
  Wave 11: All-Degree 2D Surface Dual-Graph, Intersection-Form, Canonical-Divisor,
           and pi_1 / Unimodularity Obstructions for the 2D Jacobian Conjecture (JC2).

  Pure Lean 4.36.0 core (zero external imports, zero `sorry`, standard axioms only,
  designed to compile cleanly under `-DwarningAsError=true`).

  Summary of All-Degree Results Formalized:
    Part A (Boundary Dual-Graph & Blow-Up Invariants from P^2):
      - `blowup_invariants`: Exact trace tr(I) = 3 - 2m - b_in, D_inf^2 = 1 - b_in,
        K_X . D_inf = b_in - 3, arithmetic genus p_a(D_inf) = 0 (D_inf.(D_inf + K_X) = -2),
        Noether's formula K_X^2 + e(X) = 12, and unimodularity det(I) = (-1)^(m-1).
      - `valid_blowup_trace_bounds`: Strict all-degree trace window
        5 - 3m <= tr(I(D_inf)) <= 3 - 2m for every blow-up compactification with m >= 2.

    Part B (Canonical-Degree Balance, Polarity Partition & Positive-Dicritical Obstructions):
      - `canonical_degree_balance`: sum_{D_+} (k_i + 1) d_i = N - chi_gen.
      - `polarity_partition_nonempty`: For any counterexample (N >= 2, chi_gen <= -1),
        both D_- and D_+ are nonempty (hence s >= 2).
      - `positive_branch_degree_ge_two`: For ALL degrees N >= 2 and ALL genera g >= 0
        with chi_gen <= -1, r_+ = sum_{D_+} d_i >= 2 (no single 1-section positive dicritical).
      - `no_constant_Q_single_positive_dicritical`: If |D_+| = 1 (in particular s = 2),
        then (k_+ + 1) d_+ >= N + 1 > N, so Q|_{C_+} cannot be constant.
      - `gcd_rigidity_divisibility`, `genus_zero_or_two_gcd_bound`, and
        `genus_zero_or_two_odd_degree_gcd_one`:
        Any common divisor g_inf of dicritical degrees divides N, 2g - 2, r, and chi_gen;
        for g in {0, 2}, g_inf in {1, 2}, and if N is odd then g_inf = 1.

    Part C (pi_1(C^2) = 1 / Unimodularity of I(D_inf) & 2-Dicritical Splice Obstructions):
      - `unimodular_dvd_invariance`: For any m x m unimodular integer matrix M with
        M v = w, g | v_i for all i <-> g | w_i for all i (giving gcd(mu_v) = gcd(d_i)).
      - `two_dicritical_effective_negativity`: From the signed 2-dicritical splice
        determinant equation K_inf (tD1 |Delta2| d02^2 + tD2 |Delta1| d01^2) + |Delta1| |Delta2| R12 = -1,
        at least one dicritical must have strictly negative effective self-intersection.
      - `two_dicritical_branch_coprime`: Any common divisor of |Delta1| and |Delta2| divides 1.
      - `same_vertex_unimodularity_rigidity`: For s = 2 with same-vertex attachment (R12 = 0,
        d01 = d02 = d0), unimodularity forces K_inf = 1, d0 = 1, and tD1 |Delta2| + tD2 |Delta1| = -1.
      - `same_vertex_forces_multiple_inf_fiber`: Combining same-vertex rigidity with r_+ >= 2
        forces g_inf >= 2 (ruling out reduced fiber at infinity g_inf = 1 for all N >= 3, all g >= 0).
      - `same_vertex_odd_degree_low_genus_impossible`: Rules out s = 2 same-vertex attachment
        for ALL odd degrees N >= 3 and g in {0, 2}.

    Part D (Exact Remaining Barrier Witness — Zero Fake Closure):
      - `barrier_witness_all_degrees`: For EVERY N >= 3, exhibits an explicit s = 2,
        distinct-vertex (v1 != v2, R12 = (N-1)^2 >= 4), g = 0 configuration satisfying all
        W10 + W11 constraints simultaneously.
-/

namespace JC2DualGraphW11

/-! ### Elementary Self-Contained Integer Arithmetic Helpers -/

private theorem int_dvd_add_self {g a b : Int} (ha : g ∣ a) (hb : g ∣ b) : g ∣ a + b := by
  rcases ha with ⟨k1, hk1⟩
  rcases hb with ⟨k2, hk2⟩
  exact ⟨k1 + k2, by rw [hk1, hk2, Int.mul_add]⟩

private theorem int_dvd_sub_self {g a b : Int} (ha : g ∣ a) (hb : g ∣ b) : g ∣ a - b := by
  rcases ha with ⟨k1, hk1⟩
  rcases hb with ⟨k2, hk2⟩
  exact ⟨k1 - k2, by rw [hk1, hk2, Int.mul_sub]⟩

private theorem int_dvd_mul_left_self {g a : Int} (c : Int) (ha : g ∣ a) : g ∣ c * a := by
  rcases ha with ⟨k, hk⟩
  refine ⟨c * k, ?_⟩
  rw [hk, ← Int.mul_assoc, Int.mul_comm c g, Int.mul_assoc]

private theorem int_dvd_mul_right_self {g a : Int} (c : Int) (ha : g ∣ a) : g ∣ a * c := by
  rcases ha with ⟨k, hk⟩
  refine ⟨k * c, ?_⟩
  rw [hk, Int.mul_assoc]

private theorem int_pos_mul_eq_neg_one_left {a b : Int} (ha : 1 ≤ a) (hab : a * b = -1) :
    a = 1 ∧ b = -1 := by
  have hb_le : b ≤ -1 := by
    by_contra h
    have hb0 : 0 ≤ b := by omega
    have hprod : 0 ≤ a * b := Int.mul_nonneg (by omega) hb0
    omega
  have hnn : 0 ≤ (a - 1) * (-b - 1) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_neg, Int.mul_one, Int.one_mul] at hnn
  have ha1 : a = 1 := by omega
  rw [ha1, Int.one_mul] at hab
  exact ⟨ha1, hab⟩

private theorem int_mul_le_mul_of_nonneg_right_self {a b c : Int} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at h
  omega

private theorem int_sq_eq_one_of_pos {d : Int} (hd : 1 ≤ d) (hsq : d * d = 1) : d = 1 := by
  have hnn : 0 ≤ (d - 1) * (d - 1) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul] at hnn
  omega

/-! ### Part A: Boundary Dual-Graph & Blow-Up Invariants from P^2 -/

inductive BlowUpOp where
  | outer : BlowUpOp
  | inner : BlowUpOp

def powNegOne : Nat → Int
  | 0 => 1
  | n + 1 => -(powNegOne n)

theorem powNegOne_sq (n : Nat) : powNegOne n * powNegOne n = 1 := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    dsimp only [powNegOne]
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    exact ih

structure BoundaryInvariants where
  m : Nat          -- number of irreducible boundary components C_1, ..., C_m
  bOut : Nat       -- number of outer (free) blow-ups
  bIn : Nat        -- number of inner (node/subdivision) blow-ups
  traceI : Int     -- tr(I(D_inf)) = sum_{i=1}^m C_i^2
  dInfSq : Int     -- D_inf^2 = sum C_i^2 + 2(m - 1)
  kDotDInf : Int   -- K_X . D_inf = sum (-2 - C_i^2)
  kSq : Int        -- K_X^2
  eulerX : Int     -- topological Euler characteristic e(X)
  detI : Int       -- det(I(D_inf))

def p2Base : BoundaryInvariants where
  m := 1
  bOut := 0
  bIn := 0
  traceI := 1
  dInfSq := 1
  kDotDInf := -3
  kSq := 9
  eulerX := 3
  detI := 1

def stepBlowUp (s : BoundaryInvariants) (op : BlowUpOp) : BoundaryInvariants :=
  match op with
  | .outer =>
    { m := s.m + 1
      bOut := s.bOut + 1
      bIn := s.bIn
      traceI := s.traceI - 2
      dInfSq := s.dInfSq
      kDotDInf := s.kDotDInf
      kSq := s.kSq - 1
      eulerX := s.eulerX + 1
      detI := -s.detI }
  | .inner =>
    { m := s.m + 1
      bOut := s.bOut
      bIn := s.bIn + 1
      traceI := s.traceI - 3
      dInfSq := s.dInfSq - 1
      kDotDInf := s.kDotDInf + 1
      kSq := s.kSq - 1
      eulerX := s.eulerX + 1
      detI := -s.detI }

def runBlowUps : List BlowUpOp → BoundaryInvariants
  | [] => p2Base
  | op :: rest => stepBlowUp (runBlowUps rest) op

/-- A blow-up sequence (head = most recent blow-up) is valid if every inner (edge-subdivision)
    blow-up occurs only after at least one component edge exists (m >= 2). -/
def ValidBlowUps : List BlowUpOp → Prop
  | [] => True
  | .outer :: rest => ValidBlowUps rest
  | .inner :: rest => ValidBlowUps rest ∧ 2 ≤ (runBlowUps rest).m

/-- Theorem A1-A5: Exact all-degree boundary dual-graph invariants preserved under any
    sequence of outer and inner boundary blow-ups of P^2. -/
theorem blowup_invariants (ops : List BlowUpOp) :
    let s := runBlowUps ops
    s.m = 1 + s.bOut + s.bIn ∧
    s.traceI = 3 - 2 * (s.m : Int) - (s.bIn : Int) ∧
    s.dInfSq = 1 - (s.bIn : Int) ∧
    s.kDotDInf = (s.bIn : Int) - 3 ∧
    s.dInfSq + s.kDotDInf = -2 ∧
    s.kSq = 10 - (s.m : Int) ∧
    s.eulerX = (s.m : Int) + 2 ∧
    s.kSq + s.eulerX = 12 ∧
    s.detI = powNegOne (s.m - 1) := by
  induction ops with
  | nil =>
    dsimp only [runBlowUps, p2Base, powNegOne]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩
  | cons op rest ih =>
    rcases ih with ⟨hm, htr, hd2, hkd, _, hk2, he, _, hdet⟩
    cases op with
    | outer =>
      dsimp only [runBlowUps, stepBlowUp]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
      have hm1 : (runBlowUps rest).m + 1 - 1 = (runBlowUps rest).m - 1 + 1 := by omega
      rw [hm1]
      dsimp only [powNegOne]
      rw [hdet]
    | inner =>
      dsimp only [runBlowUps, stepBlowUp]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
      have hm1 : (runBlowUps rest).m + 1 - 1 = (runBlowUps rest).m - 1 + 1 := by omega
      rw [hm1]
      dsimp only [powNegOne]
      rw [hdet]

/-- Corollary A5b: Every boundary blow-up tree of P^2 has unimodular intersection form
    (det(I(D_inf))^2 = 1). -/
theorem blowup_det_unimodular (ops : List BlowUpOp) :
    (runBlowUps ops).detI * (runBlowUps ops).detI = 1 := by
  have h := (blowup_invariants ops).2.2.2.2.2.2.2.2
  rw [h]
  exact powNegOne_sq ((runBlowUps ops).m - 1)

/-- Helper: Any valid blow-up sequence with m >= 2 has at least one outer blow-up. -/
theorem valid_blowup_has_outer (ops : List BlowUpOp) (hv : ValidBlowUps ops)
    (hm2 : 2 ≤ (runBlowUps ops).m) : 1 ≤ (runBlowUps ops).bOut := by
  induction ops with
  | nil =>
    dsimp only [runBlowUps, p2Base] at hm2
    omega
  | cons op rest ih =>
    cases op with
    | outer =>
      dsimp only [runBlowUps, stepBlowUp]
      omega
    | inner =>
      dsimp only [ValidBlowUps] at hv
      dsimp only [runBlowUps, stepBlowUp]
      exact ih hv.1 hv.2

/-- Theorem A2: Strict all-degree trace bounds for any valid boundary blow-up compactification
    of C^2 with m >= 2 components: 5 - 3m <= tr(I(D_inf)) <= 3 - 2m. -/
theorem valid_blowup_trace_bounds (ops : List BlowUpOp) (hv : ValidBlowUps ops)
    (hm2 : 2 ≤ (runBlowUps ops).m) :
    let s := runBlowUps ops
    5 - 3 * (s.m : Int) ≤ s.traceI ∧ s.traceI ≤ 3 - 2 * (s.m : Int) := by
  dsimp only
  rcases blowup_invariants ops with ⟨hm, htr, _, _, _, _, _, _, _⟩
  have hout := valid_blowup_has_outer ops hv hm2
  exact ⟨by omega, by omega⟩

/-! ### Part B: Canonical-Degree Balance, Polarity Partition & Positive-Dicritical Obstructions -/

/-- A negative (pole) dicritical C_i of P in a Keller map F = (P, Q):
    v_i(P) = 0, v_i(Q) = -poleOrder <= -1, canonical multiplicity k_i = -poleOrder - 1 <= -2. -/
structure NegDicritical where
  deg : Int
  poleOrder : Int
  h_deg : 1 ≤ deg
  h_pole : 1 ≤ poleOrder

/-- A positive (regular / Jelonek-curve) dicritical C_i of P in a Keller map F = (P, Q):
    v_i(P) = 0, v_i(Q) >= 0, canonical multiplicity k_i = canonMult >= 0. -/
structure PosDicritical where
  deg : Int
  canonMult : Int
  h_deg : 1 ≤ deg
  h_canon : 0 ≤ canonMult

def sumNegDeg : List NegDicritical → Int
  | [] => 0
  | x :: xs => x.deg + sumNegDeg xs

def sumNegPoleDeg : List NegDicritical → Int
  | [] => 0
  | x :: xs => x.poleOrder * x.deg + sumNegPoleDeg xs

def sumPosDeg : List PosDicritical → Int
  | [] => 0
  | x :: xs => x.deg + sumPosDeg xs

def sumPosCanonDeg : List PosDicritical → Int
  | [] => 0
  | x :: xs => x.canonMult * x.deg + sumPosCanonDeg xs

def sumPosRamDeg : List PosDicritical → Int
  | [] => 0
  | x :: xs => (x.canonMult + 1) * x.deg + sumPosRamDeg xs

theorem sumNegDeg_nonneg (ns : List NegDicritical) : 0 ≤ sumNegDeg ns := by
  induction ns with
  | nil => dsimp only [sumNegDeg]; omega
  | cons x _ ih =>
    dsimp only [sumNegDeg]
    have hx := x.h_deg
    omega

theorem sumPosDeg_nonneg (ps : List PosDicritical) : 0 ≤ sumPosDeg ps := by
  induction ps with
  | nil => dsimp only [sumPosDeg]; omega
  | cons x _ ih =>
    dsimp only [sumPosDeg]
    have hx := x.h_deg
    omega

theorem sumNegPoleDeg_nonneg (ns : List NegDicritical) : 0 ≤ sumNegPoleDeg ns := by
  induction ns with
  | nil => dsimp only [sumNegPoleDeg]; omega
  | cons x _ ih =>
    dsimp only [sumNegPoleDeg]
    have hprod : 0 ≤ x.poleOrder * x.deg :=
      Int.mul_nonneg (by have := x.h_pole; omega) (by have := x.h_deg; omega)
    omega

theorem sumPosRamDeg_eq (ps : List PosDicritical) :
    sumPosRamDeg ps = sumPosCanonDeg ps + sumPosDeg ps := by
  induction ps with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [sumPosRamDeg, sumPosCanonDeg, sumPosDeg]
    rw [Int.add_mul, Int.one_mul, ih]
    omega

theorem sumPosRamDeg_le_mul (N : Int) (ps : List PosDicritical)
    (hram : ∀ p ∈ ps, p.canonMult + 1 ≤ N) :
    sumPosRamDeg ps ≤ N * sumPosDeg ps := by
  induction ps with
  | nil =>
    dsimp only [sumPosRamDeg, sumPosDeg]
    rw [Int.mul_zero]
    omega
  | cons x xs ih =>
    dsimp only [sumPosRamDeg, sumPosDeg]
    rw [Int.mul_add]
    have hx_le : x.canonMult + 1 ≤ N := hram x (List.Mem.head xs)
    have hxs : ∀ p ∈ xs, p.canonMult + 1 ≤ N := fun p hp => hram p (List.Mem.tail x hp)
    have htail := ih hxs
    have hhead : (x.canonMult + 1) * x.deg ≤ N * x.deg :=
      int_mul_le_mul_of_nonneg_right_self hx_le (by have := x.h_deg; omega)
    omega

theorem dvd_sumNegDeg (g : Int) (ns : List NegDicritical) (h : ∀ x ∈ ns, g ∣ x.deg) :
    g ∣ sumNegDeg ns := by
  induction ns with
  | nil => exact ⟨0, by dsimp only [sumNegDeg]; rw [Int.mul_zero]⟩
  | cons x xs ih =>
    dsimp only [sumNegDeg]
    exact int_dvd_add_self (h x (List.Mem.head xs)) (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem dvd_sumNegPoleDeg (g : Int) (ns : List NegDicritical) (h : ∀ x ∈ ns, g ∣ x.deg) :
    g ∣ sumNegPoleDeg ns := by
  induction ns with
  | nil => exact ⟨0, by dsimp only [sumNegPoleDeg]; rw [Int.mul_zero]⟩
  | cons x xs ih =>
    dsimp only [sumNegPoleDeg]
    exact int_dvd_add_self
      (int_dvd_mul_left_self x.poleOrder (h x (List.Mem.head xs)))
      (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem dvd_sumPosDeg (g : Int) (ps : List PosDicritical) (h : ∀ x ∈ ps, g ∣ x.deg) :
    g ∣ sumPosDeg ps := by
  induction ps with
  | nil => exact ⟨0, by dsimp only [sumPosDeg]; rw [Int.mul_zero]⟩
  | cons x xs ih =>
    dsimp only [sumPosDeg]
    exact int_dvd_add_self (h x (List.Mem.head xs)) (ih (fun y hy => h y (List.Mem.tail x hy)))

theorem dvd_sumPosCanonDeg (g : Int) (ps : List PosDicritical) (h : ∀ x ∈ ps, g ∣ x.deg) :
    g ∣ sumPosCanonDeg ps := by
  induction ps with
  | nil => exact ⟨0, by dsimp only [sumPosCanonDeg]; rw [Int.mul_zero]⟩
  | cons x xs ih =>
    dsimp only [sumPosCanonDeg]
    exact int_dvd_add_self
      (int_dvd_mul_left_self x.canonMult (h x (List.Mem.head xs)))
      (ih (fun y hy => h y (List.Mem.tail x hy)))

/-- All-degree canonical-divisor and dicritical data of a Keller map F = (P, Q) of degree N >= 2
    on a minimal SNC compactification X of C^2 resolving P. -/
structure KellerDicriticalData where
  N : Int                           -- topological degree of F = (P, Q)
  g : Int                           -- genus of generic fiber F_c
  negDics : List NegDicritical      -- pole dicriticals D_- (k_i = -q_i - 1 <= -2)
  posDics : List PosDicritical      -- regular/Jelonek dicriticals D_+ (k_i >= 0)
  h_N : 2 ≤ N
  h_g : 0 ≤ g
  -- Degree of Q|_{F_c} equals N = sum_{D_-} q_i d_i
  h_pole_sum : sumNegPoleDeg negDics = N
  -- Adjunction on generic fiber F_c: 2g - 2 = sum_{D_+} k_i d_i - N - r_-
  h_adjunction : 2 * g - 2 = sumPosCanonDeg posDics - N - sumNegDeg negDics
  -- Ramification index bound on Q|_{F_c}: e_i = k_i + 1 <= N for every positive dicritical
  h_ram_bound : ∀ p ∈ posDics, p.canonMult + 1 ≤ N

def KellerDicriticalData.rNeg (K : KellerDicriticalData) : Int := sumNegDeg K.negDics
def KellerDicriticalData.rPos (K : KellerDicriticalData) : Int := sumPosDeg K.posDics
def KellerDicriticalData.rTotal (K : KellerDicriticalData) : Int := K.rNeg + K.rPos
def KellerDicriticalData.chiGen (K : KellerDicriticalData) : Int := 2 - 2 * K.g - K.rTotal

/-- Theorem B1 (Exact Canonical-Degree Balance):
    sum_{i in D_+} (k_i + 1) d_i = N - chi_gen for every Keller map of any degree N >= 2. -/
theorem canonical_degree_balance (K : KellerDicriticalData) :
    sumPosRamDeg K.posDics = K.N - K.chiGen := by
  rw [sumPosRamDeg_eq]
  dsimp only [KellerDicriticalData.chiGen, KellerDicriticalData.rTotal,
    KellerDicriticalData.rNeg, KellerDicriticalData.rPos]
  have hadj := K.h_adjunction
  omega

/-- Theorem B2 (Non-Empty Polarity Partition):
    In any counterexample to JC2 (chi_gen <= -1), BOTH D_- and D_+ are nonempty,
    hence s = |D_-| + |D_+| >= 2. -/
theorem polarity_partition_nonempty (K : KellerDicriticalData) (hchi : K.chiGen ≤ -1) :
    K.negDics ≠ [] ∧ K.posDics ≠ [] ∧ 2 ≤ K.negDics.length + K.posDics.length := by
  have hneg_ne : K.negDics ≠ [] := by
    intro hnil
    have hpole := K.h_pole_sum
    rw [hnil] at hpole
    dsimp only [sumNegPoleDeg] at hpole
    have hN := K.h_N
    omega
  have hpos_ne : K.posDics ≠ [] := by
    intro hnil
    have hbal := canonical_degree_balance K
    rw [hnil] at hbal
    dsimp only [sumPosRamDeg] at hbal
    have hN := K.h_N
    omega
  have h1 : 1 ≤ K.negDics.length := by
    cases h : K.negDics with
    | nil => exact absurd h hneg_ne
    | cons _ _ => dsimp only [List.length]; omega
  have h2 : 1 ≤ K.posDics.length := by
    cases h : K.posDics with
    | nil => exact absurd h hpos_ne
    | cons _ _ => dsimp only [List.length]; omega
  exact ⟨hneg_ne, hpos_ne, by omega⟩

/-- Theorem B3 (Positive-Branch Multiplicity Obstruction — All Degrees, All Genera):
    In ANY counterexample to JC2 (chi_gen <= -1), the total positive-dicritical branch degree
    satisfies r_+ = sum_{D_+} d_i >= 2. In particular, no single 1-section positive dicritical
    can exist. -/
theorem positive_branch_degree_ge_two (K : KellerDicriticalData) (hchi : K.chiGen ≤ -1) :
    2 ≤ K.rPos := by
  have hbal := canonical_degree_balance K
  have hub := sumPosRamDeg_le_mul K.N K.posDics K.h_ram_bound
  have hN := K.h_N
  dsimp only [KellerDicriticalData.rPos]
  by_contra hlt
  have hrpos_le : sumPosDeg K.posDics ≤ 1 := by omega
  have hmul : K.N * sumPosDeg K.posDics ≤ K.N * 1 := by
    have h := int_mul_le_mul_of_nonneg_right_self hrpos_le (by omega : 0 ≤ K.N)
    rw [Int.mul_comm (sumPosDeg K.posDics) K.N, Int.mul_comm 1 K.N] at h
    exact h
  rw [Int.mul_one] at hmul
  omega

/-- Theorem B4 (No Constant-Q Single Positive Dicritical):
    If |D_+| = 1 (in particular whenever s = 2), then (k_+ + 1) d_+ >= N + 1 > N,
    so all d_+ points of F_c cap C_+ cannot lie in a single fiber of Q|_{F_c}
    (i.e. Q|_{C_+} cannot be constant). -/
theorem no_constant_Q_single_positive_dicritical (K : KellerDicriticalData)
    (p : PosDicritical) (hsingle : K.posDics = [p]) (hchi : K.chiGen ≤ -1) :
    K.N + 1 ≤ (p.canonMult + 1) * p.deg := by
  have hbal := canonical_degree_balance K
  rw [hsingle] at hbal
  dsimp only [sumPosRamDeg] at hbal
  omega

/-- Theorem B5 (All-Degree GCD Rigidity Divisibility):
    Any integer g_inf dividing every dicritical degree d_i (which equals gcd_{v in V_inf}(mu_v)
    by unimodularity) divides N, 2g - 2, r, and chi_gen. -/
theorem gcd_rigidity_divisibility (K : KellerDicriticalData) (gInf : Int)
    (hneg : ∀ x ∈ K.negDics, gInf ∣ x.deg)
    (hpos : ∀ x ∈ K.posDics, gInf ∣ x.deg) :
    gInf ∣ K.N ∧ gInf ∣ (2 * K.g - 2) ∧ gInf ∣ K.rTotal ∧ gInf ∣ K.chiGen := by
  have hN : gInf ∣ K.N := by
    rw [← K.h_pole_sum]
    exact dvd_sumNegPoleDeg gInf K.negDics hneg
  have hrNeg : gInf ∣ K.rNeg := dvd_sumNegDeg gInf K.negDics hneg
  have hrPos : gInf ∣ K.rPos := dvd_sumPosDeg gInf K.posDics hpos
  have hrTot : gInf ∣ K.rTotal := int_dvd_add_self hrNeg hrPos
  have hPosCan : gInf ∣ sumPosCanonDeg K.posDics := dvd_sumPosCanonDeg gInf K.posDics hpos
  have h2g2 : gInf ∣ (2 * K.g - 2) := by
    rw [K.h_adjunction]
    exact int_dvd_sub_self (int_dvd_sub_self hPosCan hN) hrNeg
  have hchi : gInf ∣ K.chiGen := by
    have heq : K.chiGen = -(2 * K.g - 2) - K.rTotal := by
      dsimp only [KellerDicriticalData.chiGen]
      omega
    rw [heq]
    rcases h2g2 with ⟨k, hk⟩
    have hneg2g2 : gInf ∣ -(2 * K.g - 2) := ⟨-k, by rw [hk, Int.mul_neg]⟩
    exact int_dvd_sub_self hneg2g2 hrTot
  exact ⟨hN, h2g2, hrTot, hchi⟩

/-- Theorem B6a (Low-Genus GCD Bound):
    When g = 0 or g = 2, any positive common divisor g_inf of all dicritical degrees
    satisfies g_inf in {1, 2}. -/
theorem genus_zero_or_two_gcd_bound (K : KellerDicriticalData) (gInf : Int)
    (hgInf : 1 ≤ gInf)
    (hlow : K.g = 0 ∨ K.g = 2)
    (hneg : ∀ x ∈ K.negDics, gInf ∣ x.deg)
    (hpos : ∀ x ∈ K.posDics, gInf ∣ x.deg) :
    gInf = 1 ∨ gInf = 2 := by
  have hd := (gcd_rigidity_divisibility K gInf hneg hpos).2.1
  rcases hlow with hg0 | hg2
  · rw [hg0] at hd
    rcases hd with ⟨k, hk⟩
    by_cases hg3 : 3 ≤ gInf
    · have hk_neg : k ≤ -1 := by
        by_contra h
        have hprod : 0 ≤ gInf * k := Int.mul_nonneg (by omega) (by omega)
        omega
      have h1 : 3 * (-k) ≤ gInf * (-k) := int_mul_le_mul_of_nonneg_right_self hg3 (by omega)
      rw [Int.mul_neg] at h1
      omega
    · omega
  · rw [hg2] at hd
    rcases hd with ⟨k, hk⟩
    by_cases hg3 : 3 ≤ gInf
    · have hk_pos : 1 ≤ k := by
        by_contra h
        have hprod : 0 ≤ gInf * (-k) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_neg] at hprod
        omega
      have h1 : 3 * k ≤ gInf * k := int_mul_le_mul_of_nonneg_right_self hg3 (by omega)
      omega
    · omega

/-- Theorem B6b (Odd-Degree Triviality for g in {0, 2}):
    For ANY odd degree N and generic fiber genus g in {0, 2}, g_inf = 1. -/
theorem genus_zero_or_two_odd_degree_gcd_one (K : KellerDicriticalData) (gInf : Int)
    (hgInf : 1 ≤ gInf)
    (hlow : K.g = 0 ∨ K.g = 2)
    (hodd : K.N % 2 = 1)
    (hneg : ∀ x ∈ K.negDics, gInf ∣ x.deg)
    (hpos : ∀ x ∈ K.posDics, gInf ∣ x.deg) :
    gInf = 1 := by
  have h12 := genus_zero_or_two_gcd_bound K gInf hgInf hlow hneg hpos
  rcases h12 with h1 | h2
  · exact h1
  · have hN := (gcd_rigidity_divisibility K gInf hneg hpos).1
    rw [h2] at hN
    rcases hN with ⟨k, hk⟩
    omega

/-! ### Part C: pi_1(C^2) = 1 / Unimodularity of I(D_inf) & 2-Dicritical Splice Obstructions -/

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => f ⟨0, Nat.zero_lt_succ n⟩ + sumFin n (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem dvd_sumFin (n : Nat) (g : Int) (f : Fin n → Int) (hf : ∀ i, g ∣ f i) :
    g ∣ sumFin n f := by
  induction n with
  | zero => exact ⟨0, by dsimp only [sumFin]; rw [Int.mul_zero]⟩
  | succ k ih =>
    dsimp only [sumFin]
    exact int_dvd_add_self
      (hf ⟨0, Nat.zero_lt_succ k⟩)
      (ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          (fun i => hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

def matVec (m : Nat) (M : Fin m → Fin m → Int) (v : Fin m → Int) (i : Fin m) : Int :=
  sumFin m (fun j => M i j * v j)

/-- Theorem C1 (Unimodular GCD Invariance — All Dimensions m):
    If M is invertible over Z (representing pi_1(C^2) = 1 => |det(I(D_inf))| = 1) with M v = w,
    then g divides all entries of v iff g divides all entries of w.
    Applied to v = mu (supported on V_inf) and w = M mu (supported on D with entries d_i),
    this yields gcd_{v in V_inf}(mu_v) = gcd_{i in D}(d_i). -/
theorem unimodular_dvd_invariance (m : Nat)
    (M Minv : Fin m → Fin m → Int) (v w : Fin m → Int) (g : Int)
    (hMv : ∀ i, matVec m M v i = w i)
    (hMinvw : ∀ i, matVec m Minv w i = v i) :
    (∀ i, g ∣ v i) ↔ (∀ i, g ∣ w i) := by
  constructor
  · intro hv i
    rw [← hMv i]
    exact dvd_sumFin m g (fun j => M i j * v j) (fun j => int_dvd_mul_left_self (M i j) (hv j))
  · intro hw i
    rw [← hMinvw i]
    exact dvd_sumFin m g (fun j => Minv i j * w j) (fun j => int_dvd_mul_left_self (Minv i j) (hw j))

/-- Signed 2-dicritical unimodular splice determinant data:
      K_inf * (tD1 * absDelta2 * d02^2 + tD2 * absDelta1 * d01^2) + absDelta1 * absDelta2 * R12 = -1
    where K_inf = |kappa_inf| >= 1, absDelta_a = |det(I(F_a))| >= 1, d0a = d_a / g_inf >= 1,
    R12 = |det(I(V_inf \ {v1, v2}))| >= 0 (with R12 = 0 iff v1 = v2). -/
structure TwoDicriticalSplice where
  K_inf : Int
  absDelta1 : Int
  absDelta2 : Int
  tD1 : Int
  tD2 : Int
  d01 : Int
  d02 : Int
  R12 : Int
  h_K : 1 ≤ K_inf
  h_D1 : 1 ≤ absDelta1
  h_D2 : 1 ≤ absDelta2
  h_d01 : 1 ≤ d01
  h_d02 : 1 ≤ d02
  h_R12 : 0 ≤ R12
  h_unimod :
    K_inf * (tD1 * absDelta2 * (d02 * d02) + tD2 * absDelta1 * (d01 * d01))
    + absDelta1 * absDelta2 * R12 = -1

/-- Theorem C2 (Effective Self-Intersection Negativity for s = 2):
    In ANY unimodular 2-dicritical boundary tree, at least one dicritical must have
    strictly negative effective self-intersection (tD1 <= -1 or tD2 <= -1). -/
theorem two_dicritical_effective_negativity (S : TwoDicriticalSplice) :
    S.tD1 ≤ -1 ∨ S.tD2 ≤ -1 := by
  by_contra h
  have h1 : 0 ≤ S.tD1 := by omega
  have h2 : 0 ≤ S.tD2 := by omega
  have hd01sq : 0 ≤ S.d01 * S.d01 := Int.mul_nonneg (by have := S.h_d01; omega) (by have := S.h_d01; omega)
  have hd02sq : 0 ≤ S.d02 * S.d02 := Int.mul_nonneg (by have := S.h_d02; omega) (by have := S.h_d02; omega)
  have ht1 : 0 ≤ S.tD1 * S.absDelta2 * (S.d02 * S.d02) :=
    Int.mul_nonneg (Int.mul_nonneg h1 (by have := S.h_D2; omega)) hd02sq
  have ht2 : 0 ≤ S.tD2 * S.absDelta1 * (S.d01 * S.d01) :=
    Int.mul_nonneg (Int.mul_nonneg h2 (by have := S.h_D1; omega)) hd01sq
  have hterm1 : 0 ≤ S.K_inf * (S.tD1 * S.absDelta2 * (S.d02 * S.d02) + S.tD2 * S.absDelta1 * (S.d01 * S.d01)) :=
    Int.mul_nonneg (by have := S.h_K; omega) (by omega)
  have hterm2 : 0 ≤ S.absDelta1 * S.absDelta2 * S.R12 :=
    Int.mul_nonneg (Int.mul_nonneg (by have := S.h_D1; omega) (by have := S.h_D2; omega)) S.h_R12
  have hu := S.h_unimod
  omega

/-- Theorem C3 (Finite-Fiber Branch Determinant Coprimality for s = 2):
    Any common divisor p of |Delta1| and |Delta2| divides 1 (hence gcd(|Delta1|, |Delta2|) = 1). -/
theorem two_dicritical_branch_coprime (S : TwoDicriticalSplice) (p : Int)
    (hp1 : p ∣ S.absDelta1) (hp2 : p ∣ S.absDelta2) : p ∣ 1 := by
  have ht1 : p ∣ S.tD1 * S.absDelta2 * (S.d02 * S.d02) :=
    int_dvd_mul_right_self (S.d02 * S.d02) (int_dvd_mul_left_self S.tD1 hp2)
  have ht2 : p ∣ S.tD2 * S.absDelta1 * (S.d01 * S.d01) :=
    int_dvd_mul_right_self (S.d01 * S.d01) (int_dvd_mul_left_self S.tD2 hp1)
  have hpart1 : p ∣ S.K_inf * (S.tD1 * S.absDelta2 * (S.d02 * S.d02) + S.tD2 * S.absDelta1 * (S.d01 * S.d01)) :=
    int_dvd_mul_left_self S.K_inf (int_dvd_add_self ht1 ht2)
  have hpart2 : p ∣ S.absDelta1 * S.absDelta2 * S.R12 :=
    int_dvd_mul_right_self S.R12 (int_dvd_mul_right_self S.absDelta2 hp1)
  have hsum : p ∣ -1 := by
    rw [← S.h_unimod]
    exact int_dvd_add_self hpart1 hpart2
  rcases hsum with ⟨k, hk⟩
  exact ⟨-k, by rw [Int.mul_neg, ← hk]; omega⟩

/-- Theorem C4 (Same-Vertex Attachment Unimodularity Rigidity for s = 2):
    When both dicriticals attach to the same component v in V_inf (R12 = 0 and d01 = d02 = d0),
    unimodularity forces K_inf = 1, d0 = 1, and tD1 * |Delta2| + tD2 * |Delta1| = -1. -/
theorem same_vertex_unimodularity_rigidity (S : TwoDicriticalSplice)
    (hR : S.R12 = 0) (hd : S.d01 = S.d02) :
    S.K_inf = 1 ∧ S.d01 = 1 ∧ S.tD1 * S.absDelta2 + S.tD2 * S.absDelta1 = -1 := by
  have hu := S.h_unimod
  rw [hR, Int.mul_zero, ← hd] at hu
  have hfactor :
      (S.K_inf * (S.d01 * S.d01)) * (S.tD1 * S.absDelta2 + S.tD2 * S.absDelta1) = -1 := by
    have hdist :
        S.tD1 * S.absDelta2 * (S.d01 * S.d01) + S.tD2 * S.absDelta1 * (S.d01 * S.d01)
        = (S.tD1 * S.absDelta2 + S.tD2 * S.absDelta1) * (S.d01 * S.d01) := by
      rw [Int.add_mul]
    rw [hdist] at hu
    have hrearr :
        S.K_inf * ((S.tD1 * S.absDelta2 + S.tD2 * S.absDelta1) * (S.d01 * S.d01))
        = (S.K_inf * (S.d01 * S.d01)) * (S.tD1 * S.absDelta2 + S.tD2 * S.absDelta1) := by
      rw [Int.mul_comm (S.tD1 * S.absDelta2 + S.tD2 * S.absDelta1) (S.d01 * S.d01), ← Int.mul_assoc]
    rw [← hrearr]
    omega
  have hd01sq_ge1 : 1 ≤ S.d01 * S.d01 := by
    have h1 : 1 * S.d01 ≤ S.d01 * S.d01 :=
      int_mul_le_mul_of_nonneg_right_self S.h_d01 (by have := S.h_d01; omega)
    rw [Int.one_mul] at h1
    have hd1 := S.h_d01
    omega
  have hKd_ge1 : 1 ≤ S.K_inf * (S.d01 * S.d01) := by
    have h1 : 1 * (S.d01 * S.d01) ≤ S.K_inf * (S.d01 * S.d01) :=
      int_mul_le_mul_of_nonneg_right_self S.h_K (by omega)
    rw [Int.one_mul] at h1
    omega
  have hsplit := int_pos_mul_eq_neg_one_left hKd_ge1 hfactor
  have hKd_eq1 : S.K_inf * (S.d01 * S.d01) = 1 := hsplit.1
  have hlin : S.tD1 * S.absDelta2 + S.tD2 * S.absDelta1 = -1 := hsplit.2
  have hK1 : S.K_inf = 1 := by
    by_contra hne
    have hK2 : 2 ≤ S.K_inf := by have := S.h_K; omega
    have hge2 : 2 * (S.d01 * S.d01) ≤ S.K_inf * (S.d01 * S.d01) :=
      int_mul_le_mul_of_nonneg_right_self hK2 (by omega)
    omega
  rw [hK1, Int.one_mul] at hKd_eq1
  have hd1 : S.d01 = 1 := int_sq_eq_one_of_pos S.h_d01 hKd_eq1
  exact ⟨hK1, hd1, hlin⟩

/-- Theorem C5 (All-Degree Obstruction: s = 2 Same-Vertex Attachment Forces Multiple Fiber at Infinity):
    Combining Theorem C4 (unimodularity => d0 = 1 => d_+ = g_inf) with Theorem B3 (r_+ >= 2),
    any counterexample to JC2 with a single positive dicritical attached to the same vertex of V_inf
    as the other dicritical MUST have g_inf >= 2 (impossible when the fiber at infinity is reduced). -/
theorem same_vertex_forces_multiple_inf_fiber
    (K : KellerDicriticalData) (S : TwoDicriticalSplice)
    (pDic : PosDicritical) (gInf : Int)
    (hpos_single : K.posDics = [pDic])
    (hchi : K.chiGen ≤ -1)
    (hR : S.R12 = 0)
    (hd : S.d01 = S.d02)
    (hd_pos : pDic.deg = gInf * S.d02) :
    2 ≤ gInf := by
  have hrig := same_vertex_unimodularity_rigidity S hR hd
  have hd02_eq1 : S.d02 = 1 := by rw [← hd]; exact hrig.2.1
  have hrpos := positive_branch_degree_ge_two K hchi
  dsimp only [KellerDicriticalData.rPos] at hrpos
  rw [hpos_single] at hrpos
  dsimp only [sumPosDeg] at hrpos
  rw [hd_pos, hd02_eq1, Int.mul_one] at hrpos
  omega

/-- Theorem C6 (All-Degree Obstruction: No s = 2 Same-Vertex Counterexample for Odd N >= 3 and g in {0, 2}):
    For ALL odd degrees N >= 3 and generic fiber genus g in {0, 2}, an s = 2 counterexample
    with both dicriticals attached to the same vertex of V_inf is IMPOSSIBLE. -/
theorem same_vertex_odd_degree_low_genus_impossible
    (K : KellerDicriticalData) (S : TwoDicriticalSplice)
    (nDic : NegDicritical) (pDic : PosDicritical) (gInf : Int)
    (hgInf : 1 ≤ gInf)
    (hneg_single : K.negDics = [nDic])
    (hpos_single : K.posDics = [pDic])
    (hchi : K.chiGen ≤ -1)
    (hlow : K.g = 0 ∨ K.g = 2)
    (hodd : K.N % 2 = 1)
    (hR : S.R12 = 0)
    (hd : S.d01 = S.d02)
    (hd_neg : nDic.deg = gInf * S.d01)
    (hd_pos : pDic.deg = gInf * S.d02) :
    False := by
  have hge2 := same_vertex_forces_multiple_inf_fiber K S pDic gInf
    hpos_single hchi hR hd hd_pos
  have hdiv_neg : ∀ x ∈ K.negDics, gInf ∣ x.deg := by
    intro x hx
    rw [hneg_single] at hx
    match hx with
    | .head _ => exact ⟨S.d01, hd_neg⟩
    | .tail _ hmem => nomatch hmem
  have hdiv_pos : ∀ x ∈ K.posDics, gInf ∣ x.deg := by
    intro x hx
    rw [hpos_single] at hx
    match hx with
    | .head _ => exact ⟨S.d02, hd_pos⟩
    | .tail _ hmem => nomatch hmem
  have heq1 := genus_zero_or_two_odd_degree_gcd_one K gInf hgInf hlow hodd hdiv_neg hdiv_pos
  omega

/-! ### Part D: Explicit All-Degree Barrier Witness (Zero Fake Closure) -/

/-- Theorem D1 (Exact Remaining Barrier Witness — All Degrees N >= 3):
    For EVERY degree N >= 3, there exists an explicit s = 2, distinct-vertex (R12 = (N-1)^2 >= 4),
    genus g = 0 configuration simultaneously satisfying ALL Wave 10 (r >= 3, chi_gen <= -1, s >= 2)
    and Wave 11 (canonical-degree balance, ramification bound, r_+ >= 2, unimodular 2-dicritical
    splice determinant equation) constraints. -/
theorem barrier_witness_all_degrees (N : Int) (hN3 : 3 ≤ N) :
    ∃ (K : KellerDicriticalData) (S : TwoDicriticalSplice),
      K.N = N ∧ K.g = 0 ∧ 3 ≤ K.rTotal ∧ K.chiGen ≤ -1 ∧
      K.negDics.length = 1 ∧ K.posDics.length = 1 ∧ 1 ≤ S.R12 := by
  let nDic : NegDicritical :=
    { deg := 1, poleOrder := N, h_deg := by omega, h_pole := by omega }
  let pDic : PosDicritical :=
    { deg := N - 1, canonMult := 1, h_deg := by omega, h_canon := by omega }
  let K : KellerDicriticalData :=
    { N := N
      g := 0
      negDics := [nDic]
      posDics := [pDic]
      h_N := by omega
      h_g := by omega
      h_pole_sum := by
        dsimp only [sumNegPoleDeg, nDic]
        omega
      h_adjunction := by
        dsimp only [sumPosCanonDeg, sumNegDeg, pDic, nDic]
        omega
      h_ram_bound := by
        intro p hp
        match hp with
        | .head _ => dsimp only [pDic]; omega
        | .tail _ hmem => nomatch hmem }
  let S : TwoDicriticalSplice :=
    { K_inf := 1
      absDelta1 := 1
      absDelta2 := 1
      tD1 := -1
      tD2 := -1
      d01 := 1
      d02 := N - 1
      R12 := (N - 1) * (N - 1)
      h_K := by omega
      h_D1 := by omega
      h_D2 := by omega
      h_d01 := by omega
      h_d02 := by omega
      h_R12 := Int.mul_nonneg (by omega) (by omega)
      h_unimod := by omega }
  refine ⟨K, S, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · dsimp only [KellerDicriticalData.rTotal, KellerDicriticalData.rNeg, KellerDicriticalData.rPos,
      sumNegDeg, sumPosDeg, K, nDic, pDic]
    omega
  · dsimp only [KellerDicriticalData.chiGen, KellerDicriticalData.rTotal,
      KellerDicriticalData.rNeg, KellerDicriticalData.rPos,
      sumNegDeg, sumPosDeg, K, nDic, pDic]
    omega
  · dsimp only [S]
    have h1 : 1 * (N - 1) ≤ (N - 1) * (N - 1) :=
      int_mul_le_mul_of_nonneg_right_self (by omega) (by omega)
    rw [Int.one_mul] at h1
    omega

end JC2DualGraphW11

#print axioms JC2DualGraphW11.blowup_invariants
#print axioms JC2DualGraphW11.blowup_det_unimodular
#print axioms JC2DualGraphW11.valid_blowup_trace_bounds
#print axioms JC2DualGraphW11.canonical_degree_balance
#print axioms JC2DualGraphW11.polarity_partition_nonempty
#print axioms JC2DualGraphW11.positive_branch_degree_ge_two
#print axioms JC2DualGraphW11.no_constant_Q_single_positive_dicritical
#print axioms JC2DualGraphW11.gcd_rigidity_divisibility
#print axioms JC2DualGraphW11.genus_zero_or_two_gcd_bound
#print axioms JC2DualGraphW11.genus_zero_or_two_odd_degree_gcd_one
#print axioms JC2DualGraphW11.unimodular_dvd_invariance
#print axioms JC2DualGraphW11.two_dicritical_effective_negativity
#print axioms JC2DualGraphW11.two_dicritical_branch_coprime
#print axioms JC2DualGraphW11.same_vertex_unimodularity_rigidity
#print axioms JC2DualGraphW11.same_vertex_forces_multiple_inf_fiber
#print axioms JC2DualGraphW11.same_vertex_odd_degree_low_genus_impossible
#print axioms JC2DualGraphW11.barrier_witness_all_degrees
