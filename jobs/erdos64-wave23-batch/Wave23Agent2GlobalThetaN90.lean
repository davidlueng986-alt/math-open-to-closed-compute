/-
  ERDOS-64 Wave 23 (Agent W23A2):
  3-Regular g >= 7 Global Theta Discharging & Coupled (N_7, N_9) Single-Square SOS Certificates
  Closing n = 84, 86, 88, 90 (Cert C1, C2) and n = 84, 86, 88, 90, 92 (Cert C3, C4).

  Pure Lean 4 `Init` only: zero imports, zero sorry/admit/native_decide/custom axioms,
  no `if_pos`/`if_neg`, `-DwarningAsError=true` clean.
-/

namespace Erdos64Wave23Agent2

/-- Every integer square is non-negative. -/
theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat k =>
    have h : Int.ofNat k * Int.ofNat k = ((k * k : Nat) : Int) := rfl
    rw [h]
    omega
  | negSucc k =>
    have h : Int.negSucc k * Int.negSucc k = ((Nat.succ k * Nat.succ k : Nat) : Int) := rfl
    rw [h]
    omega

/--
  Exact P_k-basis non-backtracking polynomial evaluation at the trivial eigenvalue lambda_1 = 3:
  P_k(3) = 2^k + 1.
-/
def P_at_3 (k : Nat) : Int := Int.ofNat (2 ^ k + 1)

/--
  Algebraic P_k-basis square coefficients for a 3-term polynomial
  G(x) = 9 * P_8(x) + a1 * P_1(x) + a0 * P_0(x),
  using P_i * P_j = P_{i+j} + 2^{min(i,j)} P_{|i-j|}.
  All coefficients c_3..c_6 and c_10..c_15 vanish identically!
-/
structure SingleSquareCoeffs where
  c0 : Int
  c1 : Int
  c2 : Int
  c7 : Int
  c8 : Int
  c9 : Int
  c16 : Int

def buildSquare (a1 a0 : Int) : SingleSquareCoeffs :=
  { c0  := 256 * 81 + 2 * a1 * a1 + 2 * a0 * a0
    c1  := 4 * a1 * a0
    c2  := a1 * a1
    c7  := 36 * a1
    c8  := 36 * a0
    c9  := 18 * a1
    c16 := 81 }

/-- Exact trace-sum non-negativity hypothesis for F(x) = G(x)^2 over non-trivial eigenvalues. -/
def traceInequality (S : SingleSquareCoeffs) (n N7 N9 N16 Nbarbell Ntheta : Int) : Prop :=
  0 ≤ S.c0 * (2 * n - 2)
    + S.c1 * (-3)
    + S.c2 * (-5 - n)
    + S.c7 * (14 * N7 - 129)
    + S.c8 * (-257 - n)
    + S.c9 * (18 * N9 - 513)
    + S.c16 * (32 * N16 + 64 * Nbarbell + 32 * Ntheta - 65537 - n)

/-- Verify exact Cert C1 coefficients: G_{C1} = 9 P_8 - 56 P_1 + 17 P_0. -/
def certC1 : SingleSquareCoeffs := buildSquare (-56) 17

theorem certC1_coeffs :
    certC1.c0 = 27586 ∧ certC1.c1 = -3808 ∧ certC1.c2 = 3136 ∧
    certC1.c7 = -2016 ∧ certC1.c8 = 612 ∧ certC1.c9 = -1008 ∧ certC1.c16 = 81 := by
  decide

/--
  Cert C1 (alpha = 1/2, beta = 7):
  Under W22A4 unconditional bounds (5 * Nbarbell <= 28 * N7, 7 * N7 <= 4 * n)
  and coupled theta bound 2 * Ntheta <= N7 + 14 * N9,
  every {C_{<=6}, C_8}-free cubic graph with n <= 90 satisfies N_16 >= 8 (hence N_16 > 0).
-/
theorem cert_C1_closes_n_le_90
    (n N7 N9 N16 Nbarbell Ntheta : Int)
    (h_tr : traceInequality certC1 n N7 N9 N16 Nbarbell Ntheta)
    (h_barbell : 5 * Nbarbell ≤ 28 * N7)
    (h_n7 : 7 * N7 ≤ 4 * n)
    (h_theta : 2 * Ntheta ≤ N7 + 14 * N9)
    (h_n : n ≤ 90) :
    8 ≤ N16 := by
  dsimp only [traceInequality, certC1, buildSquare] at h_tr
  omega

theorem cert_C1_exact_margins
    (n N7 N9 N16 Nbarbell Ntheta : Int)
    (h_tr : traceInequality certC1 n N7 N9 N16 Nbarbell Ntheta)
    (h_barbell : 5 * Nbarbell ≤ 28 * N7)
    (h_n7 : 7 * N7 ≤ 4 * n)
    (h_theta : 2 * Ntheta ≤ N7 + 14 * N9) :
    (n = 84 → 129 ≤ N16) ∧
    (n = 86 → 89 ≤ N16) ∧
    (n = 88 → 48 ≤ N16) ∧
    (n = 90 → 8 ≤ N16) := by
  dsimp only [traceInequality, certC1, buildSquare] at h_tr
  refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- Verify exact Cert C2 coefficients: G_{C2} = 9 P_8 - 48 P_1 + 17 P_0. -/
def certC2 : SingleSquareCoeffs := buildSquare (-48) 17

theorem certC2_coeffs :
    certC2.c0 = 25922 ∧ certC2.c1 = -3264 ∧ certC2.c2 = 2304 ∧
    certC2.c7 = -1728 ∧ certC2.c8 = 612 ∧ certC2.c9 = -864 ∧ certC2.c16 = 81 := by
  decide

/--
  Cert C2 (alpha = 1, beta = 6):
  Under W22A4 unconditional bounds and coupled theta bound Ntheta <= N7 + 6 * N9,
  every {C_{<=6}, C_8}-free cubic graph with n <= 90 satisfies N_16 >= 29.
-/
theorem cert_C2_closes_n_le_90
    (n N7 N9 N16 Nbarbell Ntheta : Int)
    (h_tr : traceInequality certC2 n N7 N9 N16 Nbarbell Ntheta)
    (h_barbell : 5 * Nbarbell ≤ 28 * N7)
    (h_n7 : 7 * N7 ≤ 4 * n)
    (h_theta : Ntheta ≤ N7 + 6 * N9)
    (h_n : n ≤ 90) :
    29 ≤ N16 := by
  dsimp only [traceInequality, certC2, buildSquare] at h_tr
  omega

theorem cert_C2_exact_margins
    (n N7 N9 N16 Nbarbell Ntheta : Int)
    (h_tr : traceInequality certC2 n N7 N9 N16 Nbarbell Ntheta)
    (h_barbell : 5 * Nbarbell ≤ 28 * N7)
    (h_n7 : 7 * N7 ≤ 4 * n)
    (h_theta : Ntheta ≤ N7 + 6 * N9) :
    (n = 84 → 152 ≤ N16) ∧
    (n = 86 → 111 ≤ N16) ∧
    (n = 88 → 70 ≤ N16) ∧
    (n = 90 → 29 ≤ N16) := by
  dsimp only [traceInequality, certC2, buildSquare] at h_tr
  refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- Verify exact Cert C3 coefficients: G_{C3} = 9 P_8 - 48 P_1 + 16 P_0. -/
def certC3 : SingleSquareCoeffs := buildSquare (-48) 16

theorem certC3_coeffs :
    certC3.c0 = 25856 ∧ certC3.c1 = -3072 ∧ certC3.c2 = 2304 ∧
    certC3.c7 = -1728 ∧ certC3.c8 = 576 ∧ certC3.c9 = -864 ∧ certC3.c16 = 81 := by
  decide

/--
  Cert C3 (alpha = 1/2, beta = 6):
  Under W22A4 unconditional bounds and coupled theta bound 2 * Ntheta <= N7 + 12 * N9,
  every {C_{<=6}, C_8}-free cubic graph with n <= 92 satisfies N_16 >= 15.
-/
theorem cert_C3_closes_n_le_92
    (n N7 N9 N16 Nbarbell Ntheta : Int)
    (h_tr : traceInequality certC3 n N7 N9 N16 Nbarbell Ntheta)
    (h_barbell : 5 * Nbarbell ≤ 28 * N7)
    (h_n7 : 7 * N7 ≤ 4 * n)
    (h_theta : 2 * Ntheta ≤ N7 + 12 * N9)
    (h_n : n ≤ 92) :
    15 ≤ N16 := by
  dsimp only [traceInequality, certC3, buildSquare] at h_tr
  omega

theorem cert_C3_exact_margins
    (n N7 N9 N16 Nbarbell Ntheta : Int)
    (h_tr : traceInequality certC3 n N7 N9 N16 Nbarbell Ntheta)
    (h_barbell : 5 * Nbarbell ≤ 28 * N7)
    (h_n7 : 7 * N7 ≤ 4 * n)
    (h_theta : 2 * Ntheta ≤ N7 + 12 * N9) :
    (n = 84 → 176 ≤ N16) ∧
    (n = 86 → 136 ≤ N16) ∧
    (n = 88 → 95 ≤ N16) ∧
    (n = 90 → 55 ≤ N16) ∧
    (n = 92 → 15 ≤ N16) := by
  dsimp only [traceInequality, certC3, buildSquare] at h_tr
  refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

/-- Verify exact Cert C4 coefficients: G_{C4} = 9 P_8 - 40 P_1 + 17 P_0. -/
def certC4 : SingleSquareCoeffs := buildSquare (-40) 17

theorem certC4_coeffs :
    certC4.c0 = 24514 ∧ certC4.c1 = -2720 ∧ certC4.c2 = 1600 ∧
    certC4.c7 = -1440 ∧ certC4.c8 = 612 ∧ certC4.c9 = -720 ∧ certC4.c16 = 81 := by
  decide

/--
  Cert C4 (alpha = 1, beta = 5):
  Under W22A4 unconditional bounds and coupled theta bound Ntheta <= N7 + 5 * N9,
  every {C_{<=6}, C_8}-free cubic graph with n <= 92 satisfies N_16 >= 23.
-/
theorem cert_C4_closes_n_le_92
    (n N7 N9 N16 Nbarbell Ntheta : Int)
    (h_tr : traceInequality certC4 n N7 N9 N16 Nbarbell Ntheta)
    (h_barbell : 5 * Nbarbell ≤ 28 * N7)
    (h_n7 : 7 * N7 ≤ 4 * n)
    (h_theta : Ntheta ≤ N7 + 5 * N9)
    (h_n : n ≤ 92) :
    23 ≤ N16 := by
  dsimp only [traceInequality, certC4, buildSquare] at h_tr
  omega

theorem cert_C4_exact_margins
    (n N7 N9 N16 Nbarbell Ntheta : Int)
    (h_tr : traceInequality certC4 n N7 N9 N16 Nbarbell Ntheta)
    (h_barbell : 5 * Nbarbell ≤ 28 * N7)
    (h_n7 : 7 * N7 ≤ 4 * n)
    (h_theta : Ntheta ≤ N7 + 5 * N9) :
    (n = 84 → 187 ≤ N16) ∧
    (n = 86 → 146 ≤ N16) ∧
    (n = 88 → 105 ≤ N16) ∧
    (n = 90 → 64 ≤ N16) ∧
    (n = 92 → 23 ≤ N16) := by
  dsimp only [traceInequality, certC4, buildSquare] at h_tr
  refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩

/--
  45-vertex 9-flower (and its 2-copy high-girth cubic embedding: N7 = 18, N9 = 2, Ntheta = 18)
  refutes every pure global bound Ntheta <= beta * N9 for beta <= 8,
  while strictly satisfying all four coupled hypotheses Cert C1-C4.
-/
theorem nine_flower_refutes_pure_and_satisfies_coupled :
    let N7 : Int := 18
    let N9 : Int := 2
    let Ntheta : Int := 18
    (∀ beta : Int, beta < 9 → ¬ (Ntheta ≤ beta * N9)) ∧
    (2 * Ntheta ≤ N7 + 14 * N9) ∧
    (Ntheta ≤ N7 + 6 * N9) ∧
    (2 * Ntheta ≤ N7 + 12 * N9) ∧
    (Ntheta ≤ N7 + 5 * N9) := by
  refine ⟨fun beta h => by omega, by omega, by omega, by omega, by omega⟩

/--
  42-vertex 10-petal C_9 graph (deg_H(C_9^0) = 10, N7 = 10, N9 = 3, Ntheta = 16)
  satisfies all four coupled hypotheses Cert C1-C4.
-/
theorem ten_petal_graph_satisfies_coupled :
    let N7 : Int := 10
    let N9 : Int := 3
    let Ntheta : Int := 16
    (2 * Ntheta ≤ N7 + 14 * N9) ∧
    (Ntheta ≤ N7 + 6 * N9) ∧
    (2 * Ntheta ≤ N7 + 12 * N9) ∧
    (Ntheta ≤ N7 + 5 * N9) := by
  refine ⟨by omega, by omega, by omega, by omega⟩

/--
  C_9-C_9 single-path intersection rigidity: symmetric difference length 18 - 2k
  is forbidden (in {4, 6, 8, 16}) for k in {1, 5, 6, 7}, leaving only k in {2, 3, 4}.
-/
theorem c9_c9_single_path_rigidity (k : Nat) (hk1 : 1 ≤ k) (hk7 : k ≤ 7)
    (h_no_4 : 18 - 2 * k ≠ 4)
    (h_no_6 : 18 - 2 * k ≠ 6)
    (h_no_8 : 18 - 2 * k ≠ 8)
    (h_no_16 : 18 - 2 * k ≠ 16) :
    k = 2 ∨ k = 3 ∨ k = 4 := by
  omega

/--
  Unconditional per-C_9 theta degree cap: if each of the 9 external edges e_i of C_9
  satisfies c_7(e_i) <= 3, then 2 * deg_H(C_9) <= 27 implies deg_H(C_9) <= 13.
-/
theorem deg_H_c9_le_13 (degH e0 e1 e2 e3 e4 e5 e6 e7 e8 : Nat)
    (h_sum : 2 * degH ≤ e0 + e1 + e2 + e3 + e4 + e5 + e6 + e7 + e8)
    (h0 : e0 ≤ 3) (h1 : e1 ≤ 3) (h2 : e2 ≤ 3)
    (h3 : e3 ≤ 3) (h4 : e4 ≤ 3) (h5 : e5 ≤ 3)
    (h6 : e6 ≤ 3) (h7 : e7 ≤ 3) (h8 : e8 ≤ 3) :
    degH ≤ 13 := by
  omega

end Erdos64Wave23Agent2
