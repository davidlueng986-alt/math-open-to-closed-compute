/-!
# Wave 23 Q* Wall #3 (W23-04): Obstruction II Multi-Remainder Cancellation

Pure Lean 4.36.0 core formalization (ZERO imports, ZERO `sorry`, ZERO custom axioms,
clean for `-DwarningAsError=true`).

## Main Theorems Formalized
1. `wronskian_pole_order_bound`: Universal characteristic-0 Wronskian pole-order ceiling
   `1 <= D <= r - 1` whenever the leading Wronskian coefficient `-r * (e + D) * C` must
   sit at a non-negative `T`-exponent `r - 1 - D >= 0`.
2. `first_window_nonvanishing_3_4`: Exact `(18, 24)` (`r = 3, e = 4`) first-window
   non-vanishing: `r1 * r2 = 0 /\ 2 * r1^3 - 9 * r2^2 = 0 -> r1 = 0 /\ r2 = 0`.
3. `first_window_nonvanishing_3_5`: Exact `(18, 30)` (`r = 3, e = 5`) first-window
   non-vanishing: `r1^3 - 9 * r2^2 = 0 /\ r1^2 * r2 = 0 -> r1 = 0 /\ r2 = 0`.
4. `first_window_nonvanishing_4_5`: Exact `(r = 4, e = 5)` 3-remainder first-window
   non-vanishing: `E1 = 0 /\ E2 = 0 /\ E3 = 0 -> r1 = 0 /\ r2 = 0 /\ r3 = 0`.
5. `ufd_locus_3_4_exact_and_s1_survives`: On the exact UFD parameterization
   `r1 = 18 * u^2, r2 = 36 * u^3` of `2 * r1^3 = 9 * r2^2`, the `g_P^{-2}` pole vanishes
   while the `g_P^{-1}` pole numerator `r1 * r2 = 648 * u^5` is nonzero for `u != 0`.
6. `ufd_locus_3_5_exact_and_s2_survives`: On the exact UFD parameterization
   `r1 = 9 * u^2, r2 = 9 * u^3` of `r1^3 = 9 * r2^2`, the `g_P^{-1}` pole vanishes
   while the `g_P^{-2}` pole numerator `r1^2 * r2 = 729 * u^7` is nonzero for `u != 0`.
7. `ufd_bracket_factorization_3_4`: On the `(3, 4)` UFD cancellation locus, the exact
   Poisson bracket `9 * [P, [P^{4/3}]_+]` factors identically as `-38880 * u^4 * g * Jgu`.
8. `top_degree_floor_threshold_3_4`: Guaranteed non-negative first-window pole degree
   floor `(e + r - 1) * M >= (r - 1) * m` at `(r = 3, e = 4, m = 6)` iff `M >= 2`.
9. `char2_control_separation_3_4` and `char3_control_separation_3_4`: Sharp
   characteristic-2 and characteristic-3 control-system separations.
-/

namespace JC2QStarWall3W23

/-! ### Elementary Zero-Divisor Helpers over `Int` -/

theorem sq_eq_zero {x : Int} (h : x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h0 | h0
  · exact h0
  · exact h0

theorem cube_eq_zero {x : Int} (h : x * x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h2 | h1
  · exact sq_eq_zero h2
  · exact h1

theorem pow4_eq_zero {x : Int} (h : x * x * x * x = 0) : x = 0 := by
  rcases Int.mul_eq_zero.mp h with h3 | h1
  · exact cube_eq_zero h3
  · exact h1

theorem pow5_ne_zero {u : Int} (hu : u ≠ 0) : u * u * u * u * u ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h4 | h1
  · exact hu (pow4_eq_zero h4)
  · exact hu h1

theorem pow7_ne_zero {u : Int} (hu : u ≠ 0) : u * u * u * u * u * u * u ≠ 0 := by
  intro h
  rcases Int.mul_eq_zero.mp h with h6 | h1
  · rcases Int.mul_eq_zero.mp h6 with h5 | h1'
    · exact pow5_ne_zero hu h5
    · exact hu h1'
  · exact hu h1

/-! ### Theorem 1: Universal Characteristic-0 Wronskian Pole-Order Bound -/

/--
In characteristic 0, the leading coefficient `-r * (e + D) * C` of the Wronskian
`W(T) = e * P'(T) * S(T) - r * P(T) * S'(T) = r * P(T) * E'(T) - e * P'(T) * E(T)`
at exponent `r - 1 - D` is nonzero whenever `r >= 2`, `e >= 1`, `D >= 1`, `C != 0`.
-/
theorem wronskian_leading_coeff_ne_zero (r e D C : Int)
    (hr : r ≥ 2) (he : e ≥ 1) (hD : D ≥ 1) (hC : C ≠ 0) :
    -(r * (e + D) * C) ≠ 0 := by
  intro h
  have hprod : r * (e + D) * C = 0 := by omega
  rcases Int.mul_eq_zero.mp hprod with hreD | hC0
  · rcases Int.mul_eq_zero.mp hreD with hr0 | heD0
    · omega
    · omega
  · exact hC hC0

/--
Universal Wronskian Pole-Order Ceiling:
Because `W(T) ∈ K[T]` has no negative `T`-exponents, any nonzero leading term at
exponent `r - 1 - D` must satisfy `r - 1 - D >= 0`, hence `1 <= D <= r - 1`.
-/
theorem wronskian_pole_order_bound (r e D C : Int)
    (hr : r ≥ 2) (he : e ≥ 1) (hD : D ≥ 1) (hC : C ≠ 0)
    (hpoly : -(r * (e + D) * C) ≠ 0 → r - 1 - D ≥ 0) :
    1 ≤ D ∧ D ≤ r - 1 := by
  have hne : -(r * (e + D) * C) ≠ 0 := wronskian_leading_coeff_ne_zero r e D C hr he hD hC
  have hnonneg : r - 1 - D ≥ 0 := hpoly hne
  exact ⟨hD, by omega⟩

/-! ### Theorem 2 & 3: Exact First-Window Non-Vanishing for `(3, 4)` and `(3, 5)` -/

/--
For `(18, 24)` (`r = 3, e = 4`), the first-window polar numerators are `r1 * r2` (at `g_P^{-1}`)
and `2 * r1^3 - 9 * r2^2` (at `g_P^{-2}`). Their simultaneous vanishing forces `r1 = 0 ∧ r2 = 0`.
-/
theorem first_window_nonvanishing_3_4 (r1 r2 : Int)
    (h1 : r1 * r2 = 0)
    (h2 : 2 * (r1 * r1 * r1) - 9 * (r2 * r2) = 0) :
    r1 = 0 ∧ r2 = 0 := by
  rcases Int.mul_eq_zero.mp h1 with hr1 | hr2
  · subst hr1
    have hr2sq : r2 * r2 = 0 := by omega
    exact ⟨rfl, sq_eq_zero hr2sq⟩
  · subst hr2
    have hr1cb : r1 * r1 * r1 = 0 := by omega
    exact ⟨cube_eq_zero hr1cb, rfl⟩

/--
For `(18, 30)` (`r = 3, e = 5`), the first-window polar numerators are `r1^3 - 9 * r2^2`
(at `g_P^{-1}`) and `r1^2 * r2` (at `g_P^{-2}`). Simultaneous vanishing forces `r1 = 0 ∧ r2 = 0`.
-/
theorem first_window_nonvanishing_3_5 (r1 r2 : Int)
    (h1 : r1 * r1 * r1 - 9 * (r2 * r2) = 0)
    (h2 : r1 * r1 * r2 = 0) :
    r1 = 0 ∧ r2 = 0 := by
  rcases Int.mul_eq_zero.mp h2 with hr1sq | hr2
  · have hr1 : r1 = 0 := sq_eq_zero hr1sq
    subst hr1
    have hr2sq : r2 * r2 = 0 := by omega
    exact ⟨rfl, sq_eq_zero hr2sq⟩
  · subst hr2
    have hr1cb : r1 * r1 * r1 = 0 := by omega
    exact ⟨cube_eq_zero hr1cb, rfl⟩

/-! ### Theorem 4: Exact 3-Remainder First-Window Non-Vanishing for `(r = 4, e = 5)` -/

/--
For `(r = 4, e = 5)`, the three first-window polar numerators (at `g_P^{-1}, g_P^{-2}, g_P^{-3}`)
are:
  `E1 = r1^3 - 8*r1*r3 - 4*r2^2`
  `E2 = r2 * (3*r1^2 - 8*r3)`
  `E3 = 7*r1^4 - 48*r1^2*r3 - 48*r1*r2^2 + 64*r3^2`.
Simultaneous vanishing forces `r1 = 0 ∧ r2 = 0 ∧ r3 = 0`.
-/
theorem first_window_nonvanishing_4_5 (r1 r2 r3 : Int)
    (hE1 : r1 * r1 * r1 - 8 * r1 * r3 - 4 * (r2 * r2) = 0)
    (hE2 : r2 * (3 * (r1 * r1) - 8 * r3) = 0)
    (hE3 : 7 * (r1 * r1 * r1 * r1) - 48 * (r1 * r1) * r3 - 48 * r1 * (r2 * r2) + 64 * (r3 * r3) = 0) :
    r1 = 0 ∧ r2 = 0 ∧ r3 = 0 := by
  rcases Int.mul_eq_zero.mp hE2 with hr2 | hlin
  · -- Case 1: r2 = 0
    subst hr2
    have hE1' : r1 * (r1 * r1 - 8 * r3) = 0 := by
      have hexp : r1 * (r1 * r1 - 8 * r3) = r1 * r1 * r1 - 8 * r1 * r3 := by
        rw [Int.mul_sub]
        have ha : r1 * (r1 * r1) = r1 * r1 * r1 := (Int.mul_assoc r1 r1 r1).symm
        have hb : r1 * (8 * r3) = 8 * r1 * r3 := by
          rw [← Int.mul_assoc, Int.mul_comm r1 8]
        rw [ha, hb]
      omega
    rcases Int.mul_eq_zero.mp hE1' with hr1 | hsq
    · subst hr1
      have hr3sq : r3 * r3 = 0 := by omega
      exact ⟨rfl, rfl, sq_eq_zero hr3sq⟩
    · have hr1sq : r1 * r1 = 8 * r3 := by omega
      have h4 : r1 * r1 * r1 * r1 = 64 * (r3 * r3) := by
        calc
          r1 * r1 * r1 * r1 = (r1 * r1) * (r1 * r1) := by rw [Int.mul_assoc (r1 * r1) r1 r1]
          _ = (8 * r3) * (8 * r3) := by rw [hr1sq]
          _ = 64 * (r3 * r3) := by
            rw [Int.mul_assoc, Int.mul_left_comm r3 8 r3, ← Int.mul_assoc]
      have h23 : (r1 * r1) * r3 = 8 * (r3 * r3) := by
        rw [hr1sq, Int.mul_assoc]
      have h128 : 128 * (r3 * r3) = 0 := by
        rw [h4, h23] at hE3
        omega
      have hr3sq : r3 * r3 = 0 := by omega
      have hr3 : r3 = 0 := sq_eq_zero hr3sq
      subst hr3
      have hr1sq0 : r1 * r1 = 0 := by omega
      exact ⟨sq_eq_zero hr1sq0, rfl, rfl⟩
  · -- Case 2: 3 * r1^2 = 8 * r3
    have h8r3 : 8 * r3 = 3 * (r1 * r1) := by omega
    have h8r1r3 : 8 * r1 * r3 = 3 * (r1 * r1 * r1) := by
      have hrot : r1 * (r1 * r1) = r1 * r1 * r1 := (Int.mul_assoc r1 r1 r1).symm
      calc
        8 * r1 * r3 = r1 * (8 * r3) := by rw [Int.mul_comm 8 r1, Int.mul_assoc]
        _ = r1 * (3 * (r1 * r1)) := by rw [h8r3]
        _ = 3 * (r1 * r1 * r1) := by rw [Int.mul_left_comm, hrot]
    have h4r2sq : 4 * (r2 * r2) = -(2 * (r1 * r1 * r1)) := by omega
    have h48r1r2sq : 48 * r1 * (r2 * r2) = -(24 * (r1 * r1 * r1 * r1)) := by
      calc
        48 * r1 * (r2 * r2) = 12 * r1 * (4 * (r2 * r2)) := by
          rw [Int.mul_assoc 12 r1, Int.mul_left_comm r1 4, ← Int.mul_assoc 12 4, ← Int.mul_assoc]
        _ = 12 * r1 * (-(2 * (r1 * r1 * r1))) := by rw [h4r2sq]
        _ = -(24 * (r1 * r1 * r1 * r1)) := by
          rw [Int.mul_neg]
          have hpos : 12 * r1 * (2 * (r1 * r1 * r1)) = 24 * (r1 * r1 * r1 * r1) := by
            have hrot : r1 * (r1 * r1 * r1) = r1 * r1 * r1 * r1 := by
              rw [← Int.mul_assoc r1 (r1 * r1) r1, ← Int.mul_assoc r1 r1 r1]
            calc
              12 * r1 * (2 * (r1 * r1 * r1))
                  = 12 * (r1 * (2 * (r1 * r1 * r1))) := by rw [Int.mul_assoc]
              _ = 12 * (2 * (r1 * (r1 * r1 * r1))) := by rw [Int.mul_left_comm]
              _ = 24 * (r1 * (r1 * r1 * r1)) := by rw [← Int.mul_assoc]
              _ = 24 * (r1 * r1 * r1 * r1) := by rw [hrot]
          rw [hpos]
    have h48r1sq_r3 : 48 * (r1 * r1) * r3 = 18 * (r1 * r1 * r1 * r1) := by
      calc
        48 * (r1 * r1) * r3 = 6 * (r1 * r1) * (8 * r3) := by
          rw [Int.mul_assoc 6 (r1 * r1), Int.mul_left_comm (r1 * r1) 8,
              ← Int.mul_assoc 6 8, ← Int.mul_assoc]
        _ = 6 * (r1 * r1) * (3 * (r1 * r1)) := by rw [h8r3]
        _ = 18 * (r1 * r1 * r1 * r1) := by
          calc
            6 * (r1 * r1) * (3 * (r1 * r1))
                = 6 * ((r1 * r1) * (3 * (r1 * r1))) := by rw [Int.mul_assoc]
            _ = 6 * (3 * ((r1 * r1) * (r1 * r1))) := by rw [Int.mul_left_comm]
            _ = 18 * ((r1 * r1) * (r1 * r1)) := by rw [← Int.mul_assoc]
            _ = 18 * (r1 * r1 * r1 * r1) := by rw [← Int.mul_assoc (r1 * r1) r1 r1]
    have h64r3sq : 64 * (r3 * r3) = 9 * (r1 * r1 * r1 * r1) := by
      calc
        64 * (r3 * r3) = (8 * r3) * (8 * r3) := by
          rw [Int.mul_assoc, Int.mul_left_comm r3 8 r3, ← Int.mul_assoc]
        _ = (3 * (r1 * r1)) * (3 * (r1 * r1)) := by rw [h8r3]
        _ = 9 * (r1 * r1 * r1 * r1) := by
          calc
            (3 * (r1 * r1)) * (3 * (r1 * r1))
                = 3 * ((r1 * r1) * (3 * (r1 * r1))) := by rw [Int.mul_assoc]
            _ = 3 * (3 * ((r1 * r1) * (r1 * r1))) := by rw [Int.mul_left_comm]
            _ = 9 * ((r1 * r1) * (r1 * r1)) := by rw [← Int.mul_assoc]
            _ = 9 * (r1 * r1 * r1 * r1) := by rw [← Int.mul_assoc (r1 * r1) r1 r1]
    have h22 : 22 * (r1 * r1 * r1 * r1) = 0 := by
      rw [h48r1sq_r3, h48r1r2sq, h64r3sq] at hE3
      omega
    have hr1p4 : r1 * r1 * r1 * r1 = 0 := by omega
    have hr1 : r1 = 0 := pow4_eq_zero hr1p4
    subst hr1
    have hr3 : r3 = 0 := by omega
    subst hr3
    have hr2sq : r2 * r2 = 0 := by omega
    exact ⟨rfl, sq_eq_zero hr2sq, rfl⟩

/-! ### Theorem 5 & 6: Exact UFD Parameterizations and First-Window Survival -/

/--
On the exact UFD parameterization `r1 = 18*u^2`, `r2 = 36*u^3` for `(18, 24)`:
- `2*r1^3 - 9*r2^2 = 0` (`g_P^{-2}` cancels identically),
- `r1 * r2 = 648 * u^5` (`g_P^{-1}` survives for all `u != 0`, forcing `D_pole = 1`).
-/
theorem ufd_locus_3_4_exact_and_s1_survives (u : Int) :
    let r1 := 18 * (u * u)
    let r2 := 36 * (u * u * u)
    2 * (r1 * r1 * r1) - 9 * (r2 * r2) = 0 ∧
    r1 * r2 = 648 * (u * u * u * u * u) ∧
    (u ≠ 0 → r1 * r2 ≠ 0) := by
  intro r1 r2
  have hu6_1 : r1 * r1 * r1 = 5832 * (u * u * u * u * u * u) := by
    dsimp only [r1]
    have h1 : (18 * (u * u)) * (18 * (u * u)) = 324 * (u * u * u * u) := by
      calc
        (18 * (u * u)) * (18 * (u * u))
            = 18 * ((u * u) * (18 * (u * u))) := by rw [Int.mul_assoc]
        _ = 18 * (18 * ((u * u) * (u * u))) := by rw [Int.mul_left_comm]
        _ = 324 * ((u * u) * (u * u)) := by rw [← Int.mul_assoc]
        _ = 324 * (u * u * u * u) := by rw [← Int.mul_assoc (u * u) u u]
    rw [h1]
    calc
      324 * (u * u * u * u) * (18 * (u * u))
          = 324 * ((u * u * u * u) * (18 * (u * u))) := by rw [Int.mul_assoc]
      _ = 324 * (18 * ((u * u * u * u) * (u * u))) := by rw [Int.mul_left_comm]
      _ = 5832 * ((u * u * u * u) * (u * u)) := by rw [← Int.mul_assoc]
      _ = 5832 * (u * u * u * u * u * u) := by rw [← Int.mul_assoc (u * u * u * u) u u]
  have hu6_2 : r2 * r2 = 1296 * (u * u * u * u * u * u) := by
    dsimp only [r2]
    calc
      (36 * (u * u * u)) * (36 * (u * u * u))
          = 36 * ((u * u * u) * (36 * (u * u * u))) := by rw [Int.mul_assoc]
      _ = 36 * (36 * ((u * u * u) * (u * u * u))) := by rw [Int.mul_left_comm]
      _ = 1296 * ((u * u * u) * (u * u * u)) := by rw [← Int.mul_assoc]
      _ = 1296 * (u * u * u * u * u * u) := by
        rw [← Int.mul_assoc (u * u * u) (u * u) u, ← Int.mul_assoc (u * u * u) u u]
  have hu5 : r1 * r2 = 648 * (u * u * u * u * u) := by
    dsimp only [r1, r2]
    calc
      (18 * (u * u)) * (36 * (u * u * u))
          = 18 * ((u * u) * (36 * (u * u * u))) := by rw [Int.mul_assoc]
      _ = 18 * (36 * ((u * u) * (u * u * u))) := by rw [Int.mul_left_comm]
      _ = 648 * ((u * u) * (u * u * u)) := by rw [← Int.mul_assoc]
      _ = 648 * (u * u * u * u * u) := by
        rw [← Int.mul_assoc (u * u) (u * u) u, ← Int.mul_assoc (u * u) u u]
  refine ⟨by omega, hu5, ?_⟩
  intro hu hzero
  rw [hu5] at hzero
  have hp5 : u * u * u * u * u = 0 := by omega
  exact pow5_ne_zero hu hp5

/--
On the exact UFD parameterization `r1 = 9*u^2`, `r2 = 9*u^3` for `(18, 30)`:
- `r1^3 - 9*r2^2 = 0` (`g_P^{-1}` cancels identically),
- `r1^2 * r2 = 729 * u^7` (`g_P^{-2}` survives for all `u != 0`, forcing `D_pole = 2`).
-/
theorem ufd_locus_3_5_exact_and_s2_survives (u : Int) :
    let r1 := 9 * (u * u)
    let r2 := 9 * (u * u * u)
    r1 * r1 * r1 - 9 * (r2 * r2) = 0 ∧
    r1 * r1 * r2 = 729 * (u * u * u * u * u * u * u) ∧
    (u ≠ 0 → r1 * r1 * r2 ≠ 0) := by
  intro r1 r2
  have hr1sq : r1 * r1 = 81 * (u * u * u * u) := by
    dsimp only [r1]
    calc
      (9 * (u * u)) * (9 * (u * u))
          = 9 * ((u * u) * (9 * (u * u))) := by rw [Int.mul_assoc]
      _ = 9 * (9 * ((u * u) * (u * u))) := by rw [Int.mul_left_comm]
      _ = 81 * ((u * u) * (u * u)) := by rw [← Int.mul_assoc]
      _ = 81 * (u * u * u * u) := by rw [← Int.mul_assoc (u * u) u u]
  have hu6_1 : r1 * r1 * r1 = 729 * (u * u * u * u * u * u) := by
    rw [hr1sq]
    dsimp only [r1]
    calc
      81 * (u * u * u * u) * (9 * (u * u))
          = 81 * ((u * u * u * u) * (9 * (u * u))) := by rw [Int.mul_assoc]
      _ = 81 * (9 * ((u * u * u * u) * (u * u))) := by rw [Int.mul_left_comm]
      _ = 729 * ((u * u * u * u) * (u * u)) := by rw [← Int.mul_assoc]
      _ = 729 * (u * u * u * u * u * u) := by rw [← Int.mul_assoc (u * u * u * u) u u]
  have hu6_2 : r2 * r2 = 81 * (u * u * u * u * u * u) := by
    dsimp only [r2]
    calc
      (9 * (u * u * u)) * (9 * (u * u * u))
          = 9 * ((u * u * u) * (9 * (u * u * u))) := by rw [Int.mul_assoc]
      _ = 9 * (9 * ((u * u * u) * (u * u * u))) := by rw [Int.mul_left_comm]
      _ = 81 * ((u * u * u) * (u * u * u)) := by rw [← Int.mul_assoc]
      _ = 81 * (u * u * u * u * u * u) := by
        rw [← Int.mul_assoc (u * u * u) (u * u) u, ← Int.mul_assoc (u * u * u) u u]
  have hu7 : r1 * r1 * r2 = 729 * (u * u * u * u * u * u * u) := by
    rw [hr1sq]
    dsimp only [r2]
    calc
      81 * (u * u * u * u) * (9 * (u * u * u))
          = 81 * ((u * u * u * u) * (9 * (u * u * u))) := by rw [Int.mul_assoc]
      _ = 81 * (9 * ((u * u * u * u) * (u * u * u))) := by rw [Int.mul_left_comm]
      _ = 729 * ((u * u * u * u) * (u * u * u)) := by rw [← Int.mul_assoc]
      _ = 729 * (u * u * u * u * u * u * u) := by
        rw [← Int.mul_assoc (u * u * u * u) (u * u) u, ← Int.mul_assoc (u * u * u * u) u u]
  refine ⟨by omega, hu7, ?_⟩
  intro hu hzero
  rw [hu7] at hzero
  have hp7 : u * u * u * u * u * u * u = 0 := by omega
  exact pow7_ne_zero hu hp7

/-! ### Theorem 7: Exact Poisson-Bracket Factorization Kill on UFD Cancellation Locus -/

/--
On the `(3, 4)` UFD locus `r1 = 18*u^2, r2 = 36*u^3`, with chain-rule brackets
`Jg1 = 36*u*Jgu`, `Jg2 = 108*u^2*Jgu`, `J12 = 0`:
`9 * [P, [P^{4/3}]_+] = -12*(Jg1*r2 + Jg2*r1)*g + 4*(Jg1*r1^2 - 3*Jg2*r2)`
factors identically as `-38880 * (u^4 * g * Jgu)`.
-/
theorem ufd_bracket_factorization_3_4 (g u Jgu : Int) :
    let r1 := 18 * (u * u)
    let r2 := 36 * (u * u * u)
    let Jg1 := 36 * u * Jgu
    let Jg2 := 108 * (u * u) * Jgu
    -12 * (Jg1 * r2 + Jg2 * r1) * g + 4 * (Jg1 * (r1 * r1) - 3 * Jg2 * r2) =
      -38880 * (u * u * u * u) * g * Jgu := by
  intro r1 r2 Jg1 Jg2
  have hterm1 : Jg1 * r2 = 1296 * (u * u * u * u) * Jgu := by
    dsimp only [Jg1, r2]
    calc
      36 * u * Jgu * (36 * (u * u * u))
          = 36 * u * (36 * (u * u * u)) * Jgu := by
            rw [Int.mul_assoc (36 * u) Jgu, Int.mul_comm Jgu, ← Int.mul_assoc]
      _ = 1296 * (u * u * u * u) * Jgu := by
            have h1 : 36 * u * (36 * (u * u * u)) = 1296 * (u * u * u * u) := by
              calc
                36 * u * (36 * (u * u * u))
                    = 36 * (u * (36 * (u * u * u))) := by rw [Int.mul_assoc]
                _ = 36 * (36 * (u * (u * u * u))) := by rw [Int.mul_left_comm]
                _ = 1296 * (u * (u * u * u)) := by rw [← Int.mul_assoc]
                _ = 1296 * (u * u * u * u) := by
                  rw [← Int.mul_assoc u (u * u) u, ← Int.mul_assoc u u u]
            rw [h1]
  have hterm2 : Jg2 * r1 = 1944 * (u * u * u * u) * Jgu := by
    dsimp only [Jg2, r1]
    calc
      108 * (u * u) * Jgu * (18 * (u * u))
          = 108 * (u * u) * (18 * (u * u)) * Jgu := by
            rw [Int.mul_assoc (108 * (u * u)) Jgu, Int.mul_comm Jgu, ← Int.mul_assoc]
      _ = 1944 * (u * u * u * u) * Jgu := by
            have h1 : 108 * (u * u) * (18 * (u * u)) = 1944 * (u * u * u * u) := by
              calc
                108 * (u * u) * (18 * (u * u))
                    = 108 * ((u * u) * (18 * (u * u))) := by rw [Int.mul_assoc]
                _ = 108 * (18 * ((u * u) * (u * u))) := by rw [Int.mul_left_comm]
                _ = 1944 * ((u * u) * (u * u)) := by rw [← Int.mul_assoc]
                _ = 1944 * (u * u * u * u) := by rw [← Int.mul_assoc (u * u) u u]
            rw [h1]
  have hr1sq : r1 * r1 = 324 * (u * u * u * u) := by
    dsimp only [r1]
    calc
      (18 * (u * u)) * (18 * (u * u))
          = 18 * ((u * u) * (18 * (u * u))) := by rw [Int.mul_assoc]
      _ = 18 * (18 * ((u * u) * (u * u))) := by rw [Int.mul_left_comm]
      _ = 324 * ((u * u) * (u * u)) := by rw [← Int.mul_assoc]
      _ = 324 * (u * u * u * u) := by rw [← Int.mul_assoc (u * u) u u]
  have hterm3 : Jg1 * (r1 * r1) = 11664 * (u * u * u * u * u) * Jgu := by
    rw [hr1sq]
    dsimp only [Jg1]
    calc
      36 * u * Jgu * (324 * (u * u * u * u))
          = 36 * u * (324 * (u * u * u * u)) * Jgu := by
            rw [Int.mul_assoc (36 * u) Jgu, Int.mul_comm Jgu, ← Int.mul_assoc]
      _ = 11664 * (u * u * u * u * u) * Jgu := by
            have h1 : 36 * u * (324 * (u * u * u * u)) = 11664 * (u * u * u * u * u) := by
              calc
                36 * u * (324 * (u * u * u * u))
                    = 36 * (u * (324 * (u * u * u * u))) := by rw [Int.mul_assoc]
                _ = 36 * (324 * (u * (u * u * u * u))) := by rw [Int.mul_left_comm]
                _ = 11664 * (u * (u * u * u * u)) := by rw [← Int.mul_assoc]
                _ = 11664 * (u * u * u * u * u) := by
                  rw [← Int.mul_assoc u (u * u * u) u,
                      ← Int.mul_assoc u (u * u) u,
                      ← Int.mul_assoc u u u]
            rw [h1]
  have hterm4 : Jg2 * r2 = 3888 * (u * u * u * u * u) * Jgu := by
    dsimp only [Jg2, r2]
    calc
      108 * (u * u) * Jgu * (36 * (u * u * u))
          = 108 * (u * u) * (36 * (u * u * u)) * Jgu := by
            rw [Int.mul_assoc (108 * (u * u)) Jgu, Int.mul_comm Jgu, ← Int.mul_assoc]
      _ = 3888 * (u * u * u * u * u) * Jgu := by
            have h1 : 108 * (u * u) * (36 * (u * u * u)) = 3888 * (u * u * u * u * u) := by
              calc
                108 * (u * u) * (36 * (u * u * u))
                    = 108 * ((u * u) * (36 * (u * u * u))) := by rw [Int.mul_assoc]
                _ = 108 * (36 * ((u * u) * (u * u * u))) := by rw [Int.mul_left_comm]
                _ = 3888 * ((u * u) * (u * u * u)) := by rw [← Int.mul_assoc]
                _ = 3888 * (u * u * u * u * u) := by
                  rw [← Int.mul_assoc (u * u) (u * u) u, ← Int.mul_assoc (u * u) u u]
            rw [h1]
  rw [hterm1, hterm2, hterm3, hterm4]
  have hg0 : 11664 * (u * u * u * u * u) * Jgu - 3 * (3888 * (u * u * u * u * u) * Jgu) = 0 := by
    omega
  rw [hg0]
  have hsum :
      1296 * (u * u * u * u) * Jgu + 1944 * (u * u * u * u) * Jgu =
        3240 * ((u * u * u * u) * Jgu) := by
    rw [Int.mul_assoc 1296, Int.mul_assoc 1944]
    omega
  rw [hsum]
  calc
    -12 * (3240 * ((u * u * u * u) * Jgu)) * g + 4 * 0
        = -38880 * ((u * u * u * u) * Jgu) * g := by
          rw [← Int.mul_assoc (-12) 3240]
          omega
    _ = -38880 * (u * u * u * u) * g * Jgu := by
          rw [← Int.mul_assoc (-38880) (u * u * u * u) Jgu,
              Int.mul_assoc (-38880 * (u * u * u * u)) Jgu g,
              Int.mul_comm Jgu g,
              ← Int.mul_assoc (-38880 * (u * u * u * u)) g Jgu]

/-! ### Theorem 8: Undroppable Top-Degree Floor Threshold -/

/--
Leading-Form Non-Cancellation Floor Threshold:
At `(r = 3, e = 4, m = 6)`, the guaranteed undroppable first-window pole degree
`(e + r - 1) * M - (r - 1) * m = 6 * M - 12` is non-negative iff `M >= 2`.
-/
theorem top_degree_floor_threshold_3_4 (M : Int) :
    (4 + 3 - 1) * M - (3 - 1) * 6 ≥ 0 ↔ M ≥ 2 := by
  omega

/-! ### Theorem 9: Control-System Separations (Char 2 & Char 3) -/

/--
Control 2b (Char-2 Pole-Order Breach at `r = 3, e = 4`):
In characteristic 2, `243 * C_5`, `243 * C_6`, `243 * C_7` all vanish mod 2 identically
for ALL `r1, r2`, pushing `D_pole` to `4 > r - 1 = 2` (where `243 * C_8 ≡ r1^4 mod 2`).
-/
theorem char2_control_separation_3_4 (r1 r2 : Int) :
    (108 * r1 * r2) % 2 = 0 ∧
    (-6 * (2 * (r1 * r1 * r1) - 9 * (r2 * r2))) % 2 = 0 ∧
    (-36 * (r1 * r1) * r2) % 2 = 0 ∧
    (r1 * (5 * (r1 * r1 * r1) - 36 * (r2 * r2))) % 2 = (r1 * r1 * r1 * r1) % 2 := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hexp :
      r1 * (5 * (r1 * r1 * r1) - 36 * (r2 * r2)) =
        5 * (r1 * r1 * r1 * r1) - 36 * (r1 * (r2 * r2)) := by
    rw [Int.mul_sub]
    have ha : r1 * (5 * (r1 * r1 * r1)) = 5 * (r1 * r1 * r1 * r1) := by
      rw [Int.mul_left_comm, ← Int.mul_assoc r1 (r1 * r1) r1, ← Int.mul_assoc r1 r1 r1]
    have hb : r1 * (36 * (r2 * r2)) = 36 * (r1 * (r2 * r2)) := by
      rw [Int.mul_left_comm]
    rw [ha, hb]
  rw [hexp]
  omega

/--
Control 2a (Char-3 Frobenius Separation at `r = 3`):
In characteristic 3, `(T + a)^3 - (T^3 + a^3) = 3 * (T^2 * a + T * a^2) ≡ 0 (mod 3)`,
allowing `r1 = 0, r2 = a^3 != 0` with zero polar tail in `P^{4/3} = (T + a)^4`.
-/
theorem char3_control_separation_3_4 (T a : Int) :
    ((T + a) * (T + a) * (T + a) - (T * T * T + a * a * a)) % 3 = 0 := by
  have hexp :
      (T + a) * (T + a) * (T + a) - (T * T * T + a * a * a) =
        3 * (T * T * a + T * a * a) := by
    have hsq : (T + a) * (T + a) = T * T + 2 * (T * a) + a * a := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm a T]
      omega
    rw [hsq, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add 3]
    have h1 : 2 * (T * a) * T = 2 * (T * T * a) := by
      rw [Int.mul_assoc 2, Int.mul_comm (T * a) T, ← Int.mul_assoc T T a]
    have h2 : 2 * (T * a) * a = 2 * (T * a * a) := by
      rw [Int.mul_assoc 2]
    have h3 : a * a * T = T * a * a := by
      rw [Int.mul_comm (a * a) T, ← Int.mul_assoc T a a]
    rw [h1, h2, h3]
    omega
  rw [hexp]
  omega

/-! ### Axiom Audit -/

#print axioms wronskian_pole_order_bound
#print axioms first_window_nonvanishing_3_4
#print axioms first_window_nonvanishing_3_5
#print axioms first_window_nonvanishing_4_5
#print axioms ufd_locus_3_4_exact_and_s1_survives
#print axioms ufd_locus_3_5_exact_and_s2_survives
#print axioms ufd_bracket_factorization_3_4
#print axioms top_degree_floor_threshold_3_4
#print axioms char2_control_separation_3_4
#print axioms char3_control_separation_3_4

end JC2QStarWall3W23
