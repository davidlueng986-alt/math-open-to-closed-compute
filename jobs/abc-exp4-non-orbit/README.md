# ABC Explorer 4 — Non-Orbit Obstructions Verification

Self-contained Lean 4 formalization (`NonOrbitObstructions.lean`, Lean `v4.19.0` + Mathlib `c44e0c8e`, zero `sorry`, standard axioms only) and exact zero-float Python 3 verifier (`verify_non_orbit.py`, standard library only) for four non-orbit ABC disproof obstruction families:

1. **3-Modulus Fixed-Lattice Obstruction**: exact cofactor identity `c * (a * b) = M * W` and Minkowski-generic ABC bound.
2. **Universal `S`-Smooth Pigeonhole (Rankin–Euler) Obstruction**: uniform bound `Psi(Y, S) <= C(eta) * rad(S) * Y^eta` over all finite prime sets `S` and thresholds `Y`, closing worst-case pigeonhole disproofs for every fixed `eps > 0`.
3. **Pell Family Exact Excess Obstruction**: `D * (x^2)^2 <= 2 * (rad * excess(x) * excess(D * y))^2` for `x^2 = 1 + D * y^2` (`x >= 2`).
4. **Cyclotomic Power Family Exact Excess Obstruction**: `x^n * rad(x) <= 2 * rad(1 * (x^n - 1) * x^n) * excess(x^n - 1)`.

Note: These theorems unconditionally obstruct the corresponding non-orbit disproof mechanisms; the global ABC Conjecture itself remains `OPEN`.
