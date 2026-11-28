# JC2 Universal Semigroup Syzygy, Multiplicity-e Regularity, Pending Review A Closure & Belyi Rigidity

This job formally verifies in Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, standard axioms only) and SymPy 1.13.3:

1. **Sylvester's Numerical Semigroup Conductor & Gap-Count Theorem** for all coprime `m, n >= 2` and all `N >= (m - 1) * (n - 1)`:
   `|⟨m, n⟩ ∩ {0, ..., N}| = N + 1 - (m - 1) * (n - 1) / 2`.
2. **Universal Lagrange Divided-Difference & Binomial Syzygy Theorem** over any field `K` of characteristic 0, for any nonempty finite set `S ⊂ ℕ` with `max S ≤ N`:
   the divided-difference combination `∑ γ ∈ S, w(S, γ) * A₀^(N - γ) * (A₀ + Ã)^γ` annihilates all `Ã^r` for `r < |S| - 1` and has exact leading term `((|S| - 1)!)⁻¹ * A₀^(N - (|S| - 1)) * Ã^(|S| - 1)`.
3. **Universal Multiplicity-`e` Valuation Regularity** (`g * e + (e * g + 1) * v ≥ 0 → 0 ≤ v`) and **Degree-135 `(90, 135)` Newton-Polygon Bounds** (closing Pending Review A of `e287cae`).
4. **Universal `d_f = 2` Terminal Wronskian–Belyi Algebraic Non-Vanishing & `(5, 7)` Uniqueness** for all coprime `2 ≤ m₀ < n₀`.
