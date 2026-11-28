# Wave 8 — Strict Profile IV (`n_{23} = 1, deg g = 4`) of `JACOBIAN-C2`

**Date:** November 28, 2026  
**Research Branch:** `research/jc2-prof4-final-w8-20261128` (branched from `research/jc2-prof4-w7-20261128`)  
**Public Compute CI Branch:** `ci/jc2-prof4-final-w8-20261128` on `davidlueng986-alt/math-open-to-closed-compute`

## Verdict on Strict Profile IV (`n_{23} = 1, deg g = 4`)

**NOT YET FULLY CLOSED OVER `ℚ` (NO FAKE CLOSURE) — MAJOR STRUCTURAL REDUCTION + EXACT `ℤ/3ℤ`-PULLBACK OBSTRUCTION IDENTIFIED & KILLED.**

All computational evidence (exact `ℚ` `msolve 0.9.4` on `r₃ = r₂ = n₃ = 0`, 5 codimension-1/2 slices proved unit ideal `[-1]` over `GF(32003)` with `term_res ≠ 0`, exhaustive C++ search over `𝔽₁₁` and `𝔽₁₃` on `r₃ = 0`, and 40-start complex Levenberg–Marquardt search) points strongly to **NO** non-pullback `(18, 27, 15)` curve with `deg g = 4` existing. However, proving `1 ∈ I` over **exact `ℚ`** for the full general 9-variable (`r₃, r₂, r₁, r₀, n₃, n₂, n₁, g₁, A₄`, plus saturation variable `z_res`) non-pullback ideal exceeds a single-node 180–300s F4 budget on GitHub Actions.

## Key Mathematical Results

1. **Exact `ℤ/3ℤ`-Symmetric Pullback Obstruction (`pullback_wronskian_reduction`, `pullback_elim9_hyperbola`, `pullback_terminal_residue_zero`):**
   - Discovered why all prior naive Gröbner computations of `deg g = 4` + cubic-phase (including `STRICT-IV-QUARTIC.md`) were non-unit: omitting the nonzero terminal residue condition `[X⁸]S(u(X)) ≠ 0` leaves a **1-dimensional positive-dimensional component** — the exact degree-3 ramified pullback `p(u) = P(u³), q(u) = Q(u³), S(u) = S̄(u³)` of the 1-parameter `(6, 9, 5)` cuspidal curve under `t = u³`.
   - Proved in Lean 4.36.0 (`pullback_wronskian_reduction`) that the `(18, 27, 15)` Wronskian system reduces identically (factoring out `3 u⁵`) to the `(6, 9, 5)` Wronskian system along the hyperbola `(20(g₁ - r₁) + 30)(20(n₂ - r₁) + 15) = 2016/5`, satisfies all 4 cubic-phase vanishing equations `[X¹⁴, X¹³, X¹¹, X¹⁰]S = 0` identically, and forces `[X⁸]S(u(X)) = 0` identically (since `3 ∤ 8`).
   - Adding the exact terminal-residue saturation `z_res · term_res - 1 = 0` (where `term_res := [w¹⁰](P_gr(w) · P_p(w)^{1/18})`) kills this spurious pullback component.
2. **Universal Polynomial Eliminations over `ℚ` (21 → 9 Variables):**
   - Normalized by translation (`g₃ = 0`) and scaling (`n₅ = 1`), the cubic-phase equations `[X⁵, X⁴, X², X¹]B = 0` uniquely eliminate `n₄ = 13/8 r₃`, `g₂ = -7/3 n₃ + 11/3 r₂ + 119/96 r₃²`, `g₀` (constant pivot `-129/110`), and `n₀` (constant pivot `-11/5`).
   - `eq3(8)` uniquely eliminates `p₀` with exact constant pivot **`-12/5`** for all `r₃`, and `eq3(15)` is linear in `A₄` with exact pivot **`5(n₃ - r₂ - 5/8 r₃²)`**.
3. **Exact Characteristic-0 (`ℚ`) & Finite-Field Eliminations (with `term_res ≠ 0`):**
   - **Lean 4.36.0 (`deg4_r3_r2_n3_r0_zero_impossible`):** Explicit integer Bézout certificate proving `r₃ = r₂ = n₃ = r₀ = 0` forces `n₁ = 0` and `term_res = 0` over every `CharZero` field.
   - **`msolve 0.9.4` over exact `ℚ` (`char = 0`):** Proved unit ideal `[-1]:` on the full `r₃ = r₂ = n₃ = 0` slice (`n₁, r₀` both free) with `term_res ≠ 0`.
   - **`msolve 0.9.4` over `GF(32003)`:** Proved unit ideal `[-1]:` on 5 codimension-1/2 slices with `term_res ≠ 0`: `r₃ = r₂ = n₃ = 0` (0.05s), `r₃ = 0, n₃ = r₂` (7.38s), `r₃ = 0, r₂ = 0` (9.19s), `r₃ = 0, r₂ = 1` (22.65s), and `r₃ = 1, r₂ = 0` (22.62s).
   - **Exhaustive C++ `𝔽_p` search (`r₃ = 0`):** 0 solutions with `ε ≠ 0` over `𝔽₁₁` (1,771,561 pts) and `𝔽₁₃` (4,826,809 pts).
   - **40-start complex Levenberg–Marquardt search:** 0 converged solutions (best residual `2.243e-2`).
4. **Exact Remaining Obstruction:**
   - Producing a characteristic-0 (`ℚ`) unit-ideal certificate for the full 9-variable non-pullback system `(r₃, r₂, r₁, r₀, n₃, n₂, n₁, g₁, A₄)` saturated by `term_res ≠ 0` (and the `r₃ = 0` full slice with both `r₂, n₃` free), which requires either higher-memory multi-core F4 / modular CRT reconstruction or a further structural reduction of the 9-variable Wronskian ideal (e.g., coupling with the 12-sheet residual cover or eliminating `g₁, A₄` via weighted/graded F4).

## Files
- `Prof4W8.lean` — Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`, standard axioms only).
- `verify_prof4_w8.py` — Exact SymPy + `msolve 0.9.4` (`char = 0` exact `ℚ`) verifier.
