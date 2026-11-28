# Wave 9 — 9 → 7 / 8 Variable Elimination & Full `r₃ = 0` Exact-`ℚ` Closure (`JACOBIAN-C2`, Strict Profile IV `deg g = 4`)

**Date:** November 28, 2026  
**Compute CI Branch:** `ci/jc2-prof4-7var-w9-20261128` on `davidlueng986-alt/math-open-to-closed-compute`  
**Research Mirror Branch:** `research/jc2-prof4-7var-w9-20261128` on `davidlueng986-alt/math-open-to-closed`

## Executive Verdict (Zero Fake Closure)

1. **`Prof4W8.lean` (Wave 8):** **100% GREEN CI** under Lean 4.36.0 (`-DwarningAsError=true`, zero `sorry`, all 12 theorems audited for standard axioms only) — Run `46158590570`.
2. **Full `r₃ = 0` (`r₂, n₃` both completely free, `term_res ≠ 0`):** **100% CLOSED OVER EXACT `ℚ` (`char = 0`) AND `𝔽₃₂₀₀₃`!**
   - Partitioned cleanly by the exact `A₄`-pivot `P_{A₄} = 5(n₃ - r₂)` in `eq3(15)`:
     - **Singular branch `n₃ = r₂`:** `msolve 0.9.4 -t 4` returns `[-1]:` in **6.32s** (`GF(32003)`) and **6.96s** (**exact `ℚ`**, `char = 0`).
     - **Non-singular branch `n₃ ≠ r₂`** (`A₄` eliminated from `eq3(15)`, saturated by `z_sat · term_res · P_{A₄} - 1 = 0`, 8 vars, 9 `p₀`-free equations `elim9, eq3(14..9), eq3(7)`): `msolve 0.9.4 -t 4` returns `[-1]:` in **735.16s** (`GF(32003)`) and **550.01s** (**exact `ℚ`**, `char = 0`).
     - *(Independent bonus)* **Singular `g₁`-pivot branch `n₂ = r₁ - 3/4`:** `[-1]:` in **26.29s** (`GF(32003)`) and **30.18s** (**exact `ℚ`**).
3. **General `r₃ = 1` (`r₂, n₃` both free, `term_res ≠ 0`):** **BOTH SINGULAR-PIVOT BRANCHES CLOSED OVER EXACT `ℚ`; NON-SINGULAR BRANCH REMAINS OPEN.**
   - **Singular `A₄`-pivot branch `n₃ = r₂ + 5/8`:** `msolve 0.9.4 -t 4` returns `[-1]:` in **7.70s** (`GF(32003)`) and **10.81s** (**exact `ℚ`**, `char = 0`).
   - **Singular `g₁`-pivot branch `n₂ = r₁ + 3/8 n₃ + 1/2 r₂ - 111/128`:** `msolve 0.9.4 -t 4` returns `[-1]:` in **48.36s** (`GF(32003)`) and **68.49s** (**exact `ℚ`**, `char = 0`).
   - **Exact Remaining Obstruction:** The double non-singular branch of general `r₃ = 1` (`P_{A₄} ≠ 0 ∧ P_{g₁} ≠ 0`, `r₂, n₃` both free, `term_res ≠ 0`) timed out at `1500s` (25 min) in both the 8-var (`A₄`-eliminated, `10,338` terms with `eq3(7)`) and 7-var (`A₄, g₁`-eliminated, `max_deg = 15`) formulations on 4-core GitHub Actions runners.

## Exact `msolve 0.9.4 -t 4` Benchmarks (Run `46159363074`)

| Case | Branch / Formulation | Vars | Eqs | Max Deg | `GF(32003)` | Exact `ℚ` (`char = 0`) |
|---|---|---:|---:|---:|---|---|
| `r₃ = 0` singular `A₄` | `n₃ = r₂` (`P_{A₄} = 0`) | 8 | 10 | 8 | **6.32s → `[-1]:`** | **6.96s → `[-1]:`** |
| `r₃ = 0` singular `g₁` | `n₂ = r₁ - 3/4` (`P_{g₁} = 0`) | 8 | 10 | 9 | **26.29s → `[-1]:`** | **30.18s → `[-1]:`** |
| `r₃ = 0` non-singular `A₄` | `A₄` elim from `eq3(15)`, `g₁` kept | 8 | 9 | 10 | **735.16s → `[-1]:`** | **550.01s → `[-1]:`** |
| `r₃ = 0` 7-var elim | Both `A₄, g₁` eliminated | 7 | 8 | 16 | OOM / killed (1407s) | TIMEOUT (1500s) |
| `r₃ = 1` singular `A₄` | `n₃ = r₂ + 5/8` (`P_{A₄} = 0`) | 8 | 10 | 8 | **7.70s → `[-1]:`** | **10.81s → `[-1]:`** |
| `r₃ = 1` singular `g₁` | `n₂ = r₁ + 3/8 n₃ + 1/2 r₂ - 111/128` | 8 | 10 | 9 | **48.36s → `[-1]:`** | **68.49s → `[-1]:`** |
| `r₃ = 1` non-singular `A₄` | `A₄` elim from `eq3(15)`, `eq3(14..7)` | 8 | 9 | 10 | TIMEOUT (1500s) | TIMEOUT (1500s) |
| `r₃ = 1` 7-var elim | Both `A₄, g₁` eliminated, `eq3(14..7)` | 7 | 8 | 15 | TIMEOUT (1500s) | TIMEOUT (1500s) |

## Files
- `Prof4W9.lean` — Lean 4.36.0 formalization (`-DwarningAsError=true`, zero `sorry`, 12 theorems audited for standard axioms only).
- `verify_prof4_w9.py` — Exact SymPy + `msolve 0.9.4` (`char = 0` exact `ℚ`) verifier.
