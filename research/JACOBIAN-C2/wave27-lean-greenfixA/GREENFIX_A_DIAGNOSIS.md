# Wave 27 Track W27-07: Lean 4.36.0 CI Green-Fix Batch A — Diagnosis & Repair Report

## 1. Audited CI Run

- **Repository**: `davidlueng986-alt/math-open-to-closed-compute`
- **Workflow Run**: [Run #47104303815](https://github.com/davidlueng986-alt/math-open-to-closed-compute/actions/runs/47104303815) (`job_id: 144245881261`, `unified-lean-audit`)
- **Compiler**: `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **Flags**: `lean -DwarningAsError=true` with axiom/error gate `grep -E "sorryAx|unknown|error:"`
- **Batch A Scope**: 6 failing files from Waves 23–25 (all 100% pure Lean 4.36.0 `Init` core, zero external imports).

## 2. Per-File Error Diagnosis & Surgical Repairs

| # | File | Source Branch & Commit | Exact CI Error(s) in Run #47104303815 | Exact Surgical Repair |
| :-: | :--- | :--- | :--- | :--- |
| 1 | **`JC2QStarWall2W23.lean`** | `ci/jc2-w25-lean-greenfix-20261203` (`862550cc`) | Lines 199, 209, 213, 215, 225, 243, 245 (`k3_double_root_pole_degree_bound`): `omega` failed in cases `(0,0)`, `(1,0)`, `(0,1)`, `(2,0)`, `(0,2)` because `rw [Nat.sub_zero]` was only applied `at h2`, leaving `2 * r - 0` and `r - 0` as distinct opaque nonlinear atoms in `h1`, `hm_mul1`, `hm_mul2`, and the goal `⊢`. | Replaced partial `rw [Nat.sub_zero] at h2` with `simp only [Nat.sub_zero] at h1 h2 hm_mul1 hm_mul2 ⊢` (case `(0,0)`), `simp only [Nat.sub_zero] at h2 hm_mul2 ⊢` (cases `(1,0)`, `(2,0)`), and `simp only [Nat.sub_zero] at h1 hm_mul1 ⊢` (cases `(0,1)`, `(0,2)`). |
| 2 | **`JC2QStarWall3W23.lean`** | `ci/jc2-w25-lean-greenfix-20261203` (`862550cc`) | Line 311:41 (`ufd_bracket_factorization_3_4`): `error: expected ';' or line break`. Line 309 (`let Jg2 := 108 * (u * u) * Jgu`) lacked a trailing `;`, so `-12 * ...` on line 310 parsed as binary subtraction inside the `let Jg2` value rather than the body. | Added trailing `;` on line 309 (`let Jg2 := 108 * (u * u) * Jgu;`) and verified all proof steps of `ufd_bracket_factorization_3_4` line-by-line. |
| 3 | **`JC2QStarBarB1W24.lean`** | `ci/jc2-w25-lean-greenfix-20261203` (`862550cc`) | Line 135:5 (`all_k_mult_a_single_scale_pole_bound`): `Variable name hk is not explicitly referenced` under `-DwarningAsError=true` (zero `sorryAx` in entire file). | Prefixed unused binder `hk` → `_hk` (`(_hk : 2 ≤ k)`), preserving the exact theorem type. |
| 4 | **`JC2QStarW1OmegaW25.lean`** | `ci/jc2-w25-qstar-w1-omega-20261203` (`ce0a82c7`) | Lines 120:8 (`cnum_le_a1_universal_closure`) and 161:8 (`newton_polygon_top_weight_lockout`): `Unknown constant Int.lt_or_ge` in Lean 4.36.0 `Init`. Line 222:4 (`control_system_sanity_w25`): `simp at h1` reduced `Nat.gcd r (r * k) = r` to `True`, breaking `exact h1`. | Replaced both `cases Int.lt_or_ge` calls with decidable `by_cases`; replaced `simp at h1` with `simp only [Nat.gcd_one_left, Nat.mul_one] at h1`. |
| 5 | **`JC2QStarW2E2W25.lean`** | `ci/jc2-w25-qstar-w2-e2-20261203` (`7c78fe04`) | Line 283:18 (`multi_order_shifted_clearance_gap`): `Variable name hKlo is not explicitly referenced` under `-DwarningAsError=true` (zero `sorryAx` in entire file). | Prefixed unused binder `hKlo` → `_hKlo` (`(_hKlo : 1 ≤ K0)`), preserving the exact theorem type. |
| 6 | **`JC2QStarW2F2CarryW25.lean`** | `ci/jc2-w25-qstar-w2-f2-20261203` (`bc1089ae`) | Line 62:11 (`divisor_chain_ratio_product` base case `0`) and line 127:20 (`weightedDeltaSum_pos` base case `0`): `simp only [...]` reduced reflexive equalities (`q 0 = q 0`, `0 = 0`) to `True`, causing `rfl` to fail with `expected True`. | Replaced the `simp only` + `rfl` base cases with direct `change`/`Nat.one_mul`/`Nat.le_refl` (line 60–67) and direct `⟨fun _ => rfl, fun h => by omega⟩` (line 130). |

## 3. Static Verification & Guarantees

- **Zero Theorem Weakening**: Every public theorem statement across all 6 files is mathematically identical (only `_`-prefixing unused proof binders `hk` and `hKlo`, and terminating `let Jg2 := ...;` with `;`).
- **Zero Forbidden Constructs**: Statically verified 0 `sorry`, 0 `admit`, 0 custom `axiom`, and 0 `import` statements across all 6 files.
- **Axiom Audits Intact**: All 54 `#print axioms` commands across the 6 files (`8 + 10 + 8 + 8 + 12 + 8`) are preserved verbatim.
- **CI Policy**: No GitHub Actions workflow was triggered or polled; all 6 repaired files are ready for the coordinator's unified Wave 27 Lean 4.36.0 CI audit.
