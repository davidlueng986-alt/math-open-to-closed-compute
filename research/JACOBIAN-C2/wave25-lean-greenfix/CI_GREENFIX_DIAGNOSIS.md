# Wave 25 Track W25-08: Lean 4.36.0 CI Green-Fix Diagnosis & Repair Report (Waves 23–24)

## 1. Audited CI Runs

| Wave | Workflow Run | Job | Branch / Commit | Result | Files Audited |
| :--- | :--- | :--- | :--- | :---: | :--- |
| **Wave 23** | [Run #46806352151](https://github.com/davidlueng986-alt/math-open-to-closed-compute/actions/runs/46806352151) | `#143205248267` | `ci/wave23-unified-lean-audit-20261202` (`47428a51`) | `failure` (1/5 PASS, 4/5 FAIL) | 4 failing files repaired; `JC2QStarWall4W23.lean` already passed (`rc=0, axiom_bad=0`) |
| **Wave 24** | [Run #46811664062](https://github.com/davidlueng986-alt/math-open-to-closed-compute/actions/runs/46811664062) | `#143223138533` | `ci/wave24-unified-lean-audit-20261202` (`36e1f8c9`) | `failure` (0/5 PASS, 5/5 FAIL) | All 5 failing files repaired |

All 9 failing files are **100% pure Lean 4.36.0 core** (zero imports, `Init` only), compiled in CI with `lake env lean -DwarningAsError=true` and audited for `sorryAx|Lean.ofReduceBool|Lean.trustCompiler`. Every `sorryAx` observed in CI logs was solely synthetic (inserted by Lean 4 on tactic failure); zero manual `sorry`s or custom `axiom`s existed in any file, and zero theorem statements were weakened.

---

## 2. Per-File Error Breakdown & Exact Surgical Repairs

### Wave 23 (4 Failing Files; `JC2QStarWall4W23.lean` Already Passed)

| File | Original Commit | CI Failure (`rc`, `axiom_bad`) | Diagnosed Lean 4.36.0 Errors / Warnings | Surgical Repair |
| :--- | :--- | :---: | :--- | :--- |
| **`JC2QStarWall1AW23.lean`** | [`bbb3d1fb`](https://github.com/davidlueng986-alt/math-open-to-closed-compute/commit/bbb3d1fb64546ecd0ee609a15a7da6a332642b5f) | `rc=1, axiom_bad=1` | Line 105 (`tndd_all_depth_b_vanishing_self`): unary `-` binds tighter than `*`, so `-(ak - 1) * thk` and `-(j - ak + 1) * (dmink - thk)` parsed as `(-a) * b`, hiding them from `omega` against `h1` and `h4`. | Added `rw [Int.neg_mul (ak - 1) thk, Int.neg_mul (j - ak + 1) (dmink - thk)]` before `constructor <;> omega`. |
| **`JC2QStarWall1BW23.lean`** | [`8c68f2db`](https://github.com/davidlueng986-alt/math-open-to-closed-compute/commit/8c68f2dbb468b305cd4743ef77dbeaccba287c5a) | `rc=1, axiom_bad=4` | Lines 88, 141, 196 (`polynomiality_degree_drop_floor`, `E0_eq_3_universal_closure`, `obstruction_IC_universal_q1_lower_bound`): `Unknown constant Int.lt_or_ge` in Lean 4.36.0 `Init`. Line 252 (`control_system_sanity_w23`): `simp at h1` reduced `Nat.gcd r (r * k) = r` to `True`, breaking `exact h1`. | Replaced all 3 `cases Int.lt_or_ge` with decidable `by_cases`; replaced `simp at h1` with `simp only [Nat.gcd_one_left, Nat.mul_one] at h1`. |
| **`JC2QStarWall2W23.lean`** | [`9769f147`](https://github.com/davidlueng986-alt/math-open-to-closed-compute/commit/9769f147ead1d24dfde86f67e8b3471ac16f534e) | `rc=1, axiom_bad=2` | Lines 38 & 275 (`all_k_lower_integer_denom_bound`, `partition_33_exact_crt_zero_excess`): unused variables `ht_lo`, `hq` under `-DwarningAsError=true`. Lines 95–120 (`k3_double_root_lower_integer_bound`): unreduced `2 * 3 * X = 6 * X` and `3 * 2 * X = 6 * X` after `rw [← Int.mul_assoc]`. Lines 195–235 (`k3_double_root_pole_degree_bound`): `subst hueq` eliminated `r` instead of `u`, and `(2, 0)` branch lacked `hsub : (m - 1) * (2 * r - 2) ≤ 2 * ((m - 1) * r)` for `omega`. | Prefixed unused binders `_ht_lo`, `_hu_lo`, `_hq`; reduced `2 * 3 = 6` and `3 * 2 = 6` via `by decide` + `rw`; changed `subst hueq` to `subst u` and added `hsub` in the `(2, 0)` branch. |
| **`JC2QStarWall3W23.lean`** | [`8f91db79`](https://github.com/davidlueng986-alt/math-open-to-closed-compute/commit/8f91db7976bdf9cc0082c32fed7725f2e4c43bf0) | `rc=1, axiom_bad=4` | `first_window_nonvanishing_4_5`, `ufd_locus_3_4_exact_and_s1_survives`, `ufd_locus_3_5_exact_and_s2_survives`, `ufd_bracket_factorization_3_4`: unqualified `rw [Int.mul_left_comm]` matched outer products, constant products (`8*8`, `12*2`, `18*18`, etc.) remained unreduced after `rw [← Int.mul_assoc]`, and `48 * (r1 * r1) * r3` needed `Int.mul_assoc` before `rw [h23]`. Line 481 (`char2_control_separation_3_4`): `omega` saw nonlinear `(108 * r1) * r2` and `(-36 * (r1 * r1)) * r2`. | Added `private theorem mul_const_eq` to normalize `(a * c) * (b * d) = k * (c * d)` with explicit `(by decide)` constant reduction across all 4 theorems; added `Int.mul_assoc` in `h128` and `char2_control_separation_3_4`. |

### Wave 24 (All 5 Failing Files)

| File | Original Commit | CI Failure (`rc`, `axiom_bad`) | Diagnosed Lean 4.36.0 Errors / Warnings | Surgical Repair |
| :--- | :--- | :---: | :--- | :--- |
| **`JC2QStarBarAW24.lean`** | [`a4d04453`](https://github.com/davidlueng986-alt/math-open-to-closed-compute/commit/a4d0445384f0783dc4f56ff19234d8ff62690124) | `rc=1, axiom_bad=4` | Lines 49 & 140 (`indicial_Z0_nonvanishing`, `kill_all_E0_eq_3_universal`): `Unknown constant Int.lt_or_ge`. Line 107 (`centralizer_ode_divisibility_obstruction`): unary `-` parsed `-r * dZ` as `(-r) * dZ`. Line 229 (`control_system_sanity_w24`): `simp at h1` reduced `h1` to `True`. | Replaced `cases Int.lt_or_ge` with `by_cases`; added `have hneg : -r * dZ = -(r * dZ) := Int.neg_mul r dZ` before `omega`; replaced `simp at h1` with `simp only [Nat.gcd_one_left, Nat.mul_one] at h1`. |
| **`JC2QStarBarB1W24.lean`** | [`eb00a8a1`](https://github.com/davidlueng986-alt/math-open-to-closed-compute/commit/eb00a8a1f4560b224b67930aa531ee67d32acff4) | `rc=1, axiom_bad=1` | Lines 41 & 293 (`all_k_mult_a_lower_integer_denom_bound`, `partition_44_nested_high_regime_all_depths`): unused variables `ht_lo`, `hq`. Line 171 (`all_k_mult_a_single_scale_pole_bound`): `rw [hEq] at hprev hm_mul` did not rewrite `a * u - c` in the goal `⊢`, leaving `m * (a * u - c)` disconnected from `hm_mul`. | Prefixed `_ht_lo`, `_hq`; changed `rw [hEq] at hprev hm_mul` to `rw [hEq] at hprev hm_mul ⊢`. |
| **`JC2QStarBarB2W24.lean`** | [`35c5b5f9`](https://github.com/davidlueng986-alt/math-open-to-closed-compute/commit/35c5b5f9fbca1b696957dedda1997b74e6e4a9f2) | `rc=1, axiom_bad=1` | Line 300 (`m15_parity_closure_and_m16_minimal_witness`): `omega` could not eliminate `d = 3` from nonlinear `hk1 : 4 = d * k1` when proving `d = 1 ∨ d = 2 ∨ d = 4`. | Included `d = 3` in the disjunction `hcases` (closed immediately by `omega` from `1 ≤ d ≤ 4`) and discharged `d = 3` via `rw [h3] at hk1; omega`. |
| **`JC2QStarBarC1W24.lean`** | [`9ce417db`](https://github.com/davidlueng986-alt/math-open-to-closed-compute/commit/9ce417dba7fdb5dc299b5300f404057c3cb8780d) | `rc=1, axiom_bad=0` | Line 180 (`augmented_lower_integer_gP_lift_margin`): sole error in entire file — unused variable `ht_lo` under `-DwarningAsError=true` (zero `sorryAx`). | Prefixed `_ht_lo`. |
| **`JC2QStarBarC2W24.lean`** | [`a2736c06`](https://github.com/davidlueng986-alt/math-open-to-closed-compute/commit/a2736c06bc79f26b362e8a556eff7324dd2a40a1) | `rc=1, axiom_bad=1` | Lines 108 & 111 (`l1_window_carry_decay_and_auto_regime2`, inside `hTstar_split`): `rw [ha, Int.add_mul]` and `rw [hb, Int.add_mul]` rewrote `e + r` and `r` on both LHS and RHS simultaneously, mangling the goal. | Replaced both `rw` proofs with one-sided `(congrArg (· * ...) (by omega : ...)).trans (Int.add_mul ...)`. |

---

## 3. Static Verification & Guarantees

- **Zero Imports**: All 9 repaired files use pure Lean 4.36.0 core (`Init` only).
- **Zero `sorry` / `admit` / Custom `axiom`**: Verified statically across all 9 files; every `#print axioms` statement is intact and matches its theorem.
- **Zero Weakening**: Every theorem's mathematical proposition is 100% unchanged (only `_`-prefixing unused proof binders to satisfy `-DwarningAsError=true`).
- **CI Policy**: No GitHub Actions CI workflow was triggered; all 9 repaired `.lean` files are ready for the coordinator's single unified Wave 25 Lean 4.36.0 CI audit.
