# Wave 27 Track W27-08 — Lean 4.36.0 CI Green-Fix Batch B Diagnosis

- **Source CI Run:** Wave 26 Unified Lean 4.36.0 Audit — Run `#47104303815`, Job `144245881261` (`lean -DwarningAsError=true`, `Lean 4.36.0`, pure `Init` core, zero external imports).
- **Scope:** Repair 6 failing files from Run `#47104303815` (Batch B) + static audit/cleanup of newly synced `JC2W26WallB2RectTrunc.lean` (W26-06, commit `107fcd39`).
- **Invariants Enforced:** Zero weakened theorem statements, zero `sorry`/`admit`/custom `axiom`, zero external imports (`Init` only), all `#print axioms` preserved (and added to `JC2W26WallB3MixedEdge.lean` and `JC2W26WallB2RectTrunc.lean`), warning-free under `-DwarningAsError=true`.

---

## Summary Table

| # | File | Original Source Branch / Commit | Exact Run `#47104303815` Error(s) / Static Audit Findings | Surgical Fix Applied |
|---|---|---|---|---|
| 1 | `JC2QStarW25W2C1Stitch.lean` | `ci/jc2-w25-qstar-w2-c1s-20261203` (`5206b0c8`) | Line 269: `omega could not prove the goal` in `merged_all_ds_mult_a_lower_integer_and_pole_bound` (`hpole`); `hEq : aN * uN - cN = aN * rN` was rewritten only at `hprev hm_mul`, leaving `mN * (aN * uN - cN)` unrewritten in the goal. | Changed `rw [hEq] at hprev hm_mul` to `rw [hEq] at hprev hm_mul ⊢` so `omega` sees `mN * (aN * rN)` identically in `hm_mul` and the goal. |
| 2 | `JC2QStarBalancedW25.lean` | `ci/jc2-w25-qstar-bal-20261203` (`71a03540`) | (1) Lines 131 & 180: `Unknown constant Int.lt_or_ge` in `inductive_all_depth_balanced_high_regime` and `balanced_negative_slope_cnum_strictly_neg`. (2) Line 202: `omega` failed in `pure_k_proper_power_carry_telescoping` because `rw [hd1, hperm, Int.mul_sub]` matched `q * (m0 - 1)` instead of `t * (mu_num - q * (m0 - 1))`. | (1) Replaced both `cases Int.lt_or_ge ...` with `by_cases` (decidable `<` on `Int`, zero `Classical.choice`). (2) Specified explicit arguments `Int.mul_sub t mu_num (q * (m0 - 1))`. |
| 3 | `JC2WallA4WeylBezoutW26.lean` | `ci/jc2-w26-wallA4-weyl-bezout-20261203` (`4c10efbe`) | Line 190: `decide` proved `9 * 48 * (1 * 1) + 3 * 72 * 1 * -2 + 3 * (-2 * -2) = 108` is false (`432 - 432 + 12 = 12 ≠ 108`). Exact SymPy check confirms `Res_y(p_0', q_0') = 48 b_0^2 + 72 b_0 g_1 + 27 g_1^2`, so `9 * Res = 9 * 48 b_0^2 + 3 * 72 b_0 (3 g_1) + 27 (3 g_1)^2 = 108` (coefficient of `(3 g_1)^2` is `27`, not `3`). | Corrected typo `3 * ((-2) * (-2))` to `27 * ((-2) * (-2))` in `m16_u0_truncation_bezout_nonobstruction`, restoring the exact true Bezout resultant identity `9 * Res = 108`. |
| 4 | `JC2W26WallB1Seam1.lean` | `ci/jc2-w26-wallB1-seam1-m689-20261203` (`f4fd508a`) | Line 141: `-DwarningAsError=true` error `Variable name 'hd0' is not explicitly referenced` in `no_vertical_right_edge_and_no_horiz_top_edge` (all 9 theorems already proved with `[propext, Quot.sound]`). | Renamed `(hd0 : 2 ≤ d0)` to `(_hd0 : 2 ≤ d0)` (preserves exact theorem type). |
| 5 | `JC2W26WallB3MixedEdge.lean` | `ci/jc2-w26-wallB3-mixed-edge-20261203` (`9611f30a`) | Line 180: `unsolved goals` in `coprime_p_dvd_mu` (`h4`): `rw [Int.add_mul, Int.mul_assoc]` re-associated `(u * p) * mu` instead of `(v * q) * mu`, leaving `u * (p * mu) + v * q * mu = u * (p * mu) + v * (q * mu)`. | Specified `rw [Int.add_mul, Int.mul_assoc v q mu]` in `h4` and appended `#print axioms` for all 16 public theorems. |
| 6 | `JC2WallB4K6ProbeW26.lean` | `ci/jc2-w26-wallB4-k6-probe-20261203` (`274229b5`) | Line 19: `-DwarningAsError=true` error `Variable name 'hk' is not explicitly referenced` in `nw_edge_jac_shift_pos` (all 11 theorems already proved with zero `sorryAx`). | Renamed `(hk : 1 ≤ k)` to `(_hk : 1 ≤ k)` (preserves exact theorem type). |
| 7 | `JC2W26WallB2RectTrunc.lean` | `ci/jc2-w26-wallB2-rect-trunc-20261203` (`107fcd39`) | *(Static audit — committed after Run `#47104303815`)* Found 4 hazards under Lean 4.36.0 `-DwarningAsError=true`: (1) unused `hq : 1 ≤ q` in `thm1_lower_right_weight_strict`; (2) `Int.mul_le_mul_of_nonneg_right` (replaced with local `private theorem int_mul_le_right` + `Int.one_mul`); (3) deprecated `Nat.mul_sub_left_distrib` in `thm6_bottom_approx_root_lock`; (4) unused `hlock : b * (r - 1) ≤ a` in `thm6_bottom_approx_root_lock` (holds in `Nat` truncated subtraction without `hlock`). | Renamed `hq` → `_hq`, `hlock` → `_hlock`; replaced `Int.mul_le_mul_of_nonneg_right` with `int_mul_le_right` (`Int.mul_nonneg` + `Int.sub_mul`); replaced `Nat.mul_sub_left_distrib` with `Nat.mul_sub`; added `dsimp only [vP, vQ, eJ]` before `omega` in `thm5`; appended `#print axioms` for all 11 public theorems. |

---

## Static Verification Checklist (All 7 Files)

- **Zero external imports (`Init` only):** Verified across all 7 `.lean` files.
- **Zero `sorry`, zero `admit`, zero custom `axiom`:** Verified across all 7 `.lean` files.
- **Zero banned/deprecated Lean 4.36.0 identifiers:** Zero occurrences of `Int.lt_or_ge`, `Nat.mul_sub_left_distrib`, `Int.mul_le_mul_of_nonneg_right`, `push_neg`, `if_pos`, `if_neg`.
- **All `#print axioms` verified:** Every `#print axioms` directive matches an exact public `theorem` declaration in its namespace (total: `9 + 9 + 9 + 9 + 16 + 11 + 11 = 74` public theorems audited).
- **CI Compliance:** Per Hard CI Rule, no GitHub Actions Lean CI workflow was triggered or polled; all 7 repaired files are staged in `research/JACOBIAN-C2/wave27-lean-greenfixB/` for the coordinator's unified Wave 27 Lean 4.36.0 CI run.
