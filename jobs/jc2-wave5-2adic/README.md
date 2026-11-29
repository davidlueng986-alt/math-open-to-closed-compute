# Wave 5 (`JACOBIAN-C2` / `JSP-000037`): 2-Adic Closure of Subcase 2 & Honest-Failure Audit of Subcase 1

## Kernel-Verified Results (`Height4TwoAdicClosure.lean`, Lean 4.36.0)
For any degree-`M` solution `(P, H, λ)` to `4x (P^2)' + 8 P^2 - 8 P + 3 - λ x = 3 H^2` with `P(0)=P'(0)=H(0)=1` and `v_2(λ) = 2`:

1. **Theorem A (`theorem_A_no_integral_solution`, all `M ≥ 1`)**: No solution has `v_2(p_k) ≥ 0` for all `k`.
2. **Theorem B, Part 1 (`theorem_B_part1_no_beta_neg_one`, all `M ≥ 1`)**: `β = -1` (`v_2(h_k) ≥ k` for all `k ≥ 1`) is impossible.
3. **Subcase 2 Closure (`theorem_subcase2_impossible_odd`, all odd `M = 2d - 1 ≥ 1`)** & **Theorem B, Part 2 (`theorem_B_part2_no_beta_zero_EP_neg32_odd`, all odd `M ≥ 1`)**: Proved unconditionally via continuous `α`-tracking on `(-∞, β]` combining:
   - Odd-degree conservation `(E_H - E_P) + (O_H - O_P) = 2` for all `α < β`;
   - Degree `≡ 2 (mod 4)` gap forcing `O_P(α) ≥ E_P(α) + 3/2`;
   - Degree `≡ 0 (mod 4)` locking via Lipschitz `sSup`;
   - Odd-`M` top-degree jump `v_2(h_M) - v_2(p_M) = (3 + v_2(M+1))/2 ≥ 2`.

## Control-System Sanity Test
- Preserves genuine odd-`M` solutions (`v_2(λ) = 3`, e.g. `M = 1, 3`).
- Preserves genuine even-`M` solutions (`v_2(λ) = 3/2`, e.g. `M = 2`), where `v_2(h_M) - v_2(p_M) = 3/2` so `Δ_E(α) = 3/2` never breaks.
- Preserves odd-characteristic solutions (`p | 2M - 1`), which lack a 2-adic valuation.

## Subcase 1 Status (`OPEN` — Honest-Failure Protocol)
Exact CP-SAT tropical feasibility checks show Subcase 1 is **tropically infeasible** for `M = 3, 5`, but **tropically feasible** for `M = 7, 9, 11, 13, 15`. Moreover, the `M = 7` tropical profile (`β = -1/4`) satisfies all 13 leading residue-field equations over `𝔽̄_2` (failing only at order `π^2 = 2^{1/2}`), and the `M = 9` profile (`β = 17/12`) generalizes to an infinite `α = β` residue-field family `M = 9s` (`s` odd), failing only at intermediate degree `n = 8`. Hence pure tropical `α`-tracking and leading-order `α = β` residue analysis cannot close Subcase 1 for all odd `M`.
