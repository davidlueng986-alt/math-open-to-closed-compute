#!/usr/bin/env python3
"""
Wave 11 Computational Verification Suite for Erdős Problem #197 (JSP-000186).
1. Audits every step of the C3 Core proof (L1 + FLIP) on {1, ..., M} for all M = 0 (mod 8), 16 <= M <= 512.
2. Audits the All-Residues Universal Attack Theorem (D1 >= 29, L >= D1 + 1) across all 8 residues mod 8.
3. Cross-validates with OR-Tools CP-SAT:
   - 3-axiom shifted C3 core UNSAT for all L in [30, 45] (2 full periods mod 8)
   - Sliver-excision threshold: (M + c, 2M] with attackers {29, 30} vs c
"""

import json
import time
from ortools.sat.python import cp_model


def audit_c3_core_arithmetic(M_max=512):
    """Verify every arithmetic side-condition in the Lean proof of c3_core_unsat."""
    checked = 0
    for M in range(16, M_max + 1, 8):
        m0 = M // 2
        assert M % 8 == 0 and m0 % 4 == 0 and m0 >= 8
        K_polar = m0 - 1
        assert K_polar % 2 == 1
        assert 1 + (1 + 2 * K_polar) == 2 * m0
        assert 1 + 2 * (m0 - 3) == M - 5 and m0 - 3 <= K_polar
        assert 1 + 2 * (m0 // 2) == m0 + 1 and m0 // 2 <= K_polar

        K_g4 = M // 4 - 1
        assert K_g4 % 2 == 1
        assert 3 + (3 + 4 * K_g4) == 2 * (m0 + 1)
        assert 3 + 4 * (M // 8 - 1) == m0 - 1 and M // 8 - 1 <= K_g4
        assert 3 + 4 * 0 == 3 and 0 <= K_g4

        K_p2_plus = m0 - 1
        assert K_p2_plus % 2 == 1
        assert 2 + (2 + 2 * K_p2_plus) == 2 * (m0 + 1)
        assert 2 + 2 * (m0 // 2 - 1) == m0 and m0 // 2 - 1 <= K_p2_plus
        assert 2 + 2 * (m0 - 6) == M - 10 and m0 - 6 <= K_p2_plus

        assert 1 + (1 + 4 * K_g4) == 2 * (m0 - 1)
        assert 1 + 4 * (M // 8) == m0 + 1 and M // 8 <= K_g4
        assert 1 + 4 * K_g4 == M - 3

        K_p2_minus = m0 - 3
        assert K_p2_minus % 2 == 1
        assert 2 + (2 + 2 * K_p2_minus) == 2 * (m0 - 1)
        assert 2 + 2 * (m0 // 2 - 1) == m0 and m0 // 2 - 1 <= K_p2_minus
        assert 2 + 2 * 2 == 6 and 2 <= K_p2_minus

        assert m0 - 6 <= K_p2_minus
        assert 3 < m0 - 1 and 3 + (M - 5) == 2 * (m0 - 1)
        assert 1 + 4 * 1 == 5 and 1 <= K_g4

        assert 2 <= K_p2_plus
        assert 5 < m0 + 1 and 5 + (M - 3) == 2 * (m0 + 1)
        assert 3 + 4 * (K_g4 - 1) == M - 5 and K_g4 - 1 <= K_g4

        checked += 1
    return checked


def audit_all_residues_reduction(L_max=200, D1_vals=(29, 30, 31, 32, 45, 50)):
    """Verify the (c1, c2) sub-interval shift algebra for all L >= D1 + 1."""
    checked = 0
    for D1 in D1_vals:
        delta = D1 - 15
        for L in range(D1 + 1, L_max + 1):
            r = L % 8
            off = (delta + 8 - r) % 8
            c1 = off
            c2 = delta - 2 * off
            Lp = L - (c1 + c2)
            assert 0 <= c1 <= 7
            assert c2 >= 0
            assert 2 * c1 + c2 == delta
            assert Lp % 8 == 0 and Lp >= 16
            assert L - c2 - 5 == c1 + (Lp - 5)
            assert L - c2 - 3 == c1 + (Lp - 3)
            assert L - c2 - 10 == c1 + (Lp - 10)
            assert 2 * (L + c1 + 5) - D1 == 2 * L - (c2 + 5)
            assert 2 * (L + c1 + 6) - D1 == 2 * L - (c2 + 3)
            assert 2 * (L + c1 + 3) - (D1 + 1) == 2 * L - (c2 + 10)
            checked += 1
    return checked


def solve_interval_gadget(L, axioms, time_limit=10.0):
    """Check if {1, ..., L} has a 3-AP-free linear order satisfying `axioms`."""
    model = cp_model.CpModel()
    pos = [model.NewIntVar(0, L - 1, f'p_{v}') for v in range(1, L + 1)]
    model.AddAllDifferent(pos)
    lt = {}

    def get_lt(i, j):
        if i < j:
            if (i, j) not in lt:
                b = model.NewBoolVar(f'lt_{i}_{j}')
                model.Add(pos[i] < pos[j]).OnlyEnforceIf(b)
                model.Add(pos[i] > pos[j]).OnlyEnforceIf(b.Not())
                lt[(i, j)] = b
            return lt[(i, j)]
        return get_lt(j, i).Not()

    for bi in range(L):
        max_d = min(bi, L - 1 - bi)
        for d in range(1, max_d + 1):
            model.Add(get_lt(bi - d, bi) == get_lt(bi + d, bi))

    for u, v in axioms:
        model.Add(pos[u - 1] < pos[v - 1])

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 2
    status = solver.Solve(model)
    return solver.StatusName(status)


def test_sliver_excision(M=40, attackers=(29, 30)):
    """Test bottom-sliver excision (M + c, 2M] for c = 0..15 with attackers {29, 30}."""
    results = {}
    for c in range(0, 16):
        lo = M + 1 + c
        hi = 2 * M
        L = hi - lo + 1
        axioms = []
        for x in attackers:
            for y in range(lo, hi + 1):
                z = 2 * y - x
                if y < z <= hi:
                    axioms.append((z - lo + 1, y - lo + 1))
        st = solve_interval_gadget(L, axioms, time_limit=10.0)
        results[c] = {"L": L, "forced_pairs": len(axioms), "status": st}
    return results


def main():
    t0 = time.time()
    n_c3 = audit_c3_core_arithmetic(512)
    print(f"[1] Audited C3 Core (L1 + FLIP) arithmetic for {n_c3} scales (M=16..512, M=0 mod 8): PASS")

    n_red = audit_all_residues_reduction(200)
    print(f"[2] Audited All-Residues (c1, c2) reduction for {n_red} (D1, L) pairs: PASS")

    cpsat_shifted = {}
    for L in range(30, 46):
        delta = 14
        off = (delta + 8 - (L % 8)) % 8
        c1 = off
        c2 = delta - 2 * off
        axioms = [
            (L - (c2 + 5), c1 + 5),
            (L - (c2 + 3), c1 + 6),
            (L - (c2 + 10), c1 + 3),
        ]
        st = solve_interval_gadget(L, axioms)
        assert st == "INFEASIBLE", f"Unexpected {st} at L={L}"
        cpsat_shifted[L] = st
    print("[3] CP-SAT verified 3-axiom shifted C3 core UNSAT for all L=30..45 (all 8 residues mod 8): PASS")

    sliver = test_sliver_excision(M=40, attackers=(29, 30))
    print("[4] Sliver excision on (40 + c, 80] with attackers {29, 30}:")
    for c, info in sliver.items():
        print(f"    c={c:2d} (L={info['L']:2d}, forced={info['forced_pairs']:2d}): {info['status']}")

    elapsed = time.time() - t0
    summary = {
        "c3_scales_audited": n_c3,
        "all_residues_pairs_audited": n_red,
        "cpsat_shifted_c3_unsat_range": [30, 45],
        "sliver_excision_M40_D29_30": sliver,
        "elapsed_sec": round(elapsed, 2),
    }
    with open("verify_erdos197_w11_results.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(f"Done in {elapsed:.2f}s. Saved verify_erdos197_w11_results.json")


if __name__ == "__main__":
    main()
