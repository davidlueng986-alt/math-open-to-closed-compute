#!/usr/bin/env python3
"""Certified database-independent SageMath 10.6 proof=True verification of Y^2 = X^3 + 1
for Euler's non-squareness lemma z^6 - b^3 != w^2 (cubic ROOT transport exception-freeness)."""
from sage.all import *
from sage.env import SAGE_VERSION
import json
import pathlib
import sys

out = pathlib.Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
proof.all(True)

E = EllipticCurve(QQ, [0, 0, 0, 0, 1])  # Y^2 = X^3 + 1
rank = E.rank(
    use_database=False,
    only_use_mwrank=True,
    algorithm="mwrank_lib",
    proof=True,
    verbose=True,
)
assert rank == 0
torsion = E.torsion_points()
torsion_set = {tuple(str(c) for c in P) for P in torsion}
expected_torsion = {
    ("0", "1", "0"),
    ("-1", "0", "1"),
    ("0", "1", "1"),
    ("0", "-1", "1"),
    ("2", "3", "1"),
    ("2", "-3", "1"),
}
assert torsion_set == expected_torsion, (torsion_set, expected_torsion)
# Verify no rational point has -1 < X < 0 (required for X = -b/z^2 with 0 < b < z^2)
for P in torsion:
    if P[2] != 0:
        x_val = P[0] / P[2]
        assert not (QQ(-1) < x_val < QQ(0)), f"Forbidden point {P}"

result = {
    "status": "CHECKED",
    "problem_resolution": "unknown",
    "sage_version": SAGE_VERSION,
    "curve": "Y^2 = X^3 + 1",
    "rank": int(rank),
    "rank_method": "mwrank_lib, proof=True, use_database=False",
    "conductor": int(E.conductor()),
    "discriminant": str(E.discriminant()),
    "torsion_order": len(torsion),
    "torsion_points": sorted(list(torsion_set)),
    "no_rational_point_in_open_minus1_0": True,
    "consequence": "No integers 0 < b < z^2, w satisfy z^6 - b^3 = w^2; hence Phi_3(a,b,c) = (c^3-b^3, b^3, c^3) is exception-free a T-root.",
}
(out / "sage_mordell_result.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
