# Tier-1 r=6,7 and Tier-2 T*=24,25,26: free-T method (local run 2026-12-25)

## Why
The fixed-core obligations in `jobs/ramsey-r310-v8-w2-nadag-d6` and `jobs/ramsey-r310-v8-w2-nadag-d78`
quantify over every (3,8; n_T) core T with e(T) in the branch window. The complete catalogs
`r38_24.g6.gz`, `r38_25.g6.gz` and `r38_26.g6.gz` are not hosted by McKay (HTTP 404 on 2026-12-25),
and no copy was found in this repository or in Drive. Generating them was not attempted, so no
catalog coverage is claimed.

## Method
Same idea as the project's D9 Mode A (free-T) in `d9c345_compact_cnf.py`: the edges of T are
Boolean variables, and the branch is decided for all cores at once.

Static constraints (necessary for the branch, independent of which T occurs):
- triangle-freeness inside T, between each outer row and T, and across X-Y-T;
- X-Y saturation and the branch t = e(X,Y) range from the pruner manifest/plan (branch-wide range, a relaxation of per-e(T) ranges);
- degree windows of S, X, Y and of T vertices (D6: deg_W in [6,9]; D78: deg_W in [7,9]), deg_T <= 7, deg_T(x), deg_T(y) <= 7 for D6;
- A- and B-domination of every T vertex;
- the branch e(T) window;
- D6 edge-sum bounds e(H_u) in [118,127] and e(H_v) bounds, written with e(T) as a sum of T-edge variables;
- pairwise codegree caps on S (D6: <= 5; D78: tie-broken caps), and D78 X-X / Y-Y caps;
- Hall b=1 private-neighbour caps;
- saturation of non-edges between S/X/Y and T, and of non-edges inside T, with auxiliary witness variables;
- the fixed-core encoders' lex symmetry breaking on S, X, Y, plus non-strict lex_le ordering of T columns (T vertices are unlabelled), as in D9 Mode A.

Lazy clauses, each implied by a necessary condition and falsified by the current model:
- alpha(T) <= 7: independent 8-set W of T gives (OR of T-edges inside W);
- codegree cap on a non-adjacent pair (a,b) of T (D6: 7; D78: tie-broken max cap): ET(a,b) OR the literals that break each of cap+1 common neighbours;
- I_7(T) hitting bounds of the fixed-core encoders, guarded by the T-edges inside the independent 7-set;
- independent 10-sets of the 40-vertex graph.

Therefore every model of a branch that survives for some admissible core is a model of the free-T
formula plus its cuts. If the formula is UNSAT and drat-trim reports "s VERIFIED", the branch is
closed for every core. A SAT model that violates none of the conditions is passed to the
independent 40-vertex witness verifier (triangle-free, alpha <= 9) before being reported.

## Cross-check
Restricting the free-T formula (without the T-column ordering, which fixes a labelling of T) to a
fixed McKay (3,8;27,85) core by unit clauses gave SAT on the first solve for D78-T27-D99-C7, as did
the fixed-core formula within 120 s (UNKNOWN at the limit). This is a smoke check only, not a proof
of equivalence. With the T-column ordering left on, the same restricted instance is UNSAT, which is
expected because the ordering chooses the labelling of T; it is sound only when T is free.

## Status semantics
OPEN / OPEN_TIMEOUT: slice ended without a decision. CERTIFIED_UNSAT: kissat UNSAT and drat-trim
"s VERIFIED". VERIFIED_WITNESS: independently checked (3,10;40) witness. No branch is CLOSED
otherwise. R(3,10) remains OPEN.
