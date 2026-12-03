#!/usr/bin/env python3
r"""Incremental CEGAR front-end for the Free-T D9-C{3..7} orbit instances.

Why: ``d9c345_compact_cnf.proof_first_solve`` rewrites the whole CNF and restarts Kissat
(with a DRAT proof it throws away) on EVERY CEGAR iteration. A 600 s run performs ~340 iterations
and accumulates ~170k cuts without converging.

What: keep ONE persistent CaDiCaL instance (pysat) so learned clauses/phases survive between
iterations, and add the lazily generated cuts to it. Every cut is a clause that is valid for the
ORIGINAL problem (independent 10-set must contain an edge; non-edge codegree cap), so the final
formula  base + cuts  is a sound relaxation of the target:
  * incremental UNSAT  -> write base+cuts once and run ONE proof-first Kissat + drat-trim -L +
    lrat-check on that final CNF.  The certificate is for that standalone CNF; nothing is
    concatenated across incremental calls.
  * incremental SAT with no violated cut -> verify_40_witness (independent) before reporting.
A timeout at either stage is OPEN, never an exclusion.
"""
from __future__ import annotations

import argparse
import itertools
import json
import random
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import d9c345_compact_cnf as d9

N_G = d9.N_G


def derive_cuts(g40, c, M, ET_var, adj_T, T, H0, H1, t_off, rng, seen, limits):
    """Return (new_cuts, n_codeg, n_i10) violated by the 40-vertex model ``g40``."""
    new, ncg, ni10 = [], 0, 0
    if adj_T is None:
        for u in T:
            for v in T:
                if u >= v or ((g40[u] >> v) & 1):
                    continue
                common = g40[u] & g40[v]
                if common.bit_count() > c:
                    ws = [w for w in range(N_G) if (common >> w) & 1][: c + 1]
                    cl = [ET_var[(u - t_off, v - t_off)]]
                    for w in ws:
                        vu = d9.edge_var_lookup(u, w, c, M, ET_var)
                        vv = d9.edge_var_lookup(v, w, c, M, ET_var)
                        if vu is not None:
                            cl.append(-vu)
                        if vv is not None:
                            cl.append(-vv)
                    key = ("cg", tuple(sorted(cl)))
                    if key not in seen:
                        seen.add(key)
                        new.append(cl)
                        ncg += 1
    bad = set()
    lt, lh, lg = limits
    for verts, k2, prefix, lim in ((T, 8, (0, 1), lt), (H0, 9, (0,), lh), (H1, 9, (1,), lh),
                                   (range(N_G), 10, (), lg)):
        for mask in d9.enum_indep(g40, k2, limit=lim, verts=verts, rng=rng):
            for pv in prefix:
                mask |= 1 << pv
            bad.add(mask)
    for mask in sorted(bad):
        vs = [v for v in range(N_G) if (mask >> v) & 1]
        cl = []
        for a, b in itertools.combinations(vs, 2):
            ev = d9.edge_var_lookup(a, b, c, M, ET_var)
            if ev is not None:
                cl.append(ev)
        key = ("i10", tuple(sorted(cl)))
        if key not in seen:
            seen.add(key)
            assert cl, "Empty I10 cut!"
            new.append(cl)
            ni10 += 1
    return new, ncg, ni10


def certify_final_cnf(cnf, extra_cuts, out_dir: Path, seconds: int):
    """Single proof-first Kissat + drat-trim -L + lrat-check on the standalone final CNF."""
    cnf_path, drat_path, lrat_path = out_dir / "final.cnf", out_dir / "final.drat", out_dir / "final.lrat"
    cnf.write_dimacs(cnf_path, extra_cuts)
    t0 = time.monotonic()
    with open(out_dir / "kissat_final.log", "w") as log:
        try:
            r = subprocess.run(["kissat", *d9.KISSAT_OPTS, "-f", f"--time={seconds}", str(cnf_path), str(drat_path)],
                               stdout=log, stderr=subprocess.STDOUT, timeout=seconds + 60)
        except subprocess.TimeoutExpired:
            return dict(status="CEGAR_UNSAT_PROOF_TIMEOUT")
    solve_sec = time.monotonic() - t0
    if r.returncode != 20:
        return dict(status="CEGAR_UNSAT_PROOF_TIMEOUT" if r.returncode == 0 else "FINAL_CNF_NOT_UNSAT",
                    kissat_exit=r.returncode, solve_seconds=round(solve_sec, 2))
    t1 = time.monotonic()
    with open(out_dir / "drat-trim.log", "w") as log:
        v = subprocess.run(["drat-trim", str(cnf_path), str(drat_path), "-L", str(lrat_path)],
                           stdout=log, stderr=subprocess.STDOUT, timeout=max(600, seconds * 2))
    ok_drat = v.returncode == 0 and "s VERIFIED" in (out_dir / "drat-trim.log").read_text(errors="replace")
    ok_lrat = False
    if ok_drat and lrat_path.exists():
        with open(out_dir / "lrat-check.log", "w") as log:
            lv = subprocess.run(["lrat-check", str(cnf_path), str(lrat_path)], stdout=log,
                                stderr=subprocess.STDOUT, timeout=max(600, seconds * 2))
        ok_lrat = lv.returncode == 0 and any(l.strip() in ("c VERIFIED", "s VERIFIED") for l in
                                             (out_dir / "lrat-check.log").read_text(errors="replace").splitlines())
    return dict(status="CERTIFIED_UNSAT" if ok_drat else "UNSAT_VERIFICATION_FAILED",
                lrat_verified=ok_lrat, cnf_sha256=d9.sha256_file(cnf_path), drat_sha256=d9.sha256_file(drat_path),
                solve_seconds=round(solve_sec, 2), verify_seconds=round(time.monotonic() - t1, 2))


def incremental_solve(c, skeleton_rows, out_dir: Path, seconds=600, proof_seconds=1800, orbit_id=None,
                      adj_T=None, limits=(128, 128, 256), solver_name="cadical153"):
    from pysat.solvers import Solver

    out_dir.mkdir(parents=True, exist_ok=True)
    cnf, M, ET_var, meta = d9.build_d9c345_cnf(c, skeleton_rows, adj_T=adj_T, include_i7=True, include_lex=True)
    t_off = 20 - c
    T = list(range(t_off, N_G))
    X = list(range(2 + c, 11))
    Y = list(range(11, 20 - c))
    H0, H1 = [1] + Y + T, [0] + X + T
    rng = random.Random(310345 + c * 10007 + sum(r << (6 * i) for i, r in enumerate(skeleton_rows)))
    solver = Solver(name=solver_name, bootstrap_with=cnf.clauses)
    extra, seen = [], set()
    report = dict(orbit_id=orbit_id or f"D9-C{c}-custom", c=c, rows=list(skeleton_rows), meta=meta,
                  mode="incremental_cegar", status="OPEN", iters=0, cuts=0)
    t0 = time.monotonic()
    iters = tcg = ti10 = 0
    t_sat = t_cut = 0.0
    last_log = t0
    while time.monotonic() - t0 < seconds:
        iters += 1
        ts = time.monotonic()
        sat = solver.solve()
        t_sat += time.monotonic() - ts
        if not sat:
            report.update(iters=iters, cuts=len(extra), codeg_cuts=tcg, i10_cuts=ti10,
                          cegar_seconds=round(time.monotonic() - t0, 2), sat_seconds=round(t_sat, 2),
                          cut_seconds=round(t_cut, 2))
            report["cegar_status"] = "UNSAT"
            report.update(certify_final_cnf(cnf, extra, out_dir, proof_seconds))
            break
        tc = time.monotonic()
        pos = {l for l in solver.get_model() if l > 0}
        g40 = d9.model_to_40_graph(c, skeleton_rows, pos, M, ET_var, adj_T=adj_T)
        new, ncg, ni10 = derive_cuts(g40, c, M, ET_var, adj_T, T, H0, H1, t_off, rng, seen, limits)
        t_cut += time.monotonic() - tc
        if not new:
            ok, reason = d9.verify_40_witness(g40, c, skeleton_rows=skeleton_rows, check_alpha=True)
            assert ok, f"Model had 0 cuts but failed witness verification: {reason}"
            (out_dir / "witness.txt").write_text(
                "".join("".join(str((g40[i] >> j) & 1) for j in range(N_G)) + "\n" for i in range(N_G)))
            report.update(status="VERIFIED_WITNESS", iters=iters, cuts=len(extra))
            break
        for cl in new:
            solver.add_clause(cl)
        extra.extend(new)
        tcg += ncg
        ti10 += ni10
        if time.monotonic() - last_log > 30:
            last_log = time.monotonic()
            print(f"[{report['orbit_id']}] it={iters} cuts={len(extra)} t={last_log - t0:.0f}s "
                  f"sat={t_sat:.0f}s cuts_gen={t_cut:.0f}s", file=sys.stderr, flush=True)
    else:
        report.update(status="OPEN_TIMEOUT", iters=iters, cuts=len(extra), codeg_cuts=tcg, i10_cuts=ti10,
                      sat_seconds=round(t_sat, 2), cut_seconds=round(t_cut, 2))
        # keep the discovered cuts so a later run can resume from them
        (out_dir / "cuts.json").write_text(json.dumps(extra))
    report["total_seconds"] = round(time.monotonic() - t0, 3)
    solver.delete()
    (out_dir / "result.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report), flush=True)
    return report


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--c", type=int, required=True, choices=[3, 4, 5, 6, 7])
    ap.add_argument("--rows", required=True, help="JSON list of skeleton row bitmasks")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--seconds", type=int, default=600)
    ap.add_argument("--proof-seconds", type=int, default=1800)
    ap.add_argument("--orbit-id", default=None)
    a = ap.parse_args()
    incremental_solve(a.c, json.loads(a.rows), a.out, a.seconds, a.proof_seconds, a.orbit_id)


if __name__ == "__main__":
    main()
