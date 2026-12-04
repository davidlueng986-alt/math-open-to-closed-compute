# Handoff prompt — help close the R(3,10) D6 r=5 branch (e(T)=89..92)

Copy everything below the line into another AI agent / cloud session that has a shell, git push access to
`davidlueng986-alt/math-open-to-closed-compute`, and ideally 4+ vCPUs.

---

You are joining a distributed, proof-first computation for the open Ramsey problem R(3,10) (40 <= R(3,10) <= 41).
Repo: `davidlueng986-alt/math-open-to-closed-compute`. Reply to the human in Traditional Chinese.

## Task
Close the D6 "r=5" fixed-core branch of the closure DAG. Each work item is one SAT instance (branch Q6..Q9 x one core
graph T from McKay's complete (3,8;27) census with e(T)=e); the goal is CERTIFIED_UNSAT (Kissat DRAT -> drat-trim -L LRAT
-> independent lrat-check "c VERIFIED") for ALL items, or ONE verified SAT witness. Done so far: e(T)=85,86,87,88.
Remaining: e(T)=89,90,91,92 = 448 "units" (~3.8k items, ~1 CPU-hour each, ~450 CPU-hours total). Another agent is already
running units from the e(T)=89 end; DO NOT redo anything claimed/done.

## Rules (important)
1. Soundness: a timeout/failure is OPEN, never an exclusion. Never edit the worker to relax the checks.
   A unit counts only if every item is CERTIFIED_UNSAT with lrat_verified=true. Do not touch closure_ledger_v8.json.
2. If a `VERIFIED_WITNESS` appears: STOP, push immediately, and re-verify it independently (triangle-free, alpha<=9,
   40 vertices) before claiming anything. That would be a major result (R(3,10) >= 41), so be skeptical and double check.
3. Push only to your own branch; no PR, no force-push, never push to another agent's branch. Do not commit proof files.
4. Claims are coordinated through git — you do not need a shared branch (see "Coordination").

## Setup
```bash
git clone https://github.com/davidlueng986-alt/math-open-to-closed-compute && cd math-open-to-closed-compute
git fetch origin ccr-cbbee35e-0ynylr && git checkout -b <YOUR-UNIQUE-BRANCH> origin/ccr-cbbee35e-0ynylr   # has unit_farm/
# tools on PATH: kissat (4.0.x), drat-trim, lrat-check  (build recipe: containers/sat/Dockerfile; drat-trim repo builds both)
#   git clone https://github.com/arminbiere/kissat && (cd kissat && ./configure && make -j && install build/kissat /usr/local/bin/)
#   git clone https://github.com/marijnheule/drat-trim && (cd drat-trim && make drat-trim lrat-check && install drat-trim lrat-check /usr/local/bin/)
mkdir -p ~/farm && curl -sS -o ~/farm/r38_27.g6.gz https://users.cecs.anu.edu.au/~bdm/data/r38_27.g6.gz
# the worker refuses a census whose sha256 != 9a2e9723342872c95327c5bc194f5d22764b87f079047bcffcba359abf5cc7b5
```
Quick self-check (≈10 s): `cd jobs/ramsey-r310-v8-w2-nadag-d6 && FARM_TEST_GRID='{"85":4}' FARM_NO_PUSH=1 python3 -B unit_farm/unit_worker.py --agent smoke-$RANDOM --g6-file ~/farm/r38_27.g6.gz --workdir ~/farm/smoke --procs 2`
must print four lines `DONE 4/4`; then delete the generated `unit_farm/claims|results` smoke files before real work
(`git status` must be clean). 

## Run (claims first, then compute; resumable)
```bash
cd jobs/ramsey-r310-v8-w2-nadag-d6
python3 -B unit_farm/unit_worker.py --list --agent <YOUR-AGENT-ID> --g6-file ~/farm/r38_27.g6.gz --workdir ~/farm/w   # status
nohup python3 -B unit_farm/unit_worker.py --agent <YOUR-AGENT-ID> --g6-file ~/farm/r38_27.g6.gz \
      --workdir ~/farm/w --procs $(nproc) --start hash > ~/farm/worker.log 2>&1 &
```
`--start last` works from the e(T)=92 end backwards; `--start hash` rotates by your agent id (use this if several
agents join). The worker claims one unit per CPU slot, pushes the claim to your branch FIRST (that is the "I'm taking
this" signal), runs it, then pushes `unit_farm/results/<unit>.json(+.jsonl.gz)` and marks it done. If your session is
reclaimed (containers are ephemeral), re-run the same command: your own unfinished claims are resumed from the
checkpoint if the workdir survived, otherwise redone; claims older than 14 h without completion become free for everyone.
Keep the process alive (background + check `tail ~/farm/worker.log`); idle sessions get reclaimed, so check back regularly.

## Coordination protocol (what the worker does; you may inspect it)
* Your claims live in `unit_farm/claims/<agent>.json` on your branch; others' claims are read from ALL remote
  branches (`git fetch origin '+refs/heads/*:refs/remotes/origin/*'`). After pushing a claim it re-fetches and yields
  if an earlier (claimed_at, agent) claim for the same unit exists on any branch.
* `python3 unit_farm/aggregate.py` prints coverage (done / claimed / free per layer) across all branches and flags
  units whose digests disagree between agents or that ended INCOMPLETE.
* Unit = `d6_batch_runner.py --e-lo e --e-hi e --num-shards K --shard-id i` with K = {89:56, 90:128, 91:160, 92:104}.

## Report back
When you stop (or every few hours) tell the human: units done by you, INCOMPLETE units (with item ids), any witness,
and the output of `aggregate.py`. Never claim R(3,10) is solved unless every unit of every layer AND the remaining open
branches (D6 r=6/7 lacking census, D78 hard cores, D9 c<=6 free-T orbits) are closed — they are NOT in this task.
