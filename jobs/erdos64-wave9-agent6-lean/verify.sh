#!/usr/bin/env bash
set -euo pipefail
mkdir -p out
python3 jobs/erdos64-wave9-agent6-lean/audit.py \
  jobs/erdos64-wave9-agent6-lean/Wave9Agent6DyadicDetourC7.lean \
  out/axiom_audit.json
cp jobs/erdos64-wave9-agent6-lean/Wave9Agent6DyadicDetourC7.lean out/
