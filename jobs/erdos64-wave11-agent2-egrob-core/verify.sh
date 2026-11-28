#!/usr/bin/env bash
set -euo pipefail
mkdir -p out
python3 jobs/erdos64-wave11-agent2-egrob-core/audit.py \
  jobs/erdos64-wave11-agent2-egrob-core/Wave11Agent2EGRobCore.lean \
  out/axiom_audit.json
cp jobs/erdos64-wave11-agent2-egrob-core/Wave11Agent2EGRobCore.lean out/
