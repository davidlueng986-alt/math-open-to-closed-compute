#!/usr/bin/env bash
set -euo pipefail
mkdir -p out
python3 jobs/erdos64-wave12-agent2-multislot-core/audit.py \
  jobs/erdos64-wave12-agent2-multislot-core/Wave12Agent2MultiSlotCore.lean \
  out/axiom_audit.json
cp jobs/erdos64-wave12-agent2-multislot-core/Wave12Agent2MultiSlotCore.lean out/
