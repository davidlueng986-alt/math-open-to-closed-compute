#!/usr/bin/env bash
set -euo pipefail
mkdir -p out
python3 jobs/erdos64-wave10-agent3-lean/audit.py \
  jobs/erdos64-wave10-agent3-lean/Wave10Agent3MetabelianTait.lean \
  out/axiom_audit.json
cp jobs/erdos64-wave10-agent3-lean/Wave10Agent3MetabelianTait.lean out/
