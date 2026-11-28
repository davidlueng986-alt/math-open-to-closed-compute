#!/usr/bin/env bash
set -euo pipefail
mkdir -p out
python3 jobs/erdos64-wave11-agent3-lean/audit.py \
  jobs/erdos64-wave11-agent3-lean/Wave11Agent3Girth56Core.lean \
  out/axiom_audit.json
cp jobs/erdos64-wave11-agent3-lean/Wave11Agent3Girth56Core.lean out/
