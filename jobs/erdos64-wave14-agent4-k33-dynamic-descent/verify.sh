#!/usr/bin/env bash
set -euo pipefail
mkdir -p out
python3 jobs/erdos64-wave14-agent4-k33-dynamic-descent/audit.py \
  jobs/erdos64-wave14-agent4-k33-dynamic-descent/Wave14Agent4K33DynamicDescentCore.lean \
  out/axiom_audit.json
cp jobs/erdos64-wave14-agent4-k33-dynamic-descent/Wave14Agent4K33DynamicDescentCore.lean out/
