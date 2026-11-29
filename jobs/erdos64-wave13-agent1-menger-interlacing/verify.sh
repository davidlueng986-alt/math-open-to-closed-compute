#!/usr/bin/env bash
set -euo pipefail
mkdir -p out
python3 jobs/erdos64-wave13-agent1-menger-interlacing/audit.py \
  jobs/erdos64-wave13-agent1-menger-interlacing/Wave13Agent1MengerInterlacingCore.lean \
  out/axiom_audit.json
cp jobs/erdos64-wave13-agent1-menger-interlacing/Wave13Agent1MengerInterlacingCore.lean out/
