#!/usr/bin/env bash
set -euo pipefail
mkdir -p out
python3 jobs/erdos64-wave16-agent5-giant-tutte-bridge/audit.py | tee out/verify.log
