#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build
lake env lean scripts/Audit.lean
echo "Checking independent statements (eight intended proof holes in Challenge only)"
lake build Challenge
