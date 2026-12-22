#!/usr/bin/env bash
# Verify all .lean files are imported by the root file: `scripts/check_root_imports.sh [Pi1]`.
# Same check as in `.orchestra/validation.sh`.
set -euo pipefail
cd "$(dirname "$0")/.."
libs=("$@")
[ "${#libs[@]}" -gt 0 ] || libs=(Pi1)
for lib in "${libs[@]}"; do
  lake exe mk_all --lib "$lib" --git --check
done
