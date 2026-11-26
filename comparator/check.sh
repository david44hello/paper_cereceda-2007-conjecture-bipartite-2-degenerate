#!/usr/bin/env bash
# Run both comparisons against the same committed source and dependency pins.
# Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
set -euo pipefail
case "$#:${1:-}" in
    0:) config=comparator.json ;;
    1:--headlines) config=comparator-headlines.json ;;
    *) echo 'Usage: comparator/check.sh [--headlines]' >&2; exit 2 ;;
esac
root=$(cd -- "$(dirname -- "$0")/.." && pwd)
comparison_dir=$(mktemp -d)
trap 'rm -rf -- "$comparison_dir"' EXIT
git -C "$root" archive HEAD lean comparator | tar -xf - -C "$comparison_dir"
cd "$comparison_dir/lean"
mkdir -p Cereceda/Challenge
cp ../comparator/Challenge/Statements.lean Cereceda/Challenge/
cp ../comparator/comparator{,-headlines}.json .
python3 ../comparator/check_roster.py
lake exe cache get
lake --no-cache comparator --config="$config"
lake --no-cache comparator --config="$config" --paranoid
