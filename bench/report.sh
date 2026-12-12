#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Regenerates bench/report.html and prints the Markdown scoreboard from
# bench/results.json (or a specified results.json / record directory).
#
#   bench/report.sh [RESULTS_JSON_OR_DIR]

set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
export PYTHONDONTWRITEBYTECODE=1

target=${1:-$root/bench/results.json}
if [ -d "$target" ]; then
  json_file="$target/results.json"
  html_file="$target/report.html"
else
  json_file="$target"
  html_file="$(dirname "$target")/report.html"
fi

[ -f "$json_file" ] || { echo "bench/report.sh: not found: $json_file" >&2; exit 1; }

exec python3 -B "$root/bench/game.py" --from-json "$json_file" --html "$html_file" --markdown
