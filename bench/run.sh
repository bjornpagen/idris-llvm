#!/bin/sh
# SPDX-License-Identifier: 0BSD
# Copyright (c) 2026 Bjorn Pagen
# Benchmarks Game runner for the official, unofficial or combined workloads.
# --record DIR keeps this run's JSON and HTML reports in DIR.
#
#   bench/run.sh [--runs N] [--record DIR] [--compilers NAME,...] [--suite official|unofficial|all] [name ...]

set -eu

root=$(cd "$(dirname "$0")/.." && pwd -P)
record_dir=""

# Extract --record DIR from anywhere in argv while forwarding all other args.
set -- "$@" --__END__
while [ "$1" != "--__END__" ]; do
  case "$1" in
    --record)
      shift
      [ "$1" != "--__END__" ] || { echo "usage: bench/run.sh [--runs N] [--record DIR] [--compilers NAME,...] [--suite official|unofficial|all] [name ...]" >&2; exit 2; }
      record_dir=$1
      shift
      ;;
    --record=*)
      record_dir=${1#--record=}
      shift
      ;;
    *)
      set -- "$@" "$1"
      shift
      ;;
  esac
done
shift # drop --__END__

export PYTHONDONTWRITEBYTECODE=1

if [ -n "$record_dir" ]; then
  mkdir -p "$record_dir"
  exec python3 -B "$root/bench/game.py" \
    --json "$record_dir/results.json" \
    --html "$record_dir/report.html" \
    --markdown \
    "$@"
else
  exec python3 -B "$root/bench/game.py" --markdown "$@"
fi
