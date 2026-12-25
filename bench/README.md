<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->

# Benchmarks

`./dev bench` builds and runs each program in Idris, C and Rust, one at a time,
prints Markdown and writes `results.json` and `report.html` in a fresh directory
under `build/bench`, or in `--record DIR`. Run `./dev self` first.
`./dev bench --help` lists the common flags. `tools/idris/Bench/Options.idr`
lists the programs and their groups.

```sh
./dev bench --suite official --record build/results/native
./dev bench rbtree rbtree-ck
./dev bench --from-json FILE --record DIR
```

C is built by the project's Clang with the backend's CPU and ThinLTO link flags,
`-O3 -ffp-contract=off`. Rust is the pinned nightly at opt-level 3 for the native
CPU, with fat LTO, one codegen unit and panic abort.

## Run existing Linux binaries

`--prebuilt-dir DIR` measures the executables `DIR/NAME/{ours,c,rust}/prog` and
builds nothing. A native run prints its `game.*` directory, which has this
layout. Match the CPU features, ABI and page size of the run host, and keep the
matching `bench/` inputs and `tools/host.sh`. Programs with an `input-from`
file also need `fasta/c/prog` or `json-lines/c/prog`, which generate their input.
Record the revision and build flags yourself: the report cannot recover them.

## Reading the results

The first run of a program captures its stdout and peak memory (RSS on Linux,
physical footprint on macOS). When C succeeds, the others must match its stdout's
size and SHA-256. Timed runs write to `/dev/null`. The median is of three runs if
the first took under five seconds, two if under ten, else one; for three runs of
everything, pass `--runs 3` and a `--slow-threshold` equal to `--timeout`. Check
`runs_ms` and the status before quoting a result.

Ratios divide idris-llvm by the other compiler, so below 1 favors idris-llvm.
Geometric means cover successful pairs only: quote the pair count with them.

The programs are optimized ports, not transcriptions: some C and Rust ones use
SIMD, and some Rust ones arenas, where Idris uses neither. The JSON parsers share
one C and one Rust baseline, and the `-linear` variants reuse those of
`fannkuch-redux` and `spectral-norm`, so a mean over every row counts these
baselines more than once.
