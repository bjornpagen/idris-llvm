<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->

# Benchmarks Game

Run from the repository root with Python 3. The default compiler selection is
`--compilers idris-llvm,c,rust`. The wrapper prints Markdown and writes
`results.json` and `report.html` under `--record`. Use a fresh directory for
each measurement. Without `--record`, the runner overwrites the reports in `bench/`.

## Build and run natively

Use the project's bootstrapped toolchain. By default the runner resolves
the pinned Rust nightly through `project_rustc` and links Rust programs with
the project's Clang. Several ports use nightly portable SIMD.

```sh
make build
bench/run.sh --suite all --jobs 2 --build-dir build/game --record build/results/native
```

The runner builds Idris through the frontend and native backend. Clang uses
the backend's CPU and ThinLTO link flags with `-O3 -ffp-contract=off`. Rust uses
edition 2024, opt-level 3, native CPU, fat LTO, one codegen unit and panic
abort. Both C and Rust `pidigits` link static GMP from the project sysroot.
`--jobs` affects builds only. Check the report for overrides from `--rustc`
or `RUSTC` (compiler) and `RUST_LINKER` or `CC` (linker).

## Run existing Linux binaries

Copy the matching Linux executables into `build/game-linux/NAME/{ours,c,rust}/prog`,
preserving execute permissions. A native run prints its `game-*` directory
with this layout. Match the CPU features, ABI and page size of the run host.
Keep the source revision, build flags and compiler versions with the binaries
because execution-only reports cannot recover them.

```sh
bench/run.sh --prebuilt-dir build/game-linux --suite unofficial --record build/results/extra
bench/run.sh --prebuilt-dir build/game-linux --suite all --record build/results/linux
```

This mode needs no compiler. Keep the matching `bench/` inputs and
`tools/host.sh`. For `input-from` workloads, include `fasta/c/prog` and
`json-lines/c/prog` as applicable, even when selecting a single language.
The runner generates each distinct input once per invocation.

## Scope and interpretation

`--suite official` selects 10 tasks. `--suite unofficial` selects the other
24. `--suite all` runs all 34 by default. Positional names override the
selection, e.g. `bench/run.sh --record build/results/trees rbtree rbtree-ck`.

| Group | What the rows measure |
| --- | --- |
| Official (10) | Rust uses arena offsets for binary trees and SIMD for groups of eight Mandelbrot pixels, eight spectral norm rows or two n-body distances. C and Rust interleave two fannkuch permutations using vector shuffles. Idris uses a buffer. |
| Variants (3) | Linear fannkuch and spectral norm reuse the corresponding C and Rust sources. FASTA redux precomputes a lookup table. |
| Algorithms (10) | The two scheduling tasks use cooperative queues or mailboxes. Rust uses shared arenas for trees and symbolic terms, preserves tree checkpoints and splices constant-folding chains via saved tails. |
| Parsing (5) | Four Idris parsers use the same C and Rust parser baselines. The fifth row measures the input generator. |
| Micro (6) | Rust pairs Mandelbrot pixels and harmonic divisions. Both harmonic sums retain input order. |

One program runs at a time. An initial run captures stdout and memory.
When C succeeds, the runner checks each program's stdout byte count and
SHA-256 against C. Direct timings send stdout to `/dev/null`. By default,
the median uses three samples if the initial run took under five seconds,
two for five to under ten seconds, and one for ten seconds or more.
Inspect `runs_ms` and row status before quoting a result.

For three timed samples on every completed program, set `--runs 3` and
give `--slow-threshold` the same value as `--timeout`. On Linux, prefix
the command with `taskset -c N` to pin execution to a chosen core.

Ratios divide idris-llvm by the other implementation, so values below 1
favor idris-llvm. Geometric means include successful pairs only. Report
the pair count alongside the mean. Linux reports peak RSS and macOS reports
peak physical footprint. Compare memory within one host and metric.
