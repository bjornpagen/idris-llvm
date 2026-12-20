<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Cutover verification on Apple M2 Max

This record covers the 617 frozen compiler, library, runtime, build and contract
inputs. The [architecture](ARCHITECTURE.md) explains the six deleted instruction
families, the checked boundaries and the assumptions behind them.

## What changed against 5dc137fd

The graph now has 38 instruction families. Arguments belong to regions and
the instruction determines its opcode. A stored function records the binders
that survive erasure. A caller cannot silently substitute the erased argument
for the live one. An accepted edit carries evidence about retained definitions
and the checked call table.

The tradeoff is more code at the boundaries. The measured sources grew from
178,473 to 182,193 physical lines. The count includes whitespace and comments
in the production Idris sources under the checker, front, UOp and libraries,
and in the Rust runtime. It excludes contract runners and includes the removed
array implementation in the base. Explicit top-level erased definitions rose
from 332 to 630. That count omits proofs embedded in other definitions.

Two areas remain harder to follow. Function signature lowering has several
views of the same application. The worker planner still recognizes some
computation shapes after transformation. A program can keep its meaning
while losing a parallel placement. The inliner still has size thresholds.

## Reproduction

Use the repository toolchain. Run `./dev build`, `./dev uop-check` and
`./dev devices`. Run `./dev self` in a dedicated checkout, since successful
self-hosting can publish a new native toolchain in that checkout. This
qualification used separate output trees for the hosted seed, contract checks
and each native prefix. The production bootstrap used three stages. No stage
used an earlier stage's installed interfaces as its own outputs.

The front end is built by `./dev build`. There is no separate `./dev front`
target. The broad `./dev test` suite was outside this run. The result for
`./dev uop-check` covers 270 active contract checks.

The three builds produced byte-identical inventories. Each contained
the executable, its serialized input, 488 package TTCs, 27 compiler TTCs,
10 installed package manifests and 11 interface lists. Direct directory
comparisons also matched the package and compiler TTC trees. The native
revision, build driver, program, help and archive clients succeeded.

| SHA-256 | Digest |
| --- | --- |
| Frozen source manifest | `bb1147c0e69d8cd0cbaa8c6ec63a05706d2748731df8f9f13050695eb933c5b0` |
| Compiler | `85ea8f2d7cfe1fe00dea4a7033fdbda10d32fe192ad1a210686f69b03a520c43` |
| Compiler request | `c8db06b9d172c2a0bce52028ce3c6d881740189263af889703c5fa4b89075da7` |
| Inventory of 538 artifacts | `5a3d29198e89b7a3ba4c9fc9ade409f655f5b8a1a11b346524ab01674d470d24` |

The third stage took 381.14 seconds for packages and 577.31 seconds for the
compiler. The combined 958.45 seconds is 16.7% longer than the 821 seconds
recorded for the stable build. The runs took place at different times and the
new run shared the machine with other builds. This comparison describes the
observed regression and cannot isolate its cause.

## Machine behavior

| Measure | 5dc137fd | Cutover |
|---|---:|---:|
| Serialized compiler request | 43,710,651 B | 31,948,859 B |
| Native compiler executable | 45,694,736 B | 57,032,704 B |
| Native text section | 41,317,120 B | 49,091,584 B |
| Stage 1 peak physical memory | 7.45 GiB | 9.33 GiB |
| Stage 2 peak physical memory | 2.53 GiB | 2.82 GiB |

Address ranges attributed to continuations and return dispatch account for
about 5.71 MB of the 7.77 MB text increase. Attribution counts each distinct
symbol address once and includes alignment. The section totals are exact.
Host sleep interrupted stages 1 and 2. Their elapsed times are unusable.

A diagnostic copy of the eight LLVM units counted actual work assigned to
the primary and seven secondary workers. The compiler measured 1,505,306
function rows and counted 118,233 memory rows while processing its own
31,948,859-byte request. Secondary workers took 1,316,793 of those 1,623,539
rows. The checker itself still ran 1,505,306 times. The work is uneven and
the share of rows says little about whole-program speedup.

With counters removed, replaying that request through textual UIR used
203.66 CPU seconds and 2.44 GB peak physical memory. It retired 2.113
trillion instructions. This excludes source elaboration, LLVM and link.
The diagnostic and ordinary builds emitted identical statistics and
221,718,239 bytes of identical UIR. These are observations under shared load.

### Historical automatic placement

These measurements predate removal of the placement switches and the
symbol-based worker path. They cannot qualify the current compiler.

We built the emitter twice from the same 101 production modules and replay
entry point, once with `--shards=1` and once with `--shards=auto`. Both
executables processed the same 11,621,729-byte emitter request. In that
order and then the reverse order, wall times were 44.317, 43.425, 43.006
and 43.789 seconds. All four outputs and statistics matched byte for byte.
Mean CPU time was 43.645 seconds with one shard and 43.110 with automatic
placement. The 1.9% wall difference comes from two observations per variant
on a shared machine. It does not establish a scaling curve.

## Execution coverage

The hosted and stage 3 compilers both built native applications in checked
and optimized modes. The runs covered 32 strict evaluation cases, four
type-producing closure calls, 14 bit counts and 60 pricing outcomes per
compiler. The expected errors include division failures before a later
operation could print. A native Rust reminder delivered 42 on a second poll
and cancelled a separate timer before its second poll. The compiler that
built stage 3 and the stage 3 compiler both ran that client in both modes.

The CPU and Metal device programs each finished 41 of 41 workloads on
the Mac. The Wasm64 invoice library ran in Node with Memory64, SIMD128
and no imports. Five applications each produced LLVM and objects for
AArch64 Linux with 4 KiB and 16 KiB pages and x86-64 Linux targeting
Zen 3, 4 and 5. Those Linux objects were inspected only. PTX and TPU
coverage was source emission only.

## Ordinary applications

All 297 stage 3 executions across nine programs produced the expected answers.
The reference refused two programs and returned 107 instead of 108 for a
stored function with an erased first argument. Comparisons below include only
the six programs both compilers ran correctly.

Each application has three fresh build observations, 15 launch-to-exit time
observations and 15 separate counter observations. The table takes the
geometric mean of per-application medians. The last column removes Forecast,
the largest execution-time win. A background process was using about one CPU
core during the measurements.

| Metric | Stable | Cutover | Change | Without Forecast |
| --- | ---: | ---: | ---: | ---: |
| Build time | 503.3 ms | 645.7 ms | +28.3% | +28.2% |
| Build CPU | 611.0 ms | 894.3 ms | +46.4% | +45.5% |
| Build instructions | 4.01 billion | 5.85 billion | +46.0% | +45.7% |
| Build physical peak | 15.77 MB | 15.54 MB | −1.4% | −1.9% |
| Executable size | 221.2 kB | 226.8 kB | +2.5% | +2.8% |
| Launch to exit | 9.475 ms | 8.412 ms | −11.2% | −4.9% |
| Run CPU | 7.615 ms | 6.737 ms | −11.5% | −4.7% |
| Run instructions | 82.85 million | 76.17 million | −8.1% | +0.4% |
| Run physical peak | 3.23 MB | 2.34 MB | −27.4% | −0.5% |

Forecast fell from 179.19 to 106.06 million instructions, with physical
memory falling from 9.88 to 1.48 MB. Billing rose from 274.91 to 280.34
million instructions, with 25.63 MB peak on both compilers. Earlier Billing
results from other revisions do not describe this build.
