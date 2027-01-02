<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Remaining work

## Release verification

- [ ] Run the full [native suite](README.md#verify-a-change) on a supported
  64-bit Linux host with `vm.overcommit_memory=2`. Verify the
  [512 MiB address-space limit](tests/strict-host/run), the
  [64 MiB no-swap cgroup](tests/memory-limit/run) and the runtime exit
  statuses, including OOM, unsupported CPU or page size, and internal abort.
  Require zero failures, unsupported cases, timeouts and unrun tests.
- [ ] Verify the [limb arithmetic tests](tests/runtime-limbs/) and all three
  injected defects on Linux arm64 and x86-64. Cover both baseline and
  BMI2/ADX builds on x86-64. Run the arithmetic checks on Wasm64 too.
- [ ] Confirm that the [checker soundness cases](tests/checker-w3-soundness/)
  and their neighboring refusal tests detect five deliberately weakened
  checks covering linear usage, occurs checks, automatic search and coverage.
  Run each mutation separately and confirm the clean compiler passes again.

## Native compilation speed

Measure native stages on one clean revision. Preserve byte identity between
stages 2 and 3 and the results of the fresh client checks. Use
`build/self/run.*/phases.tsv` and [native Tracy captures](tools/tracy/README.md)
to separate compiler work from tool process lifetimes. Record retired instructions, elapsed
time and peak physical footprint. Compare identical inputs under similar load.

- [ ] Bring the stage 2 base build down to 43.6 billion instructions, checker
  build to 16 seconds, and compiler build to 217 seconds and 1.7 GB
  peak physical footprint.
- [ ] Reach 5 seconds for the checker and 100 seconds and 1.5 GB for the
  compiler. Verify at least a threefold checker speedup with lower peak
  footprint against `ee9a1379` and a fourfold self-host speedup against
  `b6a2a3de`. Establish comparable native baselines before reporting ratios.
- [ ] Identify phases that grow faster than `n log n` using inputs of size
  `n`, `2n` and `4n`. Use the traces to locate and eliminate repeated whole-program
  work.
- [ ] Check all four [elaborator inputs](bench/elaborator/) successfully
  within the limits below. The 10k run must take at most 2.4 times the 5k run.

| Source | Maximum time |
| --- | ---: |
| `stlc.idr` | 0.15 s |
| `stlc5k.idr` | 1.50 s |
| `stlc10k.idr` | 3.50 s |
| `stlc_lessimpl10k.idr` | 2.50 s |

## Compiler structure and correctness

- [ ] Reduce the checker to 40,000 lines and the compiler to 105,000,
  then 85,000 overall, including at most 28,000 in UOp. Track both total
  lines and nonblank, noncomment source lines, including generated Idris.
  Reduce both by at least 50.3% from `c9d35811` across the compiler.
  Start with repeated scope substitutions and duplicated checker utilities.
- [ ] Consolidate the remaining graph representations into a dense arena
  with shared admission and incremental verification. Preserve the
  [execution contract](ARCHITECTURE.md), keep at most 45 instruction
  families and keep the [structural limits](compiler/uop/checks/UOp/BoundsCheck.idr)
  from increasing.
- [ ] Merge the remaining folding, simplification, dead-code and array
  fusion traversals where they can share rewrite rules and interval facts
  in a single bottom-up engine. Include division and remainder bounds.
  Prove preservation of eager faults and observable effects, and show that
  each allocation is released exactly once, including after ownership
  transfers.

## Incremental builds

- [ ] Review the [post-bitcode driver state machine](STATE-MACHINE-PLAN.md)
  before implementing the handoff. Preserve stack verification, bounded
  relinking, diagnostics, cleanup, tracing and rollback on publication failure.

- [ ] Make Bazel the single internal package graph. Replace duplicated
  package plans and checked-in internal `.ipkg` files with generated targets
  and bootstrap inputs. Move package planning out of the compiler. Preserve standalone compilation of a single source.
- [ ] Split module checking, lowering, code generation and linking. Separate
  public interfaces from implementation bodies, including reducible
  `public export` definitions in the interface. Verify that a change to a comment or to a
  `private` or `export` body causes zero downstream type checks and leaves
  unaffected bitcode reusable.
- [ ] Use stable symbol and code-generation unit identifiers. Replace KT128
  with BLAKE3 for interface and artifact digests. Check official vectors,
  scalar, NEON and Wasm implementations and Bazel digest compatibility.

## Device compilation and execution

- [ ] Express shape changes, tiling and reductions in the shared IR. Derive
  schedules for Metal and PTX using bounded search, add reverse-mode
  differentiation and replace manual U-Net kernel assembly. Keep the
  scheduler and device emitters within 4,500 lines combined.
- [ ] Add a physical CUDA/PTX runner. Verify forward and backward U-Net on
  Metal against CPU f32 with absolute tolerance `1e-4`, relative tolerance
  `1e-3` and no latency regression.
- [ ] Reach 75% of peak for 4096³ matrix multiplication on both backends.
  Demonstrate linear device-memory scaling for forward and backward tiled
  attention at sequence length 4096 and across scaled inputs.
- [ ] Train a multilayer transformer on hardware for at least 20 steps.
  Require monotonically decreasing loss, finite-difference gradient error below `1e-3`
  and positive, ordered device timestamps.
- [ ] Run verification, rewriting, call-graph analysis and ownership dataflow
  on a shared, zero-copy arena without subprocesses or intermediate files. Match CPU
  results byte for byte, including error cases, and demonstrate a threefold
  wall-time speedup on the compiler's own graph.
