<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# PINS.md — Pinned Toolchain & Carried Upstream Patches

Every patch carried against a pinned upstream dependency lives under
`upstream/<NN>-<bug>/<project>.patch`, is applied in numeric order by
`tools/bootstrap.sh`, and carries a reproducer test in `tests/upstream-<bug>`.
When a pin moves, re-test every entry below and delete every patch upstream
has fixed or that nothing reaches.

All 76 MLIR patches, Clang patch `176` (`Kernel.h`), and LLVM patches `72`,
`75`, and `101` were purged in the `idris-llvm` reset (`BANKRUPTCY.md` §7).

## Toolchain Pins (`toolchain.lock.json`)

- **LLVM (`clang;lld` only, no MLIR):** `a0aba9f5545f1c1c1f893aad05ce715311d05bec` (`main`)
- **Idris 2 (`third_party/Idris2`):** `cecc1d5d9dfda1c976385da7a61c38da631f7b18` (`main`)
- **CMake:** `v4.5.1` (`2803b0fd98c2b0e000d36ef834cf5c2d4992e653`)
- **Ninja:** `v1.13.2` (`3441b633c2fe2c494e958780ba0f4227b1327634`)
- **Chez Scheme:** `v10.4.1` (`e95a7efbafa2cf3bd5343ea542e6bc909a7ab2c4`)
- **snmalloc:** `0.7.6` (`f126f1c94d624976d57568d2c6c8a80bc66549bc`)
- **simdutf:** `v9.5.1` (`9392cd2a86fbf5639facf778f0da6888b19cb90b`)
- **fast_float:** `v9.0.0` (`7b546290044a3ad1f44ca7a36f42356048cc4f57`)
- **GMP:** `v6.3.0` (`1ef03152c0041ed837532012de171a55d44f50ef`)
- **Ryu:** `4c0618b0e44f7ef027ebae05d2cc7812048f7c8f`

## LLVM & Clang Patches (5 patches, 385 lines — re-verify on `a0aba9f5`)

- `upstream/30-aarch64-sibcall-callee-pop` — AArch64 `tailcc` callee-pop sibcall miscompile; retire when upstream fixes.
- `upstream/86-darwin-stack-clash` — Clang driver `-fstack-clash-protection` on arm64 Darwin; retire when upstream enables Darwin probes.
- `upstream/121-constant-fold-fp-arguments` — `canConstantFoldCallTo` crash under `-disable-fp-call-folding`; retire when upstream fixes.
- `upstream/157-aarch64-callee-pop-reserved-area` — AArch64 `tailcc` callee-pop reserved-area clobber; retire when upstream fixes.
- `upstream/161-function-attrs-argument-modref` — `FunctionAttrs` `addArgLocs` ModRef bound; retire when upstream fixes.

## Runtime Dependency Patches (8 patches)

- `upstream/49-snmalloc-arm-yield-intrinsic` — snmalloc arm64 yield intrinsic under pinned clang.
- `upstream/94-snmalloc-pagemap-sanity-checks` — snmalloc pagemap sanity checks for strict-host startup.
- `upstream/95-snmalloc-notify-using-result` — snmalloc `notify_using` return handling under `overcommit_memory=2`.
- `upstream/122-snmalloc-buddy-iterative` — iterative snmalloc buddy walk on small native stacks.
- `upstream/133-snmalloc-small-alloc-slow-path` — out-of-line slow path for small cell allocation (`0005`).
- `upstream/134-snmalloc-one-allocator` — `Threads::One` static BSS single-threaded allocator (`0005`).
- `upstream/135-snmalloc-allocator-creation-failure` — clean OOM status (`111`) on allocator init failure.
- `upstream/98-simdutf-constexpr-implementation` — constexpr simdutf implementation dispatch; re-verify on `v9.5.1` and retire if upstreamed.

## Idris 2 Bootstrap Host Patches (27 patches — re-verify on `cecc1d5d`)

Bootstrap-only patches applied to `third_party/Idris2` (`tools/bootstrap.sh`):
`96`, `104`–`118`, `120`, `127`, `128`, `131`, `136`, `151`, `154`, `155`, `171`, `172`, `173`.
Each carries its README under `upstream/<NN>-*/README.md`. Re-test on `cecc1d5d`
during Rung 0 bootstrap and retire every patch fixed upstream or no longer hit
after dropping the deleted proof tower.

## Deliberate Deviations

- `idris-support-host-cc`: Chez Scheme dynamically loads Idris 2's C support
  library during bootstrap only; compiled `idris-llvm` programs and tools link
  statically against everything except the OS libc (`libSystem` / `glibc`).
- `libs/` package names (`mlir-array`, `mlir-linear`, `mlir-hash`): retained
  temporarily during Rung 0–4 salvage so the 714 imported tests and 34
  benchmarks compile without churn; rename once Rung 4 is 100% green.
