<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Checker & TTC Semantic Input Inventory (`idris-llvm/ttc-input/v1`)

Before reusing a client in memory or on disk, the checker resolves the current
dependency graph and checks every installed import against its recorded key.
It computes the client's 32-byte KT128 `BuildKey` from the inputs below.
The cache of verified dependencies lives for one snapshot. A missing, corrupt,
cyclic or stale installed dependency fails the check before lowering.

## Semantic Inputs Included in `Core.BuildKey`

Each part is written as a `.ttc` writes it, with its length, in this order; the
source is hashed where it lies. The code is `computeBuildKey`.

| Field | Why It Affects Output / Validity |
|---|---|
| Checker version (`ttcVersion`) | Staging derives it from the bytes of the checker's sources and of the libraries they use, so nothing another checker accepted is reused. Reject stale headers before reading the payload. |
| Resolved `ModuleIdent` | Module name vs file name check, namespace qualification, and `PhysicalIdrSrc` locations depend on the resolved module identity. |
| Exact logical source bytes | The program text, without the parser's sentinels. The path and the time of the file are not in the key. |
| Session options: `totalReq`, `noprelude`, `ignoreMissingPkg`, `warningsAsErrors`, `showShadowingWarning` | Changes totality checking, implicit `Prelude` injection, missing packages, warning/error promotion, and shadowing diagnostics. Elaboration directives start at their defaults in every module, and its source bytes hold those it sets. |
| Rust binding context (`sourceKey`) | Invalidates modules compiled against `--rust-package` whenever a verified provider changes. |
| Direct dependencies in `effectiveImports` order: name, reexport, alias, origin, build digest | Includes implicit Prelude and private imports. A failed lookup cannot contribute a key. |

## Non-Reuse Observables Enforced Outside `BuildKey`

Even when a TTC's stored `BuildKey` matches:
- **User Goals (`--check`):** If `needGoals = Just _`, the root module must be elaborated so open user holes and their local typing environments are reported.
- **Declaration Locations (`--interface` / `--library`):** If `needDecls = True`, declaration identifier `FC` spans are required for `describe`; disk TTCs do not store declaration `FC` lists, so the root module must be elaborated.
- **Warnings:** `TTCHead` stores `hadWarnings : Bool`. Under `warningsAsErrors = True`, any warning aborts before TTC publication (no stale TTC is written). Under `warningsAsErrors = False`, a TTC with `hadWarnings = True` is never silently reused when warnings are observable.
- **Integrity** covers the exact payload length and KT128 checksum over totality, build key, warning flag, ordered dependency digests, spellings, tables and definitions. The checksum detects damage. It does not authenticate a publisher. Rebuild installed packages from trusted source when changing formats.
- **Atomic Publication:** Disk TTCs are written to a private sibling temp file (`<target>.tmp.<pid>`) and atomically renamed into place only after all elaboration, totality, and warning checks succeed; draft (`--check`), `--interface`, `--library`, and resident checks use `PublishSessionOnly` and never touch disk.
