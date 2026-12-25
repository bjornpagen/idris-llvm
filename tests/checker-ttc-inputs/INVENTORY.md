<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Checker & TTC Semantic Input Inventory (`idris-llvm/ttc-input/v1`)

Before reusing a client in memory or on disk, the checker resolves the current
dependency graph and checks every installed import against its recorded key.
It computes the client's 32-byte KT128 `BuildKey` from the inputs below.
The cache of verified dependencies lives for one snapshot. A missing, corrupt,
cyclic or stale installed dependency fails the check before lowering.

## Semantic Inputs Included in `Core.BuildKey`

| Tag | Field | Encoding | Why It Affects Output / Validity |
|---|---|---|---|
| `0x01` | Format & Schema Version | `U64 LE` `ttcVersion` (`1_2026_12_25_01`) + `U32 LE` `buildKeySchemaVersion` (`1`) | Invalidate old clause layouts and proofs accepted before domain and coverage checks. Reject stale headers before reading the payload. |
| `0x02` | Resolved `ModuleIdent` | `U64 LE` byte len + UTF-8 canonical module name | Module name vs file name check, namespace qualification, and `PhysicalIdrSrc` locations depend on the resolved module identity. |
| `0x03` | Literate Source Class | `U8` (`0` plain `.idr`, `1` `.lidr`, `2` `.md`, `3` `.org`, `4` `.tex`, `5` `.typ`) | `isLitFile` changes which lines the lexer parses as Idris code; raw filesystem path/mtime is excluded so moving build roots never causes false misses while changing literate mode always invalidates. |
| `0x04` | Exact Logical Source Bytes | `U64 LE` `sourceLen sb` + borrowed slice `[0, sourceLen sb)` directly from `SourceBuf` | Exact program text hashed zero-copy without trailing 16-byte `0x00` parser sentinels or UTF-8 re-encoding. |
| `0x05` | Effective Checker & Elaboration Options | `U8` `totalReq` (`0` PartialOK, `1` CoveringOnly, `2` Total) + `U8` `noprelude` + `U8` `warningsAsErrors` + `U8` `showShadowingWarning` + `U8` `lazyActive` + `U8` `unboundImplicits` + `U64 LE` `nfThreshold` + `U8` `prefixRecordProjections` | Changes totality checking, implicit `Prelude` injection, warning/error promotion, shadowing diagnostics, laziness, and reduction thresholds. |
| `0x06` | Rust binding context (`sourceKey`) | `U8` `0` (none) or `1` + `U64 LE` byte len + UTF-8 64-hex `sourceKey` | Invalidates modules compiled against `--rust-package` whenever a verified provider changes. |
| `0x07` | Direct dependencies in `effectiveImports` order | `U64 LE` count, then module name, reexport byte, alias namespace, origin byte (`0x10` local or `0x11` installed), and 32-byte build digest per import | Includes implicit Prelude and private imports. A failed lookup cannot contribute a key. |

## Non-Reuse Observables Enforced Outside `BuildKey`

Even when a TTC's stored `BuildKey` matches:
- **User Goals (`--check`):** If `needGoals = Just _`, the root module must be elaborated so open user holes and their local typing environments are reported.
- **Declaration Locations (`--interface` / `--library`):** If `needDecls = True`, declaration identifier `FC` spans are required for `describe`; disk TTCs do not store declaration `FC` lists, so the root parses/checks (or reuses an in-memory resident snapshot record that retains `declarations`).
- **Warnings:** `TTCHead` stores `hadWarnings : Bool`. Under `warningsAsErrors = True`, any warning aborts before TTC publication (no stale TTC is written). Under `warningsAsErrors = False`, a TTC with `hadWarnings = True` is never silently reused when warnings are observable.
- **Integrity** covers the exact payload length and KT128 checksum over totality, build key, warning flag, ordered dependency digests, spellings, tables and definitions. The checksum detects damage. It does not authenticate a publisher. Rebuild installed packages from trusted source when changing formats.
- **Atomic Publication:** Disk TTCs are written to a private sibling temp file (`<target>.tmp.<pid>`) and atomically renamed into place only after all elaboration, totality, and warning checks succeed; draft (`--check`), `--interface`, `--library`, and resident checks use `PublishSessionOnly` and never touch disk.
