<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->

# Wave 3 Elaborator Benchmarks (`smalltt` Verbatim Idris 2 Ports)

- **Upstream repository:** `AndrasKovacs/smalltt`
- **Pinned commit:** `ea99b0f478e50dcb81ea19e40bfb4262339b22aa` (2026-02-02T17:16:19Z)
- **License:** MIT (`LICENSE`, verbatim copy of upstream `LICENSE.txt`)
- **Attribution:** Every `.idr` file carries its line-1 `SPDX-License-Identifier: MIT`, `Copyright (c) 2021 András Kovács`, and pinned upstream commit/path. Bodies are **byte-for-byte identical** to upstream `bench/*.idr`.

## Files

| File | Upstream Path | Raw Bytes | Body Lines | Upstream SHA-256 | Staged SHA-256 | Wave 3 Target | Stock Idris 2 Ref (`smalltt` README) |
| --- | --- | ---: | ---: | --- | --- | ---: | ---: |
| `stlc.idr` | `bench/stlc.idr` | 6452 | 167 | `bff3c6ded3e43dad` | `70ebf8c184f933df` | ≤ 0.15s | 1.18s |
| `stlc5k.idr` | `bench/stlc5k.idr` | 302734 | 6720 | `73a1d0a99e47846e` | `4b6ec7af7f781bf0` | ≤ 1.50s | 43.70s |
| `stlc10k.idr` | `bench/stlc10k.idr` | 612574 | 13440 | `b66d488f16a4b136` | `6be51d0048010903` | ≤ 3.50s | 129.64s |
| `stlc_lessimpl10k.idr` | `bench/stlc_lessimpl10k.idr` | 620814 | 13680 | `2ab977bf060661d5` | `3659ecf4d1034914` | ≤ 2.50s | 52.03s |

## Wave 3 Asymptotic & Run Contract

- Run command (per upstream `bench/README.md`): `idris2 -c <file>` (or Wave 3 checker `--check <file>`).
- Scaling law gate: `t(stlc10k) / t(stlc5k) <= 2.4`.
- Note on naming: `TODO.md` §4 writes `stlcLessImpl10k`, while upstream `smalltt/bench/` names the file `stlc_lessimpl10k.idr` (also keeping `stlc_lessimpl.idr` and `stlc_lessimpl5k.idr` available in `/tmp/w3-bench/upstream/bench/` if needed).
- Note on `Main.*` qualification: all 4 upstream `.idr` files omit a `module` header and qualify `Main.nat`, `Main.top`, `Main.tbool` (valid in Idris 2 for unnamed `Main` modules).
- Note on trailing newline: upstream `stlc.idr` has no trailing newline; staged copy preserves exact upstream bytes after the 4-line header.
- Also staged in `/tmp/w3-bench/upstream/bench/` (not copied into `elaborator/`): `stlc_lessimpl.idr`, `stlc_lessimpl5k.idr`, `stlc_small*.idr`, `asymptotics.idr`, `conv_eval.idr`.
