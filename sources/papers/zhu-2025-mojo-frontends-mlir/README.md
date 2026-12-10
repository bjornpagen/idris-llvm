# Building Modern Language Frontends with MLIR: Lessons from Mojo's Compile-Time Meta-Programming

- **Authors:** Billy Zhu, Chris Lattner (Modular)
- **Venue / year:** 2025 LLVM Developers' Meeting, technical talk, 2025-10-28. The copy is the
  talk's slides, 36 pages; there is no paper.
- **Canonical link:** https://llvm.org/devmtg/2025-10/slides/technical_talks/lattner_zhu.pdf
- **License:** none stated on the slides, which carry no copyright or licence notice. The Modular
  repository's Apache-2.0 licence (`docs/mojo/`) does not cover a talk deck the LLVM Foundation
  hosts. So the copy carries no grant to redistribute.
- **Thread(s):** second-wave-research (MLIR)
- **Storage form:** none. The copy was fetched, read and verified, and is linked, not stored,
  since this repository is public.
- **Status:** link-only

## The copy, to fetch again and check

| Copy | URL | Bytes | SHA-256 |
| --- | --- | --- | --- |
| slides, 36 pages, PDF 1.7 | https://llvm.org/devmtg/2025-10/slides/technical_talks/lattner_zhu.pdf | 2,130,462 | `027ffaa0c8f22517c0e68b3fedf36b586ed71b39c833086b4bc588d5ffa7db29` |

## Provenance

Fetched 2026-10-29 with `curl -sSL` (HTTP 200), from the slides directory of the 2025 meeting
(`https://llvm.org/devmtg/2025-10/`), found by a web search. Title, authors and date were read from
the first slide; the slides' text was extracted with PDFKit for reading.

## What the design record reads in it

- **Parametric types hold typed attributes, "typed holes"** filled by a constant or by
  `#kgen.param.ref<"size">` (pp. 17–19).
- **Type equality requires parameter equality.** Evaluation "requires fully concrete
  expressions, which requires instantiation", so Mojo canonicalizes: "All expressions that
  represent the same computation canonicalize into the same form. Requires a powerful
  expression canonicalizer. Complement with user-annotation to bridge any gaps" (pp. 26–28).
- **"Parameter expressions exist in attribute form ... Parameter equality reduces to pointer
  equality"** (p. 29). A function called in a parameter expression either participates in
  canonicalization or stays symbolic (p. 30).

Cited by `ff88ea0fc:audits/second-wave/research/NF.md` §2.5, beside the stored Mojo pages in `docs/mojo/`
(`stdlib/internal/mlir.md`, `site/manual/parameters/index.mdx`).

## Related

`lattner-2020-mlir` (stored); `docs/mojo/` (snapshot).
