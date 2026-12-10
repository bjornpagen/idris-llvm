# Snapshot addendum: Lean 4's compiler types, closed-term extraction and `never_extract`

Addendum to `code/lean4/SNAPSHOT.md`, at the same revision. Its `LICENSE` is not stored twice.
It was written by the second-wave research lane on 2026-10-29 for the designs in
`ff88ea0fc:audits/second-wave/research/`.

- **Upstream:** `leanprover/lean4` on GitHub.
- **Revision:** `7cd10322fcb4c2f4fd3827c9082422a49ac2dd1f`, the library's pin for `code/lean4/`.
  The three files were first fetched from `master` at `c1a8dfd916f12dc4ca7c150318106e144598db8c`
  (`git ls-remote` on 2026-10-29), then fetched again at the pin; `cmp` found them
  byte-identical.
- **Fetched:** 2026-10-29, from
  `https://raw.githubusercontent.com/leanprover/lean4/7cd10322fcb4c2f4fd3827c9082422a49ac2dd1f/<path>`
  (HTTP 200 each).
- **Paths:** relative to the repository root.
- **Licence:** Apache-2.0. Each file's header says "Released under Apache 2.0 license as
  described in the file LICENSE".
- **Threads:** second-wave-research (Types and quantities; Memory).

**What is here and why.** These files are the grounds for two design claims.
- **How a compiler of a dependently typed language treats index terms: it erases them.**
  - `src/Lean/Compiler/LCNF/Types.lean` documents and implements `toLCNFType` (94–123): "The
    arguments of type formers are type formers, or `◾` ... If reduction gets stuck, it is
    replaced with `◾`", so `Fin n` becomes `Fin ◾`.
  - It gives the reason: compiler transformations such as join points break definitional
    equalities that types rely on (85–91).
  - It also defines `joinTypes`, which joins disagreeing branch types instead of demanding
    equality (238–269).
- **Why a value made shared loses in-place update.**
  - `src/Lean/Compiler/LCNF/ExtractClosed.lean` extracts closed terms to top-level constants,
    and special-cases array literals "to avoid the quadratic overhead of repeated
    `Array.push` calls on persistent `Array` objects during initialization" (118–126).
  - `src/Lean/Compiler/NeverExtractAttr.lean` (10–28) defines `@[never_extract]`, which
    forbids closed-term extraction and common subexpression elimination of tagged
    declarations.

**Read by:**
- `ff88ea0fc:audits/second-wave/research/NF.md` §2.1;
- `ff88ea0fc:audits/second-wave/research/ONE-PLACE.md` item 9;
- the second-wave C8/C24 review (loop-invariant motion must not make a value fresh per iteration
  into a shared one).

## File manifest

Every file this addendum adds: 3 files, 28,454 bytes in all. Computed 2026-10-29 over the stored
copies; check with `shasum -a 256 <path>` from this folder.

```
SHA-256                                                           bytes  path
78d85ef350dec90a73e7393542072bc73c649cec41669acb0e29393c5d44868c      10269  src/Lean/Compiler/LCNF/ExtractClosed.lean
66faec7a6974d2ab29b302a06ceed44d5af1c40f009ac700a088eec6c1f8d0ae      16873  src/Lean/Compiler/LCNF/Types.lean
d8d3696924e8de7a22bef04fe1bda5d3e31a34e286f3144a500117b45b7034f7       1312  src/Lean/Compiler/NeverExtractAttr.lean
```
