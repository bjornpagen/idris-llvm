# Snapshot addendum: SE-0173, `MutableCollection.swapAt` (moves)

A file added to `docs/swift-evolution/` at the snapshot's own pin, for proposal 0026
(`proposals/0026-move.md`); to be merged into one `SNAPSHOT.md` with the other addenda.

- **Upstream:** `swiftlang/swift-evolution`, https://github.com/swiftlang/swift-evolution.
- **Revision:** `main` at `01180b65b4b9c1122d4a349170059d299a03a5f8` (the snapshot's pin).
- **Fetched:** 2026-11-04, from
  `https://raw.githubusercontent.com/swiftlang/swift-evolution/01180b65b4b9c1122d4a349170059d299a03a5f8/proposals/0173-swap-indices.md`.
- **Paths:** relative to the repository root.
- **Licence:** Apache-2.0 with the Runtime Library Exception (as the snapshot's).

**What is here and why.** `proposals/0173-swap-indices.md` (Ben Cohen, implemented in Swift
4.0): under the Law of Exclusivity `swap(&elements[lo], &elements[hi])` passes one variable
as two `inout` arguments, so the standard library gains `swapAt(_:_:)`, which "Has no effect
when `i` and `j` are equal", the old function's precondition removed because self-swaps are
legitimate (a shuffle).

## File manifest

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `proposals/0173-swap-indices.md` | 4011 | `bdfaa048d7967aee6a9e7bf4151c3b10d4ce97cb739bf321e9ef917c33939d97` |
