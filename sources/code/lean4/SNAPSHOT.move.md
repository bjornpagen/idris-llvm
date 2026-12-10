# Snapshot addendum: Lean 4's array primitives and its insertion sort (moves)

Files added to `code/lean4/` at the snapshot's own pin, for proposal 0026
(`proposals/0026-move.md`); to be merged into `SNAPSHOT.md`.

- **Upstream:** `leanprover/lean4`, https://github.com/leanprover/lean4.
- **Revision:** `7cd10322fcb4c2f4fd3827c9082422a49ac2dd1f` (the snapshot's pin).
- **Fetched:** 2026-11-04, from
  `https://raw.githubusercontent.com/leanprover/lean4/7cd10322fcb4c2f4fd3827c9082422a49ac2dd1f/<path>`.
- **Paths:** relative to the repository root. `lean.h` is an excerpt, suffixed so.
- **Licence:** Apache-2.0 (the snapshot's `LICENSE`).

**What is here and why.**
- `src/include/lean/lean.h.array-excerpt`: lines 1044-1210 of `src/include/lean/lean.h`
  (150,142 bytes, SHA-256 `7175b20097bd300177cda877ada3f61933e3e960b806cb00f02d8a4264c55e27`):
  the array's object primitives. A read increments (`lean_array_uget`) or borrows
  (`lean_array_uget_borrowed`, `lean_array_fget_borrowed`); a write decrements what it
  overwrites (`lean_array_uset`); a swap touches no count (`lean_array_uswap`), after the
  exclusivity test every array mutation makes (`lean_ensure_exclusive_array`).
- `src/Init/Data/Array/InsertionSort.lean`, whole: `Array.insertionSort`, whose inner loop
  `swapLoop` compares `xs[j]` with `xs[j']` and moves them with `xs.swap j j'`: three-sum's
  `sift`, written in Lean's library with the swap stated.

## File manifest

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| `src/include/lean/lean.h.array-excerpt` | 5997 | `80c6d3f6409db5dc0b8ed71a3b4267474f21126b9080ec5d4780fd50e9159955` |
| `src/Init/Data/Array/InsertionSort.lean` | 1421 | `e8d675c282533ee50b60873185fecbe7ee5c1d80946b5bda4de0f0ee35140b60` |
