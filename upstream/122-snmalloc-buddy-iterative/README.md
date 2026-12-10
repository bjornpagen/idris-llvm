<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [snmalloc] The buddy allocator's add and remove recurse on block size

At snmalloc 0.7.6 (the pin of third_party/snmalloc) and on
microsoft/snmalloc main on 2026-10-25 (*read*:
`src/snmalloc/backend_helpers/buddy.h` as fetched that day),
`Buddy::remove_block` recurses to twice the size when its level is
empty and splits on the way back, and `Buddy::add_block`
tail-recurses while consolidating. The depth is bounded by the size
bits (at most MAX_SIZE_BITS - MIN_SIZE_BITS), but neither cycle is a
tail call in the IR (`add_block`'s is a sibling call at best).

The runtime's stack is bounded statically from its final module's
call graph (`foreign/idr/lib/Driver/StackBound.cpp`): recursion in a
compiled program lives on heap frame stacks, so a cycle of calls the
final module still has must be musttail alone, and any other call on
one is the compiler's internal error ("the program's stack has no
bound"). Preparing the runtime therefore refused its own module at
`remove_block` the first time it ran (*measured* 2026-10-25:
`idris-mlir --prepare-runtime` on the runtime archive).

## Reproduce

Nothing upstream runs either way: the recursion is read in the code.
Here, `idris-mlir --prepare-runtime` over a runtime archive built
from the unpatched export fails its stack check naming
`snmalloc::Buddy::remove_block`; with the patch it prepares the
runtime (the release build's `idris_rt.o`).

## Patch

`snmalloc.patch`: both become loops. `add_block` consolidates upward
in a `while`; `remove_block` descends to the smallest level at or
above the size holding a block — each level asked as the recursive
form asked it, tree then cache exchange — and splits back down,
largest split first. A failure deeper than the first level leaves
`empty_at_or_above` at the first, as each unwinding frame set it.
No answer or cache state changes: the operations per level are the
recursive form's, in its order.

## Upstreaming plan

Status: carried (2026-10-25); not filed.

- Where: one pull request to microsoft/snmalloc, "Make Buddy
  add_block and remove_block iterative", against
  `src/snmalloc/backend_helpers/buddy.h`.
- Upstream test: snmalloc's own buddy functional test unmodified.
- Checked by tests/upstream-snmalloc-buddy-iterative.
