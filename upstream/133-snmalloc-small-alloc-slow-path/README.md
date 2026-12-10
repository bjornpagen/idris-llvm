<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [snmalloc] A small allocation inlined at its call site carries the whole refill

At snmalloc 0.7.6 (f126f1c, the pin of third_party/snmalloc) and on
microsoft/snmalloc main on 2026-11-03 (*read*:
`src/snmalloc/mem/corealloc.h` as fetched that day),
`Allocator::small_alloc` is `SNMALLOC_FAST_PATH`, and so is all it runs
when the fast free list of the size class is empty:
`handle_message_queue`'s test of the message queue, and `small_refill`,
which takes a slab's free list and ticks the ticker. Only
`small_refill_slow`, a new slab, is out of line. snmalloc's own `malloc`
is one function, so inlining the refill into it costs nothing.

The runtime inlines its allocation at every site that makes a cell:
idr-lower calls `idris_rt_cell` with a constant size, and the runtime's
bitcode joins the program before O3 (runtime/Alloc/Cells.cpp), so the
size class folds and the pop is inline in the caller. The refill comes
with it, at every site. Over the 430 corpus programs taken through O3 at
f6264b7ce (*measured*, proposals/0005-single-threaded-allocator.md §2):
12,070 allocation sites, and 683,013 instructions of cold code, 43.8% of
program code, most of it the inlined refill; on five allocation-heavy
programs, taking the empty-list path out of line removed 54.0
instructions a site (52.9 to 56.3 by program).

## Reproduce

Nothing upstream runs either way: the shape is read in the code, and
measured as above in the code O3 makes of a program. Here, a program's
object at the pin holds, at each allocation site, the refill's body
ending in calls of `small_refill_slow` and (with the platform's clock)
`check_tick_slow`; with the patch each site holds the pop and one call of
`small_alloc_slow`.

## Patch

`snmalloc.patch`: the path of `small_alloc` for an empty fast free list,
the message queue and `small_refill`, becomes one `SNMALLOC_SLOW_PATH`
member, `small_alloc_slow(sizeclass, size)`; the fast path keeps the pop
and one call. snmalloc's `malloc` pays one more call per refill, once per
batch of allocations, since a refill takes a whole free list. No
allocation's result changes.

## Upstreaming plan

Status: carried (2026-11-03); not filed. Bjorn files it, if they choose
to, as a contribution they have reviewed and answer for (the Microsoft
CLA, as 49's README notes).

- Where: one pull request against microsoft/snmalloc main, "Take the
  small allocation's empty-free-list path out of line", from
  `snmalloc.patch`; its header is the body.
- Upstream test: snmalloc's own functional and performance tests
  unmodified; the body gives the per-site count above, for a client that
  inlines `alloc<size>()`.
- The patch goes when a pinned snmalloc release has the path out of
  line. Checked by tests/upstream-snmalloc-small-alloc-slow-path.
