<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [snmalloc] A refused allocator creation aborts instead of failing the allocation

At snmalloc 0.7.6 (f126f1c, the pin of third_party/snmalloc) and on
microsoft/snmalloc main on 2026-11-03 (*read*:
`src/snmalloc/mem/corealloc.h`, `ConstructAllocator::make`, as fetched
that day), when the backend refuses the metadata for a new thread's
allocator, `make` calls `Config::Pal::error("Failed to initialise thread
local allocator.")`. A refused chunk or slab, by contrast, reaches the
allocation's failure continuation (`Conts::failure`: `nullptr` and
`ENOMEM` from `malloc`). So on a host that refuses the memory (Linux
under overcommit mode 2 or `ulimit -v`) the first allocation of a new
thread aborts the process.

The tools' runtime (Threads::Many, runtime/Alloc/Alloc.h) makes an
allocator for each thread of MLIR's pool. The runtime's PAL ends the
process from `error` as the runtime's internal error
(`allocator_failed`), where the ending table's meaning of memory refused
is out of memory, status 111. A program's runtime makes its one
allocator itself and never meets the path.

## Reproduce

Nothing upstream runs either way: the call is read in the code (*read*,
not reproduced: the refusal needs a strict Linux host, and a tool under
one meets other refusals first). Here, a tool whose worker thread's
allocator the host refuses ends as `allocator_failed` (SIGABRT) at the
pin, and with status 111 with the patch; the worker adopts the heap as
it starts (`idris_rt_start_thread`), so it meets the refusal there.

## Patch

`snmalloc.patch`, applying after 134: `ConstructAllocator::make` returns
null when the backend refuses the memory; `Pool::acquire` returns null
when the construction does; and a `CheckInit`'s `check_init` takes a
third continuation, called with the restart's arguments when the
allocator could not be made, the thread keeping the default allocator so
that its next operation tries again. An allocation's is its
`Conts::failure`; a secondary allocator's allocation, already made, is
returned as it was; a deallocation, which cannot fail and cannot send a
remote object on without an allocator, still calls `Pal::error`, as does
a `ScopedAllocator` the pool cannot give one.

## Upstreaming plan

Status: carried (2026-11-03); not filed. Bjorn files it, if they choose
to, as a contribution they have reviewed and answer for (the Microsoft
CLA, as 49's README notes).

- Where: one pull request against microsoft/snmalloc main, "Meet a
  refused allocator creation as the allocation's failure", from
  `snmalloc.patch`, after 134's; its header is the body.
- Upstream test: a functional test with a PAL whose metadata allocation
  fails for a new thread, checking that `malloc` returns null with
  `ENOMEM` and that a later allocation, once memory is given, succeeds.
- The patch goes when a pinned snmalloc release fails the allocation.
  Checked by tests/upstream-snmalloc-allocator-creation-failure.
