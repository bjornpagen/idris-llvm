<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [snmalloc] A configuration of one allocator pays for remote frees and messages

At snmalloc 0.7.6 (f126f1c, the pin of third_party/snmalloc) and on
microsoft/snmalloc main on 2026-11-03 (*read*:
`src/snmalloc/mem/corealloc.h` and
`src/snmalloc/backend_helpers/commonconfig.h` as fetched that day),
every `dealloc` compares the object's owning allocator, from the page
map, with this one, and every refill and large allocation checks this
allocator's incoming message queue (`handle_message_queue`). Both serve
programs whose threads free each other's memory: "There is one
allocator per thread" (the snmalloc paper, §2.1). `Flags`, which a
configuration sets, has no member for a configuration with exactly one
allocator.

A program this compiler accepts runs on one thread, so its runtime
(Threads::One, runtime/Alloc/Alloc.h) has exactly one allocator, made
by the runtime itself in the image, not pool allocated. No free is
remote and no message can arrive, yet each free pays the comparison and
each refill the queue's test. In the prototype of
proposals/0005-single-threaded-allocator.md (*measured*, variant C
against B), `rt::rc::release` went from 274 instructions to 87, and each
cell its loop frees from 21 to 15.

## Reproduce

Nothing upstream runs either way: the tests are read in the code. Here,
the program runtime's bitcode at the pin holds `handle_message_queue_slow`
and the remote deallocation path (`dealloc_remote_slow`); with the patch
and the option set it holds neither.

## Patch

`snmalloc.patch`, applying after 133: a `Flags` member in the form of
the others, `SingleAllocator`, false by default, so no configuration
changes. Its promise: the configuration has exactly one `Allocator`,
used by one thread at a time. Under it `handle_message_queue` runs its
action; `dealloc` frees an owned object locally, testing only whether it
is owned at all (null and the secondary allocator's objects go where
they went), and checks that the owner is this allocator only under
`sanity_checks`; the remote deallocation path is not instantiated, so
the remote cache is never filled and `post` and `flush` send nothing. A
configuration that sets it and pool-allocates its allocators fails to
compile. The backend's lock on its global range stays: it is taken once
per chunk, and snmalloc's static ranges require a concurrency-safe
parent.

## Upstreaming plan

Status: carried (2026-11-03); not filed. Bjorn files it, if they choose
to, as a contribution they have reviewed and answer for (the Microsoft
CLA, as 49's README notes).

- Where: one pull request against microsoft/snmalloc main, "Add a
  SingleAllocator option for a configuration of one allocator", from
  `snmalloc.patch`, after 133's; its header is the body.
- Upstream test: a functional test with a fixed-range configuration of
  one allocator (`SingleAllocator`, `AllocIsPoolAllocated` false) that
  allocates and frees across size classes, large objects and null, with
  and without `sanity_checks`.
- The patch goes when a pinned snmalloc release has the option. Checked
  by tests/upstream-snmalloc-one-allocator.
