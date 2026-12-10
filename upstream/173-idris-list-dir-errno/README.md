<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [base] `listDir` reads `errno` in a call of its own, which the runtime may set again, and fails on a directory it read whole

`System.Directory.listDir` sometimes returns `Left` for a directory it read
to its end: "Cannot allocate memory" (errno 12, ENOMEM), on a directory with
nothing wrong with it. Which directory fails, if any, depends on what the
program did before and on when the runtime allocates.

## What it broke here

The test runner (`harness/`, built by the stock Idris on Chez, our
bootstrap host) lists every directory of `tests/` to plan a suite. A
listing that failed came back as no names, and the planner reported that
directory as "no run script, Main.idr or .mlir file" and refused to plan
any suite:
- earlier, `conventions-per-call-site`;
- then, on every run, `contracts-crash-sites-not-added`, which holds
  exactly one `.mlir` file.

## Reproduce

The window is between two lifts: `nextDirEntry`'s read of the entry and its
read of `errno`. Anything that runs there and sets `errno` makes the end of
a directory a failure. In the test runner that was the Chez runtime (its
allocation and collector, which run between the two foreign calls), so
which directory failed depended on what the program did before.
`Reproducer.idr` makes the window deterministic with base's own interface:
its `HasIO` instance's `liftIO` first opens a path that does not exist
(which leaves `errno` at ENOENT), as a lift that logs or traces may make a
call that fails. It reads a directory of three files with `nextDirEntry`
at that instance.

*Measured* (arm64 macOS, 2026-11-08), by the pinned idris2 (0.8.0 at the
Idris pin 708075dc52):
- the planner, over `tests/` (1,380 directories): one failed listing,
  `binder-named-only-beside-an-unfixed-part-is-no-binder: listDir failed:
  Cannot allocate memory`; on later trees none, as the runtime's timing
  moved;
- the reproducer, against the pin's base: `listing failed at its end: File
  Not Found`;
- against the pin's prefix with this patch's support library and base
  (`prove/`): `listed 3 entries`.

The C control: the same 1,381 directories read with `opendir`/`readdir`,
`errno` set to 0 before each `readdir`. None ended with `errno` set. So the
`errno` read is not `readdir`'s.

## Cause

At the pin (*read*):
- `idris2_nextDirEntry` (`support/c/idris_directory.c`) sets `errno = 0`,
  calls `readdir` and returns its entry's name, or NULL.
- `nextDirEntry` (`libs/base/System/Directory.idr`), on NULL, reads `errno`
  through `getErrno`, a foreign call of its own, and takes a nonzero value
  for a failure.

Between the two foreign calls the Chez runtime runs (the result's checks,
its allocation, and its collector when one is due), and so does the
`HasIO` instance's `liftIO` of the second, which may make calls of its
own; either can set `errno` again. A directory read whole then reads as a
failed listing. Idris
main's `nextDirEntry` is the same code (read 2026-11-08), and no issue or
fix was found upstream.

## Patch

`idris.patch`: the call that reads the entry records why it read none.
- **C, entry read:** `DirInfo` gains `error`. `idris2_nextDirEntry` sets it
  from `errno` right after `readdir`: 0 when it returns an entry or meets
  the end of the stream, `readdir`'s errno when it fails.
- **C, new reader:** `idris2_dirEntryError` returns that record in the
  encoding `idris2_fileErrno` gives. That mapping is now
  `idris2_fileErrnoOf(int)`, so there is one table, which both use.
- **Idris:**
  - `nextDirEntry` reads `prim__dirEntryError` instead of `errno`, so no
    global `errno` is read across two foreign calls.
  - `System.File.Error` names its code-to-`FileError` mapping `fileErrorOf`,
    which `returnError` and `nextDirEntry` share.
  - `System.Directory` no longer imports `System.Errno`.
- **Node backend:** gains `support_system_directory_dirEntryError`, which
  reads its own last-error record as its `dirEntry` keeps it.

*Measured*: see Reproduce; `prove/build.sh` makes the scratch prefix and
`prove/prove.sh` builds and runs the reproducer against both.

## Tests

`tests/upstream-idris-list-dir-errno`: the reproducer, built by the pinned
Idris, reads a directory of three files and must list all three. On the pin
it reports the listing failed at its end.

## Upstreaming plan

Status: staged (2026-11-08). Nothing is sent to Idris, which takes no
contribution written with generative AI or a coding agent. It is carried
for what the stock host builds for us (the test runner, the
specification's generator, the bootstrap), and goes with the Idris stage
that applies it.

- Retire: when the Idris pin's `nextDirEntry` reads a record its entry read
  made, and not `errno`.
