<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# [Idris] A build decides what to rebuild by modification time alone, and its hash mode is disabled and unsound

At Idris 2 main 708075dc5 (third_party/Idris2's gitlink), the stock Idris
rebuilds a module when its source, or any import's TTC, is newer than its
TTC (`Idris/ModTree.idr` `needsBuildingTime`, through
`Idris/ProcessIdr.idr` `isTTCOutdated`). A build in a fresh export, which
is how every gate of ours builds the frontend (tools/lanes/typecheck's
`whole`), carries no information in its times: its sources are all newer
than any TTC it is seeded with, so every module is rebuilt, though nothing
but the one module the commit touched changed (`## Testing`).

The content mode that would decide otherwise is disabled:
`-Xcheck-hashes` throws "disabled (see issue #1935)"
(`Idris/SetOptions.idr`). Its hash ran an external `sha256sum` through
`popen` (`Core/Binary/Prims.idr` `hashFileWith`), chosen per system
(`Core/Options.idr` `defaultHashFn`, commented out for portability), so
every TTC records no source hash (`hashFn = Nothing`). And its check of the
imports is unsound: `needsBuildingDepHash` treats each import's TTC path as
a source file (asking for that path's own TTC, `getTTCFileName`, and
hashing the TTC as its source, a failure caught as unchanged), so it never
compares an import's interface with the one the module was built against. Re-enabled as it was, a module whose import changed
its interface, and whose own source did not, would be kept, built against
an interface that no longer exists.

## Cause

*read* at 708075dc5: `needsBuilding` decides first, by `needsBuildingTime`
or, under the flag, `needsBuildingHash`; only a module it sends on reaches
`processMod`, whose own check is the sound one (the source unchanged, and
every import's interface hash the one the TTC recorded, `readImportHashes`).

## Patch

`idris.patch`, against 708075dc5 with this repository's earlier Idris
patches applied:

- `hashFile` (`Core/Binary/Prims.idr`): the file's bytes hashed in the
  process, FNV-1a over 64 bits with the file's length. No tool is run, so it
  is one hash on every system; `hashFn`, `defaultHashFn` and the popen go.
  Every TTC records its source's hash, whether or not the build that wrote
  it ran with the flag, so a later build with it can keep it.
- `needsBuildingHash` (`Idris/ModTree.idr`): a module is rebuilt when its
  source's content is not what its TTC was built from, or when an import's
  interface hash, as the import's TTC holds it now, is none of those the
  module's TTC recorded for its imports when it was built.
- `-Xcheck-hashes` sets the session's flag again (`Idris/SetOptions.idr`),
  and its help says what it compares.
- upstream's own test `tests/idris2/misc/import001`, whose hash run was
  disabled "until we have a portable way to do this", runs it again.

A 64-bit hash with the length can collide: two different contents of one
length with one hash would keep a stale TTC. For edits, not adversaries,
that is about one in 2^64.

## Testing

*measured* on the toolchain the 2026-11-06 window built (708075dc5 with
this repository's Idris patches, 154 among them), one core of this arm64
macOS machine under the swarm's load, 2026-11-06 21:21 to 23:03
(scratch/strings-checker-2/idris154/ab.sh, its log ab-r.log):

- `tests/upstream-idris-check-hashes`'s steps, on the installed Idris:
  first build `[A B Main]`; every source newer, its content unchanged,
  `[]`; an exported body changed in A, `[A]`; an export added to A,
  `[A B]` (*read*: upstream's dependency check, re-enabled as it was,
  would keep B; it cannot run, being disabled).
- A gate's frontend step: an export of HEAD 9cfadee01's `compiler/` with
  one comment added to `Translate/Cut.idr`, `--typecheck idris-mlir.ipkg`
  against the newest complete host prefix:
  - by modification time, seeded from the newest reference tree
    (ref-9d92a99f4) as gates were: 103 of 103 modules built, 2442 s;
  - with `-Xcheck-hashes`, seeded from TTCs this Idris built of HEAD (the
    seed's own whole build: 103 modules, 3596 s): 1 module built
    (`Translate.Cut`), 34 s. Its interface did not change, so nothing
    importing it was built again.

A gate gains this once the reference tree it is seeded from was built by
this Idris: a TTC the unpatched Idris wrote records no source hash, and is
built again.

## When it goes

When the Idris pin decides rebuilds by content and checks its imports'
interfaces in that mode (`tests/upstream-idris-check-hashes` then passes
without the patch).

## Upstreaming plan

Nothing is sent: Idris takes no contribution written with generative AI or
a coding agent (upstream/README.md, **Idris**). Issue #1935 is upstream's;
whether Bjorn comments on it, in their own words, is their call. The patch
goes when the pin moves past a fix.
