<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# Native Tracy profiling

The current integration targets arm64 macOS. Build the application with
`--tracy`, then launch it with [capture](capture). No annotations, source
edits or per-function lists are required. This works for the compiler too.
An ordinary build does not link the client. A profiling binary launched
without a collector still pays for the compiled hooks.

## Setup

Use a published native compiler built from this checkout. Use a local
[Tracy checkout](https://github.com/wolfpld/tracy/tree/06242a5a22f17a9aee2d05f7828a23473313a884)
at the pinned revision. The build reads the Git archive. It ignores
uncommitted edits. Start with a new output directory. The optional
`TRACY_DEPS` directory supplies previously populated CMake dependencies.
`uv` uses Python 3.15.2 for the bindings and server. It downloads the
interpreter under the output directory if needed.

```sh
export TRACY_SOURCE="$HOME/Documents/tracy"
export IDRIS_LLVM_TRACY_DIR="$PWD/build/tracy-0.15.1"
tools/tracy/client.sh "$IDRIS_LLVM_TRACY_DIR"
tools/tracy/bindings.sh "$IDRIS_LLVM_TRACY_DIR"
(
  root=$(pwd -P)
  . "$root/tools/toolchain.sh"
  use_native_compiler
  tools/tracy/runtime.sh "$IDRIS_LLVM_RUNTIME_DIR" "$IDRIS_LLVM_TRACY_DIR/runtime"
  tools/tracy/test.sh "$idris_llvm" "$IDRIS_LLVM_TRACY_DIR/runtime"
)
```

The runtime build copies verified ordinary artifacts into a private directory,
then builds instrumented variants there. To compile the root README example
and save the native recording, run

```sh
out=${IDRIS_LLVM_TRACY_DIR:-$PWD/build/tracy-0.15.1}
tools/compile.sh --tracy --runtime-dir="$out/runtime" \
  --tool-processes=1 Main.idr dot-profile
tools/tracy/capture "$out/captures/dot.tracy" build/exec/dot-profile
"$out/tracy-check" "$out/captures/dot.tracy"
tools/tracy/analyze "$out/captures/dot.tracy"
```

Use the matching Tracy 0.15.1 profiler. It can read existing 0.14.2 captures.
Build the `tracy-profiler` target from `$TRACY_SOURCE/profiler` in a separate
CMake directory. With the pinned libc++, add `-include atomic -include cstdlib`
to `CXXFLAGS` before configuring. PPQSort needs `atomic_ref` and
`TracyStorage.cpp` needs `getenv`. When building the viewer with mold
outside the pinned macOS target configuration, also set
`-DCMAKE_OBJC_FLAGS=-fno-objc-msgsend-class-selector-stubs`. This lets
mold resolve Objective-C class calls from the windowing libraries.

The recorder refuses existing paths. It connects over loopback and records
one process. The program returns its own exit status when recording succeeds.
A client that cannot connect stops after ten seconds. Early crashes may
lose buffered data.

## Profiling the compiler itself

After setup, use the source snapshot, dependency list and installed packages
from the same published self-host. This records one complete compilation
of the compiler. Package installation and building the profiling executable
are outside the recording. Allow time and disk space for two native builds.

```sh
(
  set -efu
  root=$(pwd -P)
  . "$root/tools/toolchain.sh"
  use_native_compiler
  out=${IDRIS_LLVM_TRACY_DIR:-$root/build/tracy-0.15.1}
  work=$(mktemp -d "$out/profile.XXXXXXXX")
  export IDRIS_LLVM_RUNTIME_DIR="$out/runtime"
  export IDRIS2_PREFIX="$checkout_prefix"
  cd "$release/src/$compiler"
  set -- --no-lto-cache --source-dir "$PWD" --prefix "$IDRIS2_PREFIX" \
    --cgu=16 $compiler_packages "$PWD/$compiler_main"
  "$idris_llvm" --tool-processes="$ncpu" --tracy "$@" -o "$work/idris-llvm"
  export IDRIS_LLVM_NCPU=1 OMP_NUM_THREADS=1
  capture="$out/captures/self-host-${work##*.}.tracy"
  "$root/tools/tracy/capture" --overview "$capture" "$work/idris-llvm" \
    --tool-processes=1 "$@" -o "$work/compiler"
  "$out/tracy-check" "$capture"
  "$root/tools/tracy/analyze" "$capture"
)
```

The 16 units match the fixed self-host recipe. The recorded compiler
admits one external tool at a time and passes a one-worker limit to the
linker and LLVM. The recording client and OS can still run helper threads.

## Navigating to Idris source

Use **Find** with an Idris function name. The zone name includes the
declaration's one-based line and column. Open the source view for its file.
For an allocation in **Memory**, follow its allocation or free call stack.
The [client decoder](../../upstream/182-tracy-sources/tracy.patch) resolves
the same locations there. A byte offset in the frame name is a machine
offset within the function. The highlighted line is the declaration.

The [frontend](../../compiler/front/src/Front/Lower.idr) records the exact
worker name for each resolved specialization. Lifted lambdas use the owning
declaration's position in the input graph. When exactly one lambda reaches
an application worker, closure conversion records that worker as an alias
of the lifted lambda. The viewer can then show the owning declaration even
if later inlining removes the lambda. A dispatcher shared by several
lambdas keeps its machine name. The table travels alongside
the checked graph and is emitted only for a traced executable. Optimized
frame variants use the same location. Constructor specializations retain
their original callee before the optimizer can remove it. The linker
receives an immutable table of declarations followed by links from
specializations and generated helpers to their parents. Only the profiling
client interprets the generated symbol suffixes. Continuations and return dispatchers
inherit a location only when all their frame activations agree on the
owner. An executable entry can inherit a unique direct callee. Helpers
with ambiguous origins keep their machine names in the zone text.
Inlining, tail transfers and erasure can remove a
source function from a stack. There is no per-expression stepping.

Compiling from source records absolute paths. Installed interfaces may
only supply module-relative paths. The launcher looks under this checkout.
Set `IDRIS_LLVM_ROOT` to the matching absolute checkout if different. For a
self-host build, set `IDRIS2_PREFIX` to the prefix that built the profiled
program. Its adjacent staged packages take precedence over checkout files.
Use the same source snapshot at capture time. If several packages match a
relative path, the client omits the file. An unresolved package cannot
accidentally use a file from the recorder's working directory. A single
matching file edited since the build can still give a misleading result.
The recorder can cache readable local source files older than the executable, including
files mentioned in stacks. **Captures can contain source code and paths.**
Tracy compares timestamps in whole seconds. A source file saved in the
same second as its executable can have coordinates but no embedded copy.
The local recorder can also embed machine code. Review captures before
sharing. The client rejects remote source-file requests.

## ARM64 assembly

In Tracy 0.15.1, check **Info → Trace statistics → Symbol code fragments**.
With event stacks and no sampling, use **Statistics → Symbols → Show all**.
Filter by the function name, click a row with a nonzero code size, then
select **View symbol → Assembly**. Choose **Both** for the declaration and
assembly together when source is available. Select **Address** to distinguish
specializations. A suffix like `+ 44` in a name is an observed byte offset.
The symbol address still points to the beginning of the code.

The [client](Code.h) uses Mach-O function starts in the main executable's
text section. The interval up to the next start can include padding.
Only an exact start and its complete interval up to 128 KiB are eligible.
Shared libraries, missing boundaries, oversized functions and unobserved
symbols may have no bytes. Keep stacks enabled. The loopback collector
requests code for observed stack symbols. The [recorder patch](../../upstream/182-tracy-sources/tracy.patch)
queries one declaration per symbol instead of walking every instruction
and following calls into unrelated code. Unseen branch targets may lack
names. The first encounter still costs a transfer and adds capture data.
Source coordinates identify declarations. Instruction costs require samples.

Run this through MCP `eval` after loading a trusted local capture. For
an individual frame use its `addr` to choose the matching record.

```python
print(ctx.code_inventory())
for symbol in ctx.find_symbols("Front.Main.main"):
    addr = symbol["addr"]
    print(hex(addr), symbol["name"], symbol["code_size"])
    if symbol["code_size"]:
        print(ctx.get_symbol_code(addr)[:8].hex())
        for pc, op, args in ctx.disassemble_symbol(addr, max_instructions=8):
            print(f"{pc:#x}  {op:7} {args}")
```

The bindings decode saved bytes only. A missing fragment returns `None`
from `get_symbol_code` and raises `ValueError` on disassembly. A zero
instruction limit requests the entire symbol. Old recordings with no
machine code require an exact matching executable for offline inspection.

`tracy-check` counts zones with an Idris file and line, and allocation and
free events with at least one such frame. Each event counts once even for
a deep stack. The source file count measures files embedded in the capture.

## Reading the recording

Use **Find** for `Linker wait` on the compiler thread. The zone covers
elapsed time from a successful tool launch through the parent receiving
the exit status. **Messages** shows `LLVM link clang pid=…` and the
matching `Child pid=… status=…`. The analyzer pairs these even in older
native captures that have only the messages. Clang invokes mold outside the
compiler. The interval includes the driver, ThinLTO when enabled, linking
and reaping. It cannot tell how much CPU time went to each.

After a ThinLTO link, the compiler checks stack usage from the generated
objects. If the required limits differ from the provisional limits, it
updates the metadata object, links again and verifies the final bounds.
Look for a second launch and status pair. Independent tool jobs can finish
out of order. An overlapping batch shares one parent wait zone named for
the first launch. Use the individual messages to inspect each PID.

Search for `Middle end`, `Verify` and `Partition CGUs` to explore work
between lowering and LLVM emission. Overview includes module and round
functions selected from the generated symbols. A long `Front.Main.main`
interval includes any work whose functions were filtered out or inlined.

* The default records the entry and exit of generated functions left after
  LLVM inlining. Tail transfers close the caller first. Find groups specializations
  and case blocks under a common name. Zone text keeps the machine symbol.
  Inlined or eliminated work has no independent elapsed interval. The
  non-returning C entry point has no matching exit and is excluded.
* For whole-compiler studies, `capture --overview` retains selected generated
  function families, complete allocation counters, process messages and
  plots. Memory shows the lifetimes of a deterministic sample of addresses
  (one hash bucket in 4,096). A reused address is always selected or always
  omitted, including remote frees. Multiplying the sample by 4,096 would
  give misleading counts. Use the block and cell counter plots for totals.
* The default Memory pool measures usable snmalloc blocks. **Idris cells**
  measures requested bytes, including cache hits and logical frees into a
  cache or checked quarantine. The two pools overlap. Neither measures
  individual VM pages. Compare the committed, live-block and process
  physical footprint plots. Process footprint includes the client and
  excludes the recorder and children. There is no tracing GC.
* Event stacks default to 12 frames. Use `--depth 0` to disable unwinding.
  External frames rely on available Mach-O symbols. Stack capture can dominate
  short functions and high allocation rates. Use an ordinary binary for
  performance comparisons.
* Mutex events cover the runtime's rewritten pthread calls. A condition wait
  releases and reacquires the mutex inside the OS. The sleep interval does
  not measure mutex contention. Other libraries, atomic operations and
  spin waits are outside this coverage. The pinned MCP method
  `get_lock_count()` counts lock events. Use `get_locks()` to inspect
  individual mutexes and contention.
* Messages give program basenames, process IDs and wait results at the
  supervisor boundary. They omit arguments, environment and diagnostic
  payloads. Cache rejection causes are not available at this boundary.
  Child tools are separate processes. Their internal LLVM passes do not
  appear as native zones in the parent.
* The [pinned macOS sampler](https://github.com/wolfpld/tracy/blob/06242a5a22f17a9aee2d05f7828a23473313a884/public/client/apple/TracyMach.cpp)
  requires elevated privileges. The recorder does not request elevation.
  Event call stacks work separately from periodic sampling. Do not expect
  scheduler context switches or hardware-counter samples in these captures.

## Analysis through MCP

[The project configuration](../../.codex/config.toml) starts the pinned
[upstream MCP server](https://github.com/wolfpld/tracy/tree/06242a5a22f17a9aee2d05f7828a23473313a884/extra/mcp)
over local stdio. Its Python evaluator can execute arbitrary code with
your permissions. Use only trusted clients and captures. The project
[binding patch](../../upstream/180-tracy-thread-id/tracy.patch) reports OS
thread IDs on memory events and exposes free stacks. It also counts closed zones
directly, including zones that open and close in a single clock tick.
No HTTP service is needed.

Start with `list_captures`, then `load_capture` with an absolute path and
an alias. Wait for `background_done` in `list_instances`. Read
`tracy://prompt` and `tracy://eval-guide` before using `eval`. The
project also serves this guide at `tracy://idris`. Use the occurrence
queries below for this pin. Its aggregate statistics can omit same-tick
events, and the source lookup by name returns just one location.
[analyze](analyze) runs the same server and reports per-thread interval
unions from raw occurrences. It requests each group's full count because the
default limits truncate large groups and name-keyed summaries can lose
locations. Unload the capture when finished.

Use `ctx.get_zone_counts()` for a histogram of closed zones and
`ctx.get_source_file_cache()` for a mapping from paths to embedded byte
counts. Pass a name and its count to `ctx.get_zone_occurrences_with_thread`
for chronological triples of start time, duration and OS thread ID.
Each request scans the raw timelines. Use the histogram to narrow the
list of names first. Restart an already running MCP server after rebuilding
the Python extension.

To investigate an individual occurrence, use `get_zone_records`. The
default limit is 1,000. These records keep the source, raw text and stack
index on the same event, even when multiple locations share a name or the
event lasts zero ticks. The example fetches the longest occurrence of
each declaration-checking function in a compiler recording.

```python
for name, count in ctx.get_zone_counts().items():
    if name.startswith("Typecheck declarations / "):
        hit = max(ctx.get_zone_records(name, count), key=lambda r: r["duration"])
        print(hit["function"], hit["file"], hit["line"], hit["text"])
        print(hit["thread"], hit["start"] - ctx.get_first_time(), hit["duration"])
        data = ctx.get_source_file(hit["file"])
        if data and hit["line"]:
            i = hit["line"] - 1
            print(data.decode("utf-8", "replace").splitlines()[i:i+3])
        if hit["callstack_idx"]:
            print(ctx.get_callstack_frames(hit["callstack_idx"])[:3])
```

Times here are nanoseconds. In a full capture the text is the machine symbol.
Overview omits that text. An empty path or a zero line means the location is
unknown. Resolve only nonzero stack indexes. `get_source_file` returns
embedded bytes or `None` and never reads a file from disk. Tracy uses
timestamps to decide what to embed. It does not verify source hashes.

Look for **Typecheck declarations**, **Typecheck totality**, **Checker
snapshot**, **Checker freeze**, **Lower specialization** and **LLVM IR**.
These aliases describe surviving functions. Nested durations overlap.
The first **LLVM tool** launch message marks the external handoff. An
absent alias can mean that optimization removed the function boundary.
The [Tracy manual](https://github.com/wolfpld/tracy/blob/06242a5a22f17a9aee2d05f7828a23473313a884/manual/tracy.tex)
describes Memory pools, lock activity, Messages, plots and stack views.
