<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# A lightweight driver after bitcode generation

**Review draft · decision pending · no driver changes implemented**

The compiler can release the checker and optimizer once it has written the code-generation units. It still needs a driver to prove the executable's stack bounds, handle failures and publish the result. **Start with a small, typed driver in the same process.** A new process would recover at most the remaining parent footprint during linking and would split the current Tracy recording.

## What the compiler does today

| In the native recording | What happened |
|---|---|
| 6:26.175 to 15:16.738 | Clang PID 18806 ran mold with ThinLTO. The compiler waited 530.563 seconds. This is elapsed child time, including the driver and reaping. |
| 15:16.738 to 15:18.062 | The compiler inspected objects, computed stack bounds and recompiled the metadata object. The messages include `llvm-nm` and Clang launches. |
| 15:18.062 to 15:19.131 | Clang PID 40621 linked again in 1.069 seconds. Both link children returned zero. The compiler still had to check the new image. |

The first image is provisional. [The stack policy](compiler/uop/emit/UOp/Emit/Driver.idr#L441) starts at 131,072 bytes of stack and 4,096 bytes per frame. In this run the measured maximum stack was 1,322,880 bytes. Adding 65,536 bytes made the required limit **1,388,416 bytes**. The 2,000-byte frame stayed under the 4,096-byte floor. The stack change alone required [one more link](compiler/uop/emit/UOp/Emit/Driver.idr#L990). The same link cache was available for reuse. A second change in the effective bounds would fail with `StackMoved`.

During the first link the old traced compiler held 2,735 MB of physical memory. About 823 MB of allocator blocks were still live within 2,701 MB committed. Sampled frees implicated the old IR and pipeline result. The two categories overlap. Earlier release of graphs and returning free pages before tool batches are **already implemented**. Two newer untraced self-builds held only 196 MB in the parent during linking. The separate linker peaked near 7.9 GB. Replacing the parent cannot remove that cost or the earlier 2.09 GB compiler peak.

## Proposed handoff

Make the boundary a typed value that owns the scratch directory and the right to publish. Keep a single implementation of stack accounting and delivery. Initially move ownership by returning this value to the driver. Do not serialize the world or introduce a second linker path.

**Carry forward** the ordered staged paths and their identities, target and ABI, tool budget, link mode and cache policy, immutable stack plan and symbol owners, runtime and Rust frame charges, metadata and trace-table inputs, diagnostics, requested outputs and publication intent. Preserve inputs until their last use. Keep the staged objects available for a possible second link.

**Release** the elaborated world, specialization tables, IR, pass history, full function bodies, layout tables and emission buffers. A compact plan must contain all facts needed to recheck both images. Inspect what remains reachable before introducing any new allocator policy.

## Proposed states and transitions

Each step consumes the preceding state. Only a verified image can enter publication. The no-LTO path keeps its existing pre-link object checks. Wasm and device emission stay outside this change.

| State | Work and allowed next state |
|---|---|
| **Staged** | Validate the ordered units, plan, scratch ownership and destinations. ThinLTO goes to **Provisional link**. For native no-LTO, account for object frames first and go to **Final link** with checked bounds. |
| **Provisional link** | Build the initial metadata object and supervise Clang and mold. A successful exit supplies the image, logs and object directory to **Measure**. |
| **Measure** | [Recover and attribute frames](compiler/uop/emit/UOp/Emit/Driver.idr#L824), including Rust, reactor and calling-convention costs. Accept cached measurements only with matching evidence. Equal effective bounds go to **Finalize**. Changed bounds go to **Final link**. |
| **Final link** | Emit the measured metadata, discard only the provisional image, reuse the staged inputs and link once. ThinLTO goes to **Recheck**. The already measured no-LTO path goes to **Finalize**. |
| **Recheck** | Measure the final objects independently. Equal bounds go to **Finalize**. A mismatch goes to **Abort** with `StackMoved`. No retry loop. |
| **Finalize** | [Verify the header](compiler/uop/emit/UOp/Emit/Driver.idr#L1254), produce requested debug files, sign and verify when required, emit statistics, and check size and digest. Go to **Publish**. |
| **Publish** | [Stage and verify the batch](compiler/uop/emit/UOp/Emit/Delivery.idr#L522), then commit destinations with backups. For stdout, stage auxiliary outputs first and commit only after writing succeeds. Go to **Finish**. |
| **Abort** | Reachable from any fallible state. Stop admitting jobs, terminate and reap owned children, preserve the primary diagnostic, roll back committed destinations and report any restoration failure. Go to **Finish**. |
| **Finish** | Dispose of owned temporary files once, close tracing, flush diagnostics and return the compiler status. Never remove an unrelated destination, shared cache or the last recoverable backup. |

## Failure and process boundaries

Preserve the [supervisor's](runtime/rust/jobs/mod.rs#L73) tool label, captured output, exit status or signal and the [compiler's exit mapping](compiler/uop/emit/UOp/Emit/Driver.idr#L1044). A failed child is a compiler error, even when its numeric status differs from the CLI's. Preserve cancellation and deadlines. Partial stdout cannot be rolled back. Multi-file publication provides checked rollback, not crash-proof atomicity across paths. An uncatchable kill cannot guarantee cleanup.

An `exec` directly into Clang or mold would bypass measurement, possible relinking, publication and trace shutdown. If measurements justify **process isolation**, consider replacing the heavy process with a small native continuation driver at **Staged**. It would need a private versioned handoff, validated file identities and ownership, preserved descriptors, signal handling, and cleanup on failed `exec`. A successful replacement would need its own trace, correlated across that boundary. Forking a second driver while keeping the heavy parent waiting would leave the original problem in place.

## Review decisions and acceptance

1. Approve a single in-process state machine first, or require an isolated driver from the outset. The recommendation is to measure the compact in-process version first.
2. Keep the existing one-relink safety rule and existing delivery contract. No new public flags, no persistent handoff format in the first version.
3. Before landing, compare cold and warm ThinLTO, no-LTO and one versus multiple tool workers. Require identical results, diagnostics, stage 2 and 3 outputs, and matching frame bounds. Inject missing tools, failed links, bad frame evidence, changed final bounds, cancellation, failed stdout, rename and rollback failures. Check child reaping, old outputs, leftover scratch and trace completion.
4. Report physical footprint for the parent and linker separately, the earlier compiler peak, elapsed time and retired instructions. Do not accept extra process complexity solely to move memory between processes.

Local evidence for this review includes the [launch and status timestamps](build/tracy/native-run/retention/links.tsv), [recorded stack report](build/verification-upgrade/preflight/old-capture-stats.txt), [allocation study](build/tracy/retention.md) and [new parent and linker samples](build/verification-upgrade/memory/README.md).
