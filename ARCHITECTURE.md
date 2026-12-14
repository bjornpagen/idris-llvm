<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# The UOp execution contract

Consider a caller that builds a discount function with `900 div capacity`, then
passes it to a subtotal function. Only large orders use the discount. At zero
capacity even the smallest order must fail *when it constructs the function*.
The optimizer can eliminate the unused discount on that path. It must still
execute the division check in order, at the source location.

This distinction runs from [strict argument lowering](compiler/front/src/Front/Lower/FnSig.idr)
through [graph admission](compiler/uop/src/UOp/Arena.idr) to
[the selected program](compiler/uop/src/UOp/Pass/Pipeline.idr). An operand
names a value. A statement establishes a result at a point in an activation.
A guard can establish a fact about that result. A transfer may consume the
right to use its storage. Each has a different lifetime.

## Six deletions

The [closed instruction set](compiler/uop/src/UOp/Op.idr) has 38 families.
The holes in the tag space are intentional.

| Retired family | Why it left | What carries the behavior |
| --- | --- | --- |
| `OpParam` | A binder had an instruction identity and an independently numbered parameter position. A rewrite could update just one. | Each region owns an ordered vector of typed arguments with ownership modes. Arguments and instruction results share the value namespace. |
| `OpJoin` | Declaring a continuation creates no runtime value. Treating it as work obscured the point at which it captures its surroundings. | A declaration sits between statements. A jump supplies all the incoming values simultaneously. |
| `OpLoop` | A second encoding of loop initialization could disagree with the actual incoming transfers. | Loop declarations mark scope. Entry and repeat jumps carry the initial state and next state respectively. |
| `OpWait` | A generic wait had no specific operation, owner or terminal receipt. | Real waits keep the `WAIT` effect. The reactor and generated Rust adapters implement completion, cancellation and cleanup. |
| `OpAsyncCopy` | A generic copy handle could not specify target storage, participation or completion. | Device schedules and backends own tile moves, visibility and synchronization. No placeholder handle enters scalar IR. |
| `OpUnreachable` | A missing branch could appear to justify undefined execution. | Construct a real successor or an explicit failure. The frame dispatcher has a failure exit for an invalid tag. LLVM can still terminate a block after a nonreturning call. |

[Binary requests](compiler/uop/src/UOp/Request.idr) and
[graph codecs](compiler/uop/src/UOp/Wire.idr) share a version. Regenerate saved
requests and Rust packages when their formats change. The compiler rejects
obsolete inputs. It reconstructs the entry and linkage evidence using the
current definitions and imports.

## Where each decision belongs

1. **Formation.** A closure signature records the runtime argument modes and
   result after erasure. Stored methods must select the same source binders as
   direct calls. A receiver with an erased first argument and a live second
   argument still receives the second argument.
2. **Admission.** The instruction determines its opcode. The opaque node stores
   evidence for fixed result types and arities. Variable signatures, lexical
   visibility, block kinds, phase, operand types and import resolution require
   the surrounding graph. The verifier checks those properties before the
   first transformation. A bare graph carries no authorization to emit.
3. **Demand.** The verifier follows operand dependencies at each binding and
   exit, stopping at already established results. It checks integer divisors
   and finite conversions there. Narrowing a nonzero 256 to a byte gives zero.
   The old check cannot justify division by that byte.
4. **Control.** [Switch grouping](compiler/uop/src/UOp/Switch.idr) visits a
   destination once while accounting for every key and the default. If key 1
   and the default both enter a region, the region cannot assume the input was
   1. A loop that returns to one force site can demand the same memo twice.
   Escaping [suspensions](compiler/uop/src/UOp/Pass/Suspension.idr) use a shared
   cell with a pending environment, an evaluation in progress or a cached result.
5. **Storage.** Borrow inference establishes call modes. Perceus places
   retains and releases. [Credit checking](compiler/uop/src/UOp/Pass/ExpandReuse.idr)
   checks reads, ownership transfers and the backing of retained loans. A
   shallow reset names the actual projections receiving the field credits.
   Aliases of a field cannot each claim its one credit. Tail recursion modulo
   constructors [tracks unfinished destinations](compiler/uop/src/UOp/Pass/Destination.idr).
6. **Stack.** Non-tail cycles use [typed frame layouts](compiler/uop/src/UOp/Pass/FrameTransform.idr)
   and [activation records](compiler/uop/src/UOp/Pass/FrameCredits.idr) that
   connect saved fields to the matching dispatcher, loads and continuation.
   A value-producing inner block retains its continuation. LLVM emission and
   stack accounting share the [frame transfer decision](compiler/uop/src/UOp/Emit/LLVM/PieceLayout.idr).
   The [driver](compiler/uop/src/UOp/Emit/Driver.idr) combines call edges,
   argument areas, measured frames and runtime charges. A link cache record
   belongs to the whole link because importing another unit can change a
   caller's frame.

## Parallel execution and foreign calls

[Worker admission](compiler/uop/src/UOp/Pass/Ordered.idr) starts from a map
equation with a real invocation. The route to the final worker is tied to the
selected module, layouts and lowering run. A surviving private function name
alone cannot establish that it still implements the caller's computation.

For an [ordered list map](runtime/rust/shard/ordered.rs), the owner builds
the result spine before publication. Workers fill disjoint intervals. After
the writers finish, the owner adopts the linked result in source order.
Preallocation prevents a later result from holding the only storage an
earlier result needs. Completed intervals suffice for an admitted total
map. There is no need for a separate success bit per element.

A child finishing, an external loan returning and a runtime scope becoming
reclaimable are separate events. Joining children waits for the children.
Publishing the owner still requires its outstanding obligations to be settled.
Peak reusable storage and the number of tickets issued during an epoch are
separate resource limits.

[Rust bindings](packages/rust2idris) describe the exact scalar ABI, including
extension attributes, slices and asynchronous collection. The linked caller
and declaration use the same measured contract. A cancellation can win
against completion. Poll, wait and cancel must preserve that winner. The
adapter must also distinguish driver errors. An error code on its own cannot
prove that a caller acquired or retired a ticket.

## Backends and evidence

The array plan keeps the source arithmetic contract, backing identity, access
spans and launch shape. An empty tensor may require no work. Eleven rows of
width zero still produce eleven reduction seeds. An empty inner iteration
can also leave a scalar result for the leader to write.
[Device preparation](libs/idris-array-device/Array/Device.idr) publishes an
ordered binding layout. The [resident client](workloads/resident_projection/consume.mm)
checks the actual addresses and indirect indices and keeps the storage live
until completion.

The table separates checked mathematical results from the premises needed to
apply them. A successful bootstrap establishes reproducibility for that build.
It cannot establish correctness for every accepted source program.

| Checked source | Result | Boundary |
| --- | --- | --- |
| [Opcode proofs](compiler/uop/src/UOp/Proofs.idr), [wire proofs](compiler/uop/src/UOp/WireProofs.idr) | The inventory is complete and distinct. Decoding an encoded graph recovers the graph under the primitive codec laws. | The wire theorem takes `WirePrimLaws`. Decoding still requires graph admission. |
| [Arena](compiler/uop/src/UOp/Arena.idr), [lowering](compiler/uop/src/UOp/LowerProofs.idr) | Fixed arity, result and remapping facts, typed lowering invariants and zero exclusion for the represented divisor observations. | Dynamic operand typing, visibility and availability are checked against each graph. |
| [Switch](compiler/uop/src/UOp/Switch.idr) | `once`, `complete`, `noExtra` and `everyArrival` connect the actual grouping algorithm to dispatch. | The producer uses mathematical keys. Admission and backend encoding must agree on their widths. |
| [Perceus](compiler/uop/src/UOp/Pass/Perceus.idr), [reuse](compiler/uop/src/UOp/Pass/ExpandReuse.idr) | Path separation, projection grants and the remaining-credit arithmetic for dispatch. | The control history, layout and physical activation must match the actual execution. |
| [Ordered](compiler/uop/src/UOp/Pass/Ordered.idr), [loan](compiler/uop/src/UOp/Pass/Loan.idr) | Recognized equations and eligible worker bodies carry evidence indexed by their input or final code. | Pass semantics, the native ABI and worker memory ordering still require independent validation. |
| [Concurrency](libs/idris-concurrency/Concurrent/Proof.idr) | Interval coverage, ticket retirement, receipt codes and the direct-child relation. | The receipt theorem starts with an acquired receipt. These are models of the protocol. They assume the Rust implementation obeys it. |
| [LLVM](compiler/uop/src/UOp/Emit/LLVM/PieceLayout.idr) | Projecting an exit to the driver's return classification preserves the transfer decision. | Native stack bounds also depend on target calling conventions, complete frame measurements, linker behavior and runtime stack accounting. |
