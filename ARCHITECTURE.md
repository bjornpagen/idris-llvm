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

Only constants, arithmetic, casts and selections have a
[`RolePure` opcode](compiler/uop/src/UOp/Op.idr). The
[recipe check](compiler/uop/src/UOp/Arena.idr) also requires a scalar cast or
an unmanaged selection result for those two families. Field, tag, array index
and array view operations need a live owner. They remain scheduled statements
and cannot be hash-consed at construction. The
[statement rewriter](compiler/uop/src/UOp/Pass/Rewrite.idr) can reuse an
earlier field, tag or array index read in scope until a barrier invalidates it.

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
   argument still receives the second argument. Each [application](compiler/front/src/Front/Lower/Call.idr)
   of a stored polymorphic function consumes one binder and returns the
   specialized remainder. The first application can fail while computing
   that remainder, before evaluation of the next argument. The computation
   between applications survives argument erasure.
   A supplied world token can itself be the result of an action.
   Unwrapping a linear `IORes a` preserves that action
   and the unrestricted multiplicity of the payload `a`. A type family
   may choose between `IORes a` and bare `a`. The [representation agreement](compiler/front/src/Front/Lower/SumType.idr)
   requires every branch to identify the same whole value before a linear
   binder can claim exclusive storage for that shared layout.
   The [elaborator](compiler/checker/src/TTImp/Elab/Check.idr) can read a
   literal during type conversion or pattern matching. In an expression,
   `fromInteger @{provider months} 80` keeps both the computation of
   `provider months` and the call to its method. Either can fail.
2. **Admission.** The instruction determines its opcode. The opaque node stores
   evidence for fixed result types and arities. Variable signatures, lexical
   visibility, block kinds, phase, operand types and import resolution require
   the surrounding graph. The verifier checks those properties before the
   first transformation. A bare graph carries no authorization to emit.
   The size of a table follows its population. An external sum number is a
   lookup key. Its physical slot comes from the declaration inventory.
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
   Aliases of a field cannot each claim its one credit. Reuse of a different
   constructor requires evidence that the fresh allocation was retired
   before publication. Matching allocation sizes alone prove only capacity.
   Tail recursion modulo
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

## What an edit has to recheck

[Constructor dispatch](compiler/uop/src/UOp/Pass/Transition.idr) can
remove an unreachable arm and compact the remaining graph when the switch
is the only reader of its selector. An expression such as `10 / tag` in
the default arm can depend on the switch sending zero elsewhere. Even if
every caller supplies tag one, splicing the default arm would erase that
local evidence.

The local argument numbers can change, so the verifier compares the ordered types
and ownership modes at the two roots. The function keeps its name and
return type. This preserves the module's call table.

That pass and [memory expansion](compiler/uop/src/UOp/Pass/ExpandReuse.idr)
produce the same [ordered edit evidence](compiler/uop/src/UOp/Arena.idr).
Every replacement appears in the remaining work in source order.
A retained row carries the original graph and the facts required by
the consumer. Memory expansion also needs evidence that a retained
graph has no shallow field transfer that would change the accounting.
The erased `residual` proof establishes the same first refusal as a full
scan given the earlier successful check. A changed signature, phase or
import set requires a new admission.

The [inliner](compiler/uop/src/UOp/Pass/InlineClone.idr) visits a snapshot
of the original calls. Removing one use of a popular argument used to
scan every other reader. A sweep now retires a call by setting one bit.
Original reader occurrences have keys below the initial extent. New
occurrences have keys at or above it. If a new call occupies the old
number, retiring the original leaves the new one visible. Two operands
of the same call still count as two reads. The edit rewrites their
common instruction once. The erased `retireRows` law relates retirement
to removing those occurrences from the live sequence. It assumes the
bitmap and table implement their specified lookups.

When a [region rename](compiler/uop/src/UOp/Pass/InlineGraph.idr) can
fail, the traversal carries its result constructor directly. A failed
step stops the traversal. Success runs the constructor once on the
accumulated rows. The erased visitation proof relates both exits to the
actual sequence of state operations. A search for a unique recursive
statement needs only its position and definition. It can reject a second
occurrence as soon as it sees one.

## Parallel execution and foreign calls

[Worker admission](compiler/uop/src/UOp/Pass/Ordered.idr) starts from the
argument and result flow of a map, search or addressed call. The route to
the final worker is tied to the selected module, layouts and lowering run.
For example, an empty search can return the advanced index or a supplied
limit. Both have the same type. The source equation fixes which one the
emitter must use, even if the function table has been renumbered.

For an [ordered list map](runtime/rust/shard/ordered.rs), the owner builds
the result spine before publication. Workers fill disjoint intervals. After
the writers finish, the owner adopts the linked result in source order.
Preallocation prevents a later result from holding the only storage an
earlier result needs. Completed intervals suffice for an admitted total
map. There is no need for a separate success bit per element.

The compiler itself maps over functions to count properties of their
instructions. The [counting proof](compiler/uop/src/UOp/Pass/Loan.idr)
ties each counter to a zero seed and at most one increment per visited
cell. Distinct aligned cells on a finite spine bound the count. The private
worker takes just the input and a reserved result address. It can advance
a tagged immediate by adding two and omit the old counter's release.
The ordinary function still accepts arbitrary initial values.

A search needs only the first rejected position. A direct cursor can
stop without indexing the suffix. For a split search, each interval
reports the successor of its first rejected index, or the successor of
the full length. Zero signals a missing or invalid report and survives
the minimum reduction. Every claim must retire. After the drain the owner
checks for zero, distinguishes a hit from exhaustion and applies the
relative displacement to the original arbitrary-precision base. Only
physical offsets are machine sized. A pure join must leave unrelated
reactor actions at the same source observation point.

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

An [initialized product array](compiler/uop/src/UOp/Pass/SoAUnboxPlan.idr)
can become a set of scalar columns when every access and update resolves
to those columns. The first allocation must still reject an oversized
shape before the initializer runs. A change in header or element width
can change the largest representable count. When the limits differ, the
compiler either establishes a bound on the original dimensions or keeps
the original array.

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
| [Concurrency](libs/idris-concurrency/Concurrent/Proof.idr) | Interval coverage, ticket retirement, first rejection under arbitrary return order, receipt codes and the direct-child relation. | A well-formed result word alone cannot establish that the worker evaluated its predicate. The retirement theorem requires the actual worker steps, complete coverage and a drain. The Rust handoff and memory ordering remain implementation obligations. |
| [LLVM](compiler/uop/src/UOp/Emit/LLVM/PieceLayout.idr) | Projecting an exit to the driver's return classification preserves the transfer decision. | Native stack bounds also depend on target calling conventions, complete frame measurements, linker behavior and runtime stack accounting. |
