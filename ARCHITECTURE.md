<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# The UOp execution contract

Consider a caller that builds a discount function with `900 div capacity` and
passes it to a subtotal function. Only large orders use the discount. At zero
capacity even the smallest order must fail, *when it constructs the function*.
The optimizer may drop the unused discount. It must still run the division
check, in order.

So the [IR](compiler/uop/kernel/UOp/Op.idr) keeps two kinds of instruction apart.
Constants, arithmetic, casts and selections are pure and can be shared. All
others are statements with a place in the order, reads of a field, tag or array
index included, because they need a live owner. The
[statement rewriter](compiler/uop/pipeline/UOp/Pass/Rewrite.idr) can reuse an earlier
read until a barrier invalidates it.

There are 38 instruction families. A region owns its typed arguments, its
statements and one exit. A jump supplies every argument of its destination at
once, and a loop is a region that is jumped to again. The gaps in the opcode
numbers are retired families. The [saved request](compiler/front/src/Front/Request.idr)
and the [graph codec](compiler/uop/kernel/UOp/Wire.idr) share one version, and the
compiler rejects every other version: regenerate saved requests and Rust
packages when it changes.

## Where each decision belongs

1. **Formation.** The [frontend](compiler/front/src/Front/Lower/FnSig.idr)
   erases proofs and records which arguments of a function survive. Direct
   calls and stored functions use the same record. Applying a stored
   polymorphic function to one argument is a
   [computation of its own](compiler/front/src/Front/Lower/Call.idr) and can
   fail before the next argument is evaluated, even when the argument is erased.
2. **Admission.** The [verifier](compiler/uop/kernel/UOp/Arena.idr) checks types,
   scope, phase, dominance and linkage before the first transformation. A bare
   graph carries no permission to emit.
3. **Demand.** Integer divisors and finite conversions are checked where a
   result is bound and where a region exits. A check covers one value only: a
   nonzero 256 narrowed to a byte is zero.
4. **Control.** [Switch grouping](compiler/uop/kernel/UOp/Switch.idr) visits a
   destination once and accounts for every key and the default. If key 1 and
   the default enter the same region, it cannot assume the input was 1.
   [Escaping delays](compiler/uop/pipeline/UOp/Pass/Suspension.idr) use a shared cell
   that is pending, running or done.
5. **Storage.** [Borrow inference](compiler/uop/pipeline/UOp/Pass/Borrow.idr) decides
   which arguments a callee only reads.
   [Perceus](compiler/uop/pipeline/UOp/Pass/Perceus.idr) places the remaining
   retains and releases.
   [Reuse expansion](compiler/uop/pipeline/UOp/Pass/ExpandReuse.idr) rebuilds a value
   in the storage of one that just died, and checks that every field's one
   credit is claimed once. Eligible calls under a constructor become loops that
   [fill the result directly](compiler/uop/pipeline/UOp/Pass/Destination.idr).
6. **Stack.** Tail calls keep the native stack flat. Eligible recursion runs on the
   native stack within a [fixed budget](compiler/uop/pipeline/UOp/Pass/FrameCycles.idr)
   and then on a [separate frame stack](compiler/uop/src/UOp/Pass/FrameCycles/Transform.idr),
   whose [records](compiler/uop/pipeline/UOp/Pass/FrameCredits.idr) tie each saved
   field to the continuation that reads it. The
   [driver](compiler/uop/emit/UOp/Emit/Driver.idr) computes the native depth from
   measured frame sizes and the call graph.

## What an edit has to recheck

[Constructor dispatch](compiler/uop/pipeline/UOp/Pass/Transition.idr) can remove an
unreachable arm. An expression such as `10 / tag` in the default arm may depend
on the switch sending zero elsewhere, so the arm cannot simply be spliced in,
even if every caller supplies tag one.

A pass that edits a graph returns [evidence of the edit](compiler/uop/kernel/UOp/Arena.idr)
in source order. Unchanged functions keep the facts already checked, and the
erased `residual` proof shows that checking only the changed ones finds the same
first error as a full scan. A changed signature, phase or import set needs a new
admission.

## Workers and foreign calls

A function's name grants no worker. The compiler emits no worker launches of its
own today: ordered maps and logical shards run their Idris bodies. The
[runtime's ordered map](runtime/rust/shard/ordered.rs) is reached only through an
explicit open whose width the runtime checks, and the owner builds the result
before the workers fill it. [Its tests](tests/ordered-admission/) call it directly.

[Rust bindings](packages/rust2idris) describe the exact scalar ABI, and the
caller and the declaration use the same measured contract. When a cancellation
races a completion, poll, wait and cancel all report the same winner.

## Arrays and devices

A [product array](compiler/uop/pipeline/UOp/Pass/SoAUnbox/Plan.idr) becomes one column
per field when every access resolves to those columns. The first allocation must
still reject an oversized shape before the initializer runs. An empty tensor may
need no work, but eleven rows of width zero still produce eleven reduction seeds.
[Device preparation](libs/idris-array-device/Array/Device.idr) publishes an
ordered binding layout, and the
[resident client](workloads/resident_projection/consume.mm) keeps the storage
alive until completion.

## What is proved, and what is assumed

A successful bootstrap shows that the build reproduces itself. It cannot show
that every accepted program is compiled correctly.

| Source | Proved | Assumed or checked per program |
| --- | --- | --- |
| [Opcodes](compiler/uop/pipeline/UOp/Proofs.idr), [wire format](compiler/uop/pipeline/UOp/WireProofs.idr) | The opcode list is complete and distinct. Decoding an encoded graph gives the graph back. | The laws of the primitive codecs (`WirePrimLaws`). A decoded graph still needs admission. |
| [Lowering](compiler/uop/checks/UOp/LowerProofs.idr) | Arity, result, phase and renaming facts. | Operand types and visibility are checked on each graph. |
| [Switch](compiler/uop/kernel/UOp/Switch.idr) | Every arrival is grouped once and none is invented. | The backend encodes keys at the width admission checked. |
| [Perceus](compiler/uop/pipeline/UOp/Pass/Perceus.idr), [reuse](compiler/uop/pipeline/UOp/Pass/ExpandReuse.idr) | Path separation, projection grants and credit arithmetic. | The layout and control history match the execution. |
| [Concurrency](libs/idris-concurrency/Concurrent/Proof.idr) | Interval coverage, ticket retirement and the first rejection in any return order. | The Rust handoff and memory ordering. |
| [LLVM exits](compiler/uop/emit/UOp/Emit/LLVM/PieceLayout.idr) | The driver's view of an exit keeps the transfer decision. | Calling conventions, frame measurements, the linker and the runtime's stack accounting. |
