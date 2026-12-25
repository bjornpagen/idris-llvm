<!-- SPDX-License-Identifier: 0BSD -->
<!-- Copyright (c) 2026 Bjorn Pagen -->
# TODO: no stringly typing

The compiler's core still names some things by `String` and numbers others by
bare `Nat`. A name, callee, key or id should be an index or a membership proof
into the table that declares it, and an error should be a closed sum with typed
payloads. Every proof or witness the program does not read has quantity 0.
Only the function that proves a witness or capability can build it. There is no
`_` arm over a closed sum, and no fallback that turns a failed lookup into success.

`UOp.BoundsCheck` holds the line. It counts the `String` and `Nat` tokens, the
`Either String`, `Maybe String` and `SortedMap String` types and the `Nat`
aliases in 16 core modules, and `./dev uop-check` fails when a count passes its
ceiling. Lower the ceiling with every change that lowers the count, and never
raise one.

## Open

1. **Nominal ids.** `UOpId` and `RegionId` in `UOp/Arena.idr` are transparent
   aliases of `Nat`, so an instruction, a region and a plain number can be
   confused. Make each its own type. These are the last two aliases the bounds
   check allows.
2. **Function references.** `InstCall`, `InstTailCall`, `FnGraph.fnName` and
   `UIRModule.entryName` hold `String`. Replace them with an index into the
   module's function table.
3. **Typed errors outside the core.** `Either String` and `Maybe String` remain
   in `UOp/Pass`, `UOp/Emit` and `compiler/front`.
4. **Meaning, not only shape.** Still unproved: that the graph `Front.Builder`
   finishes does what was asked of it, that the rules `UOp.Pass.Rewrite` applies
   preserve what a program does, faults included, and that the evaluator's memory
   checks at each step add up to no leak over a whole program.
5. **Evaluator values.** `Eval.Val` is untyped, so the evaluator checks value
   tags at run time. Index it by `Ty`.
6. **Wire laws.** The wire theorems assume `WirePrimLaws`. Prove the number,
   integer, 64-bit and character laws of the leaf codecs.
