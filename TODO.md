# TODO: no stringly typing, deep refactors

Bjorn, 2026-12-14: the same push as Grizzle Next. "Where are my indexed types and erased proofs? Why do you think we're
using Idris?"; "we need to push Neon to deeply remove the stringly type bullshit"; "we must have erasure, erased values,
indexed values, dependent types, dependent contracts. We must fan out and make that happen."

idris-llvm is the standard Grizzle Next is being held to (121 named techniques, distilled by a deep Neon review on
2026-12-14). It is not done either. Everything below applies here as hard as it applies there.

## The rules

- **No stringly typing.** No `String` as a name, a callee, a symbol, a key, an id, an error or a location in the
  compiler's core. A reference is a typed index or a membership proof into the table that declares it; a message is a
  closed sum with typed payloads. Hold the count of `String`-typed positions down with a test whose bound only goes down.
- **No raw `Nat` ids.** Every id namespace is its own indexed type (a bounded `Fin` into its table, or an `Elem` proof),
  never a transparent `Nat` alias, never a `symId : Nat` stamped by hand, never a sentinel `0`.
- **Erase what costs nothing.** Proof arguments, type-level implicits and witnesses carry quantity 0 unless the program
  needs them at run time. A proof that is only an example is not a proof: state the universal law.
- **Unforgeable witnesses.** A witness, capability or verified wrapper (`MkWitness`, `VerifiedFn`, `PremiseTrust`,
  `CallSiteFacts`, `HwTarget`, `UIRModule`) is constructible only by the function that proves its property: private
  constructor, smart constructor returning the proof.
- **No wildcard holes.** No `_` catch-all in a match over a closed sum the compiler should check exhaustively; no
  `Bool` mirror of a GADT that can drift from it; no fail-open fallback (`Nothing => Right ()`, a lookup miss that
  returns a default, fuel exhaustion reported as success).
- **Hard cutovers, deep refactors.** One representation per concept; delete the old form in the same change; no aliases.

## The known gaps (from the 2026-12-14 Neon review; verify each against the source before fixing)

### UOp kernel (`Op.idr`, `Effects.idr`)
- `Bool` mirrors (`aluTypesOk`, `castTypesOk`) drift from the typing GADTs; `AluFma` and `GuardTyping` GADTs missing.
- Unproved purity/role claims, `_` exhaustiveness holes, inconsistent effect flags on call/region ops.
- Duplicated unproved codecs; silent bit truncation in `effectsFromBits`.
- Vacuous `PhPostTRMC` phase, boolean-blind phase check, unproved interval validity.
- Incomplete semilattice/homomorphism proofs; no `Op -> Effects` connection.
- Raw `Nat` field index in `HoleKind`; un-erased `CanBitcast` payload; signedness-agnostic ALU comparisons.

### Scoped regions and modules (`Typed.idr`, `ExtSym.idr`, `Module.idr`)
- Forgeable `Witness`, incomplete guard enforcement, HOAS `SGuard`; capability/type forging via unconstrained result types.
- Open, forgeable `ExtSym` record; manual `symId : Nat`; magic `TClosure 0`; partial lookups.
- Raw `Nat` schema ids, unchecked `CAtom`, unrefined `EFieldVal`, unchecked `SReuse`/`holeMaskOf`.
- No linearity or aliasing discipline for capabilities and handles.
- Untyped, unscoped static `.rodata`; unclosed module table; redundant `String` callee names.
- Forgeable `PremiseTrust`, under-constrained sub-ops, incomplete phase gating.

### Lowering proofs and the arena
- Unproved region-level rewriter (`dcePurePrefix`, `pickAndOptArm`, `optimizeTypedFn`); unchecked fault-dropping hazard.
- No semantic simulation or graph-reference integrity proof for `lowerToArena`.
- Raw `Nat` ids and redundant `String` metadata across lowering; `KnownConst` as `Maybe ConstVal` forcing `decEqTy` fallbacks.
- `VerifiedFn` forgeable; isolation soundness bug (hash-consing across isolated regions; non-transitive isolation check).
- `verifyPerceus`: fail-open fuel and lookups, skipped regions, unchecked use-after-consume, unhandled ops.
- `String`-keyed call signature lookups; `Nothing => Right ()` verification bypasses; `ErrTypeMismatch UOpId String`.
- Transparent `Nat` id aliases; unindexed `Op`/`ArgPayload` pairing; untyped `flags : Bits16`; O(N^2) verification.

### Hardware targets
- Extrinsic theorems disconnected from the IR ops, machine types and lowering passes; comment-only restrictions.
- Zero explicit quantity-0 / `auto` erasure annotations.
- Forgeable `HwTarget` with raw `String` fields and sentinel `0`s; unscoped `Nat` field indices.
- Unrefined `divModTile` result, unstated inverse round trip, missing non-multiple extent tail guard; associativity-only `ReduceMonoid`.

### Wire codec
- `WirePrimLaws` is formally false: `encodeNat`/`encodeInteger` silently truncate at 1024 fuel steps.
- The "lossless ASCII codec" claim in `Codec.idr` is unproved and false (with concrete printing bugs).
- No wire-to-verifier boundary; forgeable `UIRModule`; uncorrelated `(Op, ArgPayload)` encoding.
- Raw `Nat` ids across every reference namespace; `String`s in error types, entry points, call targets, source locations.
- Quadratic `decodeTy`; unproved canonicality (`enc (dec bs) = bs`); unchecked Idris/C++ tag parity; unmarked erasure quantities.

### Proofs and analyses (`Proofs.idr`, `Props.idr`)
- `String`-keyed interprocedural call graph with an unsound bottom fallback.
- Knaster-Tarski fixpoint "soundness" shown on examples only, never proved universally.
- Raw `Nat` ids and step-only `Either Fault` proofs leave whole-program memory safety unproved.
- Operand-multiplicity bug in `useCount`; forgeable `IntInterval`, `CallSiteFacts`; unbridged verifier mirror.
- Missing quantity-0 annotations on type-level implicits in proof signatures.

### Evaluator (`Eval.idr`, `Bits.idr`)
- Untyped `Val` and forgeable `VBits` / `Nat` ids reintroduce runtime type checks in the typed oracle.
- The direct typed evaluator `evalRegionTypedS` has a wildcard catch-all that breaks dual-oracle coverage.
- `String`-keyed `evalExt` and `lookupFnGraph`; impure `OpExtCall` leaking into pure evaluation.
- `FaultMissingEntity String` / `FaultTypeError String`; crashes and exits swallowed in loop combinators.
- Over-broad wildcards in `dropValBounded`, representable `rc = 0`, unchecked leaks, `expandConFields` truncation bug.
- Incomplete `AluOp`/`CastOp` semantics, unchecked operand widths, `MemoForce` arena-vs-typed divergence.
- Unproved termination bounds and codec/arithmetic laws.

## How to work these

- Fan out: one lane per area above, each a deep refactor that deletes the stringly or forgeable form in the same change.
- Design each type change with Neon first (one small subject per call, streamed, xhigh); verify every finding against the
  source before acting.
- Add the `String`-position and `Nat`-id bound tests first, so every refactor shows its count going down.
