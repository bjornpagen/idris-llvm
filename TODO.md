# TODO: no stringly typing, deep refactors

Bjorn, 2026-12-14: the same push as Grizzle Next. "Where are my indexed types and erased proofs? Why do you think we're
using Idris?"; "we need to push Neon to deeply remove the stringly type bullshit"; "we must have erasure, erased values,
indexed values, dependent types, dependent contracts. We must fan out and make that happen."

idris-llvm is the standard Grizzle Next is being held to (121 named techniques, distilled by a deep Neon review on
2026-12-14). Everything below applies here as hard as it applies there, subject to Brooks's Limit (keep representations
that remove real branches and invariants; never build runtime-checked proof towers).

## The rules

- **No stringly typing.** No `String` as a name, a callee, a symbol, a key, an id, an error or a location in the
  compiler's core. A reference is a typed index or a membership proof into the table that declares it; a message is a
  closed sum with typed payloads. Hold the count of `String`-typed positions down with a test whose bound only goes down
  (`UOp.BoundsCheck`, enforced in `./dev uop-check`).
- **No raw `Nat` ids.** Every id namespace is its own indexed type (a nominal id, a bounded `Fin` into its table, or an
  `Elem` proof), never a transparent `Nat` alias, never a `symId : Nat` stamped by hand, never a sentinel `0`.
- **Erase what costs nothing.** Proof arguments, type-level implicits and witnesses carry quantity 0 unless the program
  needs them at run time. A proof that is only an example is not a proof: state the universal law.
- **Unforgeable witnesses.** A witness, capability or verified wrapper (`VerifiedFn`, `LinkedProof`, `VerifiedModule`,
  `SourceGraph`, `Callees`, `RustRegistry`, `RustLeaf`, `ExtSym`, `HwTarget`, `BuildState`, `BitsWord`) is constructible
  only by the function that proves its property: private constructor, smart constructor returning the proof.
- **No wildcard holes.** No `_` catch-all in a match over a closed sum the compiler should check exhaustively; no
  `Bool` mirror of a GADT that can drift from it; no fail-open fallback (`Nothing => Right ()`, a lookup miss that
  returns a default, fuel exhaustion reported as success).
- **Hard cutovers, deep refactors.** One representation per concept; delete the old form in the same change; no aliases.

## Current `UOp.BoundsCheck` scoreboard (16 UOp core modules, enforced in `./dev uop-check`)

| Metric | Baseline (`39143893`) | Live (`0eb2cbef`) | Status |
| --- | ---: | ---: | --- |
| `String` tokens | 186 | 93 | −50% |
| `Nat` tokens | 442 | 394 | −48 |
| `StringlyErrMap` (`Either String` / `Maybe String` / `SortedMap String`) | 71 | **0** | Closed across all 16 core modules |
| `NatAliases` (`UOpId = Nat` / `RegionId = Nat` / `Addr = Nat`) | 3 | 2 | `Addr = Nat` deleted; `UOpId` / `RegionId` remain |

## Completed in Waves 1–3A (`7869ec4b`, `0eb2cbef`)

- **UOp kernel (`Op.idr`, `Effects.idr`, `Props.idr`):** single exhaustive 38-row `opSpec` linked to `UOp.Effects` with
  `MemEffectClass` and `PhaseWindow` (`0 valid : PhaseLe minPh maxPh`); deleted 51 closed-sum `_` wildcards; added
  `GuardTyping` / `DropTyping` GADTs and closed `AluWireErr`; pinned signedness on integer compares (`ABTSLt`/`ABTSLe`/
  `ABTULt`/`ABTULe`); erased `CTBitcast`/`IsArithFloat`/`IsPrimScalar` to qty 0; proved all 14 `*FromCodeCanon` laws;
  boundary-checked `decodeEffects` rejecting `>= 32` + 18 qty-0 semilattice/`Bits8` homomorphism laws; exhaustive
  `Props.localEffects` over all 38 instructions and 10 `AllocKind`s.
- **Symbols & Rust interop (`ExtSym.idr`, `Rust.idr`):** sealed `ExtSym`, `RustLeaf` (`mkRustLeaf`), and `RustRegistry`
  (typed `RustKey`, zero `SortedMap String`); `BuiltinParams` (`FixedParams`/`VariadicParam`); closed `ExtSymError` and
  `RustDecodeError`; `CheckedExtCall`; `Bits8` `symCode` bijection + `0 symFromCodeCanon`.
- **Typed regions, arena & lowering (`Typed.idr`, `Module.idr`, `Arena.idr`, `Rewrite.idr`, `LowerProofs.idr`, `ExpandReuse.idr`):**
  replaced raw-`Nat` `GuardCtx` with typed relational `FactCtx ctx`; closed `EConst` (`constValid`), `EWhere`, `SFrameOp`,
  `SDup`, `SIsUnique`, `SShuffle`, `SReset`, `SReuse` (`ReuseInits`), linear `FHoleFilled`, runtime `FnVar` callees,
  `SMemoForce Loc`, `TypedModule`; fixed `InstHole (HoleField fidx)` soundness and eliminated fail-open `RegionScope.returns`;
  O(N) forward lexical `GuardFacts` and `SortedMap` `ScopedTable`; sealed `BuildState`, `StridedView`, `Callees`
  (`CalleeKey` + `insertCallee : FnSig -> Callees -> Callees`), `LinkedProof`/`VerifiedModule`/`SourceGraph`; unified
  `CallTarget` (`directCall`); closed all `Arena` stringly errors; exhaustive `ExpandReuse.charge` over all 38
  instructions; typed `KnownConst` decoupled from `UOp.Eval`; qty-0 erased `LowerProofs` + fixed 21.6 GiB compile-time
  memory blowup (41× drop to 528 MiB / 25s).
- **Hardware targets (`TargetProofs.idr`, `Proof/*.idr`):** sealed `HwTarget` (zero `String` fields, zero sentinel `0`s,
  `0 geomOk`); `TargetSpec` + 5-backend `BackendKind`; deleted drifted `Proof/Targets` profiles and `Driver.CpuArch`;
  `GpuAllocKind`/`GpuScalarTy`/`GpuParamTy` GADTs; `Fin`-indexed `TileSplit` (inverse + tail guards) and DMP
  `Pass/Layout.slotsPtrFirstOrdered`; `ReduceSemigroup`/`ReduceMonoid`/`CommReduceMonoid`; qty-0 erased target proofs.
- **Wire & ASCII codecs (`Wire.idr`, `Codec.idr`, `WireProofs.idr`, `Request.idr`, `Contract.idr`, `Emit/Wasm.idr`):**
  wire v17 (`UIR\x11`); closed all `Either String` sites (`WireError`/`WireVerifyError`/`RequestError`/`ContractError`/
  `WasmError`); `symCode` builtin wire encoding; canonical `CBits` decode; qty-0 erased `WireProofs` + universal converse
  canonicality across all 38 ops; fixed `Codec.idr` escaping, structural `SizeAccessible` DFS, orphan preservation, and
  `printModuleAscii`.
- **Evaluator, arithmetic & proofs (`Bits.idr`, `Eval.idr`, `Proofs.idr`):** sealed `BitsWord`/`NonZeroWord`, `O(1)`
  `bitClz` verified by `Refl`, qty-0 `IntModLaws`; deleted `Addr = Nat` into nominal address types; made `rc = 0`
  unrepresentable (`extra : Nat`); closed `MachineFault`/`MismatchKind`; eliminated eval/RC wildcards; real
  `FaultMemoryLeak` check; `BitsWord` normalization; dual-host IEEE-754 F64 & `AluFma`/`AluLut4`; universal `isSendTy`/
  `coveredPromise` laws with qty-0 erasure.

## Remaining open gaps (verified against live `main`)

### 1. Nominal IDs & indexed namespaces (`NatAliases: 2 -> 0`)
- Replace transparent `UOpId = Nat` and `RegionId = Nat` in `UOp/Arena.idr` with nominal single-field types across all
  ~111 caller modules (`compiler/uop/`, `compiler/front/`, `libs/idris-array-device/`, `workloads/`), eliminating
  `UOpId`/`RegionId`/`Nat` cross-namespace confusion and driving `BoundsCheck` `NatAliases` to `0`.
- Index sum/ctor/closure/field references (`sid`, `cid`, `fidx`, `HoleField`) against `TypeEnv`/`ClosEnv` where the
  index eliminates runtime lookup/bounds branches without violating Brooks's Limit.

### 2. Typed function symbols in `UOp.Arena` & passes
- Replace remaining `String` function names in `InstCall`, `InstTailCall`, `FnGraph.fnName`, `UIRModule.entryName`, and
  `CalleeKey` with indexed function IDs into the module function table (or a validated symbol table boundary).
- Close remaining `Either String` / `Maybe String` error paths outside the 16 core modules (`UOp/Pass/*`, `UOp/Emit/*`,
  `compiler/front/`).

### 3. Semantic soundness & simulation proofs
- Prove region-level semantic preservation for `UOp.Rewrite` (`dcePurePrefix`, `pickAndOptArm`, `optimizeTypedFn`)
  including fault-preservation under eager evaluation.
- Prove semantic simulation and graph-reference integrity for `lowerToArena` (`TypedFn` → `FnGraph`).
- Bridge `Eval.idr` step-level memory safety to a whole-program leak/aliasing preservation theorem.

### 4. Evaluator & wire-primitive precision
- Refine `Eval.Val` toward an indexed representation (`Val : Ty -> Type`) to remove remaining runtime value-tag checks
  in the typed oracle, and complete dual-oracle coverage in `evalRegionTypedS`.
- Replace 1024-step fuel truncation in `Wire.encodeNat`/`encodeInteger` with structural `SizeAccessible` recursion so
  `WirePrimLaws` holds unconditionally for arbitrary `Nat`/`Integer`.

### 5. Scoped static data & capability discipline in `UOp.Typed`
- Tighten aliasing/linearity discipline for capability/handle operations and scope static `.rodata` definitions in
  `UOp.Typed` rather than treating them as unscoped constants.

## How to work these

- Keep `UOp.BoundsCheck` ceilings strictly monotonic (only move numbers downward).
- Verify every cutover under both hosts (`./dev uop-check`, `./dev build`, `./dev check-archive`, `./dev test`,
  `./dev wasm-test`, `./dev devices`, and byte-identical `./dev self`).
