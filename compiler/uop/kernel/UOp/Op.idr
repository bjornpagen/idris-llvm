-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The closed opcode algebra, reduction contracts and certified instruction table.
module UOp.Op

import Data.List
import Data.Maybe
import public UOp.Control
import UOp.Effects
import UOp.Types
import public UOp.Op.Scalar
import public UOp.Op.Alu
import public UOp.Op.Cast
import public UOp.Op.Execution
import public UOp.Op.Memory
import public UOp.Op.Properties

%default total

-- Closed 38-op opcode set (hard cap <= 45)

public export
data Op = OpConst | OpAlu | OpCast | OpWhere
        | OpJump | OpSwitch | OpReturn | OpCall | OpTailCall
        | OpGuard | OpCrash
        | OpCon | OpField | OpTag | OpLambda | OpApply | OpMemoDelay | OpMemoForce
        | OpArrayBuild | OpArrayIndex | OpArrayView | OpRange | OpReduce | OpSync
        | OpAlloc | OpLoad | OpStore | OpExchange | OpArrayUpdate | OpShuffle
        | OpDup | OpDrop | OpIsUnique | OpReset | OpReuse | OpHole | OpFrameOp
        | OpExtCall

public export
data AcOp = AcAdd | AcMul | AcMin | AcMax | AcAnd | AcOr | AcXor

||| Each step consumes two values of the accumulator type and yields that
||| same type. This does not license reassociation of floating-point steps.
public export
data ReduceTyping : AcOp -> Ty -> Type where
  ReduceInt  : ReduceTyping ac (TInt w s)
  ReduceFAdd : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcAdd t
  ReduceFMul : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcMul t
  ReduceFMin : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcMin t
  ReduceFMax : {auto 0 flt : IsArithFloat t} -> ReduceTyping AcMax t
  ReduceAnd  : ReduceTyping AcAnd TBool
  ReduceOr   : ReduceTyping AcOr TBool
  ReduceXor  : ReduceTyping AcXor TBool

public export
decideReduceFloat : {t : Ty} -> (0 flt : IsArithFloat t) -> (ac : AcOp) -> Maybe (ReduceTyping ac t)
decideReduceFloat flt AcAdd = Just (ReduceFAdd {flt})
decideReduceFloat flt AcMul = Just (ReduceFMul {flt})
decideReduceFloat flt AcMin = Just (ReduceFMin {flt})
decideReduceFloat flt AcMax = Just (ReduceFMax {flt})
decideReduceFloat _   _     = Nothing

public export
decideReduceBool : (ac : AcOp) -> Maybe (ReduceTyping ac TBool)
decideReduceBool AcAnd = Just ReduceAnd
decideReduceBool AcOr  = Just ReduceOr
decideReduceBool AcXor = Just ReduceXor
decideReduceBool _     = Nothing

public export
decideReduceTyping : (ac : AcOp) -> (t : Ty) -> Maybe (ReduceTyping ac t)
decideReduceTyping _  (TInt _ _) = Just ReduceInt
decideReduceTyping ac TBool      = decideReduceBool ac
decideReduceTyping ac TF16       = decideReduceFloat AFF16  ac
decideReduceTyping ac TBF16      = decideReduceFloat AFBF16 ac
decideReduceTyping ac TF32       = decideReduceFloat AFF32  ac
decideReduceTyping ac TF64       = decideReduceFloat AFF64  ac
decideReduceTyping _  _          = Nothing

||| Each relaxation is independent. MMA needs both contraction and reassociation.
public export
record FpContract where
  constructor MkFpContract
  allowFma         : Bool
  allowReassoc     : Bool
  allowScaleFactor : Bool
  allowApproxMath  : Bool
  allowAccWiden    : Bool

public export
Eq FpContract where
  a == b = a.allowFma == b.allowFma
        && a.allowReassoc == b.allowReassoc
        && a.allowScaleFactor == b.allowScaleFactor
        && a.allowApproxMath == b.allowApproxMath
        && a.allowAccWiden == b.allowAccWiden

public export
fpContractStrict : FpContract
fpContractStrict = MkFpContract False False False False False

public export
fpContractAllowsMma : FpContract -> Bool
fpContractAllowsMma c = c.allowFma && c.allowReassoc

public export
fpContractName : FpContract -> String
fpContractName (MkFpContract False False False False False) = "strict_order"
fpContractName (MkFpContract True  False False False False) = "contract_only"
fpContractName (MkFpContract False True  False False False) = "reassoc_only"
fpContractName (MkFpContract False True  False True  False) = "reassoc+approx"
fpContractName (MkFpContract True  True  scale approx widen) =
  "relaxed_mma"
    ++ (if scale  then "+scale"     else "")
    ++ (if approx then "+approx"    else "")
    ++ (if widen  then "+acc_widen" else "")
fpContractName (MkFpContract fma reassoc scale approx widen) =
  let tags = (if fma     then ["fma"]       else [])
          ++ (if reassoc then ["reassoc"]   else [])
          ++ (if scale   then ["scale"]     else [])
          ++ (if approx  then ["approx"]    else [])
          ++ (if widen   then ["acc_widen"] else [])
  in concat (intersperse "+" tags)

public export
Show FpContract where
  show = fpContractName

||| The operation and its accumulator travel as one. Only import from
||| untyped data needs to decide the relation at run time.
public export
record ScalarStep where
  constructor MkScalarStep
  operation : AcOp
  stateTy : Ty
  0 validStep : ReduceTyping operation stateTy

public export
scalarStep : AcOp -> Ty -> Maybe ScalarStep
scalarStep ac t = do
  ok <- decideReduceTyping ac t
  Just (MkScalarStep ac t ok)

||| A padding value is distinct from the caller's seed. In particular,
||| positive zero is not an additive identity for negative floating zero.
public export
data FoldIdentity = AddZero | MulOne | AllBits | NoBits | DomainMin | DomainMax | NegativeZero

||| Reordering live values and injecting an empty lane are independent.
||| Floating min/max with number-preferred NaNs have no infinity padding.
export
data FoldPermission = Ordered FpContract
                    | NonEmptyTree FpContract
                    | PaddedTree FpContract FoldIdentity

export
foldArithmetic : FoldPermission -> FpContract
foldArithmetic (Ordered c)      = c
foldArithmetic (NonEmptyTree c) = c
foldArithmetic (PaddedTree c _) = c

export
mayReassociate : FoldPermission -> Bool
mayReassociate (Ordered _)      = False
mayReassociate (NonEmptyTree _) = True
mayReassociate (PaddedTree _ _) = True

export
mergeIdentity : FoldPermission -> Maybe FoldIdentity
mergeIdentity (Ordered _)      = Nothing
mergeIdentity (NonEmptyTree _) = Nothing
mergeIdentity (PaddedTree _ i) = Just i

integerIdentity : AcOp -> FoldIdentity
integerIdentity AcAdd = AddZero
integerIdentity AcMul = MulOne
integerIdentity AcMin = DomainMax
integerIdentity AcMax = DomainMin
integerIdentity AcAnd = AllBits
integerIdentity AcOr  = NoBits
integerIdentity AcXor = NoBits

floatFoldPermission : AcOp -> FpContract -> FoldPermission
floatFoldPermission ac c =
  if c.allowReassoc then case ac of
    AcAdd => PaddedTree c NegativeZero
    AcMul => PaddedTree c MulOne
    _     => NonEmptyTree c
  else Ordered c

export
foldPermission : ScalarStep -> FpContract -> FoldPermission
foldPermission (MkScalarStep ac (TInt _ _) _) c = PaddedTree c (integerIdentity ac)
foldPermission (MkScalarStep ac TBool      _) c = PaddedTree c (integerIdentity ac)
foldPermission (MkScalarStep ac t          _) c = if isArithFloatTy t then floatFoldPermission ac c else Ordered c

public export
acOpInfo : (op : AcOp) -> WireSymbol op
acOpInfo AcAdd = TagByte 0 "add"
acOpInfo AcMul = TagByte 1 "mul"
acOpInfo AcMin = TagByte 2 "min"
acOpInfo AcMax = TagByte 3 "max"
acOpInfo AcAnd = TagByte 4 "and"
acOpInfo AcOr  = TagByte 5 "or"
acOpInfo AcXor = TagByte 6 "xor"

public export
acOpCode : AcOp -> Bits8
acOpCode a = (acOpInfo a).wireByte

public export
allAcOps : List AcOp
allAcOps = [AcAdd, AcMul, AcMin, AcMax, AcAnd, AcOr, AcXor]

public export
acOpFromCode : Bits8 -> Maybe AcOp
acOpFromCode = decodeCodeTable acOpCode allAcOps

public export
Eq AcOp where
  a == b = acOpCode a == acOpCode b

public export
acOpName : AcOp -> String
acOpName a = (acOpInfo a).mnemonic

||| Single authoritative specification record per opcode.
||| `roleConsistent` makes a side-effectful or memory-touching `RolePure` op unrepresentable.
||| `effConsistent` makes a non-eliminable effect with `memMayHaveEffect = False` unrepresentable.
||| `defaultProps` + `defaultValid` eliminate the duplicate 38-arm `UOp.Props` table.
public export
record OpSpec where
  constructor MkOpSpec
  role             : OpRole
  mem              : MemEffectClass
  window           : PhaseWindow
  intrinsicEff     : Effects
  name             : String
  defaultProps     : InstrProps
  fixedArity       : Maybe Nat
  0 roleConsistent : role = RolePure -> (mem = MemPure, intrinsicEff = UOp.Effects.pureEff)
  0 effConsistent  : canEliminate intrinsicEff = False -> memMayHaveEffect mem = True
  0 defaultValid   : DefaultPropsOk defaultProps

0 effImpOk : (e : Effects) -> (mc : MemEffectClass) ->
             boolImplies (not (canEliminate e)) (memMayHaveEffect mc) = True ->
             canEliminate e = False -> memMayHaveEffect mc = True
effImpOk e mc p h with (canEliminate e)
  _ | False = p
  _ | True  = absurd h

public export
pureOpSpec : PhaseWindow -> String -> Maybe Nat -> OpSpec
pureOpSpec w nm ar =
  MkOpSpec RolePure MemPure w pureEff nm pureRow ar (\_ => (Refl, Refl)) (\case Refl impossible) (certPure pureRow).valid

public export
stmtOpSpec : (m : MemEffectClass) -> PhaseWindow -> (eff : Effects) -> String ->
             CertifiedProps -> Maybe Nat ->
             {auto 0 ok : boolImplies (not (canEliminate eff)) (memMayHaveEffect m) = True} -> OpSpec
stmtOpSpec m w eff nm (CertProps props valid) ar =
  MkOpSpec RoleStmt m w eff nm props ar (\case Refl impossible) (effImpOk eff m ok) valid

public export
termOpSpec : (m : MemEffectClass) -> PhaseWindow -> (eff : Effects) -> String ->
             CertifiedProps -> Maybe Nat ->
             {auto 0 ok : boolImplies (not (canEliminate eff)) (memMayHaveEffect m) = True} -> OpSpec
termOpSpec m w eff nm (CertProps props valid) ar =
  MkOpSpec RoleTerm m w eff nm props ar (\case Refl impossible) (effImpOk eff m ok) valid

||| Exhaustive 38-row opcode specification table (zero wildcards).
||| Unknown callees and Rust imports provide no evidence of purity.
public export
opSpec : Op -> OpSpec
-- Group 1: Values & Pure Scalar (4)
opSpec OpConst       = pureOpSpec winAll "const" (Just 0)
opSpec OpAlu         = pureOpSpec winAll "alu"   Nothing
opSpec OpCast        = pureOpSpec winAll "cast"  (Just 1)
opSpec OpWhere       = pureOpSpec winAll "where" (Just 3)
-- Group 2: Structured Regions, Control & Guards (7)
opSpec OpJump        = termOpSpec MemEffectOnly   winAll        pureEff    "jump"        (certPure pureRow) Nothing
opSpec OpSwitch      = termOpSpec MemEffectOnly   winAll        pureEff    "switch"      (certPure pureRow) (Just 1)
opSpec OpReturn      = termOpSpec MemEffectOnly   winAll        pureEff    "return"      (certPure pureRow) Nothing
opSpec OpCall        = stmtOpSpec MemFull         winAll        allEffects "call"        (certKeep callRow) Nothing
opSpec OpTailCall    = termOpSpec MemFull         winAll        allEffects "tail_call"   (certKeep callRow) Nothing
opSpec OpGuard       = stmtOpSpec MemEffectOnly   winAll        effCrash   "guard"       (certKeep crashRow) Nothing
opSpec OpCrash       = termOpSpec MemEffectOnly   winAll        effCrash   "crash"       (certKeep crashRow) Nothing
-- Group 3: ADTs, Closures & Suspensions (7)
opSpec OpCon         = stmtOpSpec MemAlloc        winAll        pureEff    "con"         (certPure (MkInstrProps pureEff IMemAlloc IOwnNone False False llvmWrite)) Nothing
opSpec OpField       = stmtOpSpec MemPure         winAll        pureEff    "field"       (certPure pureRow) (Just 1)
opSpec OpTag         = stmtOpSpec MemPure         winAll        pureEff    "tag"         (certPure pureRow) (Just 1)
opSpec OpLambda      = stmtOpSpec MemAlloc        winPreDefunc  pureEff    "lambda"      (certPure (MkInstrProps pureEff IMemAlloc IOwnNone False False llvmPure)) Nothing
opSpec OpApply       = stmtOpSpec MemFull         winPreDefunc  allEffects "apply"       (certKeep callRow) Nothing
opSpec OpMemoDelay   = stmtOpSpec MemAlloc        winPreMemory  pureEff    "memo_delay"  (certPure (MkInstrProps pureEff IMemAlloc IOwnSuspension False False llvmWrite)) Nothing
opSpec OpMemoForce   = stmtOpSpec MemFull         winPreMemory  allEffects "memo_force"  (certKeep (MkInstrProps allEffects IMemFull IOwnSuspension True True llvmUnknown)) (Just 1)
-- Group 4: Pull-Arrays, Rangeify Kernels, Linear Mutable Memory & Hardware Primitives (12)
opSpec OpArrayBuild  = stmtOpSpec MemAllocBarrier winAll        effCrash   "array_build"  (certKeep (MkInstrProps effCrash IMemBarrier IOwnNone True True llvmWrite)) Nothing
opSpec OpArrayIndex  = stmtOpSpec MemEffectOnly   winAll        effCrash   "array_index"  (certKeep (MkInstrProps effCrash IMemPure IOwnNone False True llvmPure)) Nothing
opSpec OpArrayView   = stmtOpSpec MemPure         winAll        pureEff    "array_view"   (certPure pureRow) Nothing
opSpec OpRange       = stmtOpSpec MemBarrier      winAll        pureEff    "range"        (certKeep (barrierRow True llvmPure)) (Just 1)
opSpec OpReduce      = stmtOpSpec MemBarrier      winAll        pureEff    "reduce"       (certKeep (barrierRow True llvmPure)) (Just 2)
opSpec OpSync        = stmtOpSpec MemBarrier      winAll        pureEff    "sync"         (certKeep (barrierRow True llvmSync)) (Just 0)
opSpec OpAlloc       = stmtOpSpec MemAlloc        winAll        effCrash   "alloc"        (certKeep (allocProps AllocBuilder)) Nothing
opSpec OpLoad        = stmtOpSpec MemReadMut      winAll        pureEff    "load"         (certKeep (MkInstrProps pureEff IMemRead IOwnNone False True llvmPure)) Nothing
opSpec OpStore       = stmtOpSpec MemWrite        winAll        pureEff    "store"        (certKeep (writeRow IOwnRetainSlot True)) Nothing
opSpec OpExchange    = stmtOpSpec MemReadWrite    winAll        pureEff    "exchange"     (certKeep (MkInstrProps pureEff IMemWrite IOwnNone True True llvmSync)) Nothing
opSpec OpArrayUpdate = stmtOpSpec MemReadWrite    winAll        pureEff    "array_update" (certKeep (writeRow IOwnNone True)) (Just 2)
opSpec OpShuffle     = stmtOpSpec MemEffectOnly   winAll        pureEff    "shuffle"      (certKeep (barrierRow False llvmPure)) (Just 2)
-- Group 5: Perceus RC, FBIP Reuse, TRMC Holes & LIFO Frames (7)
opSpec OpDup         = stmtOpSpec MemRcOnly       winPostMemory pureEff    "dup"          (certKeep (writeRow IOwnBorrowRC False)) (Just 1)
-- Release changes ownership even when no value is returned.
opSpec OpDrop        = stmtOpSpec MemWrite        winPostMemory allEffects "drop"         (certKeep (MkInstrProps allEffects IMemWrite IOwnBorrowRC True True llvmWrite)) (Just 1)
opSpec OpIsUnique    = stmtOpSpec MemReadMut      winPostMemory pureEff    "is_unique"    (certPure (MkInstrProps pureEff IMemRead IOwnBorrowRC False False llvmPure)) (Just 1)
opSpec OpReset       = stmtOpSpec MemReadWrite    winPostMemory pureEff    "reset"        (certKeep (writeRow IOwnReuse True)) Nothing
opSpec OpReuse       = stmtOpSpec MemAllocWrite   winPostMemory pureEff    "reuse"        (certKeep (writeRow IOwnReuse True)) Nothing
opSpec OpHole        = stmtOpSpec MemFull         winPostTRMC   pureEff    "hole"         (certKeep (holeProps HoleRoot)) Nothing
opSpec OpFrameOp     = stmtOpSpec MemReadWrite    winPostFrames pureEff    "frame_op"     (certKeep (writeRow IOwnFrame True)) Nothing
-- Group 6: Builtin or Rust call (1)
opSpec OpExtCall     = stmtOpSpec MemFull         winAll        allEffects "ext_call"     (certKeep callRow) Nothing

||| Reading the wire byte for equality needs none of the instruction properties.
public export
opCode : Op -> Bits8
opCode OpConst       = 0
opCode OpAlu         = 2
opCode OpCast        = 3
opCode OpWhere       = 4
opCode OpJump        = 7
opCode OpSwitch      = 8
opCode OpReturn      = 9
opCode OpCall        = 10
opCode OpTailCall    = 11
opCode OpGuard       = 12
opCode OpCrash       = 13
opCode OpCon         = 16
opCode OpField       = 17
opCode OpTag         = 18
opCode OpLambda      = 19
opCode OpApply       = 20
opCode OpMemoDelay   = 21
opCode OpMemoForce   = 22
opCode OpArrayBuild  = 23
opCode OpArrayIndex  = 24
opCode OpArrayView   = 25
opCode OpRange       = 26
opCode OpReduce      = 27
opCode OpSync        = 45
opCode OpAlloc       = 29
opCode OpLoad        = 30
opCode OpStore       = 31
opCode OpExchange    = 32
opCode OpArrayUpdate = 34
opCode OpShuffle     = 35
opCode OpDup         = 37
opCode OpDrop        = 38
opCode OpIsUnique    = 39
opCode OpReset       = 40
opCode OpReuse       = 41
opCode OpHole        = 42
opCode OpFrameOp     = 43
opCode OpExtCall     = 44

public export
allOps : List Op
allOps =
  [ OpConst, OpAlu, OpCast, OpWhere
  , OpJump, OpSwitch, OpReturn, OpCall, OpTailCall
  , OpGuard, OpCrash
  , OpCon, OpField, OpTag, OpLambda, OpApply, OpMemoDelay, OpMemoForce
  , OpArrayBuild, OpArrayIndex, OpArrayView, OpRange, OpReduce, OpSync
  , OpAlloc, OpLoad, OpStore, OpExchange, OpArrayUpdate
  , OpShuffle
  , OpDup, OpDrop, OpIsUnique, OpReset, OpReuse, OpHole, OpFrameOp
  , OpExtCall
  ]

public export
opFromCode : Bits8 -> Maybe Op
opFromCode = decodeCodeTable opCode allOps

public export
Eq Op where
  a == b = opCode a == opCode b

public export
opName : Op -> String
opName o = (opSpec o).name

public export
Show Op where
  show = opName

public export
opRole : Op -> OpRole
opRole o = (opSpec o).role

public export
opWritesMemory : Op -> Bool
opWritesMemory o = memWritesMemory (opSpec o).mem

public export
opInvalidatesHeapReads : Op -> Bool
opInvalidatesHeapReads o = memInvalidatesHeapReads (opSpec o).mem

||| Exact op-level hash-cons eligibility: identical to `opRole o == RolePure`.
public export
opCanHashCons : Op -> Bool
opCanHashCons o = opRole o == RolePure

||| Witness that opcode `o` is legal in compilation phase `ph`.
public export
record AllowedInPhase (ph : Phase) (o : Op) where
  constructor MkAllowedInPhase
  0 geMin : PhaseLe (opSpec o).window.minPh ph
  0 leMax : PhaseLe ph (opSpec o).window.maxPh

public export
decideAllowedInPhase : (ph : Phase) -> (o : Op) -> Maybe (AllowedInPhase ph o)
decideAllowedInPhase ph o =
  case (decidePhaseLe (opSpec o).window.minPh ph, decidePhaseLe ph (opSpec o).window.maxPh) of
    (Just lo, Just hi) => Just (MkAllowedInPhase lo hi)
    _                  => Nothing

public export
allowedInPhase : Phase -> Op -> Bool
allowedInPhase ph o = isJust (decideAllowedInPhase ph o)

public export
0 opWritesImpliesInvalidates : (o : Op) -> opWritesMemory o = True -> opInvalidatesHeapReads o = True
opWritesImpliesInvalidates o = memWritesImpliesInvalidates (opSpec o).mem
