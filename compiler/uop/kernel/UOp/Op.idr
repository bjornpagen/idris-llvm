-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The closed opcode algebra, reduction contracts and certified instruction table.
module UOp.Op

import Data.List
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

||| Verification, equality and scheduling inspect these three values.
||| The role also indexes the proof that pure operations have pure effects.
public export
record OpcodeInfo where
  constructor MkOpcodeInfo
  code   : Bits8
  role   : OpRole
  window : PhaseWindow

public export
opcodeInfo : Op -> OpcodeInfo
opcodeInfo OpConst       = MkOpcodeInfo  0 RolePure winAll
opcodeInfo OpAlu         = MkOpcodeInfo  2 RolePure winAll
opcodeInfo OpCast        = MkOpcodeInfo  3 RolePure winAll
opcodeInfo OpWhere       = MkOpcodeInfo  4 RolePure winAll
opcodeInfo OpJump        = MkOpcodeInfo  7 RoleTerm winAll
opcodeInfo OpSwitch      = MkOpcodeInfo  8 RoleTerm winAll
opcodeInfo OpReturn      = MkOpcodeInfo  9 RoleTerm winAll
opcodeInfo OpCall        = MkOpcodeInfo 10 RoleStmt winAll
opcodeInfo OpTailCall    = MkOpcodeInfo 11 RoleTerm winAll
opcodeInfo OpGuard       = MkOpcodeInfo 12 RoleStmt winAll
opcodeInfo OpCrash       = MkOpcodeInfo 13 RoleTerm winAll
opcodeInfo OpCon         = MkOpcodeInfo 16 RoleStmt winAll
opcodeInfo OpField       = MkOpcodeInfo 17 RoleStmt winAll
opcodeInfo OpTag         = MkOpcodeInfo 18 RoleStmt winAll
opcodeInfo OpLambda      = MkOpcodeInfo 19 RoleStmt winPreDefunc
opcodeInfo OpApply       = MkOpcodeInfo 20 RoleStmt winPreDefunc
opcodeInfo OpMemoDelay   = MkOpcodeInfo 21 RoleStmt winPreMemory
opcodeInfo OpMemoForce   = MkOpcodeInfo 22 RoleStmt winPreMemory
opcodeInfo OpArrayBuild  = MkOpcodeInfo 23 RoleStmt winAll
opcodeInfo OpArrayIndex  = MkOpcodeInfo 24 RoleStmt winAll
opcodeInfo OpArrayView   = MkOpcodeInfo 25 RoleStmt winAll
opcodeInfo OpRange       = MkOpcodeInfo 26 RoleStmt winAll
opcodeInfo OpReduce      = MkOpcodeInfo 27 RoleStmt winAll
opcodeInfo OpSync        = MkOpcodeInfo 45 RoleStmt winAll
opcodeInfo OpAlloc       = MkOpcodeInfo 29 RoleStmt winAll
opcodeInfo OpLoad        = MkOpcodeInfo 30 RoleStmt winAll
opcodeInfo OpStore       = MkOpcodeInfo 31 RoleStmt winAll
opcodeInfo OpExchange    = MkOpcodeInfo 32 RoleStmt winAll
opcodeInfo OpArrayUpdate = MkOpcodeInfo 34 RoleStmt winAll
opcodeInfo OpShuffle     = MkOpcodeInfo 35 RoleStmt winAll
opcodeInfo OpDup         = MkOpcodeInfo 37 RoleStmt winPostMemory
opcodeInfo OpDrop        = MkOpcodeInfo 38 RoleStmt winPostMemory
opcodeInfo OpIsUnique    = MkOpcodeInfo 39 RoleStmt winPostMemory
opcodeInfo OpReset       = MkOpcodeInfo 40 RoleStmt winPostMemory
opcodeInfo OpReuse       = MkOpcodeInfo 41 RoleStmt winPostMemory
opcodeInfo OpHole        = MkOpcodeInfo 42 RoleStmt winPostTRMC
opcodeInfo OpFrameOp     = MkOpcodeInfo 43 RoleStmt winPostFrames
opcodeInfo OpExtCall     = MkOpcodeInfo 44 RoleStmt winAll

public export
opCode : Op -> Bits8
opCode o = (opcodeInfo o).code

public export
opRole : Op -> OpRole
opRole o = (opcodeInfo o).role

public export
record OpSpec (0 role : OpRole) where
  constructor MkOpSpec
  mem              : MemEffectClass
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
pureOpSpec : String -> Maybe Nat -> OpSpec RolePure
pureOpSpec nm ar =
  MkOpSpec MemPure pureEff nm pureRow ar (\_ => (Refl, Refl)) (\case Refl impossible) (certPure pureRow).valid

public export
scheduledSpec : (m : MemEffectClass) -> (eff : Effects) -> String ->
                CertifiedProps -> Maybe Nat -> {auto 0 scheduled : (role == RolePure) = False} ->
                {auto 0 ok : boolImplies (not (canEliminate eff)) (memMayHaveEffect m) = True} -> OpSpec role
scheduledSpec m eff nm (CertProps props valid) ar =
  MkOpSpec m eff nm props ar (\Refl => absurd scheduled) (effImpOk eff m ok) valid

||| Exhaustive 38-row opcode specification table (zero wildcards).
||| Unknown callees and Rust imports provide no evidence of purity.
public export
opSpec : (o : Op) -> OpSpec (opRole o)
-- Group 1: Values & Pure Scalar (4)
opSpec OpConst       = pureOpSpec "const" (Just 0)
opSpec OpAlu         = pureOpSpec "alu"   Nothing
opSpec OpCast        = pureOpSpec "cast"  (Just 1)
opSpec OpWhere       = pureOpSpec "where" (Just 3)
-- Group 2: Structured Regions, Control & Guards (7)
opSpec OpJump        = scheduledSpec MemEffectOnly   pureEff    "jump"        (certPure pureRow) Nothing
opSpec OpSwitch      = scheduledSpec MemEffectOnly   pureEff    "switch"      (certPure pureRow) (Just 1)
opSpec OpReturn      = scheduledSpec MemEffectOnly   pureEff    "return"      (certPure pureRow) Nothing
opSpec OpCall        = scheduledSpec MemFull         allEffects "call"        (certKeep callRow) Nothing
opSpec OpTailCall    = scheduledSpec MemFull         allEffects "tail_call"   (certKeep callRow) Nothing
opSpec OpGuard       = scheduledSpec MemEffectOnly   effCrash   "guard"       (certKeep crashRow) Nothing
opSpec OpCrash       = scheduledSpec MemEffectOnly   effCrash   "crash"       (certKeep crashRow) Nothing
-- Group 3: ADTs, Closures & Suspensions (7)
opSpec OpCon         = scheduledSpec MemAlloc        pureEff    "con"         (certPure (MkInstrProps pureEff IMemAlloc IOwnNone False False llvmWrite)) Nothing
opSpec OpField       = scheduledSpec MemPure         pureEff    "field"       (certPure pureRow) (Just 1)
opSpec OpTag         = scheduledSpec MemPure         pureEff    "tag"         (certPure pureRow) (Just 1)
opSpec OpLambda      = scheduledSpec MemAlloc        pureEff    "lambda"      (certPure (MkInstrProps pureEff IMemAlloc IOwnNone False False llvmPure)) Nothing
opSpec OpApply       = scheduledSpec MemFull         allEffects "apply"       (certKeep callRow) Nothing
opSpec OpMemoDelay   = scheduledSpec MemAlloc        pureEff    "memo_delay"  (certPure (MkInstrProps pureEff IMemAlloc IOwnSuspension False False llvmWrite)) Nothing
opSpec OpMemoForce   = scheduledSpec MemFull         allEffects "memo_force"  (certKeep (MkInstrProps allEffects IMemFull IOwnSuspension True True llvmUnknown)) (Just 1)
-- Group 4: Pull-Arrays, Rangeify Kernels, Linear Mutable Memory & Hardware Primitives (12)
opSpec OpArrayBuild  = scheduledSpec MemAllocBarrier effCrash   "array_build"  (certKeep (MkInstrProps effCrash IMemBarrier IOwnNone True True llvmWrite)) Nothing
opSpec OpArrayIndex  = scheduledSpec MemEffectOnly   effCrash   "array_index"  (certKeep (MkInstrProps effCrash IMemPure IOwnNone False True llvmPure)) Nothing
opSpec OpArrayView   = scheduledSpec MemPure         pureEff    "array_view"   (certPure pureRow) Nothing
opSpec OpRange       = scheduledSpec MemBarrier      pureEff    "range"        (certKeep (barrierRow True llvmPure)) (Just 1)
opSpec OpReduce      = scheduledSpec MemBarrier      pureEff    "reduce"       (certKeep (barrierRow True llvmPure)) (Just 2)
opSpec OpSync        = scheduledSpec MemBarrier      pureEff    "sync"         (certKeep (barrierRow True llvmSync)) (Just 0)
opSpec OpAlloc       = scheduledSpec MemAlloc        effCrash   "alloc"        (certKeep (allocProps AllocBuilder)) Nothing
opSpec OpLoad        = scheduledSpec MemReadMut      pureEff    "load"         (certKeep (MkInstrProps pureEff IMemRead IOwnNone False True llvmPure)) Nothing
opSpec OpStore       = scheduledSpec MemWrite        pureEff    "store"        (certKeep (writeRow IOwnRetainSlot True)) Nothing
opSpec OpExchange    = scheduledSpec MemReadWrite    pureEff    "exchange"     (certKeep (MkInstrProps pureEff IMemWrite IOwnNone True True llvmSync)) Nothing
opSpec OpArrayUpdate = scheduledSpec MemReadWrite    pureEff    "array_update" (certKeep (writeRow IOwnNone True)) (Just 2)
opSpec OpShuffle     = scheduledSpec MemEffectOnly   pureEff    "shuffle"      (certKeep (barrierRow False llvmPure)) (Just 2)
-- Group 5: Perceus RC, FBIP Reuse, TRMC Holes & LIFO Frames (7)
opSpec OpDup         = scheduledSpec MemRcOnly       pureEff    "dup"          (certKeep (writeRow IOwnBorrowRC False)) (Just 1)
-- Release changes ownership even when no value is returned.
opSpec OpDrop        = scheduledSpec MemWrite        allEffects "drop"         (certKeep (MkInstrProps allEffects IMemWrite IOwnBorrowRC True True llvmWrite)) (Just 1)
opSpec OpIsUnique    = scheduledSpec MemReadMut      pureEff    "is_unique"    (certPure (MkInstrProps pureEff IMemRead IOwnBorrowRC False False llvmPure)) (Just 1)
opSpec OpReset       = scheduledSpec MemReadWrite    pureEff    "reset"        (certKeep (writeRow IOwnReuse True)) Nothing
opSpec OpReuse       = scheduledSpec MemAllocWrite   pureEff    "reuse"        (certKeep (writeRow IOwnReuse True)) Nothing
opSpec OpHole        = scheduledSpec MemFull         pureEff    "hole"         (certKeep (holeProps HoleRoot)) Nothing
opSpec OpFrameOp     = scheduledSpec MemReadWrite    pureEff    "frame_op"     (certKeep (writeRow IOwnFrame True)) Nothing
-- Group 6: Builtin or Rust call (1)
opSpec OpExtCall     = scheduledSpec MemFull         allEffects "ext_call"     (certKeep callRow) Nothing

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
opWritesMemory : Op -> Bool
opWritesMemory o = memWritesMemory (opSpec o).mem

public export
opInvalidatesHeapReads : Op -> Bool
opInvalidatesHeapReads o = memInvalidatesHeapReads (opSpec o).mem

||| Exact op-level hash-cons eligibility: identical to `opRole o == RolePure`.
public export
opCanHashCons : Op -> Bool
opCanHashCons o = opRole o == RolePure

public export
allowedInPhase : Phase -> Op -> Bool
allowedInPhase ph o =
  let w = (opcodeInfo o).window in phaseLe w.minPh ph && phaseLe ph w.maxPh

public export
0 opWritesImpliesInvalidates : (o : Op) -> opWritesMemory o = True -> opInvalidatesHeapReads o = True
opWritesImpliesInvalidates o = memWritesImpliesInvalidates (opSpec o).mem
