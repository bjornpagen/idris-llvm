-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat arena representation mirroring the C++ backend 1-for-1, typed scoped
||| hash-consing builder, total lowering from intrinsically typed IR, full
||| structural/type verifier, and post-memory Perceus linear ownership checker.
module UOp.Arena

import Array
import Control.Applicative.Const
import Control.Monad.Identity
import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.Vect
import Linear.Notation
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import public UOp.Switch

%hide Linear.Notation.(.)
%default total

public export
UOpId : Type
UOpId = Nat

public export
RegionId : Type
RegionId = Nat

||| Typed payload attached to a flat arena UOp node.
public export
data ArgPayload : Type where
  ArgNone        : ArgPayload
  ArgConst       : ConstVal -> ArgPayload
  ArgParamSlot   : Nat -> OwnershipMode -> ArgPayload
  ArgAlu         : AluOp -> ArgPayload
  ArgCast        : CastOp -> ArgPayload
  ArgGuard       : GuardKind -> CrashCause -> Loc -> ArgPayload
  ArgCrash       : CrashCause -> Loc -> ArgPayload
  ArgUnreachable : (trusted : Bool) -> ArgPayload
  ArgCall        : Nat -> String -> ArgPayload
  ArgExtSym      : Nat -> String -> ArgPayload
  ArgRegion      : RegionId -> ArgPayload
  ArgJump        : RegionId -> ArgPayload
  ArgSwitch      : List (Integer, RegionId) -> RegionId -> ArgPayload
  ArgWait        : RegionId -> RegionId -> ArgPayload
  ArgCon         : (sumId : Nat) -> (ctorId : Nat) -> (holeMask : Bits64) -> ArgPayload
  ArgField       : (sumId : Nat) -> (ctorId : Nat) -> (fieldIdx : Nat) -> ArgPayload
  ArgLambda      : Nat -> RegionId -> ArgPayload
  ArgMemoDelay   : Bool -> RegionId -> ArgPayload
  ArgMemoForce   : MemoMode -> Loc -> ArgPayload
  ArgArrayBuild  : Nat -> RegionId -> ArgPayload
  ArgArrayView   : Nat -> ArgPayload
  ArgRange       : AxisKind -> RegionId -> ArgPayload
  ArgReduce      : AcOp -> RegionId -> ArgPayload
  ArgAlloc       : AllocKind -> ArgPayload
  ArgLoad        : LoadMode -> ArgPayload
  ArgStore       : StoreMode -> ArgPayload
  ArgArrayUpdate : RegionId -> ArgPayload
  ArgDrop        : DropKind -> ArgPayload
  ArgReuse       : Nat -> Nat -> Bits64 -> ArgPayload
  ArgHole        : HoleKind -> ArgPayload
  ArgFrame       : FrameKind -> Nat -> ArgPayload
  ArgBarrier     : MemScope -> ArgPayload
  ArgAtomic      : MemScope -> CacheHint -> ArgPayload
  ArgShuffle     : ShuffleMode -> ArgPayload
  ArgAsyncCopy   : AsyncCopyKind -> ArgPayload

public export
eqArgPayload : ArgPayload -> ArgPayload -> Bool
eqArgPayload ArgNone ArgNone = True
eqArgPayload (ArgConst a) (ArgConst b) = a == b
eqArgPayload (ArgParamSlot i1 m1) (ArgParamSlot i2 m2) = i1 == i2 && m1 == m2
eqArgPayload (ArgAlu a) (ArgAlu b) = a == b
eqArgPayload (ArgCast a) (ArgCast b) = a == b
eqArgPayload (ArgGuard g1 c1 l1) (ArgGuard g2 c2 l2) = g1 == g2 && c1 == c2 && l1 == l2
eqArgPayload (ArgCrash c1 l1) (ArgCrash c2 l2) = c1 == c2 && l1 == l2
eqArgPayload (ArgUnreachable a) (ArgUnreachable b) = a == b
eqArgPayload (ArgCall i1 n1) (ArgCall i2 n2) = i1 == i2 && n1 == n2
eqArgPayload (ArgExtSym i1 n1) (ArgExtSym i2 n2) = i1 == i2 && n1 == n2
eqArgPayload (ArgRegion a) (ArgRegion b) = a == b
eqArgPayload (ArgJump a) (ArgJump b) = a == b
eqArgPayload (ArgSwitch a1 d1) (ArgSwitch a2 d2) = a1 == a2 && d1 == d2
eqArgPayload (ArgWait r1 c1) (ArgWait r2 c2) = r1 == r2 && c1 == c2
eqArgPayload (ArgCon s1 c1 m1) (ArgCon s2 c2 m2) = s1 == s2 && c1 == c2 && m1 == m2
eqArgPayload (ArgField s1 c1 f1) (ArgField s2 c2 f2) = s1 == s2 && c1 == c2 && f1 == f2
eqArgPayload (ArgLambda c1 r1) (ArgLambda c2 r2) = c1 == c2 && r1 == r2
eqArgPayload (ArgMemoDelay f1 r1) (ArgMemoDelay f2 r2) = f1 == f2 && r1 == r2
eqArgPayload (ArgMemoForce a l1) (ArgMemoForce b l2) = a == b && l1 == l2
eqArgPayload (ArgArrayBuild k1 r1) (ArgArrayBuild k2 r2) = k1 == k2 && r1 == r2
eqArgPayload (ArgArrayView a) (ArgArrayView b) = a == b
eqArgPayload (ArgRange a1 r1) (ArgRange a2 r2) = a1 == a2 && r1 == r2
eqArgPayload (ArgReduce a1 r1) (ArgReduce a2 r2) = a1 == a2 && r1 == r2
eqArgPayload (ArgAlloc a) (ArgAlloc b) = a == b
eqArgPayload (ArgLoad a) (ArgLoad b) = a == b
eqArgPayload (ArgStore a) (ArgStore b) = a == b
eqArgPayload (ArgArrayUpdate a) (ArgArrayUpdate b) = a == b
eqArgPayload (ArgDrop a) (ArgDrop b) = a == b
eqArgPayload (ArgReuse s1 c1 m1) (ArgReuse s2 c2 m2) = s1 == s2 && c1 == c2 && m1 == m2
eqArgPayload (ArgHole a) (ArgHole b) = a == b
eqArgPayload (ArgFrame k1 n1) (ArgFrame k2 n2) = k1 == k2 && n1 == n2
eqArgPayload (ArgBarrier s1) (ArgBarrier s2) = s1 == s2
eqArgPayload (ArgAtomic s1 h1) (ArgAtomic s2 h2) = s1 == s2 && h1 == h2
eqArgPayload (ArgShuffle m1) (ArgShuffle m2) = m1 == m2
eqArgPayload (ArgAsyncCopy k1) (ArgAsyncCopy k2) = k1 == k2
eqArgPayload _ _ = False

public export
Eq ArgPayload where
  (==) = eqArgPayload

||| Each instruction determines both its opcode and its operands on the wire.
public export
data Instruction : Type where
  InstConst : ConstVal -> Instruction
  InstParam : Nat -> OwnershipMode -> Instruction
  InstAlu : AluOp -> Instruction
  InstCast : CastOp -> Instruction
  InstWhere : Instruction
  InstGuard : GuardKind -> CrashCause -> Loc -> Instruction
  InstJoin : RegionId -> Instruction
  InstLoop : RegionId -> Instruction
  InstSwitch : List (Integer, RegionId) -> RegionId -> Instruction
  InstWait : RegionId -> RegionId -> Instruction
  InstCon : (sumId : Nat) -> (ctorId : Nat) -> (holeMask : Bits64) -> Instruction
  InstField : (sumId : Nat) -> (ctorId : Nat) -> (fieldIdx : Nat) -> Instruction
  InstTag : Instruction
  InstLambda : Nat -> RegionId -> Instruction
  InstApply : Instruction
  InstMemoDelay : Bool -> RegionId -> Instruction
  InstMemoForce : MemoMode -> Loc -> Instruction
  InstArrayBuild : Nat -> RegionId -> Instruction
  InstArrayIndex : Instruction
  InstArrayView : Nat -> Instruction
  InstRange : AxisKind -> RegionId -> Instruction
  InstReduce : ScalarStep -> RegionId -> Instruction
  InstBarrier : MemScope -> Instruction
  InstAlloc : AllocKind -> Instruction
  InstLoad : LoadMode -> Instruction
  InstStore : StoreMode -> Instruction
  InstExchange : MemScope -> CacheHint -> Instruction
  InstArrayUpdate : RegionId -> Instruction
  InstShuffle : ShuffleMode -> Instruction
  InstAsyncCopy : AsyncCopyKind -> Instruction
  InstDup : Instruction
  InstDrop : DropKind -> Instruction
  InstIsUnique : Instruction
  InstReset : Instruction
  InstReuse : Nat -> Nat -> (unchangedMask : Bits64) -> Instruction
  InstHole : HoleKind -> Instruction
  InstFrameOp : FrameKind -> Nat -> Instruction
  InstCall : Nat -> String -> Instruction
  InstTailCall : Nat -> String -> Instruction
  InstExtCall : Nat -> String -> Instruction
  InstReturn : Instruction
  InstJump : RegionId -> Instruction
  InstCrash : CrashCause -> Loc -> Instruction
  InstUnreachable : (trusted : Bool) -> Instruction

public export
instructionOp : Instruction -> Op
instructionOp (InstConst _) = OpConst
instructionOp (InstParam _ _) = OpParam
instructionOp (InstAlu _) = OpAlu
instructionOp (InstCast _) = OpCast
instructionOp InstWhere = OpWhere
instructionOp (InstGuard _ _ _) = OpGuard
instructionOp (InstJoin _) = OpJoin
instructionOp (InstLoop _) = OpLoop
instructionOp (InstSwitch _ _) = OpSwitch
instructionOp (InstWait _ _) = OpWait
instructionOp (InstCon _ _ _) = OpCon
instructionOp (InstField _ _ _) = OpField
instructionOp InstTag = OpTag
instructionOp (InstLambda _ _) = OpLambda
instructionOp InstApply = OpApply
instructionOp (InstMemoDelay _ _) = OpMemoDelay
instructionOp (InstMemoForce _ _) = OpMemoForce
instructionOp (InstArrayBuild _ _) = OpArrayBuild
instructionOp InstArrayIndex = OpArrayIndex
instructionOp (InstArrayView _) = OpArrayView
instructionOp (InstRange _ _) = OpRange
instructionOp (InstReduce _ _) = OpReduce
instructionOp (InstBarrier _) = OpBarrier
instructionOp (InstAlloc _) = OpAlloc
instructionOp (InstLoad _) = OpLoad
instructionOp (InstStore _) = OpStore
instructionOp (InstExchange _ _) = OpExchange
instructionOp (InstArrayUpdate _) = OpArrayUpdate
instructionOp (InstShuffle _) = OpShuffle
instructionOp (InstAsyncCopy _) = OpAsyncCopy
instructionOp InstDup = OpDup
instructionOp (InstDrop _) = OpDrop
instructionOp InstIsUnique = OpIsUnique
instructionOp InstReset = OpReset
instructionOp (InstReuse _ _ _) = OpReuse
instructionOp (InstHole _) = OpHole
instructionOp (InstFrameOp _ _) = OpFrameOp
instructionOp (InstCall _ _) = OpCall
instructionOp (InstTailCall _ _) = OpTailCall
instructionOp (InstExtCall _ _) = OpExtCall
instructionOp InstReturn = OpReturn
instructionOp (InstJump _) = OpJump
instructionOp (InstCrash _ _) = OpCrash
instructionOp (InstUnreachable _) = OpUnreachable

public export
instructionArg : Instruction -> ArgPayload
instructionArg (InstConst x0) = ArgConst x0
instructionArg (InstParam x0 x1) = ArgParamSlot x0 x1
instructionArg (InstAlu x0) = ArgAlu x0
instructionArg (InstCast x0) = ArgCast x0
instructionArg InstWhere = ArgNone
instructionArg (InstGuard x0 x1 x2) = ArgGuard x0 x1 x2
instructionArg (InstJoin x0) = ArgRegion x0
instructionArg (InstLoop x0) = ArgRegion x0
instructionArg (InstSwitch x0 x1) = ArgSwitch x0 x1
instructionArg (InstWait x0 x1) = ArgWait x0 x1
instructionArg (InstCon x0 x1 x2) = ArgCon x0 x1 x2
instructionArg (InstField x0 x1 x2) = ArgField x0 x1 x2
instructionArg InstTag = ArgNone
instructionArg (InstLambda x0 x1) = ArgLambda x0 x1
instructionArg InstApply = ArgNone
instructionArg (InstMemoDelay x0 x1) = ArgMemoDelay x0 x1
instructionArg (InstMemoForce x0 x1) = ArgMemoForce x0 x1
instructionArg (InstArrayBuild x0 x1) = ArgArrayBuild x0 x1
instructionArg InstArrayIndex = ArgNone
instructionArg (InstArrayView x0) = ArgArrayView x0
instructionArg (InstRange x0 x1) = ArgRange x0 x1
instructionArg (InstReduce step r) = ArgReduce step.operation r
instructionArg (InstBarrier x0) = ArgBarrier x0
instructionArg (InstAlloc x0) = ArgAlloc x0
instructionArg (InstLoad x0) = ArgLoad x0
instructionArg (InstStore x0) = ArgStore x0
instructionArg (InstExchange x0 x1) = ArgAtomic x0 x1
instructionArg (InstArrayUpdate x0) = ArgArrayUpdate x0
instructionArg (InstShuffle x0) = ArgShuffle x0
instructionArg (InstAsyncCopy x0) = ArgAsyncCopy x0
instructionArg InstDup = ArgNone
instructionArg (InstDrop x0) = ArgDrop x0
instructionArg InstIsUnique = ArgNone
instructionArg InstReset = ArgNone
instructionArg (InstReuse x0 x1 x2) = ArgReuse x0 x1 x2
instructionArg (InstHole x0) = ArgHole x0
instructionArg (InstFrameOp x0 x1) = ArgFrame x0 x1
instructionArg (InstCall x0 x1) = ArgCall x0 x1
instructionArg (InstTailCall x0 x1) = ArgCall x0 x1
instructionArg (InstExtCall x0 x1) = ArgExtSym x0 x1
instructionArg InstReturn = ArgNone
instructionArg (InstJump x0) = ArgJump x0
instructionArg (InstCrash x0 x1) = ArgCrash x0 x1
instructionArg (InstUnreachable x0) = ArgUnreachable x0

public export
Eq Instruction where
  InstReduce a r == InstReduce b s = r == s && a.operation == b.operation && a.stateTy == b.stateTy
  a == b = instructionOp a == instructionOp b && instructionArg a == instructionArg b

-- Keep the key and the result of the edge action at their concrete
-- types while constructing the arm list, including for erased folds.
traverseArms : Applicative f => (RegionId -> f RegionId) -> List (Integer, RegionId) ->
               f (List (Integer, RegionId))
traverseArms _ [] = pure []
traverseArms f ((k, r) :: rs) = (\x, xs => (k, x) :: xs) <$> f r <*> traverseArms f rs

-- A jump refers to an existing declaration. A subtree move owns the
-- declaration edges only, while reachability and renaming follow both.
public export
traverseRegionEdges : Applicative f => (child, target : RegionId -> f RegionId) ->
                      Instruction -> f Instruction
traverseRegionEdges f _ (InstJoin r) = InstJoin <$> f r
traverseRegionEdges f _ (InstLoop r) = InstLoop <$> f r
traverseRegionEdges _ target (InstJump r) = InstJump <$> target r
traverseRegionEdges f _ (InstSwitch arms d) =
  InstSwitch <$> traverseArms f arms <*> f d
traverseRegionEdges f _ (InstWait r c) = InstWait <$> f r <*> f c
traverseRegionEdges f _ (InstLambda cid r) = InstLambda cid <$> f r
traverseRegionEdges f _ (InstMemoDelay caf r) = InstMemoDelay caf <$> f r
traverseRegionEdges f _ (InstArrayBuild rank r) = InstArrayBuild rank <$> f r
traverseRegionEdges f _ (InstArrayUpdate r) = InstArrayUpdate <$> f r
traverseRegionEdges f _ (InstRange ax r) = InstRange ax <$> f r
traverseRegionEdges f _ (InstReduce ac r) = InstReduce ac <$> f r
traverseRegionEdges _ _ i = pure i

public export
traverseInstrRegions : Applicative f => (RegionId -> f RegionId) -> Instruction -> f Instruction
traverseInstrRegions f = traverseRegionEdges f f

public export
mapInstrRegions : (RegionId -> RegionId) -> Instruction -> Instruction
mapInstrRegions f i = runIdentity (traverseInstrRegions (Id . f) i)

public export
record UOpNode where
  constructor MkUOpNode
  nodeId : UOpId
  flags  : Bits16
  ty     : Ty
  home   : RegionId
  src    : List UOpId
  instr  : Instruction

export
nodeRefRegions : UOpNode -> List RegionId
nodeRefRegions n = runConst (traverseInstrRegions (\r => MkConst [r]) n.instr)

export
childRegionsOfNode : UOpNode -> List RegionId
childRegionsOfNode n = runConst (traverseRegionEdges (\r => MkConst [r]) pure n.instr)

||| A reduction has exactly one extent, seed and element producer.
||| The accumulator result comes from the checked operation.
export
mkReduction : UOpId -> Bits16 -> (ac : AcOp) -> (t : Ty) ->
              {auto 0 ok : ReduceTyping ac t} -> RegionId -> UOpId -> UOpId -> RegionId -> UOpNode
mkReduction u fl ac t {ok} home extent seed body =
  MkUOpNode u fl t home [extent, seed] (InstReduce (MkScalarStep ac t ok) body)

export
record Reduction where
  constructor MkReduction
  scalar : ScalarStep
  countId : UOpId
  initialId : UOpId
  region : RegionId
  rights : FoldPermission

export
(.step) : Reduction -> ScalarStep
(.step) r = r.scalar

export
(.combiner) : Reduction -> AcOp
(.combiner) r = r.scalar.operation

export
(.accTy) : Reduction -> Ty
(.accTy) r = r.scalar.stateTy

export
(.extent) : Reduction -> UOpId
(.extent) r = r.countId

export
(.seed) : Reduction -> UOpId
(.seed) r = r.initialId

export
(.bodyId) : Reduction -> RegionId
(.bodyId) r = r.region

export
(.permission) : Reduction -> FoldPermission
(.permission) r = r.rights

export
viewReduction : UOpNode -> Maybe Reduction
viewReduction nd = do
  InstReduce step body <- pure nd.instr | _ => Nothing
  [ext, seed] <- pure nd.src | _ => Nothing
  guard (step.stateTy == nd.ty)
  Just (MkReduction step ext seed body (foldPermission step nd.flags))

-- The address determines whether an index is present and what it counts.
-- Byte offsets have no element alignment, even for a word-sized primitive.
public export
data BufferAddress a = RefCell a | LinearSlot a a | IOSlot a a | ByteOffset a a

public export
data BufferAction a = ReadCell LoadMode | WriteCell StoreMode a | ExchangeCell MemScope CacheHint a

export
record BufferAccess (a : Type) where
  constructor Access
  location : BufferAddress a
  element : Ty
  operation : BufferAction a

export
(.address) : BufferAccess a -> BufferAddress a
(.address) b = b.location

export
(.elementTy) : BufferAccess a -> Ty
(.elementTy) b = b.element

export
(.action) : BufferAccess a -> BufferAction a
(.action) b = b.operation

-- Once the access is checked, the address is borrowed and the replacement
-- moves into the slot. The returned old value belongs to the caller.
export
exchangeTransfer : List UOpId -> Maybe (List UOpId, UOpId)
exchangeTransfer [ref, v] = Just ([ref], v)
exchangeTransfer [buf, i, v] = Just ([buf, i], v)
exchangeTransfer _ = Nothing

-- Both verification and lowering pair each operand with its source type.
-- Only a typed slot can transfer the old owner via exchange.
export
viewBufferAccess : Instruction -> Ty -> List (Ty, a) -> Maybe (BufferAccess a)
viewBufferAccess ins result args = case args of
  (TIORef t, ref) :: rest => typed (RefCell ref) t rest
  (TLArray 1 t, buf) :: (TInt W64 Signed, i) :: rest => typed (LinearSlot buf i) t rest
  (TIOArray t, buf) :: (TInt W64 Signed, i) :: rest => typed (IOSlot buf i) t rest
  (TBuffer, buf) :: (TInt W64 Signed, i) :: rest => case (ins, rest) of
    (InstLoad m, []) => guard (isPrimScalarTy result) $> Access (ByteOffset buf i) result (ReadCell m)
    (InstStore m, [(t, v)]) => guard (result == TUnit && isPrimScalarTy t) $> Access (ByteOffset buf i) t (WriteCell m v)
    _ => Nothing
  _ => Nothing
  where
    typed : BufferAddress a -> Ty -> List (Ty, a) -> Maybe (BufferAccess a)
    typed loc t rest = case (ins, rest) of
      (InstLoad m, []) => guard (result == t) $> Access loc t (ReadCell m)
      (InstStore m, [(u, v)]) => guard (result == TUnit && u == t) $> Access loc t (WriteCell m v)
      (InstExchange sc ch, [(u, v)]) => guard (result == t && u == t) $> Access loc t (ExchangeCell sc ch v)
      _ => Nothing

public export
(.op) : UOpNode -> Op
(.op) n = instructionOp n.instr

public export nfStaticCell : Bits16
nfStaticCell = 1

public export isStaticCellFlag : Bits16 -> Bool
isStaticCellFlag fl = (fl .&. nfStaticCell) /= 0

||| Only literals and closed, fully initialized static cells outlive the heap.
public export isImmortalVal : UOpNode -> Bool
isImmortalVal nd = case nd.instr of
  InstConst _ => True
  InstCon _ _ 0 => isStaticCellFlag nd.flags
  _ => False

public export
(.arg) : UOpNode -> ArgPayload
(.arg) n = instructionArg n.instr

-- A call declares its parameters in the signature, a jump at the target.
-- A Rust leaf borrows its whole input spine.
public export
data OperandModes = BySignature (List (Ty, OwnershipMode))
                  | ByRegion (List UOpId)
                  | BorrowAll

public export
externalModes : Nat -> String -> Nat -> Maybe OperandModes
externalModes sid nm arity =
  if sid == rustImportId then Just BorrowAll
  else map (\s => BySignature (extCallParamSpecs s arity)) (resolveBuiltinSym sid nm)

-- Read each actual occurrence once, including repeated values. Surplus
-- operands consume by default rather than disappearing in a truncating zip.
public export
foldOperandModes : Monad m => (UOpId -> m (Maybe UOpNode)) ->
                   (a -> UOpId -> OwnershipMode -> m a) ->
                   a -> OperandModes -> List UOpId -> m a
foldOperandModes _ _ acc _ [] = pure acc
foldOperandModes get step acc modes (u :: us) = do
  (mode, rest) <- case modes of
    BySignature ((_, m) :: ps) => pure (m, BySignature ps)
    ByRegion (p :: ps) => do
      n <- get p
      let m = case n of Just (MkUOpNode _ _ _ _ _ (InstParam _ k)) => k; _ => Owned
      pure (m, ByRegion ps)
    BorrowAll => pure (Borrow, BorrowAll)
    _ => pure (Owned, modes)
  val <- step acc u mode
  foldOperandModes get step val rest us

public export
Eq UOpNode where
  a == b = a.nodeId == b.nodeId
        && a.flags  == b.flags
        && a.ty     == b.ty
        && a.home   == b.home
        && a.src    == b.src
        && a.instr  == b.instr

||| Flat Region node matching `Region(parent, kind, params[], stmts[], term)`.
public export
record RegionNode where
  constructor MkRegionNode
  rgnId  : RegionId
  parent : Maybe RegionId
  kind   : RegionKind
  params : List UOpId
  stmts  : List UOpId
  term   : UOpId

public export
Eq RegionNode where
  a == b = a.rgnId  == b.rgnId
        && a.parent == b.parent
        && a.kind   == b.kind
        && a.params == b.params
        && a.stmts  == b.stmts
        && a.term   == b.term

||| Complete function graph in flat arena form.
public export
record FnGraph where
  constructor MkFnGraph
  fnName  : String
  params  : List (Ty, OwnershipMode)
  retTy   : Ty
  root    : RegionId
  nodes   : List UOpNode
  regions : List RegionNode

public export
Eq FnGraph where
  a == b = a.fnName  == b.fnName
        && a.params  == b.params
        && a.retTy   == b.retTy
        && a.root    == b.root
        && a.nodes   == b.nodes
        && a.regions == b.regions

-- Checked role-indexed node & region construction helpers
-- (Note: `MkUOpNode`, `MkRegionNode`, and `MkFnGraph` remain exported for
-- reserved read-only passes that destructure/update graphs directly; new and
-- writable builders/passes should construct nodes through these checked APIs.)

-- Only a terminal instruction can claim that control never arrives.
-- Dynamic clones use the same decision as the erased builder constraint.
public export
exitAllowed : Instruction -> Bool
exitAllowed (InstUnreachable False) = False
exitAllowed _ = True

public export
InstTrustedUnreachable : Instruction -> Type
InstTrustedUnreachable ins = if exitAllowed ins then () else Void

public export
TrustFor : OpRole -> Instruction -> Type
TrustFor RoleTerm ins = InstTrustedUnreachable ins
TrustFor _ _ = ()

||| Role-checked `UOpNode` proving the instruction matches its declared `OpRole`
||| and is never an untrusted `OpUnreachable`.
public export
record CheckedNode (role : OpRole) where
  constructor MkCheckedNode
  node          : UOpNode
  0 roleMatches : opRole node.op = role
  0 trustedUnr  : TrustFor role node.instr

public export
mkParamNode : UOpId -> Ty -> RegionId -> Nat -> OwnershipMode -> CheckedNode RoleParam
mkParamNode nid ty home slot mode =
  MkCheckedNode (MkUOpNode nid 0 ty home [] (InstParam slot mode)) Refl ()

public export
mkPureNode : UOpId -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
             {auto 0 ok : opRole (instructionOp ins) = RolePure} -> CheckedNode RolePure
mkPureNode nid fl ty home srcs ins {ok} =
  MkCheckedNode (MkUOpNode nid fl ty home srcs ins) ok ()

public export
mkStmtNode : UOpId -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
             {auto 0 ok : opRole (instructionOp ins) = RoleStmt} -> CheckedNode RoleStmt
mkStmtNode nid fl ty home srcs ins {ok} =
  MkCheckedNode (MkUOpNode nid fl ty home srcs ins) ok ()

public export
mkTermNode : UOpId -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
             {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
             {auto 0 trOk : InstTrustedUnreachable ins} -> CheckedNode RoleTerm
mkTermNode nid fl ty home srcs ins {ok} {trOk} =
  MkCheckedNode (MkUOpNode nid fl ty home srcs ins) ok trOk


public export
mkRootRegion : RegionId -> List UOpId -> List UOpId -> UOpId -> RegionNode
mkRootRegion rid ps ss tm = MkRegionNode rid Nothing RgnFnBody ps ss tm

public export
mkChildRegion : RegionId -> RegionId -> RegionKind -> List UOpId -> List UOpId -> UOpId -> RegionNode
mkChildRegion rid par knd ps ss tm = MkRegionNode rid (Just par) knd ps ss tm

-- Typed scoped hash-consing table (zero String keys, exact IEEE-754 float bits)

public export
data PureKey : Type where
  PKConst      : ConstVal -> PureKey
  PKAlu        : AluOp -> Ty -> List UOpId -> PureKey
  PKCast       : CastOp -> Ty -> UOpId -> PureKey
  PKWhere      : Ty -> UOpId -> UOpId -> UOpId -> PureKey
  PKField      : Nat -> Nat -> Nat -> Ty -> UOpId -> PureKey
  PKTag        : UOpId -> PureKey
  PKArrayIndex : Ty -> UOpId -> List UOpId -> PureKey
  PKArrayView  : Nat -> Ty -> List UOpId -> PureKey
  PKExtPure    : Nat -> Ty -> List UOpId -> PureKey

public export
Eq PureKey where
  PKConst a == PKConst b = a == b
  PKAlu o1 t1 s1 == PKAlu o2 t2 s2 = o1 == o2 && t1 == t2 && s1 == s2
  PKCast c1 t1 u1 == PKCast c2 t2 u2 = c1 == c2 && t1 == t2 && u1 == u2
  PKWhere t1 c1 a1 b1 == PKWhere t2 c2 a2 b2 = t1 == t2 && c1 == c2 && a1 == a2 && b1 == b2
  PKField s1 c1 f1 t1 u1 == PKField s2 c2 f2 t2 u2 = s1 == s2 && c1 == c2 && f1 == f2 && t1 == t2 && u1 == u2
  PKTag u1 == PKTag u2 = u1 == u2
  PKArrayIndex t1 a1 i1 == PKArrayIndex t2 a2 i2 = t1 == t2 && a1 == a2 && i1 == i2
  PKArrayView r1 t1 s1 == PKArrayView r2 t2 s2 = r1 == r2 && t1 == t2 && s1 == s2
  PKExtPure i1 t1 s1 == PKExtPure i2 t2 s2 = i1 == i2 && t1 == t2 && s1 == s2
  _ == _ = False

public export
record ParamKey where
  constructor MkParamKey
  ownerRegion : RegionId
  slotIndex   : Nat

public export
Eq ParamKey where
  a == b = a.ownerRegion == b.ownerRegion && a.slotIndex == b.slotIndex

public export
ScopedTable : Type
ScopedTable = List (List (PureKey, UOpId))

public export
lookupScope : PureKey -> ScopedTable -> Maybe UOpId
lookupScope _ [] = Nothing
lookupScope k (layer :: rest) =
  case lookup k layer of
    Just u  => Just u
    Nothing => lookupScope k rest

public export
insertScope : PureKey -> UOpId -> ScopedTable -> ScopedTable
insertScope k u [] = [[(k, u)]]
insertScope k u (layer :: rest) = ((k, u) :: layer) :: rest

public export
isHeapReadKey : PureKey -> Bool
isHeapReadKey (PKField _ _ _ _ _)  = True
isHeapReadKey (PKTag _)            = True
isHeapReadKey (PKArrayIndex _ _ _) = True
isHeapReadKey _                    = False

public export
evictLayer : List (PureKey, UOpId) -> List (PureKey, UOpId)
evictLayer [] = []
evictLayer ((k, u) :: rest) =
  if isHeapReadKey k then evictLayer rest else (k, u) :: evictLayer rest

||| Evict heap-reading keys (`FIELD`, `TAG`, `ARRAY_INDEX`) from all active
||| scope layers on any cell-destroying or memory-mutating statement so stale
||| pre-reuse/pre-drop reads can NEVER alias with post-reuse values.
public export
evictHeapReads : ScopedTable -> ScopedTable
evictHeapReads []              = []
evictHeapReads (layer :: rest) = evictLayer layer :: evictHeapReads rest

public export
pushScope : ScopedTable -> ScopedTable
pushScope st = [] :: st

public export
popScope : ScopedTable -> ScopedTable
popScope [] = []
popScope (_ :: rest) = rest

-- Total Arena Lowering Builder

public export
record BuildState where
  constructor MkBuildState
  nextNode : UOpId
  nextRgn  : RegionId
  nodesRev : List UOpNode
  rgnsRev  : List RegionNode
  scopes   : ScopedTable

public export
initBuild : BuildState
initBuild = MkBuildState 0 0 [] [] [[]]

public export
setScopes : ScopedTable -> BuildState -> BuildState
setScopes sc (MkBuildState nn nr ns rs _) = MkBuildState nn nr ns rs sc

||| True iff entering a non-isolated child region crosses a loop, join, kernel,
||| or async suspension boundary where previously cached pure heap reads
||| (`FIELD`, `TAG`, `ARRAY_INDEX`) may have been invalidated.
public export
rgnEntersFreshHeap : RegionKind -> Bool
rgnEntersFreshHeap RgnJoin       = True
rgnEntersFreshHeap RgnLoop       = True
rgnEntersFreshHeap RgnArrayBody  = True
rgnEntersFreshHeap RgnRangeBody  = True
rgnEntersFreshHeap RgnReduceBody = True
rgnEntersFreshHeap RgnWaitResume = True
rgnEntersFreshHeap RgnWaitCancel = True
rgnEntersFreshHeap _             = False

public export
enterRegionWithScopes : ScopedTable -> BuildState -> BuildState
enterRegionWithScopes sc' (MkBuildState nn nr ns rs _) = MkBuildState nn (S nr) ns rs sc'

public export
finishRegionWithScopes : ScopedTable -> RegionNode -> BuildState -> BuildState
finishRegionWithScopes sc' rn (MkBuildState nn nr ns rs _) = MkBuildState nn nr ns (rn :: rs) sc'

public export
enterRegionState : BuildState -> BuildState
enterRegionState st = enterRegionWithScopes (pushScope st.scopes) st

||| Enter an isolated child region (`RgnLambda`, `RgnMemo`, `RgnUpdateBody`),
||| resetting hash-cons scopes to `[[]]` so pure nodes inside the isolated body
||| can never reuse an outer region's `UOpId` (`ErrIsolationBreach`).
public export
enterIsolatedRegionState : BuildState -> BuildState
enterIsolatedRegionState = enterRegionWithScopes [[]]

||| Enter a non-isolated child region, evicting cached heap reads when crossing
||| a loop/join/wait/kernel boundary (`rgnEntersFreshHeap`).
public export
enterChildRegionState : RegionKind -> BuildState -> BuildState
enterChildRegionState kind st =
  let baseSc = if rgnEntersFreshHeap kind then evictHeapReads st.scopes else st.scopes
  in enterRegionWithScopes (pushScope baseSc) st

public export
finishRegionState : RegionNode -> BuildState -> BuildState
finishRegionState rn st = finishRegionWithScopes (popScope st.scopes) rn st

public export
finishRegionRestoreScopes : ScopedTable -> RegionNode -> BuildState -> BuildState
finishRegionRestoreScopes = finishRegionWithScopes

public export
allocNode : Bits16 -> Ty -> RegionId -> List UOpId -> Instruction -> BuildState -> (UOpId, BuildState)
allocNode fl t r ss ins (MkBuildState nn nr ns rs sc) =
  (nn, MkBuildState (S nn) nr (MkUOpNode nn fl t r ss ins :: ns) rs sc)

||| Returns `(uid, wasFresh, st')` so freshly allocated heap-reading pure nodes
||| (`FIELD`, `TAG`, `ARRAY_INDEX`) can be anchored in `stmts` before any
||| subsequent `RESET`/`DROP`/`REUSE` destroys their source cell.
public export
emitConsed : PureKey -> Ty -> RegionId -> List UOpId -> Instruction -> BuildState -> (UOpId, Bool, BuildState)
emitConsed key t r ss ins st =
  case lookupScope key st.scopes of
    Just existing => (existing, False, st)
    Nothing =>
      let (uid, st1) = allocNode 0 t r ss ins st
      in (uid, True, setScopes (insertScope key uid st1.scopes) st1)

public export
lowerPure : RegionId -> Env ctx UOpId -> PureExpr tenv ctx gctx t -> BuildState -> (UOpId, Bool, BuildState)
lowerPure r _ (EConst c) st =
  emitConsed (PKConst c) (constTy c) r [] (InstConst c) st
lowerPure r env (EAluUnary op v resTy) st =
  let u = lookupVar env v
  in emitConsed (PKAlu op resTy [u]) resTy r [u] (InstAlu op) st
lowerPure r env (EAluBin op v1 v2 resTy) st =
  let u1 = lookupVar env v1
      u2 = lookupVar env v2
  in emitConsed (PKAlu op resTy [u1, u2]) resTy r [u1, u2] (InstAlu op) st
lowerPure r env (EAluDiv op a v1 v2) st =
  let u1 = lookupVar env v1
      u2 = lookupVar env v2
  in emitConsed (PKAlu op a [u1, u2]) a r [u1, u2] (InstAlu op) st
lowerPure r env (ECast cop v resTy) st =
  let u = lookupVar env v
  in emitConsed (PKCast cop resTy u) resTy r [u] (InstCast cop) st
lowerPure r env (EWhere a vc vt vf) st =
  let c = lookupVar env vc
      t = lookupVar env vt
      f = lookupVar env vf
  in emitConsed (PKWhere a c t f) a r [c, t, f] InstWhere st
lowerPure r env (EFieldVal sid cid fidx fty v) st =
  let u = lookupVar env v
  in emitConsed (PKField sid cid fidx fty u) fty r [u] (InstField sid cid fidx) st
lowerPure r env (ETag v) st =
  let u = lookupVar env v
  in emitConsed (PKTag u) (TInt W32 Unsigned) r [u] InstTag st
lowerPure r env (EArrayIndex a arr idxs) st =
  let ua = lookupVar env arr
      us = lookupVectVars env idxs
  in emitConsed (PKArrayIndex a ua us) a r (ua :: us) InstArrayIndex st
lowerPure r env (EArrayView a arr outRank off exts strs) st =
  let ua = lookupVar env arr
      uo = lookupVar env off
      ue = lookupVectVars env exts
      us = lookupVectVars env strs
      allSrc = ua :: uo :: (ue ++ us)
  in emitConsed (PKArrayView outRank (TArray outRank a) allSrc) (TArray outRank a) r allSrc (InstArrayView outRank) st
lowerPure r env (EExtPure sym args) st =
  let us = lookupAllVars env args
  in emitConsed (PKExtPure sym.symId sym.ret us) sym.ret r us (InstExtCall sym.symId sym.name) st

public export
pureReadsHeap : PureExpr tenv ctx gctx t -> Bool
pureReadsHeap (EFieldVal _ _ _ _ _) = True
pureReadsHeap (ETag _)              = True
pureReadsHeap (EArrayIndex _ _ _)   = True
pureReadsHeap _                     = False

public export
barrierScopes : BuildState -> BuildState
barrierScopes st = setScopes (evictHeapReads st.scopes) st

||| Single-source instruction-level heap-read cache invalidation law shared by
||| `UOp.Arena`, `Front.Builder`, and optimization passes (exact parity with
||| `UOp.Pass.RewritePure.nodeInvalidatesHeapReads`):
||| - `InstHole`: only `HoleFill` mutates a cell slot (`HoleRoot`/`HoleField`/`HoleTake` do not).
||| - `InstDup`: increments RC only; never mutates payloads.
||| - `InstExtCall`: resolved via strict `resolveBuiltinSym` (`extSymInvalidatesHeapReads`),
|||   conservatively `True` for unknown or name-mismatched external symbols.
||| - All other instructions: derived directly from `opInvalidatesHeapReads`
|||   (including structured region ops `OpLoop`, `OpArrayBuild`, `OpRange`, `OpReduce`, `OpBarrier`).
public export
instInvalidatesHeapReads : Instruction -> Bool
instInvalidatesHeapReads (InstHole HoleRoot)      = False
instInvalidatesHeapReads (InstHole (HoleField _)) = False
instInvalidatesHeapReads (InstHole HoleTake)      = False
instInvalidatesHeapReads (InstHole HoleFill)      = True
instInvalidatesHeapReads InstDup                  = False
instInvalidatesHeapReads (InstExtCall sid nm) =
  maybe True (extSymInvalidatesHeapReads . builtinExtSym) (resolveBuiltinSym sid nm)
instInvalidatesHeapReads ins = opInvalidatesHeapReads (instructionOp ins)

||| Apply single-source heap-read eviction before emitting an instruction.
public export
applyInvalidation : Instruction -> BuildState -> BuildState
applyInvalidation ins st =
  if instInvalidatesHeapReads ins then barrierScopes st else st

||| Allocate a statement node while enforcing `instInvalidatesHeapReads` automatically.
public export
allocStmt : Bits16 -> Ty -> RegionId -> List UOpId -> Instruction -> BuildState -> (UOpId, BuildState)
allocStmt fl t r ss ins st = allocNode fl t r ss ins (applyInvalidation ins st)

public export
allocParamsEnv : RegionId -> Nat -> (ps : List (Ty, OwnershipMode)) -> BuildState ->
                 (List UOpId, Env (map Builtin.fst ps) UOpId, BuildState)
allocParamsEnv _ _ [] st = ([], ENil, st)
allocParamsEnv r idx ((t, m) :: rest) st =
  let (u, st1) = allocNode 0 t r [] (InstParam idx m) st
      (us, envRest, st2) = allocParamsEnv r (S idx) rest st1
  in (u :: us, ECons u envRest, st2)

public export
allocOwnedParamsEnv : RegionId -> Nat -> (ts : List Ty) -> BuildState ->
                      (List UOpId, Env ts UOpId, BuildState)
allocOwnedParamsEnv _ _ [] st = ([], ENil, st)
allocOwnedParamsEnv r idx (t :: ts) st =
  let (u, st1) = allocNode 0 t r [] (InstParam idx Owned) st
      (us, envRest, st2) = allocOwnedParamsEnv r (S idx) ts st1
  in (u :: us, ECons u envRest, st2)

public export
allocRankIdxParams : RegionId -> Nat -> (k : Nat) -> BuildState ->
                     (List UOpId, Env (repeatTy k (TInt W64 Signed)) UOpId, BuildState)
allocRankIdxParams _ _ Z st = ([], ENil, st)
allocRankIdxParams r idx (S k) st =
  let (u, st1) = allocNode 0 (TInt W64 Signed) r [] (InstParam idx Borrow) st
      (us, envRest, st2) = allocRankIdxParams r (S idx) k st1
  in (u :: us, ECons u envRest, st2)

public export
bufTargetSrcs : Env ctx UOpId -> BufTarget ctx a -> List UOpId
bufTargetSrcs env (BufLArray b i)  = [lookupVar env b, lookupVar env i]
bufTargetSrcs env (BufIOArray b i) = [lookupVar env b, lookupVar env i]
bufTargetSrcs env (BufIORef r)     = [lookupVar env r]
bufTargetSrcs env (BufBytes b i)   = [lookupVar env b, lookupVar env i]

mutual
  public export
  lowerRegionBody : RegionId -> Env joins RegionId -> Env loops RegionId -> Env ctx UOpId ->
                    List UOpId -> Region tenv sigs cenv ph joins loops ctx gctx retT ->
                    BuildState -> (List UOpId, UOpId, BuildState)
  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SPure e k) st =
    let (u, fresh, st1) = lowerPure r vEnv e st
        stmtsRev' = if fresh && pureReadsHeap e then u :: stmtsRev else stmtsRev
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) stmtsRev' k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SGuard g cause loc t _ v extras body) st =
    let uv = lookupVar vEnv v
        ue = lookupAllVars vEnv extras
        (u, st1) = allocStmt 0 t r (uv :: ue) (InstGuard g cause loc) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) body st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SJoin jParams jBody cont) st =
    let (jr, st1) = buildSubRegionSpecs (Just r) RgnJoin jEnv lEnv vEnv jParams jBody st
        (u, st2) = allocStmt 0 TUnit r [] (InstJoin jr) st1
    in lowerRegionBody r (ECons jr jEnv) lEnv vEnv (u :: stmtsRev) cont st2

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLoop lParams inits body) st =
    let lr = st.nextRgn
        st0 = enterChildRegionState RgnLoop st
        (pIds, pEnv, st1) = allocParamsEnv lr 0 lParams st0
        (bStmts, bTerm, st2) = lowerRegionBody lr jEnv (ECons lr lEnv) (appendEnv pEnv vEnv) [] body st1
        rNode = mkChildRegion lr r RgnLoop pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        initIds = lookupAllVars vEnv inits
        (u, st4) = allocStmt 0 TUnit r initIds (InstLoop lr) st3
        (termId, st5) = allocNode 0 TUnit r initIds (InstJump lr) st4
    in (reverse (u :: stmtsRev), termId, st5)

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SCall fv fnName resTy args k) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocStmt 0 resTy r us (InstCall (fnVarIdx fv) fnName) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SExtCall sym args k) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocStmt 0 sym.ret r us (InstExtCall sym.symId sym.name) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SCon sid cid _ finits k) st =
    let us = lookupFieldInits vEnv finits
        hmask = holeMaskOf finits
        (u, st1) = allocStmt 0 (TSum sid) r us (InstCon sid cid hmask) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleRoot hty k) st =
    let (u, st1) = allocStmt 0 (THolePtr hty) r [] (InstHole HoleRoot) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleField _ _ fidx hty cell k) st =
    let uc = lookupVar vEnv cell
        (u, st1) = allocStmt 0 (THolePtr hty) r [uc] (InstHole (HoleField fidx)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleFill hp val k) st =
    let uh = lookupVar vEnv hp
        uv = lookupVar vEnv val
        (u, st1) = allocStmt 0 TUnit r [uh, uv] (InstHole HoleFill) st
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleTake a hp k) st =
    let uh = lookupVar vEnv hp
        (u, st1) = allocStmt 0 a r [uh] (InstHole HoleTake) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLambda cid capTys argTys _ caps body k) st =
    let capIds = lookupAllVars vEnv caps
        lamR = st.nextRgn
        st0 = enterIsolatedRegionState st
        (pIds, pEnv, st1) = allocOwnedParamsEnv lamR 0 (argTys ++ capTys) st0
        (bStmts, bTerm, st2) = lowerRegionBody lamR ENil ENil pEnv [] body st1
        rNode = mkChildRegion lamR r RgnLambda pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocStmt 0 (TClosure cid) r capIds (InstLambda cid lamR) st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SApply clos _ resTy args k) st =
    let uc = lookupVar vEnv clos
        us = lookupAllVars vEnv args
        (u, st1) = allocStmt 0 resTy r (uc :: us) InstApply st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SMemoDelay resTy isCaf capTys caps body k) st =
    let capIds = lookupAllVars vEnv caps
        memoR = st.nextRgn
        st0 = enterIsolatedRegionState st
        (pIds, pEnv, st1) = allocOwnedParamsEnv memoR 0 capTys st0
        (bStmts, bTerm, st2) = lowerRegionBody memoR ENil ENil pEnv [] body st1
        rNode = mkChildRegion memoR r RgnMemo pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocStmt 0 (TMemo resTy) r capIds (InstMemoDelay isCaf memoR) st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SMemoForce mode a thunk k) st =
    let ut = lookupVar vEnv thunk
        (u, st1) = allocStmt 0 a r [ut] (InstMemoForce mode (MkLoc "" 0 0)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SArrayBuild rank elemTy exts body k) st =
    let ue = lookupVectVars vEnv exts
        bR = st.nextRgn
        st0 = enterChildRegionState RgnArrayBody st
        (pIds, pEnv, st1) = allocRankIdxParams bR 0 rank st0
        (bStmts, bTerm, st2) = lowerRegionBody bR ENil ENil (appendEnv pEnv vEnv) [] body st1
        rNode = mkChildRegion bR r RgnArrayBody pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocStmt 0 (TArray rank elemTy) r ue (InstArrayBuild rank bR) st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SRange axis ext body k) st =
    let ue = lookupVar vEnv ext
        (bR, st1) = buildSubRegionSpecs (Just r) RgnRangeBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st
        (u, st2) = allocStmt 0 TUnit r [ue] (InstRange axis bR) st1
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st2

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReduce step arithmetic ext initV body k) st =
    let ue = lookupVar vEnv ext
        ui = lookupVar vEnv initV
        (bR, st1) = buildSubRegionSpecs (Just r) RgnReduceBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st
        (u, st2) = allocStmt (encodeFpContract arithmetic) step.stateTy r [ue, ui] (InstReduce step bR) st1
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st2

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SBarrier sc k) st =
    let (u, st1) = allocStmt 0 TUnit r [] (InstBarrier sc) st
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SAlloc kind cnt resTy k) st =
    let uc = lookupVar vEnv cnt
        (u, st1) = allocStmt 0 resTy r [uc] (InstAlloc kind) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLoad mode elemTy target k) st =
    let srcs = bufTargetSrcs vEnv target
        (u, st1) = allocStmt 0 elemTy r srcs (InstLoad mode) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SStore mode target val k) st =
    let srcs = bufTargetSrcs vEnv target ++ [lookupVar vEnv val]
        (u, st1) = allocStmt 0 TUnit r srcs (InstStore mode) st
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SExchange sc ch a buf idx val k) st =
    let ub = lookupVar vEnv buf
        ui = lookupVar vEnv idx
        uv = lookupVar vEnv val
        (u, st1) = allocStmt 0 a r [ub, ui, uv] (InstExchange sc ch) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SArrayUpdate a buf idx upd k) st =
    let ub = lookupVar vEnv buf
        ui = lookupVar vEnv idx
        uR = st.nextRgn
        st0 = enterIsolatedRegionState st
        (pIds, pEnv, st1) = allocOwnedParamsEnv uR 0 [a] st0
        (bStmts, bTerm, st2) = lowerRegionBody uR ENil ENil pEnv [] upd st1
        rNode = mkChildRegion uR r RgnUpdateBody pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocStmt 0 TUnit r [ub, ui] (InstArrayUpdate uR) st3
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SShuffle mode valTy vv vl k) st =
    let uv = lookupVar vEnv vv
        ul = lookupVar vEnv vl
        (u, st1) = allocStmt 0 valTy r [uv, ul] (InstShuffle mode) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SAsyncCopy kind vdst vsrc vlen k) st =
    let ud = lookupVar vEnv vdst
        us = lookupVar vEnv vsrc
        ul = lookupVar vEnv vlen
        (u, st1) = allocStmt 0 THandle r [ud, us, ul] (InstAsyncCopy kind) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SDup v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocStmt 0 TUnit r [uv] InstDup st
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SDrop dk v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocStmt 0 TUnit r [uv] (InstDrop dk) st
    in lowerRegionBody r jEnv lEnv vEnv (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SIsUnique v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocStmt 0 TBool r [uv] InstIsUnique st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReset cell k) st =
    let uc = lookupVar vEnv cell
        (u, st1) = allocStmt 0 TReuseTok r [uc] InstReset st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReuse tok sid cid mask _ fields k) st =
    let ut = lookupVar vEnv tok
        us = lookupAllVars vEnv fields
        (u, st1) = allocStmt 0 (TSum sid) r (ut :: us) (InstReuse sid cid mask) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SFrameOp fk bytesOrOff _ resTy args k) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocStmt 0 resTy r us (InstFrameOp fk bytesOrOff) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (u :: stmtsRev) k st1

  -- Terminators
  lowerRegionBody r _ _ vEnv stmtsRev (TReturn v) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode 0 TUnit r [uv] InstReturn st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r jEnv _ vEnv stmtsRev (TJumpJoin jv args) st =
    let jr = lookupJoin jEnv jv
        us = lookupAllVars vEnv args
        (u, st1) = allocNode 0 TUnit r us (InstJump jr) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r _ lEnv vEnv stmtsRev (TJumpLoop lv args) st =
    let lr = lookupLoop lEnv lv
        us = lookupAllVars vEnv args
        (u, st1) = allocNode 0 TUnit r us (InstJump lr) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (TSwitch scrut arms defArm) st =
    let us = lookupVar vEnv scrut
        (armPairs, st1) = lowerArms r jEnv lEnv vEnv arms st
        (defRgn, st2) = buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] defArm st1
        (u, st3) = allocNode 0 TUnit r [us] (InstSwitch armPairs defRgn) st2
    in (reverse stmtsRev, u, st3)

  lowerRegionBody r _ _ vEnv stmtsRev (TTailCall fv fnName args) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocStmt 0 TUnit r us (InstTailCall (fnVarIdx fv) fnName) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r _ _ vEnv stmtsRev (TCrash cause loc mOp) st =
    let us = case mOp of Nothing => []; Just v => [lookupVar vEnv v]
        (u, st1) = allocNode 0 TUnit r us (InstCrash cause loc) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r _ _ _ stmtsRev (TUnreachable _) st =
    let (u, st1) = allocNode 0 TUnit r [] (InstUnreachable True) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (TWait valTy fut resumeRgn cancelRgn) st =
    let uf = lookupVar vEnv fut
        (resR, st1) = buildSubRegionSpecs (Just r) RgnWaitResume jEnv lEnv vEnv [(valTy, Owned)] resumeRgn st
        (canR, st2) = buildSubRegionSpecs (Just r) RgnWaitCancel jEnv lEnv vEnv [] cancelRgn st1
        (u, st3) = allocNode 0 TUnit r [uf] (InstWait resR canR) st2
    in (reverse stmtsRev, u, st3)

  public export
  lowerArms : RegionId -> Env joins RegionId -> Env loops RegionId -> Env ctx UOpId ->
              List (Integer, Region tenv sigs cenv ph joins loops ctx gctx retT) ->
              BuildState -> (List (Integer, RegionId), BuildState)
  lowerArms _ _ _ _ [] st = ([], st)
  lowerArms r jEnv lEnv vEnv ((k, arm) :: rest) st =
    let (ar, st1) = buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] arm st
        (ps, st2) = lowerArms r jEnv lEnv vEnv rest st1
    in ((k, ar) :: ps, st2)

  public export
  buildSubRegionSpecs : Maybe RegionId -> RegionKind -> Env joins RegionId -> Env loops RegionId ->
                        Env ctx UOpId -> (pSpecs : List (Ty, OwnershipMode)) ->
                        Region tenv sigs cenv ph joins loops (map Builtin.fst pSpecs ++ ctx) bodyGctx retT ->
                        BuildState -> (RegionId, BuildState)
  buildSubRegionSpecs parentRgn kind jEnv lEnv outerEnv pSpecs body st =
    let rid = st.nextRgn
        st0 = enterChildRegionState kind st
        (pIds, pEnv, st1) = allocParamsEnv rid 0 pSpecs st0
        (bStmts, bTerm, st2) = lowerRegionBody rid jEnv lEnv (appendEnv pEnv outerEnv) [] body st1
        rNode = MkRegionNode rid parentRgn kind pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
    in (rid, st3)

||| Lower an intrinsically typed function to the flat C++-mirror arena with scoped hash-consing.
public export
lowerToArena : TypedFn tenv sigs cenv ph -> FnGraph
lowerToArena fn =
  let rid = initBuild.nextRgn
      st0 = enterRegionState initBuild
      (pIds, pEnv, st1) = allocParamsEnv rid 0 fn.params st0
      (bStmts, bTerm, st2) = lowerRegionBody rid ENil ENil pEnv [] fn.body st1
      rNode = mkRootRegion rid pIds bStmts bTerm
      st3 = finishRegionState rNode st2
  in MkFnGraph fn.fnName fn.params fn.retTy rid (reverse st3.nodesRev) (reverse st3.rgnsRev)

-- Lookup helpers

public export
lookupNode : UOpId -> List UOpNode -> Maybe UOpNode
lookupNode _ [] = Nothing
lookupNode u (n :: ns) = if n.nodeId == u then Just n else lookupNode u ns

public export
lookupRegion : RegionId -> List RegionNode -> Maybe RegionNode
lookupRegion _ [] = Nothing
lookupRegion r (g :: gs) = if g.rgnId == r then Just g else lookupRegion r gs

||| Dominance check on verified acyclic region trees.
public export
dominates : List RegionNode -> RegionId -> RegionId -> Bool
dominates rgns anc cur = go rgns cur
  where
    go : List RegionNode -> RegionId -> Bool
    go [] r = r == anc
    go (_ :: rest) r =
      if r == anc then True
      else case lookupRegion r rgns of
        Nothing => False
        Just rn => case rn.parent of
                     Nothing => False
                     Just p  => go rest p

-- Independent Complete Structural + Type Arena Verifier

public export
data VerifyError
  = ErrInFunction String VerifyError
  | ErrDuplicateFunction String
  | ErrDuplicateSum Nat
  | ErrMissingRegion RegionId
  | ErrMissingNode UOpId
  | ErrDuplicateNodeId UOpId
  | ErrDuplicateRegionId RegionId
  | ErrBadRootRegion RegionId
  | ErrCyclicRegionTree RegionId
  | ErrOrphanRegion RegionId
  | ErrPhaseViolation Phase Op UOpId
  | ErrNonTerminatorAsTerm Op UOpId
  | ErrTerminatorInStmts Op UOpId
  | ErrFloatingStmt Op UOpId
  | ErrDuplicateEffectfulStmt UOpId
  | ErrParamWrongOwner UOpId RegionId RegionId
  | ErrOperandNotDominating UOpId RegionId RegionId
  | ErrUseBeforeDef UOpId UOpId RegionId
  | ErrCyclicPureDag UOpId
  | ErrIsolationBreach RegionId UOpId
  | ErrCyclicJoin RegionId RegionId
  | ErrBadJumpTarget RegionId RegionId
  | ErrJumpArgMismatch RegionId RegionId
  | ErrBadChildRegion RegionId RegionId
  | ErrDuplicateSwitchKey UOpId Integer
  | ErrUntrustedUnreachable UOpId
  | ErrTypeMismatch UOpId String
  | ErrClosureSigMismatch UOpId Nat String

public export
Eq VerifyError where
  ErrInFunction f a == ErrInFunction g b = f == g && a == b
  ErrDuplicateFunction f == ErrDuplicateFunction g = f == g
  ErrDuplicateSum a == ErrDuplicateSum b = a == b
  ErrMissingRegion a == ErrMissingRegion b = a == b
  ErrMissingNode a == ErrMissingNode b = a == b
  ErrDuplicateNodeId a == ErrDuplicateNodeId b = a == b
  ErrDuplicateRegionId a == ErrDuplicateRegionId b = a == b
  ErrBadRootRegion a == ErrBadRootRegion b = a == b
  ErrCyclicRegionTree a == ErrCyclicRegionTree b = a == b
  ErrOrphanRegion a == ErrOrphanRegion b = a == b
  ErrPhaseViolation p1 o1 u1 == ErrPhaseViolation p2 o2 u2 = p1 == p2 && o1 == o2 && u1 == u2
  ErrNonTerminatorAsTerm o1 u1 == ErrNonTerminatorAsTerm o2 u2 = o1 == o2 && u1 == u2
  ErrTerminatorInStmts o1 u1 == ErrTerminatorInStmts o2 u2 = o1 == o2 && u1 == u2
  ErrFloatingStmt o1 u1 == ErrFloatingStmt o2 u2 = o1 == o2 && u1 == u2
  ErrDuplicateEffectfulStmt a == ErrDuplicateEffectfulStmt b = a == b
  ErrParamWrongOwner u1 a1 b1 == ErrParamWrongOwner u2 a2 b2 = u1 == u2 && a1 == a2 && b1 == b2
  ErrOperandNotDominating u1 a1 b1 == ErrOperandNotDominating u2 a2 b2 = u1 == u2 && a1 == a2 && b1 == b2
  ErrUseBeforeDef a1 b1 r1 == ErrUseBeforeDef a2 b2 r2 = a1 == a2 && b1 == b2 && r1 == r2
  ErrCyclicPureDag a == ErrCyclicPureDag b = a == b
  ErrIsolationBreach r1 u1 == ErrIsolationBreach r2 u2 = r1 == r2 && u1 == u2
  ErrCyclicJoin a1 b1 == ErrCyclicJoin a2 b2 = a1 == a2 && b1 == b2
  ErrBadJumpTarget a1 b1 == ErrBadJumpTarget a2 b2 = a1 == a2 && b1 == b2
  ErrJumpArgMismatch a1 b1 == ErrJumpArgMismatch a2 b2 = a1 == a2 && b1 == b2
  ErrBadChildRegion a1 b1 == ErrBadChildRegion a2 b2 = a1 == a2 && b1 == b2
  ErrDuplicateSwitchKey u1 k1 == ErrDuplicateSwitchKey u2 k2 = u1 == u2 && k1 == k2
  ErrUntrustedUnreachable a == ErrUntrustedUnreachable b = a == b
  ErrTypeMismatch u1 s1 == ErrTypeMismatch u2 s2 = u1 == u2 && s1 == s2
  ErrClosureSigMismatch u1 c1 s1 == ErrClosureSigMismatch u2 c2 s2 = u1 == u2 && c1 == c2 && s1 == s2
  _ == _ = False

public export
Show VerifyError where
  show (ErrInFunction fn err) = "@" ++ fn ++ ": " ++ show err
  show (ErrDuplicateFunction fn) = "duplicate function name @" ++ fn ++ " in UIRModule"
  show (ErrDuplicateSum sid) = "duplicate sumId #" ++ show sid ++ " in UIRModule"
  show (ErrMissingRegion r) = "missing region r" ++ show r
  show (ErrMissingNode u) = "missing node v" ++ show u
  show (ErrDuplicateNodeId u) = "duplicate node id v" ++ show u
  show (ErrDuplicateRegionId r) = "duplicate region id r" ++ show r
  show (ErrBadRootRegion r) = "invalid root region r" ++ show r
  show (ErrCyclicRegionTree r) = "cyclic region parent tree at r" ++ show r
  show (ErrOrphanRegion r) = "region r" ++ show r ++ " does not reach root"
  show (ErrPhaseViolation _ o u) = "op " ++ show o ++ " forbidden in phase at v" ++ show u
  show (ErrNonTerminatorAsTerm o u) = "non-terminator " ++ show o ++ " as term at v" ++ show u
  show (ErrTerminatorInStmts o u) = "terminator " ++ show o ++ " inside stmts at v" ++ show u
  show (ErrFloatingStmt o u) = "floating non-pure op " ++ show o ++ " outside stmts at v" ++ show u
  show (ErrDuplicateEffectfulStmt u) = "duplicate statement v" ++ show u
  show (ErrParamWrongOwner u ownR r) = "param v" ++ show u ++ " owned by r" ++ show ownR ++ " listed in r" ++ show r
  show (ErrOperandNotDominating u defR useR) = "v" ++ show u ++ " in r" ++ show defR ++ " does not dominate r" ++ show useR
  show (ErrUseBeforeDef useU defU r) = "v" ++ show useU ++ " uses later stmt v" ++ show defU ++ " in r" ++ show r
  show (ErrCyclicPureDag u) = "cyclic pure DAG through v" ++ show u
  show (ErrIsolationBreach r u) = "isolated region r" ++ show r ++ " references outer v" ++ show u
  show (ErrCyclicJoin fromR toR) = "cyclic jump from r" ++ show fromR ++ " to join r" ++ show toR
  show (ErrBadJumpTarget fromR toR) = "invalid jump from r" ++ show fromR ++ " to r" ++ show toR
  show (ErrJumpArgMismatch fromR toR) = "jump args mismatch from r" ++ show fromR ++ " to r" ++ show toR
  show (ErrBadChildRegion p c) = "bad child region r" ++ show c ++ " under r" ++ show p
  show (ErrDuplicateSwitchKey u k) = "duplicate switch key " ++ show k ++ " at v" ++ show u
  show (ErrUntrustedUnreachable u) = "untrusted unreachable at v" ++ show u
  show (ErrTypeMismatch u msg) = "type error at v" ++ show u ++ ": " ++ msg
  show (ErrClosureSigMismatch u cid msg) = "closure #" ++ show cid ++ " signature mismatch at v" ++ show u ++ ": " ++ msg

checkAll : (a -> Either VerifyError ()) -> List a -> Either VerifyError ()
checkAll _ [] = Right ()
checkAll f (x :: xs) = case f x of
  Left err => Left err
  Right () => checkAll f xs

-- Keep the dense part bounded by node count. A sparse input ID
-- never dictates how much memory verification reserves.
record NodeMap where
  constructor Nodes
  count : Nat
  slots : Vector count (Maybe UOpNode)
  high  : SM.SortedMap UOpId UOpNode

nodeAt : UOpId -> NodeMap -> Maybe UOpNode
nodeAt k (Nodes n slots high) = case checkIndex n k of
  Just i => index1 slots i
  Nothing => SM.lookup k high

-- Each ID is unique before its reduction body can claim a yield type.
-- Keep the original failure order even if both checks would reject.
-- A control target has one declaration and may have many incoming jumps.
-- Record that owner alongside each value body's domain and yield.
-- An update obtains the old element type from the completed node map.
data BodySignature = TransferTarget | IndexBody Nat Ty | UpdateBody UOpId

Bodies : Type
Bodies = SM.SortedMap RegionId BodySignature

bodyResult : NodeMap -> BodySignature -> Maybe Ty
bodyResult _ TransferTarget = Nothing
bodyResult _ (IndexBody _ t) = Just t
bodyResult nodes (UpdateBody buf) = do
  b <- nodeAt buf nodes
  TLArray 1 t <- pure b.ty | _ => Nothing
  Just t

buildNodeMap : List UOpNode -> Either VerifyError (NodeMap, Bodies)
buildNodeMap ns =
  let n = length ns
  in unrestricted (LArray.withArray [<n] Nothing (fillNodes n ns SM.empty SM.empty))
  where
    reject : VerifyError -> (1 arr : LArray [<n] (Maybe UOpNode)) ->
             !* (Either VerifyError (NodeMap, Bodies))
    reject err arr = case LArray.freeze arr of
      MkBang _ => MkBang (Left err)

    fillNodes : (n : Nat) -> List UOpNode -> SM.SortedMap UOpId UOpNode -> Bodies ->
                (1 arr : LArray [<n] (Maybe UOpNode)) -> !* (Either VerifyError (NodeMap, Bodies))
    fillNodes n [] high yields arr = case LArray.freeze arr of
      MkBang slots => MkBang (Right (Nodes n slots high, yields))
    fillNodes n (nd :: rest) high yields arr = case checkIndex n nd.nodeId of
      Just i => case LArray.exchange arr [<i] (Just nd) of
        Just _ # next => reject (ErrDuplicateNodeId nd.nodeId) next
        Nothing # next => register high next
      Nothing => case SM.lookup nd.nodeId high of
        Just _ => reject (ErrDuplicateNodeId nd.nodeId) arr
        Nothing => register (SM.insert nd.nodeId nd high) arr
      where
        bindBody : RegionId -> BodySignature -> SM.SortedMap UOpId UOpNode ->
                   (1 slots : LArray [<n] (Maybe UOpNode)) -> !* (Either VerifyError (NodeMap, Bodies))
        bindBody body sig seen slots = case SM.lookup body yields of
          Just _ => reject (ErrTypeMismatch nd.nodeId "region body has multiple owners") slots
          Nothing => fillNodes n rest seen (SM.insert body sig yields) slots

        register : SM.SortedMap UOpId UOpNode -> (1 slots : LArray [<n] (Maybe UOpNode)) ->
                   !* (Either VerifyError (NodeMap, Bodies))
        register seen slots = case nd.instr of
          InstJoin body => bindBody body TransferTarget seen slots
          InstLoop body => bindBody body TransferTarget seen slots
          InstReduce step body => bindBody body (IndexBody 1 step.stateTy) seen slots
          InstRange _ body => bindBody body (IndexBody 1 TUnit) seen slots
          InstArrayBuild _ body => case nd.ty of
            TArray _ t => bindBody body (IndexBody (length nd.src) t) seen slots
            _ => reject (ErrTypeMismatch nd.nodeId "array build needs an array result") slots
          InstArrayUpdate body => case nd.src of
            [buf, _] => bindBody body (UpdateBody buf) seen slots
            _ => reject (ErrTypeMismatch nd.nodeId "array update needs a buffer and index") slots
          _ => fillNodes n rest seen yields slots

buildRgnMap : List RegionNode -> SM.SortedMap RegionId RegionNode -> Either VerifyError (SM.SortedMap RegionId RegionNode)
buildRgnMap [] acc = Right acc
buildRgnMap (rn :: rs) acc =
  case SM.lookup rn.rgnId acc of
    Just _  => Left (ErrDuplicateRegionId rn.rgnId)
    Nothing => buildRgnMap rs (SM.insert rn.rgnId rn acc)

-- Each row carries its outstanding predecessors and scheduled successors.
-- Keep parallel edges on both sides so a shared suffix is visited just once.
TransferRows : Type
TransferRows = SM.SortedMap RegionId (Nat, List RegionId)

||| Within a verified function only jumps can close a cycle through child
||| entries. Callers can skip this check when their scan found no jumps.
||| This discharges only control transfers, never calls or loop progress.
export
acyclicTransfers : FnGraph -> Bool
acyclicTransfers fg = isJust $ do
  Right (nodes, _) <- pure (buildNodeMap fg.nodes) | _ => Nothing
  rows <- foldlM (schedule nodes) SM.empty fg.regions
  counted <- foldlM (\acc, (_, (_, out)) => foldlM incoming acc out) rows (SM.toList rows)
  let ready = mapMaybe (\(_, (n, out)) => if n == 0 then Just out else Nothing) (SM.toList counted)
  -- Removing one ready row per region succeeds exactly for a DAG.
  foldlM remove (counted, ready) fg.regions
  where
    entry : NodeMap -> List RegionId -> UOpId -> Maybe (List RegionId)
    entry nodes out u = do
      nd <- nodeAt u nodes
      case nd.instr of
        -- Declaring a target or suspending code does not enter its body.
        InstJoin _ => Just out
        InstLoop _ => Just out
        InstLambda _ _ => Just out
        InstMemoDelay _ _ => Just out
        _ => Just (nodeRefRegions nd ++ out)

    schedule : NodeMap -> TransferRows -> RegionNode -> Maybe TransferRows
    schedule nodes rows rn = do
      term <- nodeAt rn.term nodes
      out <- foldlM (entry nodes) (nodeRefRegions term) rn.stmts
      pure (SM.insert rn.rgnId (0, out) rows)

    incoming : TransferRows -> RegionId -> Maybe TransferRows
    incoming rows r = do
      (n, out) <- SM.lookup r rows
      pure (SM.insert r (S n, out) rows)

    Queue : Type
    Queue = (TransferRows, List (List RegionId))

    release : Queue -> RegionId -> Maybe Queue
    release (rows, ready) r = do
      (S n, out) <- SM.lookup r rows | _ => Nothing
      pure (SM.insert r (n, out) rows, if n == 0 then out :: ready else ready)

    remove : Queue -> RegionNode -> Maybe Queue
    remove (_, []) _ = Nothing
    remove (rows, out :: ready) _ = foldlM release (rows, ready) out

buildStmtSet : List RegionNode -> SS.SortedSet UOpId -> Either VerifyError (SS.SortedSet UOpId)
buildStmtSet [] acc = Right acc
buildStmtSet (rn :: rs) acc = do
  acc1 <- addList rn.stmts acc
  buildStmtSet rs acc1
  where
    addList : List UOpId -> SS.SortedSet UOpId -> Either VerifyError (SS.SortedSet UOpId)
    addList [] s = Right s
    addList (u :: us) s =
      if SS.contains u s
        then Left (ErrDuplicateEffectfulStmt u)
        else addList us (SS.insert u s)

buildPosMap : Nat -> List UOpId -> SM.SortedMap UOpId Nat -> SM.SortedMap UOpId Nat
buildPosMap _ [] acc = acc
buildPosMap idx (u :: us) acc = buildPosMap (S idx) us (SM.insert u idx acc)

-- Dispatch compares mathematical values. Each key must have that same
-- meaning after the emitter encodes it at the scrutinee's physical width.
checkSwitchKeys : UOpId -> Ty -> SS.SortedSet Integer -> List (Integer, RegionId) ->
                  Either VerifyError ()
checkSwitchKeys _ _ _ [] = Right ()
checkSwitchKeys u ty seen ((k, _) :: ks) =
  if not (represents ty k) then Left (ErrTypeMismatch u ("switch key " ++ show k ++ " outside " ++ show ty))
  else if SS.contains k seen then Left (ErrDuplicateSwitchKey u k)
  else checkSwitchKeys u ty (SS.insert k seen) ks
  where
    represents : Ty -> Integer -> Bool
    represents TBool x = x == 0 || x == 1
    represents (TInt w s) x = interpBits w s x == x
    represents TChar x = maskBits W32 x == x && isUnicodeScalar64 x
    represents _ _ = False

-- A TRMC destination omits exactly its masked operands. Once the mask
-- runs out, the untouched suffix is already the expected signature.
initializedTys : Bits64 -> List Ty -> Maybe (List Ty)
initializedTys 0 fields = Just fields
initializedTys _ [] = Nothing
initializedTys mask (t :: ts) =
  let rest = initializedTys (shiftR mask 1) ts in
  if (mask .&. 1) == 0 then map (t ::) rest else rest

isIsolatedKind : RegionKind -> Bool
isIsolatedKind RgnUpdateBody = True
isIsolatedKind RgnLambda     = True
isIsolatedKind RgnMemo       = True
isIsolatedKind _             = False

-- Specialization assigns both a slot and a name. Graph transforms preserve
-- names, but may reorder functions or synthesize calls without a slot.
-- Only a standalone graph may have callees outside its signature table.
public export
data Callees
  = Specialized (Nat -> Maybe FnSig)
  | Linked (SM.SortedMap String FnSig)
  | Standalone (SM.SortedMap String FnSig)

public export
record VerifyIndex where
  constructor MkVerifyIndex
  callees : Callees
  sumFields : SM.SortedMap Nat (List (List Ty))

public export
graphSignature : FnGraph -> FnSig
graphSignature fg = MkFnSig fg.fnName fg.params fg.retTy

-- Reverse insertion preserves the first match of the ordered declarations.
public export
indexSignatures : List FnSig -> SM.SortedMap String FnSig
indexSignatures = foldl (\m, sig => SM.insert sig.fnName sig m) SM.empty . reverse

public export
indexSums : List (Nat, List (List Ty)) -> SM.SortedMap Nat (List (List Ty))
indexSums = foldl (\m, (sid, cs) => SM.insert sid cs m) SM.empty . reverse

||| A linked signature table is unambiguous before any call can consult it.
moduleVerifyIndex : List (Nat, List (List Ty)) -> List FnGraph -> Either VerifyError VerifyIndex
moduleVerifyIndex sums fns = do
  fields <- buildSums SM.empty sums
  sigs <- buildSigs SM.empty fns
  Right (MkVerifyIndex (Linked sigs) fields)
  where
    buildSums : SM.SortedMap Nat (List (List Ty)) -> List (Nat, List (List Ty)) ->
                Either VerifyError (SM.SortedMap Nat (List (List Ty)))
    buildSums acc [] = Right acc
    buildSums acc ((sid, cs) :: rest) = case SM.lookup sid acc of
      Just _  => Left (ErrDuplicateSum sid)
      Nothing => buildSums (SM.insert sid cs acc) rest

    buildSigs : SM.SortedMap String FnSig -> List FnGraph ->
                Either VerifyError (SM.SortedMap String FnSig)
    buildSigs acc [] = Right acc
    buildSigs acc (fg :: rest) = case SM.lookup fg.fnName acc of
      Just _  => Left (ErrDuplicateFunction fg.fnName)
      Nothing => buildSigs (SM.insert fg.fnName (graphSignature fg) acc) rest

ctorFieldsAt : VerifyIndex -> Nat -> Nat -> Maybe (List Ty)
ctorFieldsAt ix sid cid = SM.lookup sid ix.sumFields >>= listNth cid

checkCall : Callees -> UOpId -> Nat -> String -> List Ty -> Maybe Ty -> String -> Either VerifyError ()
checkCall targets uid fid nm tys mRet kind = case targets of
  Specialized byId => case byId fid of
    Just sig => if sig.fnName == nm then check sig
                else Left (ErrTypeMismatch uid ("callee #" ++ show fid ++ " does not match @" ++ nm))
    Nothing => Left (ErrTypeMismatch uid ("unknown callee #" ++ show fid ++ " @" ++ nm))
  Linked table => case SM.lookup nm table of
    Just sig => check sig
    Nothing => Left (ErrTypeMismatch uid ("unknown callee @" ++ nm))
  Standalone table => maybe (Right ()) check (SM.lookup nm table)
  where
    check : FnSig -> Either VerifyError ()
    check sig =
      let retOk = case mRet of Nothing => True; Just r => r == sig.retTy
      in if tys == map Builtin.fst sig.params && retOk then Right ()
         else Left (ErrTypeMismatch uid (kind ++ " @" ++ nm ++ " signature mismatch"))

isValueSubRgnKind : RegionKind -> Bool
isValueSubRgnKind RgnLambda     = True
isValueSubRgnKind RgnMemo       = True
isValueSubRgnKind RgnArrayBody  = True
isValueSubRgnKind RgnRangeBody  = True
isValueSubRgnKind RgnReduceBody = True
isValueSubRgnKind RgnUpdateBody = True
isValueSubRgnKind _             = False

-- A value body resets the jump environment and return contract. Its
-- branches, joins and loops all inherit the same result destination.
record RegionScope where
  constructor InRegion
  kind : RegionKind
  path : List RegionId
  destination : RegionId
  returns : Maybe Ty

Scopes : Type
Scopes = SM.SortedMap RegionId RegionScope

-- Most operands are local. A strict fold would visit every ancestor.
dominatesScope : RegionId -> RegionId -> RegionScope -> Bool
dominatesScope root ancestor scope = ancestor == root || onPath scope.path
  where
    onPath : List RegionId -> Bool
    onPath [] = False
    onPath (r :: rs) = if r == ancestor then True else onPath rs

checkAllReachesRoot : SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> Ty ->
                      NodeMap -> Bodies -> List RegionNode -> Either VerifyError Scopes
checkAllReachesRoot rgnMap rgnCount root retTy nodes yields =
  goAll (SM.insert root (InRegion RgnFnBody [root] root (Just retTy)) SM.empty)
  where
    extend : Scopes -> RegionScope -> List RegionNode -> Scopes
    extend verified _ [] = verified
    extend verified parent (rn :: rs) =
      let path = rn.rgnId :: parent.path
          scope = if isValueSubRgnKind rn.kind
                     then InRegion rn.kind path rn.rgnId (SM.lookup rn.rgnId yields >>= bodyResult nodes)
                     else InRegion rn.kind path parent.destination parent.returns
      in extend (SM.insert rn.rgnId scope verified) scope rs

    walk : Nat -> Scopes -> SS.SortedSet RegionId -> List RegionNode -> RegionId ->
           Either VerifyError Scopes
    walk Z _ _ _ c = Left (ErrCyclicRegionTree c)
    walk (S k) verified seen trail c =
      case SM.lookup c verified of
        Just parent => Right (extend verified parent trail)
        Nothing => if SS.contains c seen then Left (ErrCyclicRegionTree c)
          else case SM.lookup c rgnMap of
            Nothing => Left (ErrMissingRegion c)
            Just rn => case rn.parent of
              Nothing => Left (ErrOrphanRegion c)
              Just p  => walk k verified (SS.insert c seen) (rn :: trail) p

    goAll : Scopes -> List RegionNode -> Either VerifyError Scopes
    goAll verified [] = Right verified
    goAll verified (rn :: rest) = do
      next <- walk (S rgnCount) verified SS.empty [] rn.rgnId
      goAll next rest

-- Shared single- and cross-function closure-family consistency checker

ClosFamState : Type
ClosFamState = (List Ty, Maybe (List OwnershipMode), Maybe Ty)

lookupCalleeRetFrom : Callees -> Nat -> String -> Maybe Ty
lookupCalleeRetFrom callees fid nm = case callees of
  Specialized byId => map (.retTy) (byId fid)
  Linked table     => map (.retTy) (SM.lookup nm table)
  Standalone table => map (.retTy) (SM.lookup nm table)

buildChildRgnMapFor : List RegionNode -> SM.SortedMap RegionId (List RegionNode)
buildChildRgnMapFor = foldl addChild SM.empty
  where
    addChild : SM.SortedMap RegionId (List RegionNode) -> RegionNode ->
               SM.SortedMap RegionId (List RegionNode)
    addChild m rn = case rn.parent of
      Nothing => m
      Just p  => SM.insert p (rn :: fromMaybe [] (SM.lookup p m)) m

mergeClosRetTy : UOpId -> Nat -> Maybe Ty -> Maybe Ty -> Either VerifyError (Maybe Ty)
mergeClosRetTy _   _   Nothing   r2        = Right r2
mergeClosRetTy _   _   (Just r1) Nothing   = Right (Just r1)
mergeClosRetTy uid cid (Just r1) (Just r2) =
  if r1 == r2 then Right (Just r1)
  else Left (ErrClosureSigMismatch uid cid
         ("return type " ++ show r2 ++ " disagrees with " ++ show r1))

mergeClosModesList : UOpId -> Nat -> List OwnershipMode -> List OwnershipMode -> Either VerifyError (List OwnershipMode)
mergeClosModesList _   _   []        []        = Right []
mergeClosModesList uid cid (m1 :: a) (m2 :: b) =
  case mergeArgMode m1 m2 of
    Left msg => Left (ErrClosureSigMismatch uid cid msg)
    Right m  => map (m ::) (mergeClosModesList uid cid a b)
mergeClosModesList uid cid _         _         =
  Left (ErrClosureSigMismatch uid cid "closure explicit param mode arity mismatch")

mergeClosModes : UOpId -> Nat -> Maybe (List OwnershipMode) -> Maybe (List OwnershipMode) ->
                 Either VerifyError (Maybe (List OwnershipMode))
mergeClosModes _   _   Nothing   ms2       = Right ms2
mergeClosModes _   _   (Just ms1) Nothing  = Right (Just ms1)
mergeClosModes uid cid (Just ms1) (Just ms2) = map Just (mergeClosModesList uid cid ms1 ms2)

mergeClosFamily : UOpId -> Nat -> List Ty -> Maybe (List OwnershipMode) -> Maybe Ty ->
                  SM.SortedMap Nat ClosFamState -> Either VerifyError (SM.SortedMap Nat ClosFamState)
mergeClosFamily uid cid argTys mModes mRet cmap =
  case SM.lookup cid cmap of
    Nothing => Right (SM.insert cid (argTys, mModes, mRet) cmap)
    Just (prevArgs, prevModes, prevRet) =>
      if prevArgs /= argTys
        then Left (ErrClosureSigMismatch uid cid
               ("arg types " ++ show argTys ++ " disagree with " ++ show prevArgs))
        else do
          modes' <- mergeClosModes uid cid prevModes mModes
          ret'   <- mergeClosRetTy uid cid prevRet mRet
          Right (SM.insert cid (prevArgs, modes', ret') cmap)

inferLambdaRetWith : Callees -> NodeMap -> SM.SortedMap RegionId RegionNode ->
                     SM.SortedMap RegionId (List RegionNode) -> Nat -> Nat -> RegionId ->
                     Either VerifyError (Maybe Ty)
inferLambdaRetWith callees nodeMap rgnMap childMap rgnCount cid lamR =
  case SM.lookup lamR rgnMap of
    Nothing    => Left (ErrMissingRegion lamR)
    Just lamRn => walk (S rgnCount) [lamRn] Nothing
  where
    termRet : RegionNode -> Either VerifyError (Maybe Ty)
    termRet rn = case nodeAt rn.term nodeMap of
      Nothing => Left (ErrMissingNode rn.term)
      Just tn => case tn.instr of
        InstReturn => case tn.src of
          []   => Right (Just TUnit)
          [rv] => case nodeAt rv nodeMap of
            Nothing   => Left (ErrMissingNode rv)
            Just rvNd => Right (Just rvNd.ty)
          _ => Left (ErrTypeMismatch tn.nodeId "return expects 0 or 1 val")
        InstTailCall fid nm => Right (lookupCalleeRetFrom callees fid nm)
        _ => Right Nothing

    walk : Nat -> List RegionNode -> Maybe Ty -> Either VerifyError (Maybe Ty)
    walk _     []          acc = Right acc
    walk Z     _           acc = Right acc
    walk (S k) (rn :: stk) acc = do
      rTy  <- termRet rn
      acc1 <- mergeClosRetTy rn.term cid acc rTy
      let kids = filter (\c => not (isValueSubRgnKind c.kind))
                   (fromMaybe [] (SM.lookup rn.rgnId childMap))
      walk k (kids ++ stk) acc1

hasClosNodeIn : List UOpNode -> Bool
hasClosNodeIn [] = False
hasClosNodeIn (nd :: ns) = case nd.instr of
  InstLambda _ _ => True
  InstApply      => True
  _              => hasClosNodeIn ns

checkFnClosuresWith : Callees -> FnGraph -> NodeMap ->
                      SM.SortedMap RegionId RegionNode -> Nat ->
                      SM.SortedMap Nat ClosFamState ->
                      Either VerifyError (SM.SortedMap Nat ClosFamState)
checkFnClosuresWith callees fg nodeMap rgnMap rgnCount cmap0 =
  if not (hasClosNodeIn fg.nodes) then Right cmap0
  else go (buildChildRgnMapFor fg.regions) cmap0 fg.nodes
  where
    srcTysClos : List UOpId -> Either VerifyError (List Ty)
    srcTysClos [] = Right []
    srcTysClos (u :: us) = case nodeAt u nodeMap of
      Nothing => Left (ErrMissingNode u)
      Just n  => map (n.ty ::) (srcTysClos us)

    paramSpecsClos : List UOpId -> Either VerifyError (List (Ty, OwnershipMode))
    paramSpecsClos [] = Right []
    paramSpecsClos (u :: us) = case nodeAt u nodeMap of
      Nothing => Left (ErrMissingNode u)
      Just n  => case n.instr of
        InstParam _ m => map ((n.ty, m) ::) (paramSpecsClos us)
        _             => Left (ErrTypeMismatch n.nodeId "expected param node in lambda region")

    go : SM.SortedMap RegionId (List RegionNode) -> SM.SortedMap Nat ClosFamState ->
         List UOpNode -> Either VerifyError (SM.SortedMap Nat ClosFamState)
    go _ cmap [] = Right cmap
    go childMap cmap (nd :: rest) = case nd.instr of
      InstLambda cid lamR => do
        if nd.ty /= TClosure cid
          then Left (ErrClosureSigMismatch nd.nodeId cid
                 ("lambda result type " ++ show nd.ty ++ " != " ++ show (TClosure cid)))
          else Right ()
        lamRn <- case SM.lookup lamR rgnMap of
          Nothing => Left (ErrMissingRegion lamR)
          Just r  => Right r
        parSpecs <- paramSpecsClos lamRn.params
        capTys   <- srcTysClos nd.src
        let nPar = length parSpecs
        let nCap = length capTys
        if nPar < nCap
          then Left (ErrClosureSigMismatch nd.nodeId cid
                 ("lambda region r" ++ show lamR ++ " has fewer params than captures"))
          else Right ()
        let (argSpecs, trailingCapSpecs) = splitAt (minus nPar nCap) parSpecs
        let argTys       = map Builtin.fst argSpecs
        let argModes     = map Builtin.snd argSpecs
        let trailingCaps = map Builtin.fst trailingCapSpecs
        if trailingCaps /= capTys
          then Left (ErrClosureSigMismatch nd.nodeId cid
                 ("lambda capture types " ++ show capTys ++ " do not match region params " ++ show trailingCaps))
          else Right ()
        mRet  <- inferLambdaRetWith callees nodeMap rgnMap childMap rgnCount cid lamR
        cmap1 <- mergeClosFamily nd.nodeId cid argTys (Just argModes) mRet cmap
        go childMap cmap1 rest
      InstApply => do
        tys <- srcTysClos nd.src
        case tys of
          (TClosure cid :: argTys) => do
            cmap1 <- mergeClosFamily nd.nodeId cid argTys Nothing (Just nd.ty) cmap
            go childMap cmap1 rest
          _ => Left (ErrTypeMismatch nd.nodeId "apply expects closure")
      _ => go childMap cmap rest

||| Cross-function closure-family consistency check across all functions in a
||| module: merges every `closId`'s runtime arg types, return type, and
||| explicit-parameter `OwnershipMode` compatibility (`Unique` vs `Owned`/`Borrow`).
public export
verifyFnClosures : List FnGraph -> Either VerifyError ()
verifyFnClosures fns =
  let callees = Linked (indexSignatures (map graphSignature fns))
  in go callees SM.empty fns
  where
    go : Callees -> SM.SortedMap Nat ClosFamState -> List FnGraph -> Either VerifyError ()
    go _ _ [] = Right ()
    go callees cmap (fg :: rest) =
      if not (hasClosNodeIn fg.nodes) then go callees cmap rest
      else case (buildRgnMap fg.regions SM.empty, buildNodeMap fg.nodes) of
        (Left e, _) => Left (ErrInFunction fg.fnName e)
        (_, Left e) => Left (ErrInFunction fg.fnName e)
        (Right rgnMap, Right (nodeMap, _)) =>
          case checkFnClosuresWith callees fg nodeMap rgnMap (length fg.regions) cmap of
            Left e      => Left (ErrInFunction fg.fnName e)
            Right cmap1 => go callees cmap1 rest

||| Only the verifier can certify this exact graph against this index.
export
data CheckedFn : (0 ph : Phase) -> (0 ix : VerifyIndex) -> (0 fg : FnGraph) -> Type where
  Checked : CheckedFn ph ix fg

||| Standalone clients retain the graph without retaining the whole index.
public export
record VerifiedFn where
  constructor MkVerifiedFn
  verifiedPhase : Phase
  graph         : FnGraph
  0 index       : VerifyIndex
  0 checked     : CheckedFn verifiedPhase index graph

-- The guard is an ordered source event. A floating integer division is
-- defined only where its divisor is known nonzero. An unchecked demand
-- is malformed IR, not a new source crash.
data DivisorFact
  = LiteralBits Width Integer
  | PassedNonZero
  | SelectedArm (List (Integer, RegionId)) RegionId RegionId

nonzero : DivisorFact -> Bool
nonzero (LiteralBits w n) = not (maskBits w n == 0)
nonzero PassedNonZero = True
nonzero (SelectedArm cases def arm) = not (dispatch 0 cases def == arm)

-- The observation for a literal is its width-normalized bit pattern. A
-- switch observes its mathematical scrutinee through the actual dispatch.
0 observed : Integer -> DivisorFact -> Type
observed x (LiteralBits w n) = x = maskBits w n
observed x PassedNonZero = Not (x = 0)
observed x (SelectedArm cases def arm) = dispatch x cases def = arm

0 excludesZero : (f : DivisorFact) -> nonzero f = True -> observed x f -> Not (x = 0)
excludesZero (LiteralBits w n) ok eq Refl =
  let bad : (not (maskBits w n == 0) = True) = ok
  in absurd (replace {p = \v => not (v == the Integer 0) = True} (sym eq) bad)
excludesZero PassedNonZero _ ok eq = ok eq
excludesZero (SelectedArm cases def arm) ok eq Refl =
  UOp.Switch.apart (dispatch 0 cases def) arm ok eq

-- A guard proves both its result and the unchanged SSA operand. Stop at
-- the current demand, never at the floating recipe's lexical home.
guardBefore : NodeMap -> UOpId -> (UOpNode -> Bool) -> List UOpId -> Bool
guardBefore _ _ _ [] = False
guardBefore nodes d stop (i :: rest) = case nodeAt i nodes of
  Nothing => False
  Just n => if stop n then False else
    case n.instr of
      InstGuard k _ _ => case guardCondition k n.src of
        Just (v, NonZeroInt) => if i == d || v == d then nonzero PassedNonZero else later
        _ => later
      _ => later
  where
    later : Bool
    later = guardBefore nodes d stop rest

divisorReady : NodeMap -> SM.SortedMap RegionId RegionNode ->
               RegionNode -> List RegionId -> UOpId -> UOpId -> Bool
divisorReady nodes regions rn path use d =
  literal || guardBefore nodes d (\n => n.nodeId == use) rn.stmts ||
  inherited rn (drop 1 path)
  where
    literal : Bool
    literal = case nodeAt d nodes of
      Just n => case n.instr of
        InstConst (CBits w _ v) => nonzero (LiteralBits w v)
        _ => False
      Nothing => False

    selected : RegionNode -> RegionNode -> Bool
    selected child parent = case (child.kind, nodeAt parent.term nodes) of
      (RgnSwitchArm, Just n) => case n.instr of
        InstSwitch arms def => n.src == [d] && nonzero (SelectedArm arms def child.rgnId)
        _ => False
      _ => False

    -- Iteration enters during an owning statement. Joins, loops, switch
    -- arms and wait outcomes transfer only after their parent's statements.
    inherited : RegionNode -> List RegionId -> Bool
    inherited _ [] = False
    inherited child (p :: ps) = case SM.lookup p regions of
      Nothing => False
      Just parent =>
        let enters = \n => isValueSubRgnKind child.kind && elem child.rgnId (childRegionsOfNode n)
        in not (isIsolatedKind child.kind) &&
           (selected child parent || guardBefore nodes d enters parent.stmts || inherited parent ps)

isDivision : UOpNode -> Bool
isDivision n = case n.instr of
  InstAlu op => aluRequiresNonZero op
  _ => False

-- These builtins may float even when the producer scheduled a later slot.
floatingBuiltin : UOpNode -> Bool
floatingBuiltin n = case n.instr of
  InstExtCall sid nm => maybe False (extCanHashCons . builtinExtSym) (resolveBuiltinSym sid nm)
  _ => False

-- In an activation the statements run in order. A first demand follows
-- its entire floating operand DAG. The accepted set is deliberately local
-- to this region. No branch, join or new loop iteration borrows it.
checkDemands : NodeMap -> SM.SortedMap RegionId RegionNode -> Scopes ->
               List UOpNode -> RegionNode -> Either VerifyError ()
checkDemands nodes regions scopes inventory rn = do
  Just scope <- pure (SM.lookup rn.rgnId scopes) | Nothing => Left (ErrMissingRegion rn.rgnId)
  _ <- foldlM (demand scope) SS.empty (rn.stmts ++ [rn.term])
  Right ()
  where
    Queue : Type
    Queue = (SS.SortedSet UOpId, List UOpId)

    -- Each ID is queued once. Each removal consumes one inventory entry.
    push : Queue -> UOpId -> Queue
    push q@(seen, pending) u =
      if SS.contains u seen then q else (SS.insert u seen, u :: pending)

    visit : RegionScope -> UOpId -> List UOpNode -> Queue -> Either VerifyError (SS.SortedSet UOpId)
    visit _ _ _ (seen, []) = Right seen
    visit _ _ [] (_, u :: _) = Left (ErrMissingNode u)
    visit scope use (_ :: rest) (seen, u :: pending) = do
      Just n <- pure (nodeAt u nodes) | Nothing => Left (ErrMissingNode u)
      case n.src of
        [_, d] => if isDivision n && not (divisorReady nodes regions rn scope.path use d)
          then Left (ErrTypeMismatch u ("divisor v" ++ show d ++ " not established nonzero at demand v" ++ show use))
          else Right ()
        _ => Right ()
      let next = if u == use || opRole n.op == RolePure || floatingBuiltin n
                    then foldl push (seen, pending) n.src else (seen, pending)
      visit scope use rest next

    demand : RegionScope -> SS.SortedSet UOpId -> UOpId -> Either VerifyError (SS.SortedSet UOpId)
    demand scope seen u = visit scope u inventory (SS.insert u seen, [u])

||| Complete independent structural + type verifier for flat arena graphs.
checkFnAt : (ph : Phase) -> (ix : VerifyIndex) -> (fg : FnGraph) ->
            SM.SortedMap Nat ClosFamState ->
            Either VerifyError (CheckedFn ph ix fg, SM.SortedMap Nat ClosFamState)
checkFnAt ph ix fg families = do
  -- 1. Parse flat arenas into O(log N) maps once while checking unique IDs
  rgnMap  <- buildRgnMap fg.regions SM.empty
  -- Root region must exist with parent = Nothing and kind = RgnFnBody
  case SM.lookup fg.root rgnMap of
    Nothing => Left (ErrMissingRegion fg.root)
    Just rootRn =>
      if rootRn.parent == Nothing && rootRn.kind == RgnFnBody
        then Right ()
        else Left (ErrBadRootRegion fg.root)
  (nodeMap, yields) <- buildNodeMap fg.nodes
  let rgnCount = length fg.regions
  let nodeCount = nodeMap.count
  -- 2. Every region reaches root with zero cycles and zero orphans
  scopes <- checkAllReachesRoot rgnMap rgnCount fg.root fg.retTy nodeMap yields fg.regions
  -- 3. Unique statements across all regions + every RoleStmt scheduled
  stmtSet <- buildStmtSet fg.regions SS.empty
  -- 4. Pure DAG acyclicity check (3-color DFS threading visited SortedSet -> O((|V|+|E|) log |V|))
  _ <- checkAllPure nodeMap (S nodeCount) SS.empty fg.nodes
  -- 5. Check every node (phase, scheduling, types, dominance, isolation, children)
  checkAll (checkNode nodeMap rgnMap scopes stmtSet) fg.nodes
  -- 6. Check every region (params, stmts causal order, terminator, jumps)
  checkAll (checkRegion nodeMap rgnMap scopes yields) fg.regions
  -- At input, before demand can be trimmed or the guard discharged by a zone.
  if ph == PhPreDefunc && any isDivision fg.nodes
    then checkAll (checkDemands nodeMap rgnMap scopes fg.nodes) fg.regions
    else Right ()
  -- 7. Check closure-family signature & mode consistency across all OpLambda & OpApply nodes
  next <- checkFnClosuresWith ix.callees fg nodeMap rgnMap rgnCount families
  Right (Checked, next)
  where
    mutual
      checkPureAcyclic : NodeMap -> Nat ->
                         SS.SortedSet UOpId -> SS.SortedSet UOpId -> UOpId ->
                         Either VerifyError (SS.SortedSet UOpId)
      checkPureAcyclic _ Z _ _ u = Left (ErrCyclicPureDag u)
      checkPureAcyclic nodeMap (S k) stack done u =
        if SS.contains u done then Right done
        else if SS.contains u stack then Left (ErrCyclicPureDag u)
        else case nodeAt u nodeMap of
          Nothing => Left (ErrMissingNode u)
          Just nd =>
            if opRole nd.op /= RolePure then Right (SS.insert u done)
            else do
              done' <- checkPureList nodeMap k (SS.insert u stack) done nd.src
              Right (SS.insert u done')

      checkPureList : NodeMap -> Nat ->
                      SS.SortedSet UOpId -> SS.SortedSet UOpId -> List UOpId ->
                      Either VerifyError (SS.SortedSet UOpId)
      checkPureList _ _ _ done [] = Right done
      checkPureList nodeMap k stack done (u :: us) = do
        done1 <- checkPureAcyclic nodeMap k stack done u
        checkPureList nodeMap k stack done1 us

      checkAllPure : NodeMap -> Nat ->
                     SS.SortedSet UOpId -> List UOpNode ->
                     Either VerifyError (SS.SortedSet UOpId)
      checkAllPure _ _ done [] = Right done
      checkAllPure nodeMap k done (nd :: ns) =
        if opRole nd.op /= RolePure then checkAllPure nodeMap k done ns
        else do
          done1 <- checkPureAcyclic nodeMap k SS.empty done nd.nodeId
          checkAllPure nodeMap k done1 ns

    checkChild : SM.SortedMap RegionId RegionNode -> RegionId -> RegionKind -> RegionId -> Either VerifyError ()
    checkChild rgnMap parentR expectedKind childR =
      case SM.lookup childR rgnMap of
        Nothing => Left (ErrMissingRegion childR)
        Just rn =>
          if rn.parent == Just parentR && rn.kind == expectedKind
            then Right ()
            else Left (ErrBadChildRegion parentR childR)

    srcTys : NodeMap -> List UOpId -> Either VerifyError (List Ty)
    srcTys _ [] = Right []
    srcTys nodeMap (u :: us) = do
      nd <- case nodeAt u nodeMap of
              Nothing => Left (ErrMissingNode u)
              Just n  => Right n
      rest <- srcTys nodeMap us
      Right (nd.ty :: rest)

    checkAccess : UOpNode -> List Ty -> Either VerifyError ()
    checkAccess nd tys = case viewBufferAccess nd.instr nd.ty (zip tys nd.src) of
      Just _ => Right ()
      Nothing => Left (ErrTypeMismatch nd.nodeId
        (opName nd.op ++ " cannot access " ++ show tys ++ " with result " ++ show nd.ty))

    checkNodeTypes : NodeMap -> SM.SortedMap RegionId RegionNode ->
                     Maybe Ty -> UOpNode -> List Ty -> Either VerifyError ()
    checkNodeTypes nodeMap rgnMap returns nd tys =
      case nd.instr of
        InstConst c =>
          if not (isNil tys) || nd.ty /= constTy c then Left (ErrTypeMismatch nd.nodeId "const type mismatch")
          else case c of
            CAtom sid cid => case ctorFieldsAt ix sid cid of
              Just [] => Right ()
              _ => Left (ErrTypeMismatch nd.nodeId ("atom " ++ show sid ++ "." ++ show cid ++ " requires a nullary constructor"))
            _ => Right ()
        InstParam _ _ =>
          if isNil tys then Right () else Left (ErrTypeMismatch nd.nodeId "param must take 0 srcs")
        InstAlu aop =>
          if aluTypesOk aop tys nd.ty then Right ()
          else Left (ErrTypeMismatch nd.nodeId ("bad alu types for " ++ show aop))
        InstCast cop =>
          case tys of
            [tIn] => if castTypesOk cop tIn nd.ty then Right ()
                     else Left (ErrTypeMismatch nd.nodeId ("bad cast " ++ show cop))
            _ => Left (ErrTypeMismatch nd.nodeId "cast expects 1 operand")
        InstWhere =>
          case tys of
            [TBool, t1, t2] => if t1 == t2 && nd.ty == t1 then Right ()
                               else Left (ErrTypeMismatch nd.nodeId "where branch types mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "where expects (bool, a, a)")
        InstGuard gk _ _ =>
          if guardTypesOk gk tys nd.ty then Right ()
          else Left (ErrTypeMismatch nd.nodeId ("bad guard types for " ++ show gk))
        InstJoin jr => checkChild rgnMap nd.home RgnJoin jr
        InstLoop lr => checkChild rgnMap nd.home RgnLoop lr
        InstSwitch arms defR => do
          case tys of
            [st] => if isScrutTyBool st then checkSwitchKeys nd.nodeId st SS.empty arms
                    else Left (ErrTypeMismatch nd.nodeId "switch scrutinee must be int/bool/char")
            _ => Left (ErrTypeMismatch nd.nodeId "switch expects 1 scrutinee")
          checkAll (\(_, ar) => checkChild rgnMap nd.home RgnSwitchArm ar) arms
          checkChild rgnMap nd.home RgnSwitchArm defR
        InstWait resR canR => do
          case tys of
            [THandle] => Right ()
            _ => Left (ErrTypeMismatch nd.nodeId "wait expects handle")
          checkChild rgnMap nd.home RgnWaitResume resR
          checkChild rgnMap nd.home RgnWaitCancel canR
        InstCon sid cid hmask => do
          if not (isStaticCellFlag nd.flags) then Right ()
            else if hmask /= 0 then Left (ErrTypeMismatch nd.nodeId "static constructor has uninitialized fields")
            else checkAll (\u => case nodeAt u nodeMap of
              Just src => if isImmortalVal src then Right ()
                else Left (ErrTypeMismatch nd.nodeId ("static constructor depends on dynamic v" ++ show u))
              Nothing => Left (ErrMissingNode u)) nd.src
          if hmask /= 0 && not (allowedInPhase ph OpHole)
            then Left (ErrPhaseViolation ph OpHole nd.nodeId)
            else Right ()
          Just allF <- pure (ctorFieldsAt ix sid cid)
            | Nothing => Left (ErrTypeMismatch nd.nodeId "unknown sum/ctor in con")
          Just expectedSrc <- pure (initializedTys hmask allF)
            | Nothing => Left (ErrTypeMismatch nd.nodeId "hole mask exceeds constructor arity")
          if tys == expectedSrc && nd.ty == TSum sid
            then Right ()
            else Left (ErrTypeMismatch nd.nodeId
                 ("constructor " ++ show sid ++ "." ++ show cid ++
                  " expects " ++ show expectedSrc ++ " -> " ++ show (TSum sid) ++
                  ", got " ++ show tys ++ " -> " ++ show nd.ty ++
                  " from " ++ show nd.src))
        InstField sid cid fidx =>
          case (tys, ctorFieldsAt ix sid cid >>= listNth fidx) of
            ([TSum s'], Just fty) =>
              if s' == sid && nd.ty == fty then Right ()
              else Left (ErrTypeMismatch nd.nodeId "field projection type mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "invalid field projection")
        InstTag =>
          case tys of
            [TSum _] => if nd.ty == TInt W32 Unsigned then Right ()
                        else Left (ErrTypeMismatch nd.nodeId "tag must return u32")
            _ => Left (ErrTypeMismatch nd.nodeId "tag expects sum")
        InstLambda _ lamR => checkChild rgnMap nd.home RgnLambda lamR
        InstApply =>
          case tys of
            (TClosure _ :: _) => Right ()
            _ => Left (ErrTypeMismatch nd.nodeId "apply expects closure")
        InstMemoDelay _ memoR => checkChild rgnMap nd.home RgnMemo memoR
        InstMemoForce _ _ =>
          case tys of
            [TMemo a] => if nd.ty == a then Right ()
                         else Left (ErrTypeMismatch nd.nodeId "memo_force return mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "memo_force expects memo")
        InstArrayBuild rk bR => do
          checkChild rgnMap nd.home RgnArrayBody bR
          case nd.ty of
            TArray rk' _ =>
              if rk == rk' && length tys == rk && all (== TInt W64 Signed) tys then Right ()
              else Left (ErrTypeMismatch nd.nodeId "array_build rank/extents mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "array_build must return TArray")
        InstArrayIndex =>
          case tys of
            (TArray rk elemT :: idxs) =>
              if length idxs == rk && all (== TInt W64 Signed) idxs && nd.ty == elemT then Right ()
              else Left (ErrTypeMismatch nd.nodeId "array_index rank/elem mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "array_index expects TArray")
        InstArrayView outRk =>
          case (tys, nd.ty) of
            (TArray _ elemT :: rest, TArray outRk' elemT') =>
              if outRk == outRk' && elemT == elemT' && length rest == S (outRk + outRk) && all (== TInt W64 Signed) rest
                then Right ()
                else Left (ErrTypeMismatch nd.nodeId "array_view rank/stride mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "array_view type mismatch")
        InstRange _ bR => do
          checkChild rgnMap nd.home RgnRangeBody bR
          if tys == [TInt W64 Signed] && nd.ty == TUnit
            then Right ()
            else Left (ErrTypeMismatch nd.nodeId "range expects i64 extent and unit result")
        InstReduce _ _ => do
          Just red <- pure (viewReduction nd)
            | Nothing => Left (ErrTypeMismatch nd.nodeId "invalid reduction step, arity or result")
          checkChild rgnMap nd.home RgnReduceBody red.bodyId
          if tys == [TInt W64 Signed, red.accTy] then Right ()
             else Left (ErrTypeMismatch nd.nodeId "reduce expects (i64, acc)")
        InstBarrier _ => Right ()
        InstAlloc _ =>
          if tys == [TInt W64 Signed] then Right ()
          else Left (ErrTypeMismatch nd.nodeId "alloc expects i64 count")
        InstLoad _ => checkAccess nd tys
        InstStore _ => checkAccess nd tys
        InstExchange _ _ => checkAccess nd tys
        InstArrayUpdate uR => do
          checkChild rgnMap nd.home RgnUpdateBody uR
          case tys of
            [TLArray 1 _, TInt W64 Signed] => Right ()
            _ => Left (ErrTypeMismatch nd.nodeId "array_update expects (larr, i64)")
        InstShuffle _ =>
          case tys of
            [valT, TInt _ _] =>
              if nd.ty == valT then Right () else Left (ErrTypeMismatch nd.nodeId "shuffle result type must match value")
            _ => Left (ErrTypeMismatch nd.nodeId "shuffle expects (val, laneOrMask)")
        InstAsyncCopy _ =>
          if length tys >= 3 && nd.ty == THandle then Right ()
          else Left (ErrTypeMismatch nd.nodeId "async_copy expects >= 3 operands and returns handle")
        InstDup =>
          if length tys == 1 then Right () else Left (ErrTypeMismatch nd.nodeId "dup expects 1 arg")
        InstDrop dk =>
          case (dk, tys) of
            (DropToken, [TReuseTok])      => Right ()
            (DropMaybeToken, [TReuseTok]) => Right ()
            (DropToken, _)                => Left (ErrTypeMismatch nd.nodeId "drop.token expects reuse_tok")
            (DropMaybeToken, _)           => Left (ErrTypeMismatch nd.nodeId "drop.maybe_token expects reuse_tok")
            (_, [_])                      => Right ()
            _                             => Left (ErrTypeMismatch nd.nodeId "drop expects 1 arg")
        InstIsUnique =>
          if length tys == 1 && nd.ty == TBool then Right ()
          else Left (ErrTypeMismatch nd.nodeId "is_unique expects 1 arg -> bool")
        InstReset =>
          case tys of
            [TSum _] => if nd.ty == TReuseTok then Right ()
                        else Left (ErrTypeMismatch nd.nodeId "reset must return reuse_tok")
            _ => Left (ErrTypeMismatch nd.nodeId "reset expects sum cell")
        InstReuse sid cid _ =>
          case (tys, ctorFieldsAt ix sid cid) of
            (TReuseTok :: fTys, Just expF) =>
              if fTys == expF && nd.ty == TSum sid then Right ()
              else Left (ErrTypeMismatch nd.nodeId "reuse field types mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "reuse expects (reuse_tok, fields...)")
        InstHole HoleRoot =>
          case nd.ty of
            THolePtr _ => if isNil tys then Right () else Left (ErrTypeMismatch nd.nodeId "hole.root takes 0 args")
            _ => Left (ErrTypeMismatch nd.nodeId "hole.root must return THolePtr")
        InstHole (HoleField _) =>
          case (tys, nd.ty) of
            ([TSum _], THolePtr _) => Right ()
            _ => Left (ErrTypeMismatch nd.nodeId "hole.field expects sum -> THolePtr")
        InstHole HoleFill =>
          case tys of
            [THolePtr a, v] => if a == v && nd.ty == TUnit then Right ()
                               else Left (ErrTypeMismatch nd.nodeId "hole.fill type mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "hole.fill expects (THolePtr a, a)")
        InstHole HoleTake =>
          case tys of
            [THolePtr a] => if nd.ty == a then Right ()
                            else Left (ErrTypeMismatch nd.nodeId "hole.take type mismatch")
            _ => Left (ErrTypeMismatch nd.nodeId "hole.take expects THolePtr a")
        InstFrameOp fk n =>
          let addr = \t => if t == TInt W64 Signed then Just () else Nothing
          in case frameAccess addr fk n nd.ty tys of
               Just _ => Right ()
               Nothing => Left (ErrTypeMismatch nd.nodeId ("invalid frame." ++ frameKindName fk ++ " signature"))
        InstCall fid nm => checkCall ix.callees nd.nodeId fid nm tys (Just nd.ty) "call"
        InstTailCall fid nm =>
          checkCall ix.callees nd.nodeId fid nm tys returns "tail_call"
        InstExtCall sid nm =>
          let matchTy : Ty -> Ty -> Bool
              matchTy a e =
                a == e
                || (case (a, e) of (TIOArray _, TIOArray TUnit) => True; _ => False)
                || ((a == TInt W64 Signed || a == THandle) && (e == TInt W64 Signed || e == THandle))
                || ((a == TInt W32 Signed || a == TChar) && (e == TInt W32 Signed || e == TChar))
              matchList : List Ty -> List Ty -> Bool
              matchList [] [] = True
              matchList (x :: xs) (y :: ys) = matchTy x y && matchList xs ys
              matchList _ _ = False
              checkBuiltin : BuiltinSym -> Either VerifyError ()
              checkBuiltin bs =
                let sym    = builtinExtSym bs
                    expTys = map Builtin.fst (extCallParamSpecs bs (length tys))
                in if matchList tys expTys && matchTy nd.ty sym.ret then Right ()
                   else Left (ErrTypeMismatch nd.nodeId ("ext_call @" ++ sym.name ++ " signature mismatch"))
          in case (symFromId sid, if nm == "" then Nothing else symFromName nm) of
               (Just s1, Just s2) =>
                 if s1 /= s2
                   then Left (ErrTypeMismatch nd.nodeId ("ext_call id #" ++ show sid ++ " conflicts with name @" ++ nm))
                   else checkBuiltin s1
               (Just s1, Nothing) =>
                 if nm == "" || symName s1 == nm then checkBuiltin s1
                 else Left (ErrTypeMismatch nd.nodeId ("ext_call id #" ++ show sid ++ " conflicts with unknown name @" ++ nm))
               (Nothing, Just s2) => checkBuiltin s2
               (Nothing, Nothing) => Right ()
        InstReturn =>
          if length tys <= 1 then Right ()
          else Left (ErrTypeMismatch nd.nodeId "return expects 0 or 1 val")
        InstJump _ => Right ()
        InstCrash _ _ => Right ()
        InstUnreachable _ => Right ()

    checkNode : NodeMap -> SM.SortedMap RegionId RegionNode ->
                Scopes -> SS.SortedSet UOpId -> UOpNode -> Either VerifyError ()
    checkNode nodeMap rgnMap scopes stmtSet nd = do
      if not (allowedInPhase ph nd.op)
        then Left (ErrPhaseViolation ph nd.op nd.nodeId)
        else Right ()
      if opRole nd.op == RoleStmt && not (floatingBuiltin nd) && not (SS.contains nd.nodeId stmtSet)
        then Left (ErrFloatingStmt nd.op nd.nodeId)
        else Right ()
      if exitAllowed nd.instr then Right () else Left (ErrUntrustedUnreachable nd.nodeId)
      Just scope <- pure (SM.lookup nd.home scopes) | Nothing => Left (ErrMissingRegion nd.home)
      tys <- operands scope nd.src
      checkNodeTypes nodeMap rgnMap scope.returns nd tys
      where
        operands : RegionScope -> List UOpId -> Either VerifyError (List Ty)
        operands _ [] = Right []
        operands scope (s :: rest) = do
          Just sn <- pure (nodeAt s nodeMap) | Nothing => Left (ErrMissingNode s)
          if isIsolatedKind scope.kind && sn.home /= nd.home
            then Left (ErrIsolationBreach nd.home s)
            else if dominatesScope fg.root sn.home scope
              then map (sn.ty ::) (operands scope rest)
              else Left (ErrOperandNotDominating s sn.home nd.home)

    checkJump : NodeMap -> SM.SortedMap RegionId RegionNode ->
                RegionScope -> RegionId -> List UOpId -> RegionId -> Either VerifyError ()
    checkJump nodeMap rgnMap scope fromR argIds toR =
      case SM.lookup toR rgnMap of
        Nothing => Left (ErrMissingRegion toR)
        Just target => do
          case target.kind of
            RgnJoin =>
              if dominatesScope fg.root toR scope
                then Left (ErrCyclicJoin fromR toR)
                else if maybe False (\parent => dominatesScope fg.root parent scope) target.parent
                  then Right ()
                  else Left (ErrBadJumpTarget fromR toR)
            RgnLoop =>
              if dominatesScope fg.root toR scope || target.parent == Just fromR
                then Right ()
                else Left (ErrBadJumpTarget fromR toR)
            _ => Left (ErrBadJumpTarget fromR toR)
          argTs <- srcTys nodeMap argIds
          parTs <- srcTys nodeMap target.params
          if argTs == parTs
            then Right ()
            else Left (ErrJumpArgMismatch fromR toR)

    -- Dominance and switch-arm facts depend on the scheduled region.
    checkHome : RegionId -> UOpNode -> Either VerifyError ()
    checkHome rid nd =
      if nd.home == rid then Right ()
      else Left (ErrTypeMismatch nd.nodeId ("scheduled in r" ++ show rid ++ " but belongs to r" ++ show nd.home))

    checkCausalStmts : NodeMap -> RegionId ->
                       SM.SortedMap UOpId Nat -> Nat -> List UOpId -> Either VerifyError ()
    checkCausalStmts _ _ _ _ [] = Right ()
    checkCausalStmts nodeMap rid stmtPos pos (u :: rest) =
      case nodeAt u nodeMap of
        Nothing => Left (ErrMissingNode u)
        Just nd => do
          checkHome rid nd
          if opRole nd.op == RoleTerm
            then Left (ErrTerminatorInStmts nd.op u)
            else Right ()
          checkAll (\s => checkOperandBefore rid stmtPos pos u s) nd.src
          checkCausalStmts nodeMap rid stmtPos (S pos) rest
      where
        checkOperandBefore : RegionId -> SM.SortedMap UOpId Nat -> Nat -> UOpId -> UOpId -> Either VerifyError ()
        checkOperandBefore curR posMap usePos userId opId =
          case nodeAt opId nodeMap of
            Nothing => Left (ErrMissingNode opId)
            Just sn =>
              if sn.home /= curR then Right ()
              else case SM.lookup opId posMap of
                Nothing => Right () -- param or pure node
                Just defPos =>
                  if defPos < usePos then Right ()
                  else Left (ErrUseBeforeDef userId opId curR)

    checkRegion : NodeMap -> SM.SortedMap RegionId RegionNode ->
                  Scopes -> Bodies -> RegionNode -> Either VerifyError ()
    checkRegion nodeMap rgnMap scopes bodies rn = do
      Just scope <- pure (SM.lookup rn.rgnId scopes) | Nothing => Left (ErrMissingRegion rn.rgnId)
      if rn.rgnId == fg.root then checkParams 0 rn.params (Just fg.params)
        else case SM.lookup rn.rgnId bodies of
          Just TransferTarget => checkParams 0 rn.params Nothing
          Just (IndexBody n _) => checkParams 0 rn.params (Just (replicate n (TInt W64 Signed, Borrow)))
          Just (UpdateBody _) => case scope.returns of
            Just t => checkParams 0 rn.params (Just [(t, Owned)])
            Nothing => Left (ErrTypeMismatch rn.term "update body needs a typed buffer")
          Nothing => case rn.kind of
            RgnJoin => missingOwner
            RgnLoop => missingOwner
            RgnReduceBody => missingOwner
            RgnRangeBody => missingOwner
            RgnArrayBody => missingOwner
            RgnUpdateBody => missingOwner
            _ => checkParams 0 rn.params Nothing
      let stmtPos = buildPosMap 0 rn.stmts SM.empty
      checkCausalStmts nodeMap rn.rgnId stmtPos 0 rn.stmts
      case nodeAt rn.term nodeMap of
        Nothing => Left (ErrMissingNode rn.term)
        Just tn => do
          checkHome rn.rgnId tn
          if opRole tn.op /= RoleTerm
            then Left (ErrNonTerminatorAsTerm tn.op rn.term)
            else Right ()
          case (tn.instr, scope.returns, tn.src) of
            (InstJump toR, _, args) => do
              Just target <- pure (SM.lookup toR scopes) | Nothing => Left (ErrMissingRegion toR)
              if target.destination /= scope.destination then Left (ErrBadJumpTarget rn.rgnId toR)
                else checkJump nodeMap rgnMap scope rn.rgnId args toR
            (InstReturn, Just ret, []) =>
              if ret == TUnit then Right () else Left (ErrTypeMismatch tn.nodeId "missing return value")
            (InstReturn, Just ret, [rv]) => case nodeAt rv nodeMap of
              Just rvNd => if rvNd.ty == ret then Right ()
                           else Left (ErrTypeMismatch tn.nodeId "return type != region result")
              Nothing => Left (ErrMissingNode rv)
            _ => Right ()
      where
        missingOwner : Either VerifyError ()
        missingOwner = Left (ErrTypeMismatch rn.term ("unowned " ++ rgnKindName rn.kind ++ " region r" ++ show rn.rgnId))

        -- Jumps check parameters at each edge. An explicit signature,
        -- including an empty one, instead fixes the entire parameter list.
        checkParams : Nat -> List UOpId -> Maybe (List (Ty, OwnershipMode)) -> Either VerifyError ()
        checkParams _ [] Nothing = Right ()
        checkParams _ [] (Just []) = Right ()
        checkParams idx [] (Just (_ :: _)) =
          Left (ErrTypeMismatch rn.term ("missing region parameter #" ++ show idx))
        checkParams idx (p :: ps) sig = do
          Just pn <- pure (nodeAt p nodeMap) | Nothing => Left (ErrMissingNode p)
          let bad = ErrParamWrongOwner p pn.home rn.rgnId
          InstParam slot mode <- pure pn.instr | _ => Left bad
          if pn.home /= rn.rgnId || slot /= idx then Left bad else case sig of
            Nothing => checkParams (S idx) ps Nothing
            Just [] => Left (ErrTypeMismatch p ("extra region parameter #" ++ show idx))
            Just ((t, m) :: rest) =>
              if pn.ty == t && mode == m then checkParams (S idx) ps (Just rest)
              else Left (ErrTypeMismatch p ("region parameter #" ++ show idx ++ " expected "
                         ++ show (t, m) ++ ", got " ++ show (pn.ty, mode)))

||| A linked check uses one table for all calls and threads one closure
||| contract per family across the module. Node and region maps stay local.
data AllVerifiedAt : (0 ph : Phase) -> (0 ix : VerifyIndex) -> (0 fns : List FnGraph) -> Type where
  AVNil  : AllVerifiedAt ph ix []
  AVCons : (0 ok : CheckedFn ph ix fg) -> (0 rest : AllVerifiedAt ph ix gs) ->
           AllVerifiedAt ph ix (fg :: gs)

export
data LinkedProof : (0 ph : Phase) -> (0 sums : List (Nat, List (List Ty))) ->
                   (0 fns : List FnGraph) -> Type where
  MkLinkedProof : {0 sums : List (Nat, List (List Ty))} -> (0 ix : VerifyIndex) ->
                  (0 indexed : moduleVerifyIndex sums fns = Right ix) ->
                  (0 checks : AllVerifiedAt ph ix fns) -> LinkedProof ph sums fns

checkFunctions : (ph : Phase) -> (ix : VerifyIndex) -> SM.SortedMap Nat ClosFamState ->
                 (fns : List FnGraph) -> Either VerifyError (AllVerifiedAt ph ix fns)
checkFunctions _ _ _ [] = Right AVNil
checkFunctions ph ix families (fg :: rest) = do
  Right (here, next) <- pure (checkFnAt ph ix fg families)
    | Left err => Left (ErrInFunction fg.fnName err)
  there <- checkFunctions ph ix next rest
  Right (AVCons here there)

export
checkLinked : (ph : Phase) -> (sums : List (Nat, List (List Ty))) -> (fns : List FnGraph) ->
              Either VerifyError (LinkedProof ph sums fns)
checkLinked ph sums fns with (moduleVerifyIndex sums fns) proof eq
  _ | Left err = Left err
  _ | Right ix = do
    checks <- checkFunctions ph ix SM.empty fns
    Right (MkLinkedProof ix eq checks)

||| Only wire clients requesting individual wrappers pay for the list.
export
verifiedGraphs : {0 sums : List (Nat, List (List Ty))} ->
                 (ph : Phase) -> (fns : List FnGraph) ->
                 (0 ok : LinkedProof ph sums fns) -> List VerifiedFn
verifiedGraphs ph fns (MkLinkedProof ix _ checks) = collect fns checks
  where
    collect : (gs : List FnGraph) -> (0 proofs : AllVerifiedAt ph ix gs) -> List VerifiedFn
    collect [] AVNil = []
    collect (g :: gs) (AVCons cert rest) = MkVerifiedFn ph g ix cert :: collect gs rest

export
verifyFnWith : Phase -> VerifyIndex -> FnGraph -> Either VerifyError VerifiedFn
verifyFnWith ph ix fg = do
  (ok, _) <- checkFnAt ph ix fg SM.empty
  Right (MkVerifiedFn ph fg ix ok)

public export
verifyFn : Phase -> TypeEnv -> List FnSig -> FnGraph -> Either VerifyError VerifiedFn
verifyFn ph tenv sigs =
  verifyFnWith ph (MkVerifyIndex (Standalone (indexSignatures sigs))
                      (indexSums (map (\sm => (sm.sumId, sm.ctors)) tenv.sums)))

-- Post-Memory Perceus Linear Ownership & Capability Checker

public export
data OwnershipError
  = ErrOwnershipInFunction String OwnershipError
  | ErrUseAfterConsume UOpId
  | ErrConsumeBorrowed UOpId
  | ErrDupLinearCapability UOpId
  | ErrLeakAtTerminator (List UOpId) RegionId
  | ErrBranchOwnershipMismatch RegionId (List UOpId) (List UOpId)
  | ErrPrematureHoleTake UOpId
  | ErrDoubleHoleFillStatic UOpId

public export
Eq OwnershipError where
  ErrOwnershipInFunction f a == ErrOwnershipInFunction g b = f == g && a == b
  ErrUseAfterConsume a == ErrUseAfterConsume b = a == b
  ErrConsumeBorrowed a == ErrConsumeBorrowed b = a == b
  ErrDupLinearCapability a == ErrDupLinearCapability b = a == b
  ErrLeakAtTerminator a r1 == ErrLeakAtTerminator b r2 = a == b && r1 == r2
  ErrBranchOwnershipMismatch r1 a1 b1 == ErrBranchOwnershipMismatch r2 a2 b2 = r1 == r2 && a1 == a2 && b1 == b2
  ErrPrematureHoleTake a == ErrPrematureHoleTake b = a == b
  ErrDoubleHoleFillStatic a == ErrDoubleHoleFillStatic b = a == b
  _ == _ = False

public export
Show OwnershipError where
  show (ErrOwnershipInFunction fn err) = "@" ++ fn ++ ": " ++ show err
  show (ErrUseAfterConsume u) = "use of already-consumed owned/linear v" ++ show u
  show (ErrConsumeBorrowed u) = "cannot consume borrowed v" ++ show u
  show (ErrDupLinearCapability u) = "cannot DUP strictly linear capability v" ++ show u
  show (ErrLeakAtTerminator us r) = "leaked owned values " ++ show us ++ " at terminator of r" ++ show r
  show (ErrBranchOwnershipMismatch r a b) = "branch ownership mismatch in r" ++ show r ++ ": " ++ show a ++ " vs " ++ show b
  show (ErrPrematureHoleTake u) = "hole.take before hole.fill on v" ++ show u
  show (ErrDoubleHoleFillStatic u) = "double hole.fill on v" ++ show u

isStrictlyLinearTy : Ty -> Bool
isStrictlyLinearTy TReuseTok    = True
isStrictlyLinearTy (THolePtr _) = True
isStrictlyLinearTy TBuilder     = True
isStrictlyLinearTy _            = False

record OwnState where
  constructor MkOwnState
  owned    : SM.SortedMap UOpId Nat   -- live owned reference count per SSA id
  borrowed : SS.SortedSet UOpId       -- borrowed SSA ids (must never be consumed)
  filledH  : SS.SortedSet UOpId       -- holes statically known filled

emptyOwnState : OwnState
emptyOwnState = MkOwnState SM.empty SS.empty SS.empty

OwnKey : Type
OwnKey = (List (UOpId, Nat), List UOpId, List UOpId)

ownStateKey : OwnState -> OwnKey
ownStateKey st = (SM.toList st.owned, Prelude.toList st.borrowed, Prelude.toList st.filledH)

addOwn : UOpId -> OwnState -> OwnState
addOwn u st =
  let n = case SM.lookup u st.owned of
            Nothing => 1
            Just k  => S k
  in { owned := SM.insert u n st.owned } st

liveOwnedIds : OwnState -> List UOpId
liveOwnedIds st = SM.keys st.owned

||| Verify Perceus linear ownership discipline on `PhPostMemory` / `PhPostFrames` graphs.
||| Checks that every `Owned` value, `TReuseTok`, `THolePtr`, and `TBuilder` is
||| consumed/dropped exactly once along every path with zero leaks and zero double-use.
public export
verifyPerceusWith : (Ty -> Bool) -> Phase -> SM.SortedMap String FnSig -> FnGraph -> Either OwnershipError ()
verifyPerceusWith managed ph sigs fg =
  if phaseOrd ph < phaseOrd PhPostMemory then Right ()
  else do
    let nodeMap : SM.SortedMap UOpId UOpNode
        nodeMap = foldr (\n, acc => SM.insert n.nodeId n acc) SM.empty fg.nodes
    let rgnMap : SM.SortedMap RegionId RegionNode
        rgnMap = foldr (\r, acc => SM.insert r.rgnId r acc) SM.empty fg.regions
    _ <- checkRegionOwn nodeMap rgnMap (S (length fg.regions)) fg.root emptyOwnState SM.empty
    Right ()
  where
    consumeOwnMap : SM.SortedMap UOpId UOpNode -> UOpId -> OwnState -> Either OwnershipError OwnState
    consumeOwnMap nodeMap u st =
      case SM.lookup u nodeMap of
        Just nd =>
          if isImmortalVal nd then Right st
          else if not (managed nd.ty) && not (isStrictlyLinearTy nd.ty) then Right st
          else case SM.lookup u st.owned of
            Just (S Z)     => Right ({ owned := SM.delete u st.owned } st)
            Just (S (S m)) => Right ({ owned := SM.insert u (S m) st.owned } st)
            _ =>
              if SS.contains u st.borrowed then Left (ErrConsumeBorrowed u)
              else Left (ErrUseAfterConsume u)
        Nothing => Right st

    consumeAllOwnMap : SM.SortedMap UOpId UOpNode -> List UOpId -> OwnState -> Either OwnershipError OwnState
    consumeAllOwnMap _ [] st = Right st
    consumeAllOwnMap nodeMap (u :: us) st = do
      st1 <- consumeOwnMap nodeMap u st
      consumeAllOwnMap nodeMap us st1

    JoinMemo : Type
    JoinMemo = SM.SortedMap RegionId (List OwnKey)

    bindRegionParams : SM.SortedMap UOpId UOpNode -> List UOpId -> OwnState -> OwnState
    bindRegionParams _ [] st = st
    bindRegionParams nodeMap (p :: ps) st =
      let st1 = case SM.lookup p nodeMap of
                  Just nd =>
                    case nd.arg of
                      ArgParamSlot _ Borrow => { borrowed := SS.insert p st.borrowed } st
                      ArgParamSlot _ _ =>
                        if managed nd.ty || isStrictlyLinearTy nd.ty then addOwn p st else st
                      _ => st
                  Nothing => st
      in bindRegionParams nodeMap ps st1

    consumeByModes : SM.SortedMap UOpId UOpNode -> OperandModes -> List UOpId ->
                     OwnState -> Either OwnershipError OwnState
    consumeByModes nodeMap modes us st =
      foldOperandModes (\p => Right (SM.lookup p nodeMap))
        (\s, u, m => if m == Borrow then Right s else consumeOwnMap nodeMap u s) st modes us

    mutual
      stepStmt : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                 Nat -> UOpId -> OwnState -> JoinMemo ->
                 Either OwnershipError (OwnState, JoinMemo)
      stepStmt nodeMap rgnMap fuel uid st memo =
        case SM.lookup uid nodeMap of
          Nothing => Right (st, memo)
          Just nd =>
            let call : OperandModes -> Either OwnershipError (OwnState, JoinMemo)
                call modes = do
                  st1 <- consumeByModes nodeMap modes nd.src st
                  Right (if managed nd.ty || isStrictlyLinearTy nd.ty then addOwn uid st1 else st1, memo)
            in case nd.op of
              OpDup =>
                case nd.src of
                  [v] => case SM.lookup v nodeMap of
                    Just vnd =>
                      if isStrictlyLinearTy vnd.ty then Left (ErrDupLinearCapability v)
                      else if managed vnd.ty then Right (addOwn v st, memo)
                      else Right (st, memo)
                    Nothing => Right (st, memo)
                  _ => Right (st, memo)
              OpDrop =>
                case nd.src of
                  [v] => do st1 <- consumeOwnMap nodeMap v st; Right (st1, memo)
                  _ => Right (st, memo)
              OpReset =>
                case nd.src of
                  [cell] => do
                    st1 <- consumeOwnMap nodeMap cell st
                    Right (addOwn uid st1, memo)
                  _ => Right (st, memo)
              OpReuse =>
                case nd.src of
                  (tok :: fs) => do
                    st1 <- consumeOwnMap nodeMap tok st
                    st2 <- consumeAllOwnMap nodeMap fs st1
                    Right (addOwn uid st2, memo)
                  _ => Right (st, memo)
              OpCon => do
                st1 <- consumeAllOwnMap nodeMap nd.src st
                Right (if isImmortalVal nd || not (managed nd.ty) then st1 else addOwn uid st1, memo)
              OpHole =>
                case (nd.arg, nd.src) of
                  (ArgHole HoleRoot, _) => Right (addOwn uid st, memo)
                  (ArgHole (HoleField _), _) => Right (addOwn uid st, memo)
                  (ArgHole HoleFill, [hp, val]) =>
                    if SS.contains hp st.filledH then Left (ErrDoubleHoleFillStatic hp)
                    else do
                      st1 <- consumeOwnMap nodeMap hp st
                      st2 <- consumeOwnMap nodeMap val st1
                      Right ({ filledH := SS.insert hp st2.filledH } st2, memo)
                  (ArgHole HoleTake, [hp]) =>
                    if not (SS.contains hp st.filledH) then Left (ErrPrematureHoleTake hp)
                    else Right (if managed nd.ty then addOwn uid st else st, memo)
                  _ => Right (st, memo)
              OpAlloc => Right (if managed nd.ty then addOwn uid st else st, memo)
              OpArrayBuild => Right (addOwn uid st, memo)
              OpArrayUpdate =>
                case nd.arg of
                  ArgArrayUpdate uR => do
                    memo1 <- checkRegionOwn nodeMap rgnMap fuel uR emptyOwnState memo
                    Right (st, memo1)
                  _ => Right (st, memo)
              OpMemoDelay => do
                st1 <- consumeAllOwnMap nodeMap nd.src st
                memo1 <- case nd.arg of
                  ArgMemoDelay _ mR => checkRegionOwn nodeMap rgnMap fuel mR emptyOwnState memo
                  _ => Right memo
                Right (addOwn uid st1, memo1)
              OpMemoForce =>
                case (nd.arg, nd.src) of
                  (ArgMemoForce MemoConsume _, [m]) => do
                    st1 <- consumeOwnMap nodeMap m st
                    Right (if managed nd.ty then addOwn uid st1 else st1, memo)
                  _ => Right (if managed nd.ty then addOwn uid st else st, memo)
              OpExchange =>
                case exchangeTransfer nd.src of
                  Just (_, newV) => do
                    st1 <- consumeOwnMap nodeMap newV st
                    Right (if managed nd.ty then addOwn uid st1 else st1, memo)
                  _ => Right (st, memo)
              OpExtCall => case nd.instr of
                InstExtCall sid nm => case externalModes sid nm (length nd.src) of
                  Just modes => call modes
                  Nothing => case symFromId sid of
                    Just bs => call (BySignature (builtinExtSym bs).params)
                    Nothing => Right (st, memo)
                _ => Right (st, memo)
              OpCall => case nd.instr of
                InstCall _ nm => case SM.lookup nm sigs of
                  Just sig => call (BySignature sig.params)
                  Nothing => Right (st, memo)
                _ => Right (st, memo)
              OpCast => Right (if nd.ty == TBig then addOwn uid st else st, memo)
              _ => Right (st, memo)

      stepStmts : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                  Nat -> List UOpId -> OwnState -> JoinMemo ->
                  Either OwnershipError (OwnState, JoinMemo)
      stepStmts _ _ _ [] st memo = Right (st, memo)
      stepStmts nodeMap rgnMap fuel (u :: us) st memo = do
        (st1, memo1) <- stepStmt nodeMap rgnMap fuel u st memo
        stepStmts nodeMap rgnMap fuel us st1 memo1

      checkRegionOwn : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                       Nat -> RegionId -> OwnState -> JoinMemo ->
                       Either OwnershipError JoinMemo
      checkRegionOwn _ _ Z _ _ memo = Right memo
      checkRegionOwn nodeMap rgnMap (S fuel) rid stIn memo =
        case SM.lookup rid rgnMap of
          Nothing => Right memo
          Just rn => do
            let st0 = bindRegionParams nodeMap rn.params stIn
            (st1, memo1) <- stepStmts nodeMap rgnMap fuel rn.stmts st0 memo
            checkTerm nodeMap rgnMap fuel rid rn.term st1 memo1

      checkArms : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                  Nat -> List RegionId -> OwnState -> JoinMemo ->
                  Either OwnershipError JoinMemo
      checkArms _ _ _ [] _ memo = Right memo
      checkArms nodeMap rgnMap f (ar :: ars) s memo = do
        memo1 <- checkRegionOwn nodeMap rgnMap f ar s memo
        checkArms nodeMap rgnMap f ars s memo1

      checkTerm : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode ->
                  Nat -> RegionId -> UOpId -> OwnState -> JoinMemo ->
                  Either OwnershipError JoinMemo
      checkTerm nodeMap rgnMap fuel rid tid st memo =
        case SM.lookup tid nodeMap of
          Nothing => Right memo
          Just tn =>
            case tn.op of
              OpReturn => do
                stEnd <- case tn.src of
                  [v] => consumeOwnMap nodeMap v st
                  _   => Right st
                case liveOwnedIds stEnd of
                  [] => Right memo
                  leaked => Left (ErrLeakAtTerminator leaked rid)
              OpTailCall =>
                case tn.arg of
                  ArgCall _ nm => do
                    stEnd <- case SM.lookup nm sigs of
                      Just sig => consumeByModes nodeMap (BySignature sig.params) tn.src st
                      Nothing  => consumeAllOwnMap nodeMap tn.src st
                    case liveOwnedIds stEnd of
                      [] => Right memo
                      leaked => Left (ErrLeakAtTerminator leaked rid)
                  _ => Right memo
              OpSwitch =>
                case tn.arg of
                  ArgSwitch arms defR =>
                    checkArms nodeMap rgnMap fuel (map Builtin.fst (switchEntries arms defR)) st memo
                  _ => Right memo
              OpWait =>
                case tn.arg of
                  ArgWait resR canR => do
                    memo1 <- checkRegionOwn nodeMap rgnMap fuel resR st memo
                    checkRegionOwn nodeMap rgnMap fuel canR st memo1
                  _ => Right memo
              OpJump =>
                case tn.arg of
                  ArgJump targetR =>
                    case SM.lookup targetR rgnMap of
                      Just trn =>
                        if trn.kind == RgnJoin then do
                          stAfterArgs <- consumeByModes nodeMap (ByRegion trn.params) tn.src st
                          let key = ownStateKey stAfterArgs
                              already = case SM.lookup targetR memo of
                                          Nothing => False
                                          Just ks => elem key ks
                          if already
                            then Right memo
                            else do
                              memo1 <- checkRegionOwn nodeMap rgnMap fuel targetR stAfterArgs memo
                              let prevs = fromMaybe [] (SM.lookup targetR memo1)
                              Right (SM.insert targetR (key :: prevs) memo1)
                        else Right memo
                      Nothing => Right memo
                  _ => Right memo
              _ => Right memo

public export
verifyPerceus : (Ty -> Bool) -> Phase -> List FnSig -> FnGraph -> Either OwnershipError ()
verifyPerceus managed ph sigs = verifyPerceusWith managed ph (indexSignatures sigs)
