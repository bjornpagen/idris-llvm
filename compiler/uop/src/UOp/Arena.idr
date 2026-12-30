-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat arena representation, typed scoped
||| hash-consing builder, total lowering from intrinsically typed IR, full
||| structural/type verifier, and post-memory Perceus linear ownership checker.
module UOp.Arena

import Array
import Concurrent.Parallel
import Control.Monad.Identity
import Data.Bits
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import public Data.List1
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.Vect
import Decidable.Equality
import Linear.Notation
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Proofs.Alu
import UOp.Typed
import UOp.Types
import UOp.HashName
import public UOp.Id
import UOp.Id.Numbered
import public UOp.Switch
import public UOp.SumIndex

%hide Linear.Notation.(.)
%default total

-- A reset either releases the old payload or transfers ownership of
-- its tracked fields to the projections named after the cell operand.
public export
data ResetMode : Type where
  ReleaseFields : ResetMode
  TakeFields : (sumId, ctorId : Nat) -> ResetMode

||| Each instruction determines both its opcode and its operands on the wire.
public export
data Instruction : Type where
  InstConst : ConstVal -> Instruction
  InstAlu : AluOp -> Instruction
  InstCast : CastOp -> Instruction
  InstWhere : Instruction
  InstGuard : GuardKind -> CrashCause -> Loc -> Instruction
  InstSwitch : List (Integer, RegionId) -> RegionId -> Instruction
  InstCon : (sumId, ctorId : Nat) -> Formation -> Instruction
  InstField : (sumId, ctorId, fieldIdx : Nat) -> Instruction
  InstTag : Instruction
  InstLambda : Nat -> RegionId -> Instruction
  InstApply : Instruction
  InstMemoDelay : Bool -> RegionId -> Instruction
  InstMemoForce : Loc -> Instruction
  InstArrayBuild : Nat -> RegionId -> Instruction
  InstArrayIndex : Instruction
  InstArrayView : Nat -> Instruction
  InstRange : AxisKind -> RegionId -> Instruction
  InstReduce : ScalarStep -> FpContract -> RegionId -> Instruction
  InstSync : Sync -> Instruction
  InstAlloc : AllocKind -> Instruction
  InstLoad : Instruction
  InstStore : Instruction
  InstExchange : MemScope -> CacheHint -> Instruction
  InstArrayUpdate : RegionId -> Instruction
  InstShuffle : ShuffleMode -> Instruction
  InstDup : Instruction
  InstDrop : DropKind -> Instruction
  InstIsUnique : Instruction
  InstReset : ResetMode -> Instruction
  InstReuse : (sumId, ctorId : Nat) -> ReusePlan -> Instruction
  InstHole : HoleKind -> Instruction
  InstFrameOp : FrameKind -> Nat -> Instruction
  InstCall : FnId -> Instruction
  InstTailCall : FnId -> Instruction
  InstExtCall : External -> Instruction
  InstReturn : Instruction
  InstJump : RegionId -> Instruction
  InstCrash : CrashCause -> Loc -> Instruction

public export
instructionOp : Instruction -> Op
instructionOp (InstConst _) = OpConst
instructionOp (InstAlu _) = OpAlu
instructionOp (InstCast _) = OpCast
instructionOp InstWhere = OpWhere
instructionOp (InstGuard _ _ _) = OpGuard
instructionOp (InstSwitch _ _) = OpSwitch
instructionOp (InstCon _ _ _) = OpCon
instructionOp (InstField _ _ _) = OpField
instructionOp InstTag = OpTag
instructionOp (InstLambda _ _) = OpLambda
instructionOp InstApply = OpApply
instructionOp (InstMemoDelay _ _) = OpMemoDelay
instructionOp (InstMemoForce _) = OpMemoForce
instructionOp (InstArrayBuild _ _) = OpArrayBuild
instructionOp InstArrayIndex = OpArrayIndex
instructionOp (InstArrayView _) = OpArrayView
instructionOp (InstRange _ _) = OpRange
instructionOp (InstReduce _ _ _) = OpReduce
instructionOp (InstSync _) = OpSync
instructionOp (InstAlloc _) = OpAlloc
instructionOp InstLoad = OpLoad
instructionOp InstStore = OpStore
instructionOp (InstExchange _ _) = OpExchange
instructionOp (InstArrayUpdate _) = OpArrayUpdate
instructionOp (InstShuffle _) = OpShuffle
instructionOp InstDup = OpDup
instructionOp (InstDrop _) = OpDrop
instructionOp InstIsUnique = OpIsUnique
instructionOp (InstReset _) = OpReset
instructionOp (InstReuse _ _ _) = OpReuse
instructionOp (InstHole _) = OpHole
instructionOp (InstFrameOp _ _) = OpFrameOp
instructionOp (InstCall _) = OpCall
instructionOp (InstTailCall _) = OpTailCall
instructionOp (InstExtCall _) = OpExtCall
instructionOp InstReturn = OpReturn
instructionOp (InstJump _) = OpJump
instructionOp (InstCrash _ _) = OpCrash

public export
Eq Instruction where
  InstWhere == InstWhere = True
  InstTag == InstTag = True
  InstApply == InstApply = True
  InstArrayIndex == InstArrayIndex = True
  InstDup == InstDup = True
  InstIsUnique == InstIsUnique = True
  InstReset ReleaseFields == InstReset ReleaseFields = True
  InstReset (TakeFields s c) == InstReset (TakeFields t d) = s == t && c == d
  InstReturn == InstReturn = True
  InstConst a == InstConst b = a == b
  InstAlu a == InstAlu b = a == b
  InstCast a == InstCast b = a == b
  InstGuard g1 c1 l1 == InstGuard g2 c2 l2 = g1 == g2 && c1 == c2 && l1 == l2
  InstCrash c1 l1 == InstCrash c2 l2 = c1 == c2 && l1 == l2
  InstCall n1 == InstCall n2 = n1 == n2
  InstExtCall a == InstExtCall b = a == b
  InstJump a == InstJump b = a == b
  InstSwitch a1 d1 == InstSwitch a2 d2 = a1 == a2 && d1 == d2
  InstCon s1 c1 m1 == InstCon s2 c2 m2 = s1 == s2 && c1 == c2 && m1 == m2
  InstField s1 c1 f1 == InstField s2 c2 f2 = s1 == s2 && c1 == c2 && f1 == f2
  InstLambda c1 r1 == InstLambda c2 r2 = c1 == c2 && r1 == r2
  InstMemoDelay f1 r1 == InstMemoDelay f2 r2 = f1 == f2 && r1 == r2
  InstMemoForce l1 == InstMemoForce l2 = l1 == l2
  InstArrayBuild k1 r1 == InstArrayBuild k2 r2 = k1 == k2 && r1 == r2
  InstArrayView a == InstArrayView b = a == b
  InstRange a1 r1 == InstRange a2 r2 = a1 == a2 && r1 == r2
  InstAlloc a == InstAlloc b = a == b
  InstLoad == InstLoad = True
  InstStore == InstStore = True
  InstArrayUpdate a == InstArrayUpdate b = a == b
  InstDrop a == InstDrop b = a == b
  InstReuse s1 c1 m1 == InstReuse s2 c2 m2 = s1 == s2 && c1 == c2 && m1 == m2
  InstHole a == InstHole b = a == b
  InstFrameOp k1 n1 == InstFrameOp k2 n2 = k1 == k2 && n1 == n2
  InstSync s1 == InstSync s2 = s1 == s2
  InstExchange s1 h1 == InstExchange s2 h2 = s1 == s2 && h1 == h2
  InstShuffle m1 == InstShuffle m2 = m1 == m2
  InstTailCall n1 == InstTailCall n2 = n1 == n2
  InstReduce a x r == InstReduce b y s = r == s && x == y && a.operation == b.operation && a.stateTy == b.stateTy
  _ == _ = False

-- Keep the key and the result of the edge action at their concrete
-- types while constructing the arm list, including for erased folds.
traverseArms : Applicative f => (RegionId -> f RegionId) -> List (Integer, RegionId) ->
               f (List (Integer, RegionId))
traverseArms _ [] = pure []
traverseArms f ((k, r) :: rs) = (\x, xs => (k, x) :: xs) <$> f r <*> traverseArms f rs

-- A result fixed by the instruction has no independent annotation.
-- Other results need the operand and declaration environment at linkage.
public export
intrinsicResult : Instruction -> Maybe Ty
intrinsicResult (InstConst c) = Just (constTy c)
intrinsicResult (InstCon s _ _) = Just (TSum s)
intrinsicResult (InstReuse s _ _) = Just (TSum s)
intrinsicResult (InstLambda c _) = Just (TClosure c)
intrinsicResult InstTag = Just (TInt W32 Unsigned)
intrinsicResult (InstReduce step _ _) = Just step.stateTy
intrinsicResult InstIsUnique = Just TBool
intrinsicResult (InstReset _) = Just TReuseTok
intrinsicResult (InstRange _ _) = Just TUnit
intrinsicResult (InstSync _) = Just TUnit
intrinsicResult (InstArrayUpdate _) = Just TUnit
intrinsicResult InstStore = Just TUnit
intrinsicResult InstDup = Just TUnit
intrinsicResult (InstDrop _) = Just TUnit
intrinsicResult (InstHole HoleFill) = Just TUnit
intrinsicResult (InstFrameOp FramePush _) = Just (TInt W64 Signed)
intrinsicResult (InstFrameOp FrameTop _) = Just (TInt W64 Signed)
intrinsicResult (InstFrameOp FramePop _) = Just TUnit
intrinsicResult (InstFrameOp FrameFieldStore _) = Just TUnit
intrinsicResult (InstSwitch _ _) = Just TUnit
intrinsicResult (InstTailCall _) = Just TUnit
intrinsicResult (InstCrash _ _) = Just TUnit
intrinsicResult (InstJump _) = Just TUnit
intrinsicResult InstReturn = Just TUnit
intrinsicResult _ = Nothing

public export
pick : Ty -> Maybe Ty -> Ty
pick supplied Nothing = supplied
pick _ (Just fixed) = fixed

-- Fixed-width operand spines are independent of lexical lookup. Callable,
-- target, constructor and primitive signatures are resolved at admission.
public export
operandCount : Instruction -> Maybe Nat
operandCount (InstConst _) = Just 0
operandCount (InstAlu op) = Just (aluArity op)
operandCount (InstFrameOp fk _) = Just (frameArity fk)
operandCount (InstArrayBuild rank _) = Just rank
operandCount (InstArrayView rank) = Just (S (S (rank + rank)))
operandCount (InstGuard kind _ _) = Just (guardArity kind)
operandCount (InstAlloc kind) = Just (allocArity kind)
operandCount (InstCast _) = Just 1
operandCount InstWhere = Just 3
operandCount (InstSwitch _ _) = Just 1
operandCount (InstField _ _ _) = Just 1
operandCount InstTag = Just 1
operandCount (InstMemoForce _) = Just 1
operandCount (InstRange _ _) = Just 1
operandCount (InstReduce _ _ _) = Just 2
operandCount (InstSync _) = Just 0
operandCount (InstArrayUpdate _) = Just 2
operandCount (InstShuffle _) = Just 2
operandCount InstDup = Just 1
operandCount (InstDrop _) = Just 1
operandCount InstIsUnique = Just 1
operandCount (InstReset ReleaseFields) = Just 1
operandCount (InstHole HoleRoot) = Just 0
operandCount (InstHole (HoleField _)) = Just 1
operandCount (InstHole HoleFill) = Just 2
operandCount (InstHole HoleTake) = Just 1
operandCount _ = Nothing

public export
0 Concludes : Instruction -> Ty -> Type
Concludes i t = pick t (intrinsicResult i) = t

public export
0 Fits : Instruction -> List UOpId -> Type
Fits i xs = fromMaybe (length xs) (operandCount i) = length xs

-- Keep one flat record. No type discrimination or tuple is needed on read.
export
data UOpNode : Type where
  BindNode : UOpId -> (t : Ty) -> RegionId -> (xs : List UOpId) -> (i : Instruction) ->
             (0 fixed : Concludes i t) -> (0 count : Fits i xs) -> UOpNode

public export
(.nodeId) : UOpNode -> UOpId
(.nodeId) (BindNode u _ _ _ _ _ _) = u

public export
(.ty) : UOpNode -> Ty
(.ty) (BindNode _ t _ _ _ _ _) = t

public export
(.home) : UOpNode -> RegionId
(.home) (BindNode _ _ h _ _ _ _) = h

public export
(.src) : UOpNode -> List UOpId
(.src) (BindNode _ _ _ ss _ _ _) = ss

public export
(.instr) : UOpNode -> Instruction
(.instr) (BindNode _ _ _ _ i _ _) = i

public export
nodeId : UOpNode -> UOpId
nodeId = (.nodeId)

0 chosen : (a : Maybe Ty) -> (t : Ty) ->
           pick (pick t a) a = pick t a
chosen Nothing _ = Refl
chosen (Just _) _ = Refl

public export
allocatedNode : UOpId -> Ty -> RegionId -> (ss : List UOpId) -> (i : Instruction) ->
                {auto 0 arity : Fits i ss} -> UOpNode
allocatedNode u t h ss i {arity} =
  BindNode u (pick t (intrinsicResult i)) h ss i (chosen (intrinsicResult i) t) arity

export
0 fixedTy : (n : UOpNode) -> Concludes n.instr n.ty
fixedTy (BindNode _ _ _ _ _ fixed _) = fixed

export
0 fixedArity : (n : UOpNode) -> Fits n.instr n.src
fixedArity (BindNode _ _ _ _ _ _ ar) = ar

public export
arityOf : (a : Maybe Nat) -> (ss : List UOpId) -> Dec (fromMaybe (length ss) a = length ss)
arityOf Nothing _ = Yes Refl
arityOf (Just k) ss = decNat k (length ss)

public export
data NodeReadError = ErrIncorrectOperandCount Op

public export
Eq NodeReadError where
  ErrIncorrectOperandCount a == ErrIncorrectOperandCount b = a == b

public export
Show NodeReadError where
  show (ErrIncorrectOperandCount o) = "incorrect operand count for " ++ opName o

public export
readNode : UOpId -> Ty -> RegionId -> List UOpId -> Instruction -> Either NodeReadError UOpNode
readNode u t h ss i = case arityOf (operandCount i) ss of
  No _ => Left (ErrIncorrectOperandCount (instructionOp i))
  Yes arity => Right (allocatedNode u t h ss i {arity})

export
0 allocatedReadback : (n : UOpNode) -> readNode n.nodeId n.ty n.home n.src n.instr = Right n
allocatedReadback (BindNode u t h ss i ok ar) with (arityOf (operandCount i) ss)
  _ | No no = void (no ar)
  _ | Yes proofAr = same (chosen (intrinsicResult i) t) ok proofAr ar ok
  where
    unique : {a : Type} -> {x, y : a} -> (p, q : x = y) -> p = q
    unique Refl Refl = Refl

    same : {a,b : Ty} -> (p : Concludes i a) -> (q : Concludes i b) ->
           (l, r : Fits i ss) -> a = b ->
           Right {a = NodeReadError} (BindNode u a h ss i p l) = Right (BindNode u b h ss i q r)
    same p q l r Refl = rewrite unique p q in rewrite unique l r in Refl

0 transported : (n : UOpNode) -> (ss : List UOpId) -> length ss = length n.src -> Fits n.instr ss
transported n ss eq = rewrite eq in fixedArity n

-- Substitution can redirect each use, never insert or remove an argument.
public export
data Remap : (0 source : List UOpId) -> Type where
  Remapped : (ys : List UOpId) -> (0 same : length ys = length source) -> Remap source

public export
sameSrc : (xs : List UOpId) -> Remap xs
sameSrc xs = Remapped xs Refl

public export
remapSrc : (UOpId -> UOpId) -> (xs : List UOpId) -> Remap xs
remapSrc σ@_ xs = Remapped (map σ xs) (count xs)
  where
    0 count : (us : List UOpId) -> length (map σ us) = length us
    count [] = Refl
    count (_ :: us) = cong S (count us)

public export
relabelNode : UOpId -> RegionId -> (n : UOpNode) -> Remap n.src -> UOpNode
relabelNode u h n (Remapped ss eq) = BindNode u n.ty h ss n.instr (fixedTy n) (transported n ss eq)

public export
rehomeNode : RegionId -> UOpNode -> UOpNode
rehomeNode h n = relabelNode n.nodeId h n (sameSrc n.src)

public export
withNodeSrc : (n : UOpNode) -> Remap n.src -> UOpNode
withNodeSrc n = relabelNode n.nodeId n.home n

public export
withNodeTyAndSrc : Ty -> (n : UOpNode) -> Remap n.src -> UOpNode
withNodeTyAndSrc t n (Remapped ss eq) = allocatedNode n.nodeId t n.home ss n.instr {arity = transported n ss eq}

-- Traverse owned child scopes and jump destinations in one place. A change
-- of label leaves the binding, input count and output type unchanged.
public export
traverseNodeRegions : Applicative f => (RegionId -> f RegionId) -> UOpNode -> f UOpNode
traverseNodeRegions f (BindNode u t h xs (InstJump r) ty ar) =
  (\p => BindNode u t h xs (InstJump p) ty ar) <$> f r
traverseNodeRegions f (BindNode u t h xs (InstSwitch arms d) ty ar) =
  (\as, z => BindNode u t h xs (InstSwitch as z) ty ar) <$> traverseArms f arms <*> f d
traverseNodeRegions f (BindNode u t h xs (InstLambda cid r) ty ar) =
  (\p => BindNode u t h xs (InstLambda cid p) ty ar) <$> f r
traverseNodeRegions f (BindNode u t h xs (InstMemoDelay caf r) ty ar) =
  (\p => BindNode u t h xs (InstMemoDelay caf p) ty ar) <$> f r
traverseNodeRegions f (BindNode u t h xs (InstArrayBuild rank r) ty ar) =
  (\p => BindNode u t h xs (InstArrayBuild rank p) ty ar) <$> f r
traverseNodeRegions f (BindNode u t h xs (InstArrayUpdate r) ty ar) =
  (\p => BindNode u t h xs (InstArrayUpdate p) ty ar) <$> f r
traverseNodeRegions f (BindNode u t h xs (InstRange ax r) ty ar) =
  (\p => BindNode u t h xs (InstRange ax p) ty ar) <$> f r
traverseNodeRegions f (BindNode u t h xs (InstReduce ac fp r) ty ar) =
  (\p => BindNode u t h xs (InstReduce ac fp p) ty ar) <$> f r
traverseNodeRegions _ n = pure n

public export
mapNodeRegions : (RegionId -> RegionId) -> UOpNode -> UOpNode
mapNodeRegions f n = runIdentity (traverseNodeRegions (Id . f) n)

public export
viewNode : UOpNode -> (Ty, List UOpId, Instruction)
viewNode n = (n.ty, n.src, n.instr)

public export
instrRegions : Instruction -> List RegionId
instrRegions (InstSwitch arms d)  = map Builtin.snd arms ++ [d]
instrRegions (InstLambda _ r)     = [r]
instrRegions (InstMemoDelay _ r)  = [r]
instrRegions (InstArrayBuild _ r) = [r]
instrRegions (InstArrayUpdate r)  = [r]
instrRegions (InstRange _ r)      = [r]
instrRegions (InstReduce _ _ r)   = [r]
instrRegions _                    = []

export
childRegionsOfNode : UOpNode -> List RegionId
childRegionsOfNode n = instrRegions n.instr

export
nodeRefRegions : UOpNode -> List RegionId
nodeRefRegions n = case n.instr of
  InstJump r => [r]
  _          => childRegionsOfNode n

||| A reduction has exactly one extent, seed and element producer.
||| The accumulator result comes from the checked operation.
export
mkReduction : UOpId -> FpContract -> (ac : AcOp) -> (t : Ty) ->
              {auto 0 ok : ReduceTyping ac t} -> RegionId -> UOpId -> UOpId -> RegionId -> UOpNode
mkReduction u fp ac t {ok} home extent seed body =
  allocatedNode u t home [extent, seed] (InstReduce (MkScalarStep ac t ok) fp body)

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
  InstReduce step fp body <- pure nd.instr | _ => Nothing
  [ext, seed] <- pure nd.src | _ => Nothing
  Just (MkReduction step ext seed body (foldPermission step fp))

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
viewBufferAccess InstLoad = decodeSlotAccess ReadCell
viewBufferAccess InstStore = decodeSlotAccess (WriteCell ())
viewBufferAccess (InstExchange sc ch) = decodeSlotAccess (ExchangeCell sc ch ())
viewBufferAccess _ = \_, _ => Nothing

public export
(.op) : UOpNode -> Op
(.op) n = instructionOp n.instr

public export
isStaticCell : UOpNode -> Bool
isStaticCell n = case n.instr of
  InstCon _ _ StaticCell => True
  _ => False

||| Only literals and closed, fully initialized static cells outlive the heap.
public export
isImmortalVal : UOpNode -> Bool
isImmortalVal nd = case nd.instr of
  InstConst _ => True
  _ => isStaticCell nd

public export
data CallKind = DirectCall | TailCall

public export
Eq CallKind where
  DirectCall == DirectCall = True
  TailCall   == TailCall   = True
  _          == _          = False

public export
Show CallKind where
  show DirectCall = "call"
  show TailCall   = "tail_call"

public export
record CallTarget where
  constructor MkCallTarget
  kind   : CallKind
  callee : FnId

public export
Eq CallTarget where
  a == b = a.kind == b.kind && a.callee == b.callee

||| Direct and tail transfers carry both their transfer kind and callee identity.
public export
directCall : UOpNode -> Maybe CallTarget
directCall n = case n.instr of
  InstCall fn     => Just (MkCallTarget DirectCall fn)
  InstTailCall fn => Just (MkCallTarget TailCall fn)
  _                 => Nothing

||| Arguments are definitions, never executable instructions. The binder supplies
||| the region and the position supplies the ordinal.
public export
record BlockArg where
  constructor MkBlockArg
  argId    : UOpId
  argTy    : Ty
  argMode  : OwnershipMode

-- A call declares its parameters in the signature, a jump at the target.
-- A Rust leaf borrows its whole input spine.
public export
data OperandModes = BySignature (List (Ty, OwnershipMode))
                  | ByArguments (List BlockArg)
                  | BorrowAll

public export
externalModes : External -> Nat -> OperandModes
externalModes (RustCall _) _ = BorrowAll
externalModes (BuiltinCall s) arity = BySignature (extCallParamSpecs s arity)

-- Read each actual occurrence once, including repeated values. Surplus
-- operands consume by default rather than disappearing in a truncating zip.
public export
foldOperandModes : Monad m => (a -> UOpId -> OwnershipMode -> m a) ->
                   a -> OperandModes -> List UOpId -> m a
foldOperandModes _ acc _ [] = pure acc
foldOperandModes step acc modes (u :: us) = do
  let (mode, rest) = case modes of
        BySignature ((_, m) :: ps) => (m, BySignature ps)
        ByArguments (p :: ps) => (p.argMode, ByArguments ps)
        BorrowAll => (Borrow, BorrowAll)
        _ => (Owned, modes)
  val <- step acc u mode
  foldOperandModes step val rest us

public export
Eq UOpNode where
  a == b = a.nodeId == b.nodeId
        && a.ty     == b.ty
        && a.home   == b.home
        && a.src    == b.src
        && a.instr  == b.instr

public export
argSpec : BlockArg -> (Ty, OwnershipMode)
argSpec a = (a.argTy, a.argMode)

||| Binder identities are local to their block, the transfer contract is not.
export
sameArgumentSpecs : List BlockArg -> List BlockArg -> Bool
sameArgumentSpecs xs ys = map argSpec xs == map argSpec ys

public export
Eq BlockArg where
  a == b = a.argId == b.argId && argSpec a == argSpec b

public export
record RegionNode where
  constructor MkRegionNode
  rgnId  : RegionId
  parent : Maybe RegionId
  kind   : RegionKind
  args   : List BlockArg
  decls  : List (Nat, RegionId)
  stmts  : List UOpId
  term   : UOpId

namespace RegionNode
  public export
  (.params) : RegionNode -> List UOpId
  (.params) r = map argId r.args

public export
Eq RegionNode where
  a == b = a.rgnId == b.rgnId && a.parent == b.parent && a.kind == b.kind
        && a.args == b.args && a.decls == b.decls && a.stmts == b.stmts && a.term == b.term

export
parameterAt : RegionNode -> UOpId -> Maybe (Nat, BlockArg)
parameterAt r u = go 0 r.args
  where
    go : Nat -> List BlockArg -> Maybe (Nat, BlockArg)
    go _ [] = Nothing
    go i (a :: rest) = if u == a.argId then Just (i, a) else go (S i) rest

public export
traverseBlockArg : Applicative f => (UOpId -> f UOpId) -> BlockArg -> f BlockArg
traverseBlockArg f a = (\i => {argId := i} a) <$> f a.argId

public export
data SpineItem = Declare RegionId | Execute UOpId

public export
data SpineOrderError = ErrInvalidDeclOffset RegionId

public export
Eq SpineOrderError where
  ErrInvalidDeclOffset a == ErrInvalidDeclOffset b = a == b

public export
Show SpineOrderError where
  show (ErrInvalidDeclOffset r) = "invalid declaration offset in region " ++ show r

||| A declaration sits between statements. Repeated offsets preserve lexical
||| order, including for a block whose only executable action is its exit.
public export
orderedSpine : RegionNode -> Either SpineOrderError (List SpineItem)
orderedSpine r = go r.decls r.stmts 0 []
  where
    go : List (Nat, RegionId) -> List UOpId -> Nat -> List SpineItem -> Either SpineOrderError (List SpineItem)
    go [] ss _ acc = Right (reverseOnto (map Execute ss) acc)
    go ds@((at, k) :: rest) ss i acc =
      if at == i then go rest ss i (Declare k :: acc)
      else case ss of
        [] => Left (ErrInvalidDeclOffset r.rgnId)
        u :: us => go ds us (S i) (Execute u :: acc)

public export
splitSpine : List SpineItem -> (List (Nat, RegionId), List UOpId)
splitSpine = go 0 [] []
  where
    go : Nat -> List (Nat, RegionId) -> List UOpId -> List SpineItem -> (List (Nat, RegionId), List UOpId)
    go _ ds ss [] = (reverse ds, reverse ss)
    go n ds ss (Declare k :: xs) = go n ((n,k) :: ds) ss xs
    go n ds ss (Execute u :: xs) = go (S n) ds (u :: ss) xs

public export
withSpine : RegionNode -> List SpineItem -> RegionNode
withSpine r items = let (ds, ss) = splitSpine items in {decls := ds, stmts := ss} r

-- The old spine is a subsequence. Every insertion before a boundary
-- moves that boundary and the declarations attached to it together.
export
insertBindings : RegionNode -> List UOpId -> RegionNode
insertBindings rn us =
  { stmts := us, decls := shift 0 0 rn.stmts us rn.decls } rn
  where
    shift : (oldPos, newPos : Nat) -> List UOpId -> List UOpId -> List (Nat, RegionId) -> List (Nat, RegionId)
    shift _ _ _ _ [] = []
    shift _ j _ [] ds = map (\(_, r) => (j, r)) ds
    shift i j old (u :: rest) ds = case old of
      v :: vs => if u == v
        then let (here, later) = span (\(pos, _) => pos == i) ds in
             map (\(_, r) => (j, r)) here ++ shift (S i) (S j) vs rest later
        else shift i (S j) old rest ds
      [] => let end = S j + length rest in map (\(_, r) => (end, r)) ds

-- Keep the declarations at the same cuts when removing statements.
export
retainBindings : RegionNode -> List UOpId -> RegionNode
retainBindings rn us =
  { stmts := us, decls := thin 0 0 rn.stmts us rn.decls } rn
  where
    thin : (oldPos, newPos : Nat) -> List UOpId -> List UOpId -> List (Nat, RegionId) -> List (Nat, RegionId)
    thin _ _ _ _ [] = []
    thin _ j [] _ ds = map (\(_, r) => (j, r)) ds
    thin i j (u :: rest) ys ds =
      let (here, later) = span (\(pos, _) => pos == i) ds
          (k, zs) = case ys of
            v :: vs => if u == v then (S j, vs) else (j, ys)
            [] => (j, [])
      in map (\(_, r) => (j, r)) here ++ thin (S i) k rest zs later

public export
isLabelKind : RegionKind -> Bool
isLabelKind RgnJoin = True
isLabelKind RgnLoop = True
isLabelKind _ = False

public export
data TransferClass = EnterLoop | RepeatLoop | EnterJoin

public export
transferClass : RegionId -> List RegionId -> RegionNode -> Maybe TransferClass
transferClass source loops target = case target.kind of
  RgnJoin => Just EnterJoin
  RgnLoop => if elem target.rgnId loops then Just RepeatLoop
             else if target.parent == Just source then Just EnterLoop else Nothing
  _ => Nothing

||| A row of the function table. The name labels it for the linker and for
||| people. Only the id refers to it.
public export
record FnGraph where
  constructor MkFnGraph
  fnId    : FnId
  fnName  : String
  retTy   : Ty
  root    : RegionId
  nodes   : List UOpNode
  regions : List RegionNode

public export
lookupNode : UOpId -> List UOpNode -> Maybe UOpNode
lookupNode _ [] = Nothing
lookupNode u (n :: ns) = if n.nodeId == u then Just n else lookupNode u ns

public export
lookupRegion : RegionId -> List RegionNode -> Maybe RegionNode
lookupRegion _ [] = Nothing
lookupRegion r (g :: gs) = if g.rgnId == r then Just g else lookupRegion r gs

public export
fastRootRegion : FnGraph -> Maybe RegionNode
fastRootRegion g = lookupRegion g.root g.regions

namespace FnGraph
  -- Admission establishes one root by ID, regardless of inventory order.
  public export
  (.rootArgs) : FnGraph -> Maybe (List BlockArg)
  (.rootArgs) g = map (.args) (fastRootRegion g)

  public export
  (.params) : FnGraph -> List (Ty, OwnershipMode)
  (.params) g = maybe [] (map argSpec) g.rootArgs

  public export
  (.paramCount) : FnGraph -> Nat
  (.paramCount) g = maybe 0 length g.rootArgs

||| The global iteration domain makes the function a kernel.
public export
isGpuKernelFn : FnGraph -> Bool
isGpuKernelFn fg = any global fg.nodes
  where
    global : UOpNode -> Bool
    global n = case n.instr of
      InstRange AxisGlobal _ => True
      _ => False

public export
regionCapacity : FnGraph -> Bound Regions
regionCapacity fg = spanning (.rgnId) (widen emptyBound fg.root) fg.regions

public export
foldDefinitions : (a -> UOpId -> Ty -> a) -> a -> FnGraph -> a
foldDefinitions step z g =
  foldl (\n, r => foldl (\m, a => step m a.argId a.argTy) n r.args)
        (foldl (\n, u => step n u.nodeId u.ty) z g.nodes) g.regions

public export
definitionCapacity : FnGraph -> Bound Definitions
definitionCapacity = foldDefinitions (\end, u, _ => widen end u) emptyBound

||| A pure polymorphic linear identity (`the`, `replace`, `assert_total`,
||| `assert_smaller`, `rewrite__impl`) has no body statements or nested
||| regions and returns its sole `Unique` parameter untouched. It never
||| deconstructs, copies, or resets its input, so its `Unique` annotation
||| carries no in-place reset obligation of its own.
public export
isUniqueIdentityFn : FnGraph -> Bool
isUniqueIdentityFn fg = case fg.regions of
  [r] => r.rgnId == fg.root && isNil r.stmts && isNil r.decls &&
         case find (\n => n.nodeId == r.term) fg.nodes of
           Just tn => case (tn.instr, tn.src) of
             (InstReturn, [v]) =>
               any (\a => a.argId == v && a.argMode == Unique && a.argTy == fg.retTy) r.args
               && all (\a => a.argId == v || a.argMode /= Unique) r.args
             _ => False
           Nothing => False
  _ => False

-- Loads establish their own references. Reading a projection instead
-- requires keeping its backing value alive.
public export
loanParents : UOpNode -> List UOpId
loanParents n = case (n.op, n.src) of
  (OpField,      s :: _)    => [s]
  (OpArrayIndex, s :: _)    => [s]
  (OpArrayView,  s :: _)    => [s]
  (OpGuard,      s :: _)    => [s]
  (OpCast,       s :: _)    => if n.ty == TBig then [] else [s]
  (OpWhere,      [_, t, f]) => [t, f]
  _                         => []

public export
Eq FnGraph where
  a == b = a.fnId    == b.fnId
        && a.fnName  == b.fnName
        && a.retTy   == b.retTy
        && a.root    == b.root
        && a.nodes   == b.nodes
        && a.regions == b.regions

||| A closure ID is a slot in the source module's signature table.
||| Only modules before defunctionalization may carry these declarations.
public export
record UIRModule where
  constructor MkUIRModule
  roots    : List1 FnId
  ||| Above every id given out so far, those of deleted functions included.
  nextFn   : Bound Functions
  sums     : SumRows
  closures : ClosEnv
  fns      : List FnGraph

-- The first root is the initial call. All roots participate in liveness,
-- preservation of the external ABI and destination eligibility.
public export
(.entry) : UIRModule -> FnId
(.entry) m = head m.roots

public export
Eq UIRModule where
  a == b = a.roots == b.roots && a.nextFn.size == b.nextFn.size && a.sums == b.sums &&
           a.closures == b.closures && a.fns == b.fns

||| The role of a constructed instruction follows from its constructor.
public export
record CheckedNode (role : OpRole) where
  constructor MkCheckedNode
  node          : UOpNode
  0 roleMatches : opRole node.op = role

public export
bindNode : UOpId -> (t : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
           {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins t} ->
           {auto 0 bindable : (opRole (instructionOp ins) == RoleTerm) = False} -> UOpNode
bindNode u t h xs ins {arity} {result} = BindNode u t h xs ins result arity

public export
mkPureNode : UOpId -> (t : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
             {auto 0 ok : opRole (instructionOp ins) = RolePure} ->
             {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins t} -> CheckedNode RolePure
mkPureNode nid ty home srcs ins {ok} {arity} {result} =
  MkCheckedNode (BindNode nid ty home srcs ins result arity) ok

public export
mkStmtNode : UOpId -> (t : Ty) -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
             {auto 0 ok : opRole (instructionOp ins) = RoleStmt} ->
             {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins t} -> CheckedNode RoleStmt
mkStmtNode nid ty home srcs ins {ok} {arity} {result} =
  MkCheckedNode (BindNode nid ty home srcs ins result arity) ok

public export
mkTermNode : UOpId -> RegionId -> (xs : List UOpId) -> (ins : Instruction) ->
             {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
             {auto 0 arity : Fits ins xs} -> CheckedNode RoleTerm
mkTermNode nid home srcs ins {ok} {arity} =
  MkCheckedNode (allocatedNode nid TUnit home srcs ins {arity}) ok

public export
retargetCall : UOpNode -> FnId -> List UOpId -> UOpNode
retargetCall nd fn args = case directCall nd of
  Just (MkCallTarget DirectCall _) => (mkStmtNode nd.nodeId nd.ty nd.home args (InstCall fn)).node
  Just (MkCallTarget TailCall _) => (mkTermNode nd.nodeId nd.home args (InstTailCall fn)).node
  Nothing => nd

||| A function in no module yet. It can call only itself.
export
loneGraph : String -> Ty -> RegionId -> List UOpNode -> List RegionNode -> FnGraph
loneGraph = MkFnGraph (fst (allot emptyBound))

||| Functions built on their own. Each but the entry gets a new id. Its calls to others name nothing.
export
kernelModule : FnGraph -> List FnGraph -> UIRModule
kernelModule entry others =
  let (ids, end) = allotAll (length others) (widen emptyBound entry.fnId)
      named = \fn, g => { fnId := fn, nodes $= map (\n =>
        retargetCall n (if map (.callee) (directCall n) == Just g.fnId then fn else fst (allot end)) n.src) } g
  in MkUIRModule (entry.fnId ::: []) end [] [] (entry :: zipWith named (toList ids) others)

public export
regionFromSpine : RegionId -> Maybe RegionId -> RegionKind -> List BlockArg -> List SpineItem -> UOpId -> RegionNode
regionFromSpine rid par kind ps items tm =
  let (ds, ss) = splitSpine items in MkRegionNode rid par kind ps ds ss tm

-- Typed scoped hash-consing table (zero String keys, exact IEEE-754 float bits)

public export
data PureKey : Type where
  PKConst      : ConstVal -> PureKey
  PKAlu        : (op : AluOp) -> Ty -> (xs : List UOpId) ->
                 {auto 0 size : aluArity op = length xs} -> PureKey
  PKCast       : (op : CastOp) -> (ty : Ty) -> UOpId ->
                 {auto 0 scalar : scalarCast op ty = True} -> PureKey
  PKWhere      : (ty : Ty) -> UOpId -> UOpId -> UOpId ->
                 {auto 0 scalar : isManagedTy ty = False} -> PureKey

public export
Eq PureKey where
  PKConst a == PKConst b = a == b
  PKAlu o1 t1 s1 == PKAlu o2 t2 s2 = o1 == o2 && t1 == t2 && s1 == s2
  PKCast c1 t1 u1 == PKCast c2 t2 u2 = c1 == c2 && t1 == t2 && u1 == u2
  PKWhere t1 c1 a1 b1 == PKWhere t2 c2 a2 b2 = t1 == t2 && c1 == c2 && a1 == a2 && b1 == b2
  _ == _ = False

export cmpTy : Ty -> Ty -> Ordering
cmpTyList : List Ty -> List Ty -> Ordering

cmpTy (TInt w1 s1)    (TInt w2 s2)    = compare (widthCode w1) (widthCode w2) <+> compare (signedCode s1) (signedCode s2)
cmpTy (TSum x)        (TSum y)        = compare x y
cmpTy (TProd xs)      (TProd ys)      = cmpTyList xs ys
cmpTy (TArray r1 t1)  (TArray r2 t2)  = compare r1 r2 <+> cmpTy t1 t2
cmpTy (TLArray r1 t1) (TLArray r2 t2) = compare r1 r2 <+> cmpTy t1 t2
cmpTy (TIORef t1)     (TIORef t2)     = cmpTy t1 t2
cmpTy (TIOArray t1)   (TIOArray t2)   = cmpTy t1 t2
cmpTy (TClosure x)    (TClosure y)    = compare x y
cmpTy (TMemo t1)      (TMemo t2)      = cmpTy t1 t2
cmpTy (THolePtr t1)   (THolePtr t2)   = cmpTy t1 t2
cmpTy (TPacked4 p1)   (TPacked4 p2)   = compare (packed4Code p1) (packed4Code p2)
cmpTy (TVec n1 t1)    (TVec n2 t2)    = compare n1 n2 <+> cmpTy t1 t2
cmpTy (TFin b1)       (TFin b2)       = compare b1 b2
cmpTy a               b               = compare (tyTag a) (tyTag b)

cmpTyList []        []        = EQ
cmpTyList []        (_ :: _)  = LT
cmpTyList (_ :: _)  []        = GT
cmpTyList (x :: xs) (y :: ys) = cmpTy x y <+> cmpTyList xs ys

cmpAluOp : AluOp -> AluOp -> Ordering
cmpAluOp (AluLop3 x) (AluLop3 y) = compare x y
cmpAluOp a b = compare (aluOpCode a) (aluOpCode b)

pureKeyTag : PureKey -> Bits8
pureKeyTag (PKConst _)       = 0
pureKeyTag (PKAlu _ _ _)     = 1
pureKeyTag (PKCast _ _ _)    = 2
pureKeyTag (PKWhere _ _ _ _) = 3

public export
Ord PureKey where
  compare a b = case compare (pureKeyTag a) (pureKeyTag b) of
    EQ => case (a, b) of
      (PKConst x, PKConst y) => compare x y
      (PKAlu o1 t1 s1, PKAlu o2 t2 s2) => cmpAluOp o1 o2 <+> cmpTy t1 t2 <+> compare s1 s2
      (PKCast c1 t1 u1, PKCast c2 t2 u2) => compare (castOpCode c1) (castOpCode c2) <+> cmpTy t1 t2 <+> compare u1 u2
      (PKWhere t1 c1 a1 b1, PKWhere t2 c2 a2 b2) => cmpTy t1 t2 <+> compare c1 c2 <+> compare a1 a2 <+> compare b1 b2
      _ => EQ
    ord => ord

public export
floatingRecipe : UOpNode -> Bool
floatingRecipe n = case n.instr of
  InstCast op => scalarCast op n.ty
  InstWhere   => not (isManagedTy n.ty)
  i           => opCanHashCons (instructionOp i)

-- A consumer requests the operands that actually execute at this point.
-- The ready set belongs to that consumer's current activation. Traversing
-- an operand before its user preserves order even in a shared expression.
export
foldRecipes : List UOpNode -> (UOpId -> Maybe UOpNode) -> (st -> UOpId -> Bool) ->
              (UOpId -> err) -> (UOpNode -> st -> Either err st) -> List UOpId -> st -> Either err st
foldRecipes inventory fetch ready missing bind = flip (foldlM (need inventory))
  where
    need : List UOpNode -> st -> UOpId -> Either err st
    need depth state u = if ready state u then Right state else case depth of
      [] => Left (missing u)
      _ :: rest => do
        Just n <- pure (fetch u) | Nothing => Left (missing u)
        unless (floatingRecipe n) (Left (missing u))
        prior <- foldlM (need rest) state n.src
        bind n prior

-- Origins compose in element units. A view replaces the shape and
-- strides of its parent, retaining the actual backing identity.
-- Sealed constructor + shared existential `rank` make extent/stride
-- length mismatch unrepresentable.
export
data StridedView : Type where
  MkStridedView : {rank : Nat} ->
                  (base    : UOpId) ->
                  (offset  : UOpId) ->
                  (origins : List UOpId) ->
                  (extents : Vect rank UOpId) ->
                  (strides : Vect rank UOpId) ->
                  StridedView

namespace StridedView
  export
  (.base) : StridedView -> UOpId
  (.base) (MkStridedView b _ _ _ _) = b

  export
  (.offset) : StridedView -> UOpId
  (.offset) (MkStridedView _ o _ _ _) = o

  export
  (.origins) : StridedView -> List UOpId
  (.origins) (MkStridedView _ _ os _ _) = os

  export
  (.extents) : StridedView -> List UOpId
  (.extents) (MkStridedView _ _ _ es _) = toList es

  export
  (.strides) : StridedView -> List UOpId
  (.strides) (MkStridedView _ _ _ _ ss) = toList ss

0 predEq : S a = S b -> a = b
predEq Refl = Refl

splitExact : (k : Nat) -> (xs : List a) -> (0 exact : k + m = length xs) ->
             (Vect k a, Subset (List a) (\ys => m = length ys))
splitExact Z     xs        eq = ([], Element xs eq)
splitExact (S _) []        Refl impossible
splitExact (S k) (x :: xs) eq =
  let (vs, rest) = splitExact k xs (predEq eq)
  in (x :: vs, rest)

export
viewLayout : UOpNode -> Maybe StridedView
viewLayout (BindNode _ _ _ xs (InstArrayView rank) _ count) = Just (layout xs count)
  where
    layout : (ids : List UOpId) -> (0 exact : S (S (rank + rank)) = length ids) -> StridedView
    layout [] Refl impossible
    layout [_] Refl impossible
    layout (buf :: off :: rest) eq =
      let (es, Element tail tailEq) = splitExact rank rest (predEq (predEq eq))
          (ss, _) = splitExact {m = 0} rank tail (rewrite plusZeroRightNeutral rank in tailEq)
      in MkStridedView buf off [] es ss
viewLayout _ = Nothing

export
attachParent : StridedView -> Maybe StridedView -> StridedView
attachParent v Nothing = v
attachParent (MkStridedView {rank} _ off origs es ss) (Just (MkStridedView pbase poff porigs _ _)) =
  MkStridedView {rank} pbase off (origs ++ (poff :: porigs)) es ss

public export
data IndexAddress = Address UOpId (List UOpId) (List (UOpId, UOpId))

public export
data IndexAddressError
  = ErrIndexRankMismatch UOpId
  | ErrNeedsStridedView UOpId

public export
Eq IndexAddressError where
  ErrIndexRankMismatch a == ErrIndexRankMismatch b = a == b
  ErrNeedsStridedView  a == ErrNeedsStridedView  b = a == b
  _                      == _                      = False

public export
Show IndexAddressError where
  show (ErrIndexRankMismatch u) = "array_index rank mismatch on v" ++ show u
  show (ErrNeedsStridedView  u) = "buffer v" ++ show u ++ " needs an explicit strided view"

zipAxes : Vect k a -> Vect k b -> Vect k c -> List (a, b, c)
zipAxes []        []        []        = []
zipAxes (x :: xs) (y :: ys) (z :: zs) = (x, y, z) :: zipAxes xs ys zs

||| Pair each index with its exact matching extent and stride from a sealed `StridedView`.
export
viewIndexAxes : StridedView -> List UOpId -> Either IndexAddressError (UOpId, List UOpId, List (UOpId, UOpId, UOpId))
viewIndexAxes (MkStridedView {rank} base off origs es ss) indices =
  case toVect rank indices of
    Nothing => Left (ErrIndexRankMismatch base)
    Just ix => Right (base, off :: origs, zipAxes ix es ss)

export
indexAddress : Maybe StridedView -> UOpId -> List UOpId -> Either IndexAddressError IndexAddress
indexAddress (Just (MkStridedView {rank} base off origs _ ss)) _ indices =
  case toVect rank indices of
    Nothing => Left (ErrIndexRankMismatch base)
    Just ix => Right (Address base (off :: origs) (zip (toList ix) (toList ss)))
indexAddress Nothing buf [] = Right (Address buf [] [])
indexAddress Nothing buf [i] = Right (Address buf [i] [])
indexAddress Nothing buf _ = Left (ErrNeedsStridedView buf)

public export
recipeNode : UOpId -> RegionId -> PureKey -> UOpNode
recipeNode u r (PKConst c) = allocatedNode u (constTy c) r [] (InstConst c)
recipeNode u r (PKAlu op t xs {size}) = allocatedNode u t r xs (InstAlu op) {arity = size}
recipeNode u r (PKCast op t x) = allocatedNode u t r [x] (InstCast op)
recipeNode u r (PKWhere t c a b) = allocatedNode u t r [c,a,b] InstWhere

public export
ScopedTable : Type
ScopedTable = List (SM.SortedMap PureKey UOpId)

public export
emptyScopes : ScopedTable
emptyScopes = []

public export
lookupScope : PureKey -> ScopedTable -> Maybe UOpId
lookupScope _ [] = Nothing
lookupScope k (layer :: rest) =
  case SM.lookup k layer of
    Just u  => Just u
    Nothing => lookupScope k rest

public export
insertScope : PureKey -> UOpId -> ScopedTable -> ScopedTable
insertScope k u [] = [SM.singleton k u]
insertScope k u (layer :: rest) = SM.insert k u layer :: rest

public export
pushScope : ScopedTable -> ScopedTable
pushScope st = SM.empty :: st

public export
popScope : ScopedTable -> ScopedTable
popScope [] = []
popScope (_ :: rest) = rest

-- Total Arena Lowering Builder (sealed constructor; inspectable via erased lemmas)

export
data BuildState : Type where
  MkBuildState : (nodeEnd : Bound Definitions) -> (rgnEnd : Bound Regions) ->
                 (nodesRev : List UOpNode) -> (rgnsRev : List RegionNode) ->
                 (scopes : ScopedTable) -> BuildState

namespace BuildState
  public export
  (.nextNode) : BuildState -> UOpId
  (.nextNode) (MkBuildState nn _ _ _ _) = fst (allot nn)

  public export
  (.nextRgn) : BuildState -> RegionId
  (.nextRgn) (MkBuildState _ nr _ _ _) = fst (allot nr)

  public export
  (.nodesRev) : BuildState -> List UOpNode
  (.nodesRev) (MkBuildState _ _ ns _ _) = ns

  public export
  (.rgnsRev) : BuildState -> List RegionNode
  (.rgnsRev) (MkBuildState _ _ _ rs _) = rs

  public export
  (.scopes) : BuildState -> ScopedTable
  (.scopes) (MkBuildState _ _ _ _ sc) = sc

||| The region of a function body is the first to be numbered.
public export
rootId : RegionId
rootId = fst (allot emptyBound)

public export
initBuild : BuildState
initBuild = MkBuildState emptyBound emptyBound [] [] emptyScopes

public export
bumpNextNode : BuildState -> BuildState
bumpNextNode (MkBuildState nn nr ns rs sc) = MkBuildState (snd (allot nn)) nr ns rs sc

public export
enterRegionWithScopes : ScopedTable -> BuildState -> BuildState
enterRegionWithScopes sc' (MkBuildState nn nr ns rs _) = MkBuildState nn (snd (allot nr)) ns rs sc'

public export
finishRegionWithScopes : ScopedTable -> RegionNode -> BuildState -> BuildState
finishRegionWithScopes sc' rn (MkBuildState nn nr ns rs _) = MkBuildState nn nr ns (rn :: rs) sc'

public export
enterRegionState : BuildState -> BuildState
enterRegionState st = enterRegionWithScopes (pushScope st.scopes) st

||| Enter an isolated child region (`RgnLambda`, `RgnMemo`, `RgnUpdateBody`),
||| resetting hash-cons scopes to `emptyScopes` so pure nodes inside the
||| isolated body can never reuse an outer region's `UOpId`.
public export
enterIsolatedRegionState : BuildState -> BuildState
enterIsolatedRegionState st = enterRegionWithScopes emptyScopes st

public export
finishRegionState : RegionNode -> BuildState -> BuildState
finishRegionState rn st = finishRegionWithScopes (popScope st.scopes) rn st

public export
finishRegionRestoreScopes : ScopedTable -> RegionNode -> BuildState -> BuildState
finishRegionRestoreScopes sc rn st = finishRegionWithScopes sc rn st

public export
allocNode : Ty -> RegionId -> (ss : List UOpId) -> (ins : Instruction) ->
            {auto 0 arity : Fits ins ss} -> BuildState -> (UOpId, BuildState)
allocNode t r ss ins {arity} (MkBuildState nn nr ns rs sc) =
  let (u, end) = allot nn in (u, MkBuildState end nr (allocatedNode u t r ss ins {arity} :: ns) rs sc)

emitConsed : RegionId -> PureKey -> BuildState -> (UOpId, Bool, BuildState)
emitConsed r key st@(MkBuildState nn nr ns rs sc) = case lookupScope key sc of
  Just hit => (hit, False, st)
  Nothing =>
    let (u, end) = allot nn in (u, False, MkBuildState end nr (recipeNode u r key :: ns) rs (insertScope key u sc))

-- Erased observation lemmas for sealed `BuildState` steps (zero access to `MkBuildState`).
public export
0 recipeState : RegionId -> PureKey -> BuildState -> BuildState
recipeState r k st = snd (snd (emitConsed r k st))

export
0 isolatedRegionScopesEmpty : (st : BuildState) -> (enterIsolatedRegionState st).scopes = UOp.Arena.emptyScopes
isolatedRegionScopesEmpty (MkBuildState _ _ _ _ _) = Refl

export
0 bumpNextNodeEq : (st : BuildState) ->
                   ((bumpNextNode st).nextNode.ordinal = S st.nextNode.ordinal,
                    (bumpNextNode st).nextRgn = st.nextRgn,
                    (bumpNextNode st).nodesRev = st.nodesRev,
                    (bumpNextNode st).rgnsRev = st.rgnsRev,
                    (bumpNextNode st).scopes = st.scopes)
bumpNextNodeEq (MkBuildState _ _ _ _ _) = (Refl, Refl, Refl, Refl, Refl)

export
0 allocNodeEq : (t : Ty) -> (r : RegionId) -> (ss : List UOpId) -> (ins : Instruction) ->
                {auto 0 arity : Fits ins ss} -> (st : BuildState) ->
                (fst (allocNode t r ss ins {arity} st) = st.nextNode,
                 (snd (allocNode t r ss ins {arity} st)).nextNode.ordinal = S st.nextNode.ordinal,
                 (snd (allocNode t r ss ins {arity} st)).nextRgn = st.nextRgn,
                 (snd (allocNode t r ss ins {arity} st)).nodesRev = allocatedNode st.nextNode t r ss ins {arity} :: st.nodesRev,
                 (snd (allocNode t r ss ins {arity} st)).rgnsRev = st.rgnsRev,
                 (snd (allocNode t r ss ins {arity} st)).scopes = st.scopes)
allocNodeEq _ _ _ _ (MkBuildState _ _ _ _ _) = (Refl, Refl, Refl, Refl, Refl, Refl)

export
0 enterRegionWithEq : (sc' : ScopedTable) -> (st : BuildState) ->
                      ((enterRegionWithScopes sc' st).nextNode = st.nextNode,
                       (enterRegionWithScopes sc' st).nextRgn.ordinal = S st.nextRgn.ordinal,
                       (enterRegionWithScopes sc' st).nodesRev = st.nodesRev,
                       (enterRegionWithScopes sc' st).rgnsRev = st.rgnsRev,
                       (enterRegionWithScopes sc' st).scopes = sc')
enterRegionWithEq _ (MkBuildState _ _ _ _ _) = (Refl, Refl, Refl, Refl, Refl)

export
0 initBuildNextRgn : UOp.Arena.initBuild.nextRgn = UOp.Arena.rootId
initBuildNextRgn = Refl

export
0 initBuildRgns : UOp.Arena.initBuild.rgnsRev = []
initBuildRgns = Refl

export
0 enterRegionNextRgn : (sc' : ScopedTable) -> (st : BuildState) ->
                       (enterRegionWithScopes sc' st).nextRgn.ordinal = S st.nextRgn.ordinal
enterRegionNextRgn _ (MkBuildState _ _ _ _ _) = Refl

export
0 enterRegionRgns : (sc' : ScopedTable) -> (st : BuildState) ->
                    (enterRegionWithScopes sc' st).rgnsRev = st.rgnsRev
enterRegionRgns _ (MkBuildState _ _ _ _ _) = Refl

export
0 finishRegionRgns : (sc' : ScopedTable) -> (rn : RegionNode) -> (st : BuildState) ->
                     (finishRegionWithScopes sc' rn st).rgnsRev = rn :: st.rgnsRev
finishRegionRgns _ _ (MkBuildState _ _ _ _ _) = Refl

export
0 finishRegionWithEq : (sc' : ScopedTable) -> (rn : RegionNode) -> (st : BuildState) ->
                       ((finishRegionWithScopes sc' rn st).nextNode = st.nextNode,
                        (finishRegionWithScopes sc' rn st).nextRgn = st.nextRgn,
                        (finishRegionWithScopes sc' rn st).nodesRev = st.nodesRev,
                        (finishRegionWithScopes sc' rn st).rgnsRev = rn :: st.rgnsRev,
                        (finishRegionWithScopes sc' rn st).scopes = sc')
finishRegionWithEq _ _ (MkBuildState _ _ _ _ _) = (Refl, Refl, Refl, Refl, Refl)

export
0 onRecipeState : (r : RegionId) -> (k : PureKey) -> (st : BuildState) ->
                  (p : BuildState -> Type) -> p st ->
                  ((st1 : BuildState) ->
                    st1.nextNode.ordinal = S st.nextNode.ordinal ->
                    st1.nextRgn = st.nextRgn ->
                    st1.nodesRev = recipeNode st.nextNode r k :: st.nodesRev ->
                    st1.rgnsRev = st.rgnsRev ->
                    st1.scopes = insertScope k st.nextNode st.scopes ->
                    p st1) ->
                  p (recipeState r k st)
onRecipeState r k (MkBuildState nn nr ns rs sc) p hit miss with (lookupScope k sc)
  _ | Just _ = hit
  _ | Nothing = miss (MkBuildState (snd (allot nn)) nr (recipeNode (fst (allot nn)) r k :: ns) rs (insertScope k (fst (allot nn)) sc)) Refl Refl Refl Refl Refl

public export
scheduledResult : (UOpId, BuildState) -> (UOpId, Bool, BuildState)
scheduledResult (u, next) = (u, True, next)

public export
lowerBinding : RegionId -> Env ctx UOpId -> Binding tenv ctx gctx t -> BuildState -> (UOpId, Bool, BuildState)
lowerBinding r _ (EConst c) st =
  emitConsed r (PKConst c) st
lowerBinding r env (EAluUnary op v resTy {tyOk}) st =
  let u = lookupVar env v
  in emitConsed r (PKAlu op resTy [u] {size = typedArity (ATUnary tyOk)}) st
lowerBinding r env (EAluBin op v1 v2 resTy {tyOk}) st =
  let u1 = lookupVar env v1
      u2 = lookupVar env v2
  in emitConsed r (PKAlu op resTy [u1, u2] {size = typedArity (ATBin tyOk)}) st
lowerBinding r env (EAluDiv op a v1 v2 {tyOk}) st =
  let u1 = lookupVar env v1
      u2 = lookupVar env v2
  in emitConsed r (PKAlu op a [u1, u2] {size = typedArity (ATDiv tyOk)}) st
lowerBinding r env (EAluTernary op v1 v2 v3 resTy {tyOk}) st =
  let u1 = lookupVar env v1
      u2 = lookupVar env v2
      u3 = lookupVar env v3
  in emitConsed r (PKAlu op resTy [u1, u2, u3] {size = typedArity (ATTernary tyOk)}) st
lowerBinding r env (ECast cop v ty) st with (decideBool (scalarCast cop ty))
  _ | IsTrue scalar = emitConsed r (PKCast cop ty (lookupVar env v) {scalar}) st
  _ | IsFalse _ = scheduledResult (allocNode ty r [lookupVar env v] (InstCast cop) st)
lowerBinding r env (EWhere a c t f) st with (decideBool (isManagedTy a))
  _ | IsTrue _ = scheduledResult (allocNode a r [lookupVar env c, lookupVar env t, lookupVar env f] InstWhere st)
  _ | IsFalse managed = emitConsed r (PKWhere a (lookupVar env c) (lookupVar env t) (lookupVar env f) {scalar = managed}) st
lowerBinding r env (EFieldVal sid cid fidx fty v) st =
  let u = lookupVar env v
  in scheduledResult (allocNode fty r [u] (InstField sid cid fidx) st)
lowerBinding r env (ETag v) st =
  let u = lookupVar env v
  in scheduledResult (allocNode (TInt W32 Unsigned) r [u] InstTag st)
lowerBinding r env (EArrayIndex a arr idxs) st =
  let ua = lookupVar env arr
      us = lookupVectVars env idxs
  in scheduledResult (allocNode a r (ua :: us) InstArrayIndex st)
lowerBinding r env (EArrayView a arr outRank off exts strs) st =
  scheduledResult (allocNode (TArray outRank a) r (lookupVar env arr :: lookupVar env off ::
    (lookupVectVars env exts ++ lookupVectVars env strs)) (InstArrayView outRank)
    {arity = cong S (cong S (viewCount env exts strs))} st)

public export
allocParamsEnv : (ps : List (Ty, OwnershipMode)) -> BuildState ->
                 (List BlockArg, Env (map Builtin.fst ps) UOpId, BuildState)
allocParamsEnv [] st = ([], ENil, st)
allocParamsEnv ((t, m) :: rest) st =
  let u = st.nextNode
      (us, envRest, st2) = allocParamsEnv rest (bumpNextNode st)
  in (MkBlockArg u t m :: us, ECons u envRest, st2)

public export
allocUniform : OwnershipMode -> (ts : List Ty) -> BuildState ->
               (List BlockArg, Env ts UOpId, BuildState)
allocUniform _ [] st = ([], ENil, st)
allocUniform m (t :: ts) st =
  let u = st.nextNode
      (us, envRest, st2) = allocUniform m ts (bumpNextNode st)
  in (MkBlockArg u t m :: us, ECons u envRest, st2)

mutual
  public export
  lowerRegionBody : RegionId -> Env joins RegionId -> Env loops RegionId -> Env ctx UOpId ->
                    List SpineItem -> Region tenv sigs cenv ph joins loops ctx gctx retT ->
                    BuildState -> (List SpineItem, UOpId, BuildState)
  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLet e k) st =
    let (u, scheduled, st1) = lowerBinding r vEnv e st
        stmtsRev' = if scheduled then Execute u :: stmtsRev else stmtsRev
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) stmtsRev' k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SGuard g cause loc t ts v extras body {ok}) st =
    let (u, st1) = allocNode t r (lookupVar vEnv v :: lookupAllVars vEnv extras) (InstGuard g cause loc)
                              {arity = guardOperands vEnv extras ok} st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) body st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SJoin jParams jBody cont) st =
    let (jr, st1) = buildSubRegionSpecs (Just r) RgnJoin jEnv lEnv vEnv jParams jBody st
    in lowerRegionBody r (ECons jr jEnv) lEnv vEnv (Declare jr :: stmtsRev) cont st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLoop lParams inits body) st =
    let lr = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocParamsEnv lParams st0
        (bStmts, bTerm, st2) = lowerRegionBody lr jEnv (ECons lr lEnv) (appendEnv pEnv vEnv) [] body st1
        rNode = regionFromSpine lr (Just r) RgnLoop pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        initIds = lookupAllVars vEnv inits
        (termId, st5) = allocNode TUnit r initIds (InstJump lr) st3
    in (reverse (Declare lr :: stmtsRev), termId, st5)

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SCall {sig} _ args k) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode sig.retTy r us (InstCall sig.fnId) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SExtCall sym args k) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode (builtinExtSym sym).ret r us (InstExtCall (BuiltinCall sym)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SCon sid cid _ finits k) st =
    let us = lookupFieldInits vEnv finits
        hmask = holeMaskOf finits
        (u, st1) = allocNode (TSum sid) r us (InstCon sid cid (formation hmask)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleRoot hty k) st =
    let (u, st1) = allocNode (THolePtr hty) r [] (InstHole HoleRoot) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleField _ _ fidx hty cell k) st =
    let uc = lookupVar vEnv cell
        (u, st1) = allocNode (THolePtr hty) r [uc] (InstHole (HoleField fidx)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleFill hp val k) st =
    let uh = lookupVar vEnv hp
        uv = lookupVar vEnv val
        (u, st1) = allocNode TUnit r [uh, uv] (InstHole HoleFill) st
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SHoleTake a hp k) st =
    let uh = lookupVar vEnv hp
        (u, st1) = allocNode a r [uh] (InstHole HoleTake) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLambda cid capTys argPs _ caps body k) st =
    let capIds = lookupAllVars vEnv caps
        lamR = st.nextRgn
        st0 = enterIsolatedRegionState st
        (pIds, pEnv, st1) = allocParamsEnv (argPs ++ map (\t => (t, Owned)) capTys) st0
        (bStmts, bTerm, st2) = lowerRegionBody lamR ENil ENil pEnv [] body st1
        rNode = regionFromSpine lamR (Just r) RgnLambda pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocNode (TClosure cid) r capIds (InstLambda cid lamR) st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SApply clos _ resTy args k) st =
    let uc = lookupVar vEnv clos
        us = lookupAllVars vEnv args
        (u, st1) = allocNode resTy r (uc :: us) InstApply st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SMemoDelay resTy isCaf capTys caps body k) st =
    let capIds = lookupAllVars vEnv caps
        memoR = st.nextRgn
        st0 = enterIsolatedRegionState st
        (pIds, pEnv, st1) = allocUniform Owned capTys st0
        (bStmts, bTerm, st2) = lowerRegionBody memoR ENil ENil pEnv [] body st1
        rNode = regionFromSpine memoR (Just r) RgnMemo pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocNode (TMemo resTy) r capIds (InstMemoDelay isCaf memoR) st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SMemoForce loc a thunk k) st =
    let ut = lookupVar vEnv thunk
        (u, st1) = allocNode a r [ut] (InstMemoForce loc) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SArrayBuild {rank} result exts body k) st =
    let bR = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocUniform Borrow (repeatTy rank (TInt W64 Signed)) st0
        (bStmts, bTerm, st2) = lowerRegionBody bR ENil ENil (appendEnv pEnv vEnv) [] body st1
        rNode = regionFromSpine bR (Just r) RgnArrayBody pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocNode result r (lookupVectVars vEnv exts) (InstArrayBuild rank bR)
                              {arity = extentCount vEnv exts} st3
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SRange axis ext body k) st =
    let ue = lookupVar vEnv ext
        (bR, st1) = buildSubRegionSpecs (Just r) RgnRangeBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st
        (u, st2) = allocNode TUnit r [ue] (InstRange axis bR) st1
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st2

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReduce step arithmetic ext initV body k) st =
    let ue = lookupVar vEnv ext
        ui = lookupVar vEnv initV
        (bR, st1) = buildSubRegionSpecs (Just r) RgnReduceBody ENil ENil vEnv [(TInt W64 Signed, Borrow)] body st
        (u, st2) = allocNode step.stateTy r [ue, ui] (InstReduce step arithmetic bR) st1
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st2

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SSync sc k) st =
    let (u, st1) = allocNode TUnit r [] (InstSync sc) st
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SAlloc kind cnt resTy k {valid}) st =
    let (u, st1) = allocNode resTy r (lookupAllVars vEnv cnt) (InstAlloc kind)
                     {arity = allocOperands vEnv cnt valid} st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SLoad t args k) st =
    let (u, st1) = allocNode t r (lookupAllVars vEnv args) InstLoad st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SStore args k) st =
    let (u, st1) = allocNode TUnit r (lookupAllVars vEnv args) InstStore st
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SExchange sc ch t args k) st =
    let (u, st1) = allocNode t r (lookupAllVars vEnv args) (InstExchange sc ch) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SArrayUpdate a buf idx upd k) st =
    let ub = lookupVar vEnv buf
        ui = lookupVar vEnv idx
        uR = st.nextRgn
        st0 = enterIsolatedRegionState st
        (pIds, pEnv, st1) = allocUniform Owned [a] st0
        (bStmts, bTerm, st2) = lowerRegionBody uR ENil ENil pEnv [] upd st1
        rNode = regionFromSpine uR (Just r) RgnUpdateBody pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
        (u, st4) = allocNode TUnit r [ub, ui] (InstArrayUpdate uR) st3
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st4

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SShuffle mode valTy vv vl k) st =
    let uv = lookupVar vEnv vv
        ul = lookupVar vEnv vl
        (u, st1) = allocNode valTy r [uv, ul] (InstShuffle mode) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SDup v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode TUnit r [uv] InstDup st
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SDrop dk v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode TUnit r [uv] (InstDrop dk) st
    in lowerRegionBody r jEnv lEnv vEnv (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SIsUnique v k) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode TBool r [uv] InstIsUnique st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReset cell k) st =
    let uc = lookupVar vEnv cell
        (u, st1) = allocNode TReuseTok r [uc] (InstReset ReleaseFields) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReuse tok sid cid _ fields k) st =
    let ut = lookupVar vEnv tok
        us = lookupReuseInits vEnv fields
        mask = reuseMaskOf fields
        (u, st1) = allocNode (TSum sid) r (ut :: us) (InstReuse sid cid (TryReuse mask)) st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SFrameOp fk bytesOrOff resTy args k {valid}) st =
    let (u, st1) = allocNode resTy r (lookupAllVars vEnv args) (InstFrameOp fk bytesOrOff)
                              {arity = frameOperands vEnv args valid} st
    in lowerRegionBody r jEnv lEnv (ECons u vEnv) (Execute u :: stmtsRev) k st1

  -- Terminators
  lowerRegionBody r _ _ vEnv stmtsRev (TReturn v) st =
    let uv = lookupVar vEnv v
        (u, st1) = allocNode TUnit r [uv] InstReturn st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r jEnv _ vEnv stmtsRev (TJumpJoin jv args) st =
    let jr = lookupJoin jEnv jv
        us = lookupAllVars vEnv args
        (u, st1) = allocNode TUnit r us (InstJump jr) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r _ lEnv vEnv stmtsRev (TJumpLoop lv args) st =
    let lr = lookupLoop lEnv lv
        us = lookupAllVars vEnv args
        (u, st1) = allocNode TUnit r us (InstJump lr) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (TSwitch scrut arms defArm) st =
    let us = lookupVar vEnv scrut
        (armPairs, st1) = lowerArms r jEnv lEnv vEnv arms st
        (defRgn, st2) = buildSubRegionSpecs (Just r) RgnSwitchArm jEnv lEnv vEnv [] defArm st1
        (u, st3) = allocNode TUnit r [us] (InstSwitch armPairs defRgn) st2
    in (reverse stmtsRev, u, st3)

  lowerRegionBody r _ _ vEnv stmtsRev (TTailCall {sig} _ args) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode TUnit r us (InstTailCall sig.fnId) st
    in (reverse stmtsRev, u, st1)

  lowerRegionBody r _ _ vEnv stmtsRev (TCrash cause loc args) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode TUnit r us (InstCrash cause loc) st
    in (reverse stmtsRev, u, st1)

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
                        {0 bodyGctx : FactCtx (map Builtin.fst pSpecs ++ ctx)} ->
                        Region tenv sigs cenv ph joins loops (map Builtin.fst pSpecs ++ ctx) bodyGctx retT ->
                        BuildState -> (RegionId, BuildState)
  buildSubRegionSpecs parentRgn kind jEnv lEnv outerEnv pSpecs body st =
    let rid = st.nextRgn
        st0 = enterRegionState st
        (pIds, pEnv, st1) = allocParamsEnv pSpecs st0
        (bStmts, bTerm, st2) = lowerRegionBody rid jEnv lEnv (appendEnv pEnv outerEnv) [] body st1
        rNode = regionFromSpine rid parentRgn kind pIds bStmts bTerm
        st3 = finishRegionRestoreScopes st.scopes rNode st2
    in (rid, st3)

||| Lower an intrinsically typed function to the flat arena with scoped hash-consing.
public export
lowerToArena : TypedFn tenv sigs cenv ph -> FnGraph
lowerToArena fn =
  let st0 = enterRegionState initBuild
      (pIds, pEnv, st1) = allocParamsEnv fn.params st0
      (bStmts, bTerm, st2) = lowerRegionBody rootId ENil ENil pEnv [] fn.body st1
      rNode = regionFromSpine rootId Nothing RgnFnBody pIds bStmts bTerm
      st3 = finishRegionState rNode st2
  in MkFnGraph fn.fnId fn.fnName fn.retTy rootId (reverse st3.nodesRev) (reverse st3.rgnsRev)

-- Independent Complete Structural + Type Arena Verifier

public export
data ClosureErrorKind
  = ClosUndeclaredLambda
  | ClosUndeclaredApply
  | ClosApplyMismatch

public export
Eq ClosureErrorKind where
  ClosUndeclaredLambda == ClosUndeclaredLambda = True
  ClosUndeclaredApply  == ClosUndeclaredApply  = True
  ClosApplyMismatch    == ClosApplyMismatch    = True
  _                    == _                    = False

public export
Show ClosureErrorKind where
  show ClosUndeclaredLambda = "undeclared lambda"
  show ClosUndeclaredApply  = "undeclared application"
  show ClosApplyMismatch    = "application differs from declaration"

public export
data TypeCheckReason
  = TCRMultipleBodyOwners RegionId
  | TCRInvalidArrayBuild
  | TCRInvalidArrayUpdate
  | TCRSwitchKeyOutOfRange Integer Ty
  | TCRCallSigMismatch CallTarget
  | TCRUnknownCallee FnId
  | TCRUnscheduledBodyOwner
  | TCRUnprovedVariant Ty Integer UOpId
  | TCRUnprovedNonZero UOpId UOpId
  | TCRUnprovedFinite UOpId UOpId
  | TCRUnprovedFinBound UOpId Integer UOpId
  | TCRWrongScheduledRegion RegionId
  | TCRUnprovedRustPrefix UOpId UOpId
  | TCRMissingRustBufferLen
  | TCRNonNullaryAtom Ty Integer
  | TCRStaticConDynamicInput UOpId
  | TCRUnknownCtor Ty Integer
  | TCRHoleMaskOverflow Ty Integer
  | TCRConFieldMismatch Ty Integer (List Ty) (List Ty)
  | TCRInvalidTag (List Ty)
  | TCRInvalidApplyTarget (List Ty)
  | TCRSharedMemoHasCaptures
  | TCRInvalidCafInit
  | TCRDupStrictlyLinear Ty
  | TCRReuseMaskOverflow Ty Integer
  | TCRExternal ExtSymError
  | TCRReturnMismatch Ty Ty
  | TCRArrayViewEscapes
  | TCRUnownedRegion RegionKind RegionId
  | TCRRegionArgMismatch RegionId
  | TCRInvalidOp Op (List Ty) Ty
  | TCRMalformed Op

public export
Eq TypeCheckReason where
  TCRMultipleBodyOwners a == TCRMultipleBodyOwners b = a == b
  TCRInvalidArrayBuild == TCRInvalidArrayBuild = True
  TCRInvalidArrayUpdate == TCRInvalidArrayUpdate = True
  TCRSwitchKeyOutOfRange k1 t1 == TCRSwitchKeyOutOfRange k2 t2 = k1 == k2 && t1 == t2
  TCRCallSigMismatch t1 == TCRCallSigMismatch t2 = t1 == t2
  TCRUnknownCallee a == TCRUnknownCallee b = a == b
  TCRUnscheduledBodyOwner == TCRUnscheduledBodyOwner = True
  TCRUnprovedVariant t1 c1 u1 == TCRUnprovedVariant t2 c2 u2 = t1 == t2 && c1 == c2 && u1 == u2
  TCRUnprovedNonZero d1 u1 == TCRUnprovedNonZero d2 u2 = d1 == d2 && u1 == u2
  TCRUnprovedFinite v1 u1 == TCRUnprovedFinite v2 u2 = v1 == v2 && u1 == u2
  TCRUnprovedFinBound v1 b1 u1 == TCRUnprovedFinBound v2 b2 u2 = v1 == v2 && b1 == b2 && u1 == u2
  TCRWrongScheduledRegion a == TCRWrongScheduledRegion b = a == b
  TCRUnprovedRustPrefix n1 b1 == TCRUnprovedRustPrefix n2 b2 = n1 == n2 && b1 == b2
  TCRMissingRustBufferLen == TCRMissingRustBufferLen = True
  TCRNonNullaryAtom t1 c1 == TCRNonNullaryAtom t2 c2 = t1 == t2 && c1 == c2
  TCRStaticConDynamicInput a == TCRStaticConDynamicInput b = a == b
  TCRUnknownCtor t1 c1 == TCRUnknownCtor t2 c2 = t1 == t2 && c1 == c2
  TCRHoleMaskOverflow t1 c1 == TCRHoleMaskOverflow t2 c2 = t1 == t2 && c1 == c2
  TCRConFieldMismatch t1 c1 e1 g1 == TCRConFieldMismatch t2 c2 e2 g2 = t1 == t2 && c1 == c2 && e1 == e2 && g1 == g2
  TCRInvalidTag a == TCRInvalidTag b = a == b
  TCRInvalidApplyTarget a == TCRInvalidApplyTarget b = a == b
  TCRSharedMemoHasCaptures == TCRSharedMemoHasCaptures = True
  TCRInvalidCafInit == TCRInvalidCafInit = True
  TCRDupStrictlyLinear a == TCRDupStrictlyLinear b = a == b
  TCRReuseMaskOverflow t1 c1 == TCRReuseMaskOverflow t2 c2 = t1 == t2 && c1 == c2
  TCRExternal a == TCRExternal b = a == b
  TCRReturnMismatch a1 b1 == TCRReturnMismatch a2 b2 = a1 == a2 && b1 == b2
  TCRArrayViewEscapes == TCRArrayViewEscapes = True
  TCRUnownedRegion k1 r1 == TCRUnownedRegion k2 r2 = k1 == k2 && r1 == r2
  TCRRegionArgMismatch a == TCRRegionArgMismatch b = a == b
  TCRInvalidOp o1 ts1 t1 == TCRInvalidOp o2 ts2 t2 = o1 == o2 && ts1 == ts2 && t1 == t2
  TCRMalformed a == TCRMalformed b = a == b
  _ == _ = False

public export
Show TypeCheckReason where
  show (TCRMultipleBodyOwners r) = "region body r" ++ show r ++ " has multiple owners"
  show TCRInvalidArrayBuild = "invalid array_build result or extents"
  show TCRInvalidArrayUpdate = "invalid array_update operands or element"
  show (TCRSwitchKeyOutOfRange k t) = "switch key " ++ show k ++ " outside " ++ show t
  show (TCRCallSigMismatch ct) = show ct.kind ++ " f" ++ show ct.callee ++ " signature mismatch"
  show (TCRUnknownCallee fn) = "unknown callee f" ++ show fn
  show TCRUnscheduledBodyOwner = "indexed body has no scheduled owner"
  show (TCRUnprovedVariant t c v) = "constructor " ++ show t ++ "." ++ show c ++ " not established for projection of v" ++ show v
  show (TCRUnprovedNonZero d u) = "divisor v" ++ show d ++ " not established nonzero at demand v" ++ show u
  show (TCRUnprovedFinite v u) = "unproved finite input v" ++ show v ++ " at demand v" ++ show u
  show (TCRUnprovedFinBound v b u) = "unproved Fin<" ++ show b ++ "> bound on v" ++ show v ++ " at v" ++ show u
  show (TCRWrongScheduledRegion r) = "wrong scheduled region r" ++ show r
  show (TCRUnprovedRustPrefix n b) = "Rust prefix v" ++ show n ++ " not established for buffer v" ++ show b
  show TCRMissingRustBufferLen = "missing Rust buffer length"
  show (TCRNonNullaryAtom t c) = "atom " ++ show t ++ "." ++ show c ++ " requires a nullary constructor"
  show (TCRStaticConDynamicInput u) = "static constructor depends on dynamic v" ++ show u
  show (TCRUnknownCtor t c) = "unknown constructor " ++ show t ++ "." ++ show c
  show (TCRHoleMaskOverflow t c) = "hole mask exceeds arity of " ++ show t ++ "." ++ show c
  show (TCRConFieldMismatch t c exp got) = "constructor " ++ show t ++ "." ++ show c ++ " expects " ++ show exp ++ ", got " ++ show got
  show (TCRInvalidTag ts) = "tag expects sum, got " ++ show ts
  show (TCRInvalidApplyTarget ts) = "apply expects closure, got " ++ show ts
  show TCRSharedMemoHasCaptures = "shared memo cannot have local captures"
  show TCRInvalidCafInit = "caf requires a nullary constant atom initializer"
  show (TCRDupStrictlyLinear t) = "cannot dup strictly linear type " ++ show t
  show (TCRReuseMaskOverflow t c) = "reuse mask exceeds arity of " ++ show t ++ "." ++ show c
  show (TCRExternal e) = show e
  show (TCRReturnMismatch got exp) = "return type " ++ show got ++ " != region result " ++ show exp
  show TCRArrayViewEscapes = "array view escapes its backing"
  show (TCRUnownedRegion k r) = "unowned " ++ rgnKindName k ++ " region r" ++ show r
  show (TCRRegionArgMismatch r) = "region r" ++ show r ++ " argument signature mismatch"
  show (TCRInvalidOp o ts t) = "invalid " ++ opName o ++ " " ++ show ts ++ " -> " ++ show t
  show (TCRMalformed o) = "malformed " ++ show o

public export
data VerifyError
  = ErrInFunction String VerifyError
  | ErrDuplicateFunction FnId
  | ErrDuplicateFnLabel
  | ErrUnissuedFunction FnId
  | ErrMissingEntryFn FnId
  | ErrDuplicateSum Nat
  | ErrOpenType Ty
  | ErrResidualClosures
  | ErrMissingRegion RegionId
  | ErrMissingNode UOpId
  | ErrMissingFunction FnId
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
  | ErrOperandNotDominating UOpId RegionId RegionId
  | ErrUseBeforeDef UOpId UOpId RegionId
  | ErrCyclicPureDag UOpId
  | ErrBadJumpTarget RegionId RegionId
  | ErrJumpArgMismatch RegionId RegionId
  | ErrBadChildRegion RegionId RegionId
  | ErrDuplicateSwitchKey UOpId Integer
  | ErrTypeMismatch UOpId TypeCheckReason
  | ErrClosureSigMismatch UOpId Nat ClosureErrorKind

public export
Eq VerifyError where
  ErrInFunction f a == ErrInFunction g b = f == g && a == b
  ErrDuplicateFunction f == ErrDuplicateFunction g = f == g
  ErrDuplicateFnLabel == ErrDuplicateFnLabel = True
  ErrUnissuedFunction f == ErrUnissuedFunction g = f == g
  ErrMissingEntryFn f == ErrMissingEntryFn g = f == g
  ErrResidualClosures == ErrResidualClosures = True
  ErrOpenType a == ErrOpenType b = a == b
  ErrDuplicateSum a == ErrDuplicateSum b = a == b
  ErrMissingRegion a == ErrMissingRegion b = a == b
  ErrMissingNode a == ErrMissingNode b = a == b
  ErrMissingFunction a == ErrMissingFunction b = a == b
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
  ErrOperandNotDominating u1 a1 b1 == ErrOperandNotDominating u2 a2 b2 = u1 == u2 && a1 == a2 && b1 == b2
  ErrUseBeforeDef a1 b1 r1 == ErrUseBeforeDef a2 b2 r2 = a1 == a2 && b1 == b2 && r1 == r2
  ErrCyclicPureDag a == ErrCyclicPureDag b = a == b
  ErrBadJumpTarget a1 b1 == ErrBadJumpTarget a2 b2 = a1 == a2 && b1 == b2
  ErrJumpArgMismatch a1 b1 == ErrJumpArgMismatch a2 b2 = a1 == a2 && b1 == b2
  ErrBadChildRegion a1 b1 == ErrBadChildRegion a2 b2 = a1 == a2 && b1 == b2
  ErrDuplicateSwitchKey u1 k1 == ErrDuplicateSwitchKey u2 k2 = u1 == u2 && k1 == k2
  ErrTypeMismatch u1 r1 == ErrTypeMismatch u2 r2 = u1 == u2 && r1 == r2
  ErrClosureSigMismatch u1 c1 k1 == ErrClosureSigMismatch u2 c2 k2 = u1 == u2 && c1 == c2 && k1 == k2
  _ == _ = False

public export
Show VerifyError where
  show (ErrInFunction fn err) = "@" ++ fn ++ ": " ++ show err
  show (ErrDuplicateFunction fn) = "duplicate function f" ++ show fn ++ " in UIRModule"
  show ErrDuplicateFnLabel = "duplicate function label in UIRModule"
  show (ErrUnissuedFunction fn) = "function f" ++ show fn ++ " is not below the next id"
  show (ErrMissingEntryFn fn) = "missing entry function f" ++ show fn
  show ErrResidualClosures = "closure declarations after defunctionalization"
  show (ErrOpenType t) = "undeclared sum or closure in " ++ show t
  show (ErrDuplicateSum sid) = "duplicate sumId #" ++ show sid ++ " in UIRModule"
  show (ErrMissingRegion r) = "missing region r" ++ show r
  show (ErrMissingNode u) = "missing node v" ++ show u
  show (ErrMissingFunction i) = "missing function #" ++ show i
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
  show (ErrOperandNotDominating u defR useR) = "v" ++ show u ++ " in r" ++ show defR ++ " does not dominate r" ++ show useR
  show (ErrUseBeforeDef useU defU r) = "v" ++ show useU ++ " uses later stmt v" ++ show defU ++ " in r" ++ show r
  show (ErrCyclicPureDag u) = "cyclic pure DAG through v" ++ show u
  show (ErrBadJumpTarget fromR toR) = "invalid jump from r" ++ show fromR ++ " to r" ++ show toR
  show (ErrJumpArgMismatch fromR toR) = "jump args mismatch from r" ++ show fromR ++ " to r" ++ show toR
  show (ErrBadChildRegion p c) = "bad child region r" ++ show c ++ " under r" ++ show p
  show (ErrDuplicateSwitchKey u k) = "duplicate switch key " ++ show k ++ " at v" ++ show u
  show (ErrTypeMismatch u why) = "type error at v" ++ show u ++ ": " ++ show why
  show (ErrClosureSigMismatch u cid why) = "closure #" ++ show cid ++ " signature mismatch at v" ++ show u ++ ": " ++ show why

||| A node whose operands, result or payload the verifier would have refused.
||| Only for a fault that no other reason names.
export
malformed : UOpNode -> VerifyError
malformed nd = ErrTypeMismatch nd.nodeId (TCRMalformed nd.op)

||| An operand names either an entry argument or an instruction result.
public export
data Definition = Argument RegionId BlockArg | Result UOpNode

public export
defTy : Definition -> Ty
defTy (Argument _ a) = a.argTy
defTy (Result n) = n.ty

public export
defHome : Definition -> RegionId
defHome (Argument r _) = r
defHome (Result n) = n.home

public export
defId : Definition -> UOpId
defId (Argument _ a) = a.argId
defId (Result n) = n.nodeId

-- Both indices use the number of definitions as the extent. A sparse
-- identifier can add a binding but can never increase that extent.
-- Constructor is private so callers cannot forge out-of-range keys in `high`.
export
data ById : Type -> Type -> Type where
  Indexed : (count : Nat) -> Vector count (Maybe a) -> SM.SortedMap k a -> ById k a

export
atId : Key k => k -> ById k a -> Maybe a
atId k (Indexed n slots high) = case checkIndex n (slot k) of
  Just i => index1 slots i
  Nothing => SM.lookup k high

-- Dense ordinals come from the declaration spine itself. Store each row once.
data Ranked : Type -> Type where
  RankedBy : (len : Nat) -> Vector len a -> Ranked a

ranked : List a -> Ranked a
ranked xs = RankedBy (length xs) (Array.fromList xs)

rankCount : Ranked a -> Nat
rankCount (RankedBy len _) = len

atRank : Nat -> Ranked a -> Maybe a
atRank i (RankedBy len xs) = map (index1 xs) (checkIndex len i)

rankedToList : Ranked a -> List a
rankedToList (RankedBy totalLen vec) = go totalLen []
  where
    go : Nat -> List a -> List a
    go Z acc = acc
    go (S i) acc = case checkIndex totalLen i of
      Just fi => go i (index1 vec fi :: acc)
      Nothing => go i acc

export
byIdFromPairsWithSize : (Key k, Ord k) => Nat -> List (k, a) -> ById k a
byIdFromPairsWithSize n rows = unrestricted (LArray.withArray [<n] Nothing (fill rows SM.empty))
  where
    fill : List (k, a) -> SM.SortedMap k a -> (1 arr : LArray [<n] (Maybe a)) -> !* (ById k a)
    fill [] high arr = case LArray.freeze arr of
      MkBang slots => MkBang (Indexed n slots high)
    fill ((k, v) :: rest) high arr = case checkIndex n (slot k) of
      Just i => case LArray.exchange arr [<i] (Just v) of
        _ # next => fill rest high next
      Nothing => fill rest (SM.insert k v high) arr

export
byIdFromPairs : (Key k, Ord k) => List (k, a) -> ById k a
byIdFromPairs rows = byIdFromPairsWithSize (length rows) rows

export
byIdFromKeyed : (Key k, Ord k) => (a -> k) -> List a -> ById k a
byIdFromKeyed key xs = byIdFromPairs (map (\x => (key x, x)) xs)

-- DFS preorder interval for structural region-tree ancestry ONLY.
-- Never conflate with lexical visibility across isolated bodies or CFG dominance.
public export
record SubtreeSpan where
  constructor MkSubtreeSpan
  dfsEnter, dfsExit : Nat

public export
isSubtreeOf : (anc, child : SubtreeSpan) -> Bool
isSubtreeOf anc child = anc.dfsEnter <= child.dfsEnter && child.dfsExit <= anc.dfsExit

-- Restart at zero for each owner. Consing reverses each row, but the
-- ordinal is always the source position, including repeated operands.
numberRows : (row -> List a) -> (row -> a -> Nat -> b) -> List row -> List b
numberRows items make = foldr (\r, acc =>
  fst (foldl (\(xs, i), x => (make r x i :: xs, S i)) (acc, Z) (items r))) []

NodeMap : Type
NodeMap = ById UOpId Definition

RgnMap : Type
RgnMap = ById RegionId RegionNode

nodeAt : UOpId -> NodeMap -> Maybe UOpNode
nodeAt k nodes = case atId k nodes of
  Just (Result n) => Just n
  _ => Nothing

operandTypes : NodeMap -> List UOpId -> Either VerifyError (List Ty)
operandTypes nodes = traverse (\u => maybe (Left (ErrMissingNode u)) (Right . defTy) (atId u nodes))

ClosureTable : Type
ClosureTable = Ranked ClosSig

data BodySignature
  = TransferTarget RegionId Nat Nat
  | SwitchArmTarget UOpId
  | IndexBody Nat Ty UOpId
  | UpdateBody UOpId
  | CapturedBody UOpId (List (Ty, OwnershipMode)) Ty

Bodies : Type
Bodies = SM.SortedMap RegionId BodySignature

bodyResult : NodeMap -> BodySignature -> Maybe Ty
bodyResult _ (TransferTarget _ _ _) = Nothing
bodyResult _ (SwitchArmTarget _) = Nothing
bodyResult _ (IndexBody _ t _) = Just t
bodyResult _ (CapturedBody _ _ t) = Just t
bodyResult nodes (UpdateBody buf) = do
  b <- atId buf nodes
  TLArray 1 t <- pure (defTy b) | _ => Nothing
  Just t

bindBody : UOpId -> RegionId -> BodySignature -> Bodies -> Either VerifyError Bodies
bindBody u body sig seen = case SM.lookup body seen of
  Just _ => Left (ErrTypeMismatch u (TCRMultipleBodyOwners body))
  Nothing => Right (SM.insert body sig seen)

bindSwitchArm : UOpId -> Bodies -> RegionId -> Either VerifyError Bodies
bindSwitchArm u seen body = case SM.lookup body seen of
  Nothing => Right (SM.insert body (SwitchArmTarget u) seen)
  Just (SwitchArmTarget owner) =>
    if owner == u then Right seen else Left (ErrTypeMismatch u (TCRMultipleBodyOwners body))
  Just _ => Left (ErrTypeMismatch u (TCRMultipleBodyOwners body))

declarations : Bodies -> RegionNode -> Either VerifyError Bodies
declarations seen r = go (length r.stmts) 0 0 r.decls seen
  where
    go : (size, prev, ordinal : Nat) -> List (Nat, RegionId) -> Bodies -> Either VerifyError Bodies
    go _ _ _ [] acc = Right acc
    go size prev ordinal ((pos, dest) :: ds) acc = do
      unless (prev <= pos && pos <= size) (Left (ErrBadChildRegion r.rgnId dest))
      more <- bindBody r.term dest (TransferTarget r.rgnId pos ordinal) acc
      go size pos (S ordinal) ds more

valueBody : ClosureTable -> Bodies -> UOpNode -> Either VerifyError Bodies
valueBody families seen nd = case nd.instr of
  InstSwitch arms defR => foldlM (bindSwitchArm nd.nodeId) seen (defR :: map snd arms)
  InstLambda cid body => case atRank cid families of
    Nothing => Left (ErrClosureSigMismatch nd.nodeId cid ClosUndeclaredLambda)
    Just sig => bindBody nd.nodeId body (CapturedBody nd.nodeId sig.argParams sig.resTy) seen
  InstMemoDelay _ body => case nd.ty of
    TMemo t => bindBody nd.nodeId body (CapturedBody nd.nodeId [] t) seen
    _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidOp nd.op [] nd.ty))
  InstReduce step _ body => bindBody nd.nodeId body (IndexBody 1 step.stateTy nd.nodeId) seen
  InstRange _ body => bindBody nd.nodeId body (IndexBody 1 TUnit nd.nodeId) seen
  InstArrayBuild _ body => case arrayBuildOutput nd.ty of
    Just (rank, t) => bindBody nd.nodeId body (IndexBody rank t nd.nodeId) seen
    _ => Left (ErrTypeMismatch nd.nodeId TCRInvalidArrayBuild)
  InstArrayUpdate body => case nd.src of
    [buf, _] => bindBody nd.nodeId body (UpdateBody buf) seen
    _ => Left (ErrTypeMismatch nd.nodeId TCRInvalidArrayUpdate)
  _ => Right seen

cycleRoot : UOpNode -> Bool
cycleRoot n = floatingRecipe n && not (isNil n.src)

buildById : (Key k, Ord k) => (n : Nat) -> (k -> VerifyError) -> List (k, a) -> Either VerifyError (ById k a)
buildById n dupErr rows = unrestricted (LArray.withArray [<n] Nothing (fill rows SM.empty))
  where
    fill : List (k, a) -> SM.SortedMap k a -> (1 arr : LArray [<n] (Maybe a)) ->
           !* (Either VerifyError (ById k a))
    fill [] high arr = case LArray.freeze arr of
      MkBang slots => MkBang (Right (Indexed n slots high))
    fill ((k, v) :: rest) high arr = case checkIndex n (slot k) of
      Just i => case LArray.exchange arr [<i] (Just v) of
        Just _  # next => case LArray.freeze next of MkBang _ => MkBang (Left (dupErr k))
        Nothing # next => fill rest high next
      Nothing => case SM.lookup k high of
        Just _  => case LArray.freeze arr of MkBang _ => MkBang (Left (dupErr k))
        Nothing => fill rest (SM.insert k v high) arr

buildNodeMap : FnGraph -> Either VerifyError NodeMap
buildNodeMap fg =
  let resRows = map (\nd => (nd.nodeId, Result nd)) fg.nodes
      argRows = concatMap (\r => map (\a => (a.argId, Argument r.rgnId a)) r.args) fg.regions
      rows = resRows ++ argRows
  in buildById (length rows) ErrDuplicateNodeId rows

buildRgnMap : List RegionNode -> Either VerifyError RgnMap
buildRgnMap rs = buildById (length rs) ErrDuplicateRegionId (map (\rn => (rn.rgnId, rn)) rs)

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
  Right nodes <- pure (buildNodeMap fg) | _ => Nothing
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

-- Bindings are numbered only within their owning block. This one index
-- establishes uniqueness, distinguishes scheduled scalars from recipes,
-- and supplies the lexical limits of statement-owned bodies.
Positions : Type
Positions = ById UOpId Nat

positions : List RegionNode -> Either VerifyError Positions
positions rs =
  let rows = numberRows (.stmts) (\_, u, i => (u, i)) rs
  in buildById (length rows) ErrDuplicateEffectfulStmt rows

-- Dispatch compares mathematical values. Each key must have that same
-- meaning after the emitter encodes it at the scrutinee's physical width.
checkSwitchKeys : UOpId -> Ty -> SS.SortedSet Integer -> List (Integer, RegionId) ->
                  Either VerifyError ()
checkSwitchKeys _ _ _ [] = Right ()
checkSwitchKeys u ty seen ((k, _) :: ks) =
  if not (represents ty k) then Left (ErrTypeMismatch u (TCRSwitchKeyOutOfRange k ty))
  else if SS.contains k seen then Left (ErrDuplicateSwitchKey u k)
  else checkSwitchKeys u ty (SS.insert k seen) ks
  where
    represents : Ty -> Integer -> Bool
    represents TBool x = x == 0 || x == 1
    represents (TInt w s) x = interpBits w s x == x
    represents TChar x = isUnicodeScalar x
    represents (TFin b) x = x >= 0 && x < cast b
    represents _ _ = False

-- A TRMC destination omits exactly its masked operands. Once the mask
-- runs out, the untouched suffix is already the expected signature.
initializedTys : Bits64 -> List Ty -> Maybe (List Ty)
initializedTys 0 fields = Just fields
initializedTys _ [] = Nothing
initializedTys mask (t :: ts) =
  let rest = initializedTys (shiftR mask 1) ts in
  if (mask .&. 1) == 0 then map (t ::) rest else rest

public export
isIsolatedKind : RegionKind -> Bool
isIsolatedKind RgnUpdateBody = True
isIsolatedKind RgnLambda     = True
isIsolatedKind RgnMemo       = True
isIsolatedKind _             = False

-- Reordering or filtering declarations cannot change the target of a call.
-- Sealed: only verified module indexing may mint a `Callees` table.
||| One fact for each function of a module, sized by population (never max FnId).
||| In a verified module `absent` is never read for a callee: `checkCall` found a row.
export
data FnFacts : Type -> Type where
  MkFnFacts : (absent : a) -> (entries : ById FnId a) -> FnFacts a

export
factsFrom : (absent : a) -> (end : Bound Functions) -> List (FnId, a) -> FnFacts a
factsFrom absent _ rows = MkFnFacts absent (byIdFromPairs rows)

export
factAt : FnFacts a -> FnId -> a
factAt (MkFnFacts absent entries) fn = fromMaybe absent (atId fn entries)

export
data Callees : Type where
  MkCallees : FnFacts (Maybe FnSig) -> Callees

export
lookupCallee : FnId -> Callees -> Maybe FnSig
lookupCallee fn (MkCallees rows) = factAt rows fn

SumFields : Type
SumFields = ById Nat (Ranked (Ranked Ty))

public export
sumTreeOk : SumTree Bool -> Nat -> Bool
sumTreeOk tbl sid = fromMaybe False (stLookup sid tbl)

public export
sumTreeVisit : SumTree Bool -> Nat -> () -> Maybe ()
sumTreeVisit tbl sid _ = if sumTreeOk tbl sid then Just () else Nothing

public export
immutableResultTyIn : SumTree Bool -> Ty -> Bool
immutableResultTyIn tbl t = isJust (inspectTy ImmutableResult (sumTreeVisit tbl) t ())

||| Sealed per-sum `ImmutableResult` table admitted strictly by
||| `admitImmutableSums`. Constructor stays private so no caller can mint
||| an unproved table; retains the single checked `base` `SumTree` so downstream
||| admission (`UOp.Contract`) reuses it without rebuilding.
export
data ImmutableSumTable : (0 ss : SumRows) -> Type where
  MkImmutableSumTable : {0 ss : SumRows} ->
                        (base      : SumTree (List (List Ty))) ->
                        (table     : SumTree Bool) ->
                        (0 baseBuilt : stBuildUnique ss = Right base) ->
                        (0 tableEq   : table = finishImmutableBase base ss) ->
                        ImmutableSumTable ss

export
admitImmutableSums : (ss : SumRows) -> Either VerifyError (ImmutableSumTable ss)
admitImmutableSums ss with (stBuildUnique ss) proof h
  _ | Left d     = Left (ErrDuplicateSum (firstDupKey d ss))
  _ | Right base = Right (MkImmutableSumTable base (finishImmutableBase base ss) h Refl)

export
sumBaseTree : {0 ss : SumRows} -> ImmutableSumTable ss -> SumTree (List (List Ty))
sumBaseTree (MkImmutableSumTable base _ _ _) = base

export
0 sumBaseTreeBuilt : {0 ss : SumRows} -> (t : ImmutableSumTable ss) ->
                     stBuildUnique ss = Right (sumBaseTree t)
sumBaseTreeBuilt (MkImmutableSumTable _ _ built _) = built

export
immutableTree : {0 ss : SumRows} -> ImmutableSumTable ss -> SumTree Bool
immutableTree (MkImmutableSumTable _ tbl _ _) = tbl

export
0 immutableTableEq : {0 ss : SumRows} -> (t : ImmutableSumTable ss) ->
                     immutableTree t = finishImmutableBase (sumBaseTree t) ss
immutableTableEq (MkImmutableSumTable _ _ _ eq) = eq

||| What a module declares around its functions. A body is checked against
||| this alone, so no change to another function can undo the answer.
export
record Declarations where
  constructor MkDeclarations
  sumFields : SumFields
  0 rawSums : SumRows
  sumImmutable : ImmutableSumTable rawSums
  families : ClosureTable
  externals : RustRegistry

export
0 declaredSums : Declarations -> SumRows
declaredSums = (.rawSums)

export
sumImmutableTable : (ds : Declarations) -> ImmutableSumTable (declaredSums ds)
sumImmutableTable = (.sumImmutable)

export
declaredSumTree : Declarations -> SumTree (List (List Ty))
declaredSumTree ds = sumBaseTree (sumImmutableTable ds)

export
0 declaredSumTreeBuilt : (ds : Declarations) ->
                         stBuildUnique (declaredSums ds) = Right (declaredSumTree ds)
declaredSumTreeBuilt ds = sumBaseTreeBuilt ds.sumImmutable

public export
graphSignature : FnGraph -> FnSig
graphSignature fg = MkFnSig fg.fnId fg.params fg.retTy

-- Close every declaration against the complete tables. An edge needs
-- only one lookup even in mutually recursive storage and call families.
-- `inspectTy (Undeclared _)` enforces both `TVec lanes > 0` and `isValidFinBound`.
declaredTy : Declarations -> Ty -> Either VerifyError ()
declaredTy ix t =
  case inspectTy (Undeclared (< rankCount ix.families)) (\sid, _ => () <$ atId sid ix.sumFields) t () of
    Just () => Right ()
    Nothing => Left (ErrOpenType t)

-- Only the sum identifiers may be sparse. As for definitions, size
-- the dense prefix by population and preserve all higher identifiers.
-- (Constructed via `fillById` after `admitImmutableSums` validates uniqueness once.)

-- Each signature takes a unique slot below the next id, sized by population.
buildSigs : Bound Functions -> List FnSig -> Either VerifyError Callees
buildSigs end sigs = do
  traverse_ (\sig => unless (within end sig.fnId) (Left (ErrUnissuedFunction sig.fnId))) sigs
  entries <- buildById (length sigs) ErrDuplicateFunction (map (\sig => (sig.fnId, Just sig)) sigs)
  Right (MkCallees (MkFnFacts Nothing entries))

checkDeclaredDecls : Declarations -> SumRows -> ClosEnv -> Either VerifyError ()
checkDeclaredDecls ds sums closures = do
  traverse_ (traverse_ (traverse_ (declaredTy ds)) . snd) sums
  traverse_ (\sig => do
    declaredTy ds sig.resTy
    traverse_ (declaredTy ds . fst) sig.argParams) closures

finishDeclare : (ds : Declarations) -> SumRows -> ClosEnv -> Either VerifyError Declarations
finishDeclare ds sums closures with (checkDeclaredDecls ds sums closures)
  _ | Left err = Left err
  _ | Right () = Right ds

0 finishDeclareSame : (ds : Declarations) -> (sums : SumRows) -> (closures : ClosEnv) ->
                      (ds' : Declarations) -> finishDeclare ds sums closures = Right ds' -> ds' = ds
finishDeclareSame ds sums closures ds' eq with (checkDeclaredDecls ds sums closures)
  _ | Left _   = case eq of {}
  _ | Right () = case eq of Refl => Refl

sumRows : SumRows -> List (Nat, Ranked (Ranked Ty))
sumRows = map (\(sid, cs) => (sid, ranked (map ranked cs)))

buildDeclaration : Bool -> RustRegistry -> SumRows -> ClosEnv -> Either VerifyError Declarations
buildDeclaration admitted imports sums closures with (admitted)
  _ | False = Left ErrResidualClosures
  _ | True with (admitImmutableSums sums)
    _ | Left err = Left err
    _ | Right imm =
      finishDeclare
        (MkDeclarations (byIdFromPairs (sumRows sums)) sums imm (ranked closures) imports)
        sums closures

declare : Phase -> RustRegistry -> SumRows -> ClosEnv -> Either VerifyError Declarations
declare ph imports sums closures = buildDeclaration (allowedInPhase ph OpLambda || isNil closures) imports sums closures

export
0 declaredSumsEq : (0 ph : Phase) -> (0 imports : RustRegistry) -> (0 sums : SumRows) ->
                   (0 closures : ClosEnv) -> (0 ds : Declarations) ->
                   declare ph imports sums closures = Right ds -> declaredSums ds = sums
declaredSumsEq ph imports sums closures ds eq
  with (allowedInPhase ph OpLambda || isNil closures)
  _ | False = case eq of {}
  _ | True with (admitImmutableSums sums)
    _ | Left _ = case eq of {}
    _ | Right imm =
      cong declaredSums (finishDeclareSame
        (MkDeclarations (byIdFromPairs (sumRows sums)) sums imm (ranked closures) imports)
        sums closures ds eq)

export
checkRoots : (FnId -> Bool) -> List1 FnId -> Either VerifyError ()
checkRoots present roots = go SS.empty (forget roots)
  where
    go : SS.SortedSet FnId -> List FnId -> Either VerifyError ()
    go _ [] = Right ()
    go seen (fn :: fs) = do
      unless (present fn) (Left (ErrMissingEntryFn fn))
      when (SS.contains fn seen) (Left (ErrDuplicateFunction fn))
      go (SS.insert fn seen) fs

calleesFor : List1 FnId -> Bound Functions -> List FnSig -> Either VerifyError Callees
calleesFor roots next sigs = do
  callees <- buildSigs next sigs
  callees <$ checkRoots (\fn => isJust (lookupCallee fn callees)) roots

ctorFieldsAt : Declarations -> (sumId, ctorId : Nat) -> Maybe (Ranked Ty)
ctorFieldsAt ix sid cid = atId sid ix.sumFields >>= atRank cid

export
checkSignature : UOpId -> FnSig -> List Ty -> Ty -> CallKind -> Either VerifyError ()
checkSignature uid sig tys ret kind =
  if tys == map Builtin.fst sig.params && ret == sig.retTy then Right ()
  else Left (ErrTypeMismatch uid (TCRCallSigMismatch (MkCallTarget kind sig.fnId)))

||| A call asks the table of functions for a signature that takes these
||| arguments and gives this result.
record CallDemand where
  constructor Demanded
  site : UOpId
  target : CallTarget
  args : List Ty
  result : Ty

checkCall : Callees -> CallDemand -> Either VerifyError ()
checkCall callees (Demanded uid ct tys ret) = case lookupCallee ct.callee callees of
  Just sig => checkSignature uid sig tys ret ct.kind
  Nothing => Left (ErrTypeMismatch uid (TCRUnknownCallee ct.callee))

public export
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
data Point : Type where
  AtExit : Point
  AtBinding : Nat -> Point
  AtDeclaration : (position, ordinal : Nat) -> Point

before : Nat -> Point -> Bool
before _ AtExit = True
before i (AtBinding pos) = i < pos
before i (AtDeclaration pos _) = i < pos

record RegionScope where
  constructor InRegion
  here : RegionId
  inherited : List (RegionId, Point)
  destination : RegionId
  returns : Ty

Scopes : Type
Scopes = SM.SortedMap RegionId RegionScope

-- Each edge freezes the parent environment at its actual entry point.
-- Descendants of a closure or memo see only its explicit captures.
visibleAt : RegionScope -> Point -> RegionId -> Maybe Point
visibleAt scope site owner = if owner == scope.here then Just site
                           else lookup owner scope.inherited

entryPoint : Positions -> Maybe BodySignature -> Either VerifyError Point
entryPoint _ (Just (TransferTarget _ pos ord)) = Right (AtDeclaration pos ord)
entryPoint slots (Just (IndexBody _ _ u)) = case atId u slots of
  Just pos => Right (AtBinding pos)
  Nothing => Left (ErrTypeMismatch u TCRUnscheduledBodyOwner)
entryPoint _ _ = Right AtExit

checkAllReachesRoot : RgnMap -> Nat -> RegionId -> Ty ->
                      NodeMap -> Bodies -> Positions -> List RegionNode -> Either VerifyError Scopes
checkAllReachesRoot rgnMap rgnCount root retTy nodes yields slots =
  goAll (SM.insert root (InRegion root [] root retTy) SM.empty)
  where
    extend : Scopes -> RegionScope -> List RegionNode -> Either VerifyError Scopes
    extend verified _ [] = Right verified
    extend verified parent (rn :: rs) = do
      let sig = SM.lookup rn.rgnId yields
      site <- entryPoint slots sig
      let path = if isIsolatedKind rn.kind then [] else (parent.here, site) :: parent.inherited
      scope <- if isValueSubRgnKind rn.kind
                 then case sig >>= bodyResult nodes of
                   Nothing  => Left (ErrTypeMismatch rn.term (TCRUnownedRegion rn.kind rn.rgnId))
                   Just ret => Right (InRegion rn.rgnId path rn.rgnId ret)
                 else Right (InRegion rn.rgnId path parent.destination parent.returns)
      extend (SM.insert rn.rgnId scope verified) scope rs

    walk : Nat -> Scopes -> SS.SortedSet RegionId -> List RegionNode -> RegionId ->
           Either VerifyError Scopes
    walk Z _ _ _ c = Left (ErrCyclicRegionTree c)
    walk (S k) verified seen trail c =
      case SM.lookup c verified of
        Just parent => extend verified parent trail
        Nothing => if SS.contains c seen then Left (ErrCyclicRegionTree c)
          else case atId c rgnMap of
            Nothing => Left (ErrMissingRegion c)
            Just rn => case rn.parent of
              Nothing => Left (ErrOrphanRegion c)
              Just p  => walk k verified (SS.insert c seen) (rn :: trail) p

    goAll : Scopes -> List RegionNode -> Either VerifyError Scopes
    goAll verified [] = Right verified
    goAll verified (rn :: rest) = do
      next <- walk (S rgnCount) verified SS.empty [] rn.rgnId
      goAll next rest

-- These tables belong to one exact body. They witness placement and
-- visibility only. Instruction types and ownership are checked separately.
export
data Schedule : (0 g : FnGraph) -> Type where
  Scheduled : NodeMap -> RgnMap -> Positions -> Scopes -> Bodies -> Schedule g

indexSchedule : ClosureTable -> (g : FnGraph) -> Either VerifyError (Schedule g)
indexSchedule families fg = do
  rgnMap  <- buildRgnMap fg.regions
  -- Root region must exist with parent = Nothing and kind = RgnFnBody
  case atId fg.root rgnMap of
    Nothing => Left (ErrMissingRegion fg.root)
    Just rootRn =>
      if rootRn.parent == Nothing && rootRn.kind == RgnFnBody
        then Right ()
        else Left (ErrBadRootRegion fg.root)
  nodeMap <- buildNodeMap fg
  labels <- foldlM declarations SM.empty fg.regions
  yields <- foldlM (valueBody families) labels fg.nodes
  let rgnCount = length fg.regions
  slots <- positions fg.regions
  scopes <- checkAllReachesRoot rgnMap rgnCount fg.root fg.retTy nodeMap yields slots fg.regions
  Right (Scheduled nodeMap rgnMap slots scopes yields)

||| Build an authenticated `Schedule` for one function graph under a closed
||| closure-signature environment.
export
indexFunctionSchedule : ClosEnv -> (g : FnGraph) -> Either VerifyError (UOp.Arena.Schedule g)
indexFunctionSchedule closures fg = indexSchedule (ranked closures) fg

||| Query the exact in-scope `(UOpId, Ty)` bindings visible at `uid` inside
||| `rid` using an authenticated `Schedule`. Returns `Nothing` if `rid` or
||| `uid` is missing, wrong-region, or unscheduled; respects isolated region
||| boundaries and ancestor entry points without exposing later statements.
export
inScheduleScope : UOp.Arena.Schedule g -> RegionId -> UOpId -> Maybe (List (UOpId, Ty))
inScheduleScope (Scheduled nodeMap rgnMap slots scopes _) rid uid = do
  rn <- atId rid rgnMap
  nd <- nodeAt uid nodeMap
  guard (nd.home == rid)
  scope <- SM.lookup rid scopes
  site <- if uid == rn.term
            then Just AtExit
            else do
              pos <- atId uid slots
              Just (AtBinding pos)
  let here = regionBinds rn site
      ancs = concatMap ancestorBinds (reverse scope.inherited)
  Just (ancs ++ here)
  where
    stmtBinds : List UOpId -> Point -> List (UOpId, Ty)
    stmtBinds [] _ = []
    stmtBinds (u :: us) pt =
      let keep = case (atId u slots, pt) of
                   (Just pos, _) => before pos pt
                   (Nothing, _)  => False
      in if keep
           then case nodeAt u nodeMap of
                  Just n  => (u, n.ty) :: stmtBinds us pt
                  Nothing => stmtBinds us pt
           else []

    regionBinds : RegionNode -> Point -> List (UOpId, Ty)
    regionBinds rn pt = map (\a => (a.argId, a.argTy)) rn.args ++ stmtBinds rn.stmts pt

    ancestorBinds : (RegionId, Point) -> List (UOpId, Ty)
    ancestorBinds (ar, pt) = maybe [] (`regionBinds` pt) (atId ar rgnMap)

-- A guard establishes its own result. A literal establishes precisely
-- those unary checks justified by its represented value.
public export
establishesUnary : GuardKind -> UOpNode -> Bool
establishesUnary needed n = case n.instr of
  InstConst c => case (needed, c) of
    (GuardNonZero, CBits w _ v) => nonZeroLiteral (CBits w Unsigned v)
    (GuardNonZero, CBig v) => v /= 0
    (GuardFinite, CF64 bits) => isFiniteF64Bits bits
    _ => False
  InstGuard kind _ _ => (needed == GuardNonZero || needed == GuardFinite) && kind == needed
  _ => False

-- Lexical guard facts propagated top-down across the verified region tree
-- in O(N log N) instead of rescanning ancestor spines at each demand.
record GuardFacts where
  constructor MkGuardFacts
  nonZero     : SS.SortedSet UOpId
  finite      : SS.SortedSet UOpId
  knownTags   : SS.SortedSet (UOpId, Integer)
  upperBounds : SM.SortedMap UOpId Integer

emptyGuardFacts : GuardFacts
emptyGuardFacts = MkGuardFacts SS.empty SS.empty SS.empty SM.empty

recordUpper : UOpId -> Integer -> GuardFacts -> GuardFacts
recordUpper v bnd facts =
  let tight = maybe bnd (min bnd) (SM.lookup v facts.upperBounds)
  in {upperBounds $= SM.insert v tight} facts

-- A set flag proves its comparison on exactly the value tested. In
-- where p q p the false arm returns p itself, so a set result requires
-- q. In where p x 0 it requires p. Each follows one recipe edge only.
nonZeroUpperBound : List UOpNode -> NodeMap -> UOpId -> Maybe (UOpId, Integer)
nonZeroUpperBound [] _ _ = Nothing
nonZeroUpperBound (_ :: rest) nodes flag = do
  n <- nodeAt flag nodes
  case (n.instr, n.src) of
    (InstAlu AluULt, [x, lim]) => do
      ln <- nodeAt lim nodes
      InstConst (CBits w Unsigned k) <- pure ln.instr | _ => Nothing
      Just (x, maskBits w k)
    (InstWhere, [p, q, alt]) =>
      if p == alt then nonZeroUpperBound rest nodes q else do
        z <- nodeAt alt nodes
        InstConst (CBits _ _ 0) <- pure z.instr | _ => Nothing
        nonZeroUpperBound rest nodes p
    _ => Nothing

recordSet : UOpId -> Maybe (UOpId, Integer) -> GuardFacts -> GuardFacts
recordSet v implied facts =
  let f = {nonZero $= SS.insert v} facts
  in maybe f (\(x, bnd) => recordUpper x bnd f) implied

recordStmtFact : List UOpNode -> NodeMap -> GuardFacts -> UOpNode -> GuardFacts
recordStmtFact inventory nodes facts n = case (n.instr, n.src) of
  (InstGuard GuardNonZero _ _, [v]) => recordSet v (nonZeroUpperBound inventory nodes v) facts
  (InstGuard GuardFinite  _ _, [v]) => {finite $= SS.insert v} facts
  (InstGuard GuardTag     _ _, [v, k]) => fromMaybe facts $ do
    tn <- nodeAt v nodes
    kn <- nodeAt k nodes
    (InstTag, [subj], InstConst (CBits W32 Unsigned i)) <- pure (tn.instr, tn.src, kn.instr) | _ => Nothing
    Just ({knownTags $= SS.insert (subj, maskBits W32 i)} facts)
  _ => facts

record SwitchContext where
  constructor MkSwitchContext
  scrutinee : UOpId
  implied   : Maybe (UOpId, Integer)
  entryMap  : SM.SortedMap RegionId SwitchFact
  tagInfo   : Maybe (UOpId, Ranked (Ranked Ty), Maybe Integer)
  defArm    : RegionId

buildSwitchContext : List UOpNode -> Declarations -> NodeMap -> UOpId -> Maybe SwitchContext
buildSwitchContext inventory ix nodes termId = do
  tn <- nodeAt termId nodes
  ([v], InstSwitch arms def) <- pure (tn.src, tn.instr) | _ => Nothing
  let entryMap = SM.fromList (switchEntries arms def)
      tagInfo = do
        tagNd <- nodeAt v nodes
        guard (tagNd.instr == InstTag)
        [subj] <- pure tagNd.src | _ => Nothing
        subjDef <- atId subj nodes
        TSum sid <- pure (defTy subjDef) | _ => Nothing
        ctors <- atId sid ix.sumFields
        let defC = map cast (defaultCtor (rankCount ctors) arms def)
        Just (subj, ctors, defC)
  Just (MkSwitchContext v (nonZeroUpperBound inventory nodes v) entryMap tagInfo def)

applySwitchFacts : Maybe SwitchContext -> RegionId -> GuardFacts -> GuardFacts
applySwitchFacts Nothing _ facts = facts
applySwitchFacts (Just sc) child facts =
  let f1 = case SM.lookup child sc.entryMap of
             Just (SoleKey k) =>
               let f0 = if k /= 0 then recordSet sc.scrutinee sc.implied facts else facts
               in if k >= 0 then recordUpper sc.scrutinee (k + 1) f0 else f0
             Just ExcludesZero => recordSet sc.scrutinee sc.implied facts
             _                 => facts
  in case sc.tagInfo of
       Nothing => f1
       Just (subj, ctors, defC) =>
         let mTag : Maybe Integer
             mTag = if child == sc.defArm then defC
                    else case SM.lookup child sc.entryMap of
                      Just (SoleKey k) => map (\(Element c _) => cast c) (constructorKey (rankCount ctors) k)
                      _ => Nothing
         in case mTag of
              Just tag => {knownTags $= SS.insert (subj, tag)} f1
              Nothing  => f1

-- Even a dead recipe must denote a finite expression. The same operand
-- walk handles disconnected components and stops at established bindings.
checkRecipeGraph : NodeMap -> Positions -> List UOpNode -> Either VerifyError ()
checkRecipeGraph nodes slots inventory = ignore (foldlM root SS.empty inventory)
  where
    known : SS.SortedSet UOpId -> UOpId -> Bool
    known seen u = SS.contains u seen || isJust (atId u slots) || isNothing (nodeAt u nodes)

    root : SS.SortedSet UOpId -> UOpNode -> Either VerifyError (SS.SortedSet UOpId)
    root seen n = if cycleRoot n then
        foldRecipes inventory (\u => nodeAt u nodes) known ErrCyclicPureDag
                    (\nd, prior => Right (SS.insert nd.nodeId prior)) [n.nodeId] seen
      else Right seen

-- Each entry has independent dynamic demands. A scheduled scalar is an
-- established value, never a recipe to re-execute at its consumer.
-- Returns the direct child regions paired with their exact entry guard facts.
checkDemands : Bool -> Declarations -> NodeMap -> Positions -> Bodies -> RegionScope ->
               List UOpNode -> RegionNode -> GuardFacts -> List RegionNode ->
               Either VerifyError (List (RegionNode, GuardFacts))
checkDemands isPre ix nodes slots bodies scope inventory rn factsIn kids = do
  let (isoRev, byPos, exitRev) = foldl addChild ([], SM.empty, []) kids
  (_, seen, endFacts, remPending, readyRev) <- foldlM stepStmt (0, SS.empty, factsIn, byPos, []) rn.stmts
  _ <- execute AtExit True seen endFacts rn.term
  let remKids = concatMap (map (, endFacts) . reverse . snd) (SM.toList remPending)
      swCtx = buildSwitchContext inventory ix nodes rn.term
      exitKids = map (\c => (c, applySwitchFacts swCtx c.rgnId endFacts)) (reverse exitRev)
      isoKids = map (, emptyGuardFacts) (reverse isoRev)
  Right (reverse readyRev ++ remKids ++ exitKids ++ isoKids)
  where
    Seen : Type
    Seen = SS.SortedSet UOpId

    ByPos : Type
    ByPos = SM.SortedMap Nat (List RegionNode)

    addChild : (List RegionNode, ByPos, List RegionNode) -> RegionNode ->
               (List RegionNode, ByPos, List RegionNode)
    addChild (iso, byPos, exit) c =
      if isIsolatedKind c.kind then (c :: iso, byPos, exit)
      else case SM.lookup c.rgnId bodies of
        Just (TransferTarget _ pos _) =>
          (iso, SM.insert pos (c :: fromMaybe [] (SM.lookup pos byPos)) byPos, exit)
        Just (IndexBody _ _ ownerU) => case atId ownerU slots of
          Just pos => (iso, SM.insert pos (c :: fromMaybe [] (SM.lookup pos byPos)) byPos, exit)
          Nothing  => (iso, byPos, c :: exit)
        _ => (iso, byPos, c :: exit)

    -- Only floating literals have neither schedule nor prerequisites.
    ready : Point -> Seen -> UOpId -> Bool
    ready point seen u = case atId u nodes of
      Just (Argument _ _) => True
      Just (Result n) => case atId u slots of
        Nothing => case n.instr of InstConst _ => True; _ => SS.contains u seen
        Just pos => maybe False (before pos) (visibleAt scope point n.home)
      Nothing => False

    fetch : UOpId -> Maybe UOpNode
    fetch u = if isJust (atId u slots) then Nothing else nodeAt u nodes

    hasUnary : GuardKind -> GuardFacts -> UOpId -> Bool
    hasUnary k facts d =
      maybe False (establishesUnary k) (nodeAt d nodes)
      || SS.contains d (case k of GuardNonZero => facts.nonZero; _ => facts.finite)

    hasVariant : GuardFacts -> Integer -> UOpId -> Bool
    hasVariant facts c d =
      (case nodeAt d nodes of
         Just n => case n.instr of
           InstCon _ actual _ => cast actual == c
           _ => False
         Nothing => False)
      || SS.contains (d, c) facts.knownTags

    constUint : UOpId -> Maybe Integer
    constUint x = do
      xn <- nodeAt x nodes
      InstConst (CBits w Unsigned k) <- pure xn.instr | _ => Nothing
      Just (maskBits w k)

    finTyFits : UOpId -> Integer -> Bool
    finTyFits src bnd = maybe False (\d => maybe False (<= bnd) (tyFinBound (defTy d))) (atId src nodes)

    rawFits : GuardFacts -> UOpId -> Integer -> Bool
    rawFits facts v bnd =
      maybe False (<= bnd) (SM.lookup v facts.upperBounds) || finTyFits v bnd ||
      case nodeAt v nodes of
        Just n => case (n.instr, n.src) of
          (InstConst (CBits w Unsigned val), []) => maskBits w val < bnd
          (InstCast CastBitcast, [src]) => finTyFits src bnd
          _ => False
        Nothing => False

    -- The unsigned successor may widen at a word boundary. Subtract
    -- the addend from the exclusive bound in mathematical integers.
    offsetFits : GuardFacts -> Integer -> UOpId -> UOpId -> Bool
    offsetFits facts bnd x y = case constUint y of
      Nothing => False
      Just k => case nodeAt x nodes of
        Just n => case (n.instr, n.src) of
          (InstCast CastZExt, [src]) => rawFits facts src (bnd - k)
          _ => rawFits facts x (bnd - k)
        Nothing => rawFits facts x (bnd - k)

    provedBelow : GuardFacts -> UOpId -> Integer -> Bool
    provedBelow facts v bnd =
      rawFits facts v bnd || case nodeAt v nodes of
        Just n => case (n.instr, n.src) of
          (InstCast CastZExt, [src]) => rawFits facts src bnd
          (InstCast CastTrunc, [src]) => maybe False (<= bnd) (SM.lookup src facts.upperBounds)
          (InstAlu AluAdd, [x, y]) => offsetFits facts bnd x y || offsetFits facts bnd y x
          (InstAlu AluURem, [_, d]) => maybe False (\m => m > 0 && m <= bnd) (constUint d)
          (InstAlu AluAnd, [a, b]) => maybe False (< bnd) (constUint a) || maybe False (< bnd) (constUint b)
          _ => False
        Nothing => False

    require : GuardFacts -> UOpId -> UOpNode -> Either VerifyError ()
    require facts use n = case (n.instr, n.src) of
      -- Source images must justify the exact constructor before any
      -- transformation can erase its discriminator or move the load.
      (InstField t c _, [v]) => when isPre $ case atId t ix.sumFields of
        Just ctors => unless (rankCount ctors == 1 || hasVariant facts (cast c) v)
          (Left (ErrTypeMismatch n.nodeId (TCRUnprovedVariant (TSum t) (cast c) v)))
        Nothing => Left (ErrOpenType (TSum t))
      (InstHole (HoleField fidx), [v]) => when isPre $ case (atId v nodes, n.ty) of
        (Just subj, THolePtr holeTy) => case defTy subj of
          TSum t => case atId t ix.sumFields of
            Just ctors =>
              let checkKnown : Nat -> Bool -> Bool -> Bool
                  checkKnown Z     seenAny matched = not seenAny || matched
                  checkKnown (S c) seenAny matched =
                    if hasVariant facts (cast c) v
                      then checkKnown c True (matched || (atRank c ctors >>= atRank fidx) == Just holeTy)
                      else checkKnown c seenAny matched
              in unless (checkKnown (rankCount ctors) False False)
                   (Left (ErrTypeMismatch n.nodeId (TCRInvalidOp n.op [TSum t] n.ty)))
            Nothing => Left (ErrOpenType (TSum t))
          _ => Right ()
        _ => Right ()
      (InstAlu op, [_, d]) =>
        when (aluRequiresNonZero op && not (hasUnary GuardNonZero facts d))
          (Left (ErrTypeMismatch n.nodeId (TCRUnprovedNonZero d use)))
      (InstCast op, [v]) => do
        when (castNeedsFinite op && not (hasUnary GuardFinite facts v))
          (Left (ErrTypeMismatch n.nodeId (TCRUnprovedFinite v use)))
        case castFinBoundRequired op (maybe TUnit defTy (atId v nodes)) n.ty of
          Just b => unless (provedBelow facts v (cast b))
            (Left (ErrTypeMismatch n.nodeId (TCRUnprovedFinBound v (cast b) use)))
          Nothing => Right ()
      _ => Right ()

    execute : Point -> Bool -> Seen -> GuardFacts -> UOpId -> Either VerifyError (Seen, UOpNode)
    execute site terminal seen facts u = do
      Just n <- pure (nodeAt u nodes) | Nothing => Left (ErrMissingNode u)
      unless (n.home == rn.rgnId) (Left (ErrTypeMismatch u (TCRWrongScheduledRegion rn.rgnId)))
      unless (terminal == (opRole n.op == RoleTerm))
             (Left (if terminal then ErrNonTerminatorAsTerm n.op u else ErrTerminatorInStmts n.op u))
      live <- case dropWhile (ready site seen) n.src of
        [] => Right seen
        rest => foldRecipes inventory fetch (ready site) (\v => ErrUseBeforeDef u v rn.rgnId)
                   (\v, prev => require facts u v $> SS.insert v.nodeId prev) rest seen
      require facts u n
      Right (live, n)

    stepStmt : (Nat, Seen, GuardFacts, ByPos, List (RegionNode, GuardFacts)) -> UOpId ->
               Either VerifyError (Nat, Seen, GuardFacts, ByPos, List (RegionNode, GuardFacts))
    stepStmt (pos, seen, facts, pending, acc) u = do
      let (pending', acc') = case SM.lookup pos pending of
            Nothing => (pending, acc)
            Just cs => (SM.delete pos pending, map (, facts) cs ++ acc)
      (seen', nd) <- execute (AtBinding pos) False seen facts u
      Right (S pos, seen', recordStmtFact inventory nodes facts nd, pending', acc')

record InstructionEnv where
  constructor MkInstructionEnv
  index : Declarations
  resultFor : UOpId -> Maybe UOpNode
  regionFor : RegionId -> Maybe RegionNode

checkChild : InstructionEnv -> RegionId -> RegionKind -> RegionId -> Either VerifyError ()
checkChild env parentR expectedKind childR =
  case env.regionFor childR of
    Nothing => Left (ErrMissingRegion childR)
    Just rn =>
      if rn.parent == Just parentR && rn.kind == expectedKind
        then Right ()
        else Left (ErrBadChildRegion parentR childR)

checkAccess : UOpNode -> List Ty -> Either VerifyError ()
checkAccess nd tys = case viewBufferAccess nd.instr nd.ty (zip tys nd.src) of
  Just _ => Right ()
  Nothing => Left (ErrTypeMismatch nd.nodeId (TCRInvalidOp nd.op tys nd.ty))

-- The length must name the immutable extent of this buffer, or a guard
-- result proved within it. A successful range check returns the offset.
-- Its count is nonnegative, so the offset itself is a legal prefix size.
export
bufferPrefix : (UOpId -> Maybe UOpNode) -> UOpId -> UOpId -> Bool
bufferPrefix fetch buf n = case fetch n of
  Just r => case r.instr of
    InstGuard kind _ _ => case guardCondition kind r.src of
      Just (Guarded _ (SignedSliceWithin _ size) _) => maybe False extent (fetch size)
      Just (Guarded _ (SignedIndexBelow size) _) => maybe False extent (fetch size)
      _ => False
    _ => extent r
  Nothing => False
  where
    extent : UOpNode -> Bool
    extent r = r.instr == InstLoad && r.src == [buf]

-- checkExternal has already established the exact import signature.
-- checkDemands ensures that every named statement executed before this use.
checkPrefixes : UOpId -> (UOpId -> Maybe UOpNode) -> List (Ty, UOpId) -> Either VerifyError ()
checkPrefixes call fetch ((TBuffer, buf) :: (_, n) :: rest) = do
  unless (bufferPrefix fetch buf n) $
    Left (ErrTypeMismatch call (TCRUnprovedRustPrefix n buf))
  checkPrefixes call fetch rest
checkPrefixes call _ [(TBuffer, _)] = Left (ErrTypeMismatch call TCRMissingRustBufferLen)
checkPrefixes call fetch (_ :: rest) = checkPrefixes call fetch rest
checkPrefixes _ _ [] = Right ()

-- A closed suspension has one mutable slot per nullary initializer.
-- The tag is stable across cloning and across all functions in the module.
export
cafIdentity : (UOpId -> Maybe UOpNode) -> UOpNode -> Maybe (Nat, Nat)
cafIdentity fetch nd = do
  InstAlloc AllocCaf <- pure nd.instr | _ => Nothing
  [u] <- pure nd.src | _ => Nothing
  seed <- fetch u
  InstConst (CAtom sid cid) <- pure seed.instr | _ => Nothing
  guard (seed.ty == TSum sid && nd.ty == TIORef seed.ty)
  Just (sid, cid)

||| Decide whether `t` is an immutable CAF result using the sealed per-sum
||| `ImmutableResult` table precomputed once in `Declarations`.
||| Reuses A4's `UOp.Types.inspectTy ImmutableResult` directly (O(log V) per `TSum`).
export
immutableResultTy : Declarations -> Ty -> Bool
immutableResultTy ix t = immutableResultTyIn (immutableTree ix.sumImmutable) t

export
0 immutableResultTyDef : (ds : Declarations) -> (t : Ty) ->
                         immutableResultTy ds t = immutableResultTyIn (immutableTree (sumImmutableTable ds)) t
immutableResultTyDef _ _ = Refl

public export
data PhaseUpgrade : (0 from, to : Phase) -> Type where
  UpgradeRefl   : (ph : Phase) -> PhaseUpgrade ph ph
  UpgradeArrays : PhaseUpgrade PhPostDefunc PhPostArrays
  UpgradeTRMC   : PhaseUpgrade PhPostMemory PhPostTRMC
  UpgradeFrames : PhaseUpgrade PhPostTRMC PhPostFrames

0 isPreUpgrade : PhaseUpgrade ph0 ph1 -> (ph0 == PhPreDefunc) = (ph1 == PhPreDefunc)
isPreUpgrade (UpgradeRefl _) = Refl
isPreUpgrade UpgradeArrays   = Refl
isPreUpgrade UpgradeTRMC     = Refl
isPreUpgrade UpgradeFrames   = Refl

0 declareUpgrade : {0 imports : RustRegistry} -> {0 sums : SumRows} -> {0 closures : ClosEnv} -> {0 ds : Declarations} -> {0 ph0, ph1 : Phase} -> PhaseUpgrade ph0 ph1 ->
                   declare ph0 imports sums closures = Right ds ->
                   declare ph1 imports sums closures = Right ds
declareUpgrade (UpgradeRefl _) eq = eq
declareUpgrade UpgradeArrays   eq = eq
declareUpgrade UpgradeTRMC     eq = eq
declareUpgrade UpgradeFrames   eq = eq

0 opPhaseMono : (o : Op) ->
                (allowedInPhase PhPostDefunc o = True -> allowedInPhase PhPostArrays o = True,
                 allowedInPhase PhPostMemory o = True -> allowedInPhase PhPostTRMC o = True,
                 allowedInPhase PhPostTRMC o = True -> allowedInPhase PhPostFrames o = True)
opPhaseMono OpConst       = (id, id, id)
opPhaseMono OpAlu         = (id, id, id)
opPhaseMono OpCast        = (id, id, id)
opPhaseMono OpWhere       = (id, id, id)
opPhaseMono OpJump        = (id, id, id)
opPhaseMono OpSwitch      = (id, id, id)
opPhaseMono OpReturn      = (id, id, id)
opPhaseMono OpCall        = (id, id, id)
opPhaseMono OpTailCall    = (id, id, id)
opPhaseMono OpGuard       = (id, id, id)
opPhaseMono OpCrash       = (id, id, id)
opPhaseMono OpCon         = (id, id, id)
opPhaseMono OpField       = (id, id, id)
opPhaseMono OpTag         = (id, id, id)
opPhaseMono OpLambda      = (\case Refl impossible, \case Refl impossible, \case Refl impossible)
opPhaseMono OpApply       = (\case Refl impossible, \case Refl impossible, \case Refl impossible)
opPhaseMono OpMemoDelay   = (id, \case Refl impossible, \case Refl impossible)
opPhaseMono OpMemoForce   = (id, \case Refl impossible, \case Refl impossible)
opPhaseMono OpArrayBuild  = (id, id, id)
opPhaseMono OpArrayIndex  = (id, id, id)
opPhaseMono OpArrayView   = (id, id, id)
opPhaseMono OpRange       = (id, id, id)
opPhaseMono OpReduce      = (id, id, id)
opPhaseMono OpSync        = (id, id, id)
opPhaseMono OpAlloc       = (id, id, id)
opPhaseMono OpLoad        = (id, id, id)
opPhaseMono OpStore       = (id, id, id)
opPhaseMono OpExchange    = (id, id, id)
opPhaseMono OpArrayUpdate = (id, id, id)
opPhaseMono OpShuffle     = (id, id, id)
opPhaseMono OpDup         = (\case Refl impossible, id, id)
opPhaseMono OpDrop        = (\case Refl impossible, id, id)
opPhaseMono OpIsUnique    = (\case Refl impossible, id, id)
opPhaseMono OpReset       = (\case Refl impossible, id, id)
opPhaseMono OpReuse       = (\case Refl impossible, id, id)
opPhaseMono OpHole        = (\case Refl impossible, \case Refl impossible, id)
opPhaseMono OpFrameOp     = (\case Refl impossible, \case Refl impossible, \case Refl impossible)
opPhaseMono OpExtCall     = (id, id, id)

data PhaseGate : Type where
  GateHole     : Bits64 -> PhaseGate
  GateOpenHole : PhaseGate
  GateMemo     : Bool -> PhaseGate
  GateAlloc    : AllocKind -> PhaseGate
  GateNone     : PhaseGate

phaseGate : Instruction -> PhaseGate
phaseGate (InstCon _ _ kind)                = GateHole (holeMask kind)
phaseGate (InstReuse _ _ (OpenReuse _ _ _)) = GateOpenHole
phaseGate (InstReuse _ _ _)                 = GateNone
phaseGate (InstMemoDelay caf _)             = GateMemo caf
phaseGate (InstAlloc kind)                  = GateAlloc kind
phaseGate _                                 = GateNone

checkPhaseGate : Phase -> UOpNode -> PhaseGate -> Either VerifyError ()
checkPhaseGate ph nd (GateHole mask) =
  if mask /= 0 && not (allowedInPhase ph OpHole)
    then Left (ErrPhaseViolation ph OpHole nd.nodeId)
    else Right ()
checkPhaseGate ph nd GateOpenHole =
  if allowedInPhase ph OpHole
    then Right ()
    else Left (ErrPhaseViolation ph OpHole nd.nodeId)
checkPhaseGate ph nd (GateMemo caf) =
  if memoDelayPhaseOk caf ph then Right () else Left (ErrPhaseViolation ph nd.op nd.nodeId)
checkPhaseGate ph nd (GateAlloc kind) =
  if isJust (decidePhaseLe (allocMinPhase kind) ph) then Right () else Left (ErrPhaseViolation ph nd.op nd.nodeId)
checkPhaseGate _ _ GateNone = Right ()

||| Phase legality of an instruction node, including sub-opcode phase gates:
||| constructor TRMC holes (`OpHole`), `AllocCaf`, and shared CAF delays
||| (`InstMemoDelay True _`) all require their minimum pipeline phase
||| (`allocMinPhase AllocCaf = PhPostArrays`).
export
checkNodePhase : Phase -> UOpNode -> Either VerifyError ()
checkNodePhase ph nd =
  if allowedInPhase ph nd.op
    then checkPhaseGate ph nd (phaseGate nd.instr)
    else Left (ErrPhaseViolation ph nd.op nd.nodeId)

0 checkPhaseGateUpgrade : {0 ph0, ph1 : Phase} -> PhaseUpgrade ph0 ph1 -> (nd : UOpNode) -> (g : PhaseGate) ->
                          checkPhaseGate ph0 nd g = Right () -> checkPhaseGate ph1 nd g = Right ()
checkPhaseGateUpgrade (UpgradeRefl _) _ _ eq = eq
checkPhaseGateUpgrade UpgradeArrays _ (GateHole mask) eq with (mask /= 0)
  _ | False = Refl
  _ | True  = case eq of {}
checkPhaseGateUpgrade UpgradeTRMC _ (GateHole mask) eq with (mask /= 0)
  _ | False = Refl
  _ | True  = case eq of {}
checkPhaseGateUpgrade UpgradeFrames _ (GateHole mask) _ with (mask /= 0)
  _ | False = Refl
  _ | True  = Refl
checkPhaseGateUpgrade UpgradeArrays _ GateOpenHole eq = case eq of {}
checkPhaseGateUpgrade UpgradeTRMC _ GateOpenHole eq = case eq of {}
checkPhaseGateUpgrade UpgradeFrames _ GateOpenHole _ = Refl
checkPhaseGateUpgrade UpgradeArrays _ (GateMemo False) _ = Refl
checkPhaseGateUpgrade UpgradeArrays _ (GateMemo True) eq = case eq of {}
checkPhaseGateUpgrade UpgradeTRMC _ (GateMemo False) _ = Refl
checkPhaseGateUpgrade UpgradeTRMC _ (GateMemo True) _ = Refl
checkPhaseGateUpgrade UpgradeFrames _ (GateMemo False) _ = Refl
checkPhaseGateUpgrade UpgradeFrames _ (GateMemo True) _ = Refl
checkPhaseGateUpgrade UpgradeArrays _ (GateAlloc kind) eq with (allocMinPhase kind)
  _ | PhPreDefunc  = Refl
  _ | PhPostDefunc = Refl
  _ | PhPostArrays = case eq of {}
  _ | PhPostMemory = case eq of {}
  _ | PhPostTRMC   = case eq of {}
  _ | PhPostFrames = case eq of {}
checkPhaseGateUpgrade UpgradeTRMC _ (GateAlloc kind) eq with (allocMinPhase kind)
  _ | PhPreDefunc  = Refl
  _ | PhPostDefunc = Refl
  _ | PhPostArrays = Refl
  _ | PhPostMemory = Refl
  _ | PhPostTRMC   = case eq of {}
  _ | PhPostFrames = case eq of {}
checkPhaseGateUpgrade UpgradeFrames _ (GateAlloc kind) eq with (allocMinPhase kind)
  _ | PhPreDefunc  = Refl
  _ | PhPostDefunc = Refl
  _ | PhPostArrays = Refl
  _ | PhPostMemory = Refl
  _ | PhPostTRMC   = Refl
  _ | PhPostFrames = case eq of {}
checkPhaseGateUpgrade _ _ GateNone _ = Refl

0 checkNodePhaseUpgrade : {0 ph0, ph1 : Phase} -> PhaseUpgrade ph0 ph1 -> (nd : UOpNode) ->
                          checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()
checkNodePhaseUpgrade (UpgradeRefl _) _ eq = eq
checkNodePhaseUpgrade UpgradeArrays nd eq with (allowedInPhase PhPostDefunc nd.op) proof h0
  _ | False = case eq of {}
  _ | True = rewrite fst (opPhaseMono nd.op) h0 in checkPhaseGateUpgrade UpgradeArrays nd (phaseGate nd.instr) eq
checkNodePhaseUpgrade UpgradeTRMC nd eq with (allowedInPhase PhPostMemory nd.op) proof h0
  _ | False = case eq of {}
  _ | True = rewrite fst (snd (opPhaseMono nd.op)) h0 in checkPhaseGateUpgrade UpgradeTRMC nd (phaseGate nd.instr) eq
checkNodePhaseUpgrade UpgradeFrames nd eq with (allowedInPhase PhPostTRMC nd.op) proof h0
  _ | False = case eq of {}
  _ | True = rewrite snd (snd (opPhaseMono nd.op)) h0 in checkPhaseGateUpgrade UpgradeFrames nd (phaseGate nd.instr) eq

-- A node already fixes the intrinsic result. Lexical resolution supplies
-- exactly one type per operand before this contextual decision.
checkInstructionBody : InstructionEnv -> Ty -> UOpNode -> List Ty -> Either VerifyError ()
checkInstructionBody env returns nd tys = do
  let err : {0 a : Type} -> TypeCheckReason -> Either VerifyError a
      err r = Left (ErrTypeMismatch nd.nodeId r)
      bad : Either VerifyError ()
      bad = err (TCRInvalidOp nd.op tys nd.ty)
  case nd.instr of
    InstConst (CAtom sid cid) => case ctorFieldsAt env.index sid cid of
      Just (RankedBy Z _) => Right ()
      _ => err (TCRNonNullaryAtom (TSum sid) (cast cid))
    InstConst (CFin b v) => unless (isValidFinBound b && v < b) bad
    InstConst _ => Right ()
    InstAlu aop => unless (aluTypesOk aop tys nd.ty) bad
    InstCast cop => case tys of [tIn] => unless (castTypesOk cop tIn nd.ty) bad; _ => bad
    InstWhere => case tys of
      [TBool, t1, t2] => unless (t1 == t2 && nd.ty == t1 && not (isStrictlyLinearTy t1)) bad
      _ => bad
    InstGuard gk cause _ => unless (guardTypesOk gk cause tys nd.ty) bad
    InstSwitch arms defR => do
      case tys of
        [st] => if isScrutTyBool st then checkSwitchKeys nd.nodeId st SS.empty arms else bad
        _ => bad
      traverse_ (\(_, ar) => checkChild env nd.home RgnSwitchArm ar) arms
      checkChild env nd.home RgnSwitchArm defR
    InstCon sid cid kind => do
      let hmask = holeMask kind
      if kind /= StaticCell then Right ()
        else traverse_ (\u => case env.resultFor u of
          Just src => if isImmortalVal src then Right ()
            else err (TCRStaticConDynamicInput u)
          Nothing => Left (ErrMissingNode u)) nd.src
      Just allRs <- pure (ctorFieldsAt env.index sid cid)
        | Nothing => err (TCRUnknownCtor (TSum sid) (cast cid))
      let allF = rankedToList allRs
      Just expectedSrc <- pure (initializedTys hmask allF)
        | Nothing => err (TCRHoleMaskOverflow (TSum sid) (cast cid))
      unless (tys == expectedSrc) $ err (TCRConFieldMismatch (TSum sid) (cast cid) expectedSrc tys)
    InstField sid cid fidx =>
      case (tys, ctorFieldsAt env.index sid cid >>= atRank fidx) of
        ([TSum s'], Just fty) => unless (s' == sid && nd.ty == fty) bad
        _ => bad
    InstTag => case tys of [TSum _] => Right (); _ => err (TCRInvalidTag tys)
    InstLambda _ lamR => do
      checkChild env nd.home RgnLambda lamR
      unless (slotElementOkList RetainSlot tys) bad
    InstApply =>
      case tys of
        (TClosure cid :: args) => case atRank cid env.index.families of
          Nothing => Left (ErrClosureSigMismatch nd.nodeId cid ClosUndeclaredApply)
          Just sig => unless (args == map fst sig.argParams && nd.ty == sig.resTy)
                         (Left (ErrClosureSigMismatch nd.nodeId cid ClosApplyMismatch))
        _ => err (TCRInvalidApplyTarget tys)
    InstMemoDelay caf memoR => do
      checkChild env nd.home RgnMemo memoR
      unless (memoCapturesOk caf tys) (err TCRSharedMemoHasCaptures)
      unless (caf || slotElementOkList RetainSlot tys) bad
      case nd.ty of
        TMemo resTy =>
          if caf then unless (immutableResultTy env.index resTy) bad
          else unless (slotElementOk RetainSlot resTy) bad
        _ => bad
    InstMemoForce _ => case tys of [TMemo a] => unless (nd.ty == a) bad; _ => bad
    InstArrayBuild rk bR => do
      checkChild env nd.home RgnArrayBody bR
      Just (rank, _) <- pure (arrayBuildOutput nd.ty) | Nothing => err TCRInvalidArrayBuild
      unless (rk == rank && all (== TInt W64 Signed) tys) (err TCRInvalidArrayBuild)
    InstArrayIndex =>
      case tys of
        (TArray rk elemT :: idxs) =>
          unless (length idxs == rk && all (== TInt W64 Signed) idxs && nd.ty == elemT && slotElementOk MoveSlot elemT) bad
        _ => bad
    InstArrayView outRk =>
      case (tys, nd.ty) of
        (TArray _ elemT :: rest, TArray outRk' elemT') =>
          unless (outRk == outRk' && elemT == elemT' && slotElementOk MoveSlot elemT && all (== TInt W64 Signed) rest) bad
        _ => bad
    InstRange _ bR => do
      checkChild env nd.home RgnRangeBody bR
      unless (tys == [TInt W64 Signed]) bad
    InstReduce _ _ _ => do
      Just red <- pure (viewReduction nd) | Nothing => bad
      checkChild env nd.home RgnReduceBody red.bodyId
      unless (tys == [TInt W64 Signed, red.accTy]) bad
    InstSync _ => Right ()
    InstAlloc kind => do
      unless (allocTypesOk kind tys nd.ty) bad
      when (kind == AllocCaf) $ do
        Just (sid, cid) <- pure (cafIdentity env.resultFor nd) | Nothing => err TCRInvalidCafInit
        unless (map rankCount (ctorFieldsAt env.index sid cid) == Just Z) (err TCRInvalidCafInit)
    InstLoad => checkAccess nd tys
    InstStore => checkAccess nd tys
    InstExchange _ _ => checkAccess nd tys
    InstArrayUpdate uR => do
      checkChild env nd.home RgnUpdateBody uR
      case tys of
        [TLArray 1 t, TInt W64 Signed] => unless (slotElementOk MoveSlot t) (err TCRInvalidArrayUpdate)
        _ => err TCRInvalidArrayUpdate
    InstShuffle _ => case tys of
      [valT, TInt W32 _] => unless (nd.ty == valT && isPrimScalarTy valT) bad
      _ => bad
    InstDup => case tys of [t] => when (isStrictlyLinearTy t) (err (TCRDupStrictlyLinear t)); _ => bad
    InstDrop dk => unless (isJust (decideDropTyping dk tys)) bad
    InstIsUnique =>
      case tys of
        [t] => unless (isManagedTy t && not (isStrictlyLinearTy t)) bad
        _ => bad
    InstReset mode =>
      case (mode, tys, nd.src) of
        (ReleaseFields, [TSum _], [_]) => Right ()
        (TakeFields sid cid, TSum s :: _, cell :: fields) =>
          case ctorFieldsAt env.index sid cid of
            Just rs =>
              let ok = fst (foldl (\(good, prev), u =>
                    if not good then (False, prev)
                    else case env.resultFor u of
                      Just fn => case fn.instr of
                        InstField s' c' fidx =>
                          (s' == sid && c' == cid && fn.src == [cell]
                            && maybe True (< fidx) prev
                            && atRank fidx rs == Just fn.ty, Just fidx)
                        _ => (False, prev)
                      Nothing => (False, prev)) (True, Nothing) fields)
              in unless (sid == s && ok) bad
            Nothing => bad
        _ => bad
    InstReuse sid cid plan =>
      case (tys, ctorFieldsAt env.index sid cid) of
        (TReuseTok :: fTys, Just rs) =>
          let expF = rankedToList rs
              keep = reuseMask plan
              holes = reuseHoleMask plan
              openZero = case plan of
                OpenReuse _ _ 0 => True
                _ => False
          in if openZero || prim__and_Bits64 keep holes /= 0 || not (isJust (initializedTys keep expF))
               then err (TCRReuseMaskOverflow (TSum sid) (cast cid))
               else case initializedTys holes expF of
                 Nothing => err (TCRReuseMaskOverflow (TSum sid) (cast cid))
                 Just expPresent => unless (fTys == expPresent) bad
        _ => bad
    InstHole HoleRoot =>
      case (tys, nd.ty) of
        ([], THolePtr holeTy) => unless (slotElementOk MoveSlot holeTy) bad
        _ => bad
    InstHole (HoleField fidx) =>
      case (tys, nd.ty) of
        ([TSum sid], THolePtr holeTy) =>
          if fidx < 64 && slotElementOk MoveSlot holeTy
            then case atId sid env.index.sumFields of
              Just ctors => unless (any (\fields => atRank fidx fields == Just holeTy) (rankedToList ctors)) bad
              Nothing => Left (ErrOpenType (TSum sid))
            else bad
        _ => bad
    InstHole HoleFill => case tys of [THolePtr a, v] => unless (a == v) bad; _ => bad
    InstHole HoleTake => case tys of [THolePtr a] => unless (nd.ty == a) bad; _ => bad
    InstFrameOp fk n => unless (frameSignature fk n nd.ty tys) bad
    InstCall _ => Right ()
    InstTailCall _ => Right ()
    InstExtCall target => case checkExternal env.index.externals target tys nd.ty of
      Left e => err (TCRExternal e)
      Right () => case target of
        RustCall _ => checkPrefixes nd.nodeId env.resultFor (zip tys nd.src)
        BuiltinCall _ => Right ()
    InstReturn => case (tys, returns) of
      ([], TUnit) => Right ()
      ([t], result) => unless (t == result) (err (TCRReturnMismatch t result))
      _ => bad
    InstJump toR => do
      Just target <- pure (env.regionFor toR) | Nothing => Left (ErrMissingRegion toR)
      unless (tys == map argTy target.args) (Left (ErrJumpArgMismatch nd.home toR))
    InstCrash cause _ => unless (crashTypesOk cause tys) bad

||| Sealed dense immutable checked body produced exclusively by `checkBody`.
||| Holds `ById` index maps, DFS `SubtreeSpan`s (structural region ancestry
||| only), lexical `Scopes`, positions, argument ordinals, and verified calls.
export
data CheckedBody : (0 ph : Phase) -> (0 ds : Declarations) -> Type where
  MkCheckedBody :
    (graph       : FnGraph) ->
    (nodeMap     : NodeMap) ->
    (rgnMap      : RgnMap) ->
    (slots       : Positions) ->
    (scopes      : Scopes) ->
    (subtrees    : ById RegionId SubtreeSpan) ->
    (calls       : List CallDemand) ->
    (argOrdinals : Positions) ->
    CheckedBody ph ds

export
checkedGraph : CheckedBody ph ds -> FnGraph
checkedGraph (MkCheckedBody g _ _ _ _ _ _ _) = g

export
checkedCalls : CheckedBody ph ds -> List CallDemand
checkedCalls (MkCheckedBody _ _ _ _ _ _ cs _) = cs

export
bodyDef : CheckedBody ph ds -> UOpId -> Maybe Definition
bodyDef (MkCheckedBody _ nm _ _ _ _ _ _) u = atId u nm

export
bodyNode : CheckedBody ph ds -> UOpId -> Maybe UOpNode
bodyNode (MkCheckedBody _ nm _ _ _ _ _ _) u = nodeAt u nm

export
bodyRegion : CheckedBody ph ds -> RegionId -> Maybe RegionNode
bodyRegion (MkCheckedBody _ _ rm _ _ _ _ _) r = atId r rm

export
bodyNodeCount, bodyRegionCount : CheckedBody ph ds -> Nat
bodyNodeCount cb = length (checkedGraph cb).nodes
bodyRegionCount cb = length (checkedGraph cb).regions

export
bodyNodes : CheckedBody ph ds -> List UOpNode
bodyNodes cb = (checkedGraph cb).nodes

export
bodyIsSubtree : CheckedBody ph ds -> (anc, child : RegionId) -> Bool
bodyIsSubtree (MkCheckedBody _ _ _ _ _ subs _ _) anc child = case (atId anc subs, atId child subs) of
  (Just a, Just c) => isSubtreeOf a c
  _                => False

export
bodyScopeVisible : CheckedBody ph ds -> (siteR, ownerR : RegionId) -> Maybe Point
bodyScopeVisible (MkCheckedBody _ _ _ _ scopes _ _ _) siteR ownerR = do
  scope <- SM.lookup siteR scopes
  visibleAt scope AtExit ownerR

export
bodyHasPosition : CheckedBody ph ds -> UOpId -> Bool
bodyHasPosition (MkCheckedBody _ _ _ slots _ _ _ _) u =
  isJust (atId u slots)

export
bodyArgOrdinal : CheckedBody ph ds -> UOpId -> Maybe Nat
bodyArgOrdinal (MkCheckedBody _ _ _ _ _ _ _ ords) u = atId u ords

rephaseBody : CheckedBody ph0 ds -> CheckedBody ph1 ds
rephaseBody (MkCheckedBody g nm rm sl sc sub cd ao) =
  MkCheckedBody g nm rm sl sc sub cd ao

0 rephaseGraph : (cb : CheckedBody ph0 ds) -> checkedGraph (rephaseBody {ph1} cb) = checkedGraph cb
rephaseGraph (MkCheckedBody _ _ _ _ _ _ _ _) = Refl

0 rephaseSubset : {0 ph0, ph1 : Phase} -> {0 ix : Declarations} -> {0 fg : FnGraph} ->
                  Subset (CheckedBody ph0 ix) (\cb => checkedGraph cb = fg) ->
                  Subset (CheckedBody ph1 ix) (\cb => checkedGraph cb = fg)
rephaseSubset (Element cb eq) = Element (rephaseBody cb) (trans (rephaseGraph {ph1} cb) eq)

-- A view describes how to address its backing. Only a subsequent
-- index or view consumes that description without storing a pointer.
checkNodeInputs : RegionScope -> Point -> Bool -> NodeMap -> UOpId -> RegionId -> List UOpId -> Either VerifyError (List Ty)
checkNodeInputs _ _ _ _ _ _ [] = Right []
checkNodeInputs scope site base nodeMap ndId ndHome (s :: rest) =
  case atId s nodeMap of
    Nothing => Left (ErrMissingNode s)
    Just sn =>
      let viewOk : Either VerifyError ()
          viewOk = case sn of
            Result src => if src.op == OpArrayView && not base
                            then Left (ErrTypeMismatch ndId TCRArrayViewEscapes)
                            else Right ()
            Argument _ _ => Right ()
      in case viewOk of
        Left err => Left err
        Right () => case visibleAt scope site (defHome sn) of
          Nothing => Left (ErrOperandNotDominating s (defHome sn) ndHome)
          Just _ => map (defTy sn ::) (checkNodeInputs scope site False nodeMap ndId ndHome rest)

checkNodeHeader : Declarations -> NodeMap -> RgnMap -> Scopes -> Positions -> UOpNode ->
                  Either VerifyError (Ty, List Ty)
checkNodeHeader ix nodeMap rgnMap scopes slots nd =
  case declaredTy ix nd.ty of
    Left err => Left err
    Right () =>
      let position = atId nd.nodeId slots
          isTerm = opRole nd.op == RoleTerm
      in if isTerm && isJust position
        then Left (ErrTerminatorInStmts nd.op nd.nodeId)
        else if not isTerm && not (floatingRecipe nd) && isNothing position
          then Left (ErrFloatingStmt nd.op nd.nodeId)
        else case SM.lookup nd.home scopes of
          Nothing => Left (ErrMissingRegion nd.home)
          Just scope =>
            case atId nd.home rgnMap of
              Nothing => Left (ErrMissingRegion nd.home)
              Just rn =>
                if isTerm && nd.nodeId /= rn.term
                  then Left (ErrFloatingStmt nd.op nd.nodeId)
                  else
                    let site = if nd.nodeId == rn.term then AtExit
                               else maybe AtExit AtBinding position
                    in case checkNodeInputs scope site (nd.op == OpArrayIndex || nd.op == OpArrayView) nodeMap nd.nodeId nd.home nd.src of
                      Left err => Left err
                      Right tys => Right (scope.returns, tys)

nodeDemand : InstructionEnv -> Ty -> UOpNode -> List Ty -> Either VerifyError (Maybe CallDemand)
nodeDemand env rets nd tys = case checkInstructionBody env rets nd tys of
        Left err => Left err
        Right () => Right (map (\ct => Demanded nd.nodeId ct tys (case ct.kind of DirectCall => nd.ty; TailCall => rets)) (directCall nd))

checkNodeAt : Phase -> Declarations -> NodeMap -> RgnMap -> InstructionEnv ->
              Scopes -> Positions -> UOpNode -> Either VerifyError (Maybe CallDemand)
checkNodeAt ph ix nodeMap rgnMap env scopes slots nd =
  case checkNodeHeader ix nodeMap rgnMap scopes slots nd of
    Left err => Left err
    Right (rets, tys) => case checkNodePhase ph nd of
      Left err => Left err
      Right () => nodeDemand env rets nd tys

thenEither : {0 e, a, b : Type} -> Either e a -> (a -> Either e b) -> Either e b
thenEither (Left err) _ = Left err
thenEither (Right x)  k = k x

checkBodyNodes : Phase -> Declarations -> NodeMap -> RgnMap -> InstructionEnv ->
                 Scopes -> Positions -> List CallDemand -> List UOpNode -> Either VerifyError (List CallDemand)
checkBodyNodes _ _ _ _ _ _ _ acc [] = Right acc
checkBodyNodes ph ix nm rm env scopes slots acc (n :: ns) =
  thenEither (checkNodeAt ph ix nm rm env scopes slots n)
             (\mcd => checkBodyNodes ph ix nm rm env scopes slots (maybe acc (:: acc) mcd) ns)

addParentEdge : SM.SortedMap RegionId (List RegionNode) -> RegionNode ->
                SM.SortedMap RegionId (List RegionNode)
addParentEdge acc rn = case rn.parent of
  Nothing => acc
  Just p  => SM.insert p (rn :: fromMaybe [] (SM.lookup p acc)) acc

finishCheckedBody : {0 ph : Phase} -> {0 ix : Declarations} -> (fg : FnGraph) -> NodeMap -> RgnMap -> Positions -> Scopes ->
                    List CallDemand -> List (RegionId, SubtreeSpan) ->
                    Subset (CheckedBody ph ix) (\cb => checkedGraph cb = fg)
finishCheckedBody fg nodeMap rgnMap slots scopes calls subRev =
  let argOrdPairs = numberRows (.args) (\_, a, i => (a.argId, i)) fg.regions
      argOrds = byIdFromPairsWithSize (length fg.nodes + length argOrdPairs) argOrdPairs
  in Element (MkCheckedBody fg nodeMap rgnMap slots scopes (byIdFromPairs subRev) (reverse calls) argOrds) Refl

checkBodyJump : RgnMap -> Scopes -> Bodies -> RegionScope -> RegionId -> Either VerifyError ()
checkBodyJump regions scopes bodies scope target = do
  Just dest <- pure (SM.lookup target scopes) | Nothing => Left (ErrMissingRegion target)
  Just rn <- pure (atId target regions) | Nothing => Left (ErrMissingRegion target)
  unless (dest.destination == scope.destination) bad
  case transferClass scope.here (scope.here :: map fst scope.inherited) rn of
    Just EnterJoin => do
      Just (TransferTarget parent _ slot) <- pure (SM.lookup target bodies) | _ => bad
      case visibleAt scope AtExit parent of
        Just AtExit => Right ()
        Just (AtDeclaration _ ordinal) => unless (slot < ordinal) bad
        _ => bad
    Just EnterLoop => Right ()
    Just RepeatLoop => Right ()
    Nothing => bad
  where
    bad : Either VerifyError ()
    bad = Left (ErrBadJumpTarget scope.here target)

checkBodyRegion : Bool -> Declarations -> RegionId -> List UOpNode -> NodeMap -> RgnMap ->
                  Scopes -> Bodies -> Positions -> RegionNode -> GuardFacts -> List RegionNode ->
                  Either VerifyError (List (RegionNode, GuardFacts))
checkBodyRegion isPre ix rootId allNodes nodeMap rgnMap scopes bodies slots rn factsIn kids = do
  Just scope <- pure (SM.lookup rn.rgnId scopes) | Nothing => Left (ErrMissingRegion rn.rgnId)
  traverse_ (declaredTy ix . argTy) rn.args
  traverse_ (checkDeclaration rgnMap) rn.decls
  case SM.lookup rn.rgnId bodies of
    Just (TransferTarget owner _ _) =>
      unless (rn.parent == Just owner && isLabelKind rn.kind) missingOwner
    Just (SwitchArmTarget _) => do
      unless (rn.kind == RgnSwitchArm) missingOwner
      require []
    Just (CapturedBody u ps _) => do
      Just alloc <- pure (nodeAt u nodeMap) | Nothing => Left (ErrMissingNode u)
      captures <- operandTypes nodeMap alloc.src
      require (ps ++ map (\t => (t, Owned)) captures)
    Just (IndexBody n _ _) => require (replicate n (TInt W64 Signed, Borrow))
    Just (UpdateBody _) => require [(scope.returns, Owned)]
    Nothing => case rn.kind of
      RgnFnBody => unless (rn.rgnId == rootId) (Left (ErrBadRootRegion rn.rgnId))
      _ => missingOwner
  childWork <- checkDemands isPre ix nodeMap slots bodies scope allNodes rn factsIn kids
  Just tn <- pure (nodeAt rn.term nodeMap) | Nothing => Left (ErrMissingNode rn.term)
  case tn.instr of
    InstJump toR => checkBodyJump rgnMap scopes bodies scope toR
    _ => Right ()
  Right childWork
  where
    missingOwner : Either VerifyError ()
    missingOwner = Left (ErrTypeMismatch rn.term (TCRUnownedRegion rn.kind rn.rgnId))

    require : List (Ty, OwnershipMode) -> Either VerifyError ()
    require specs = unless (map argSpec rn.args == specs)
      (Left (ErrTypeMismatch rn.term (TCRRegionArgMismatch rn.rgnId)))

    checkDeclaration : RgnMap -> (Nat, RegionId) -> Either VerifyError ()
    checkDeclaration regions (_, dest) = case atId dest regions of
      Nothing => Left (ErrMissingRegion dest)
      Just child => unless (child.parent == Just rn.rgnId && isLabelKind child.kind)
                      (Left (ErrBadChildRegion rn.rgnId dest))

walkBodyTree : Bool -> Declarations -> RegionId -> List UOpNode -> Nat -> NodeMap -> RgnMap ->
               Scopes -> Bodies -> Positions -> SM.SortedMap RegionId (List RegionNode) ->
               RegionNode -> GuardFacts -> Nat -> List (RegionId, SubtreeSpan) ->
               Either VerifyError (Nat, List (RegionId, SubtreeSpan))
walkBodyTree _ _ _ _ Z _ _ _ _ _ _ rn _ _ _ = Left (ErrCyclicRegionTree rn.rgnId)
walkBodyTree isPre ix rootId allNodes (S k) nodeMap rgnMap scopes bodies slots childrenMap rn factsIn enter acc = do
  let kids = reverse (fromMaybe [] (SM.lookup rn.rgnId childrenMap))
  childWork <- checkBodyRegion isPre ix rootId allNodes nodeMap rgnMap scopes bodies slots rn factsIn kids
  (exit, acc1) <- foldlM (\(clk, sub), (c, f) => walkBodyTree isPre ix rootId allNodes k nodeMap rgnMap scopes bodies slots childrenMap c f clk sub)
                         (S enter, acc) childWork
  Right (exit, (rn.rgnId, MkSubtreeSpan enter exit) :: acc1)

finishBody : (ph : Phase) -> Bool -> (ix : Declarations) -> (fg : FnGraph) -> NodeMap -> RgnMap ->
             Positions -> Scopes -> Bodies -> List CallDemand ->
             Either VerifyError (Subset (CheckedBody ph ix) (\cb => checkedGraph cb = fg))
finishBody ph isPre ix fg nodeMap rgnMap slots scopes yields calls =
  let childrenMap = foldl addParentEdge SM.empty fg.regions
  in case atId fg.root rgnMap of
       Nothing => Left (ErrMissingRegion fg.root)
       Just rootRn => case walkBodyTree isPre ix fg.root fg.nodes (S (length fg.regions)) nodeMap rgnMap scopes yields slots childrenMap rootRn emptyGuardFacts 0 [] of
         Left err => Left err
         Right (_, subRev) =>
           Right (finishCheckedBody fg nodeMap rgnMap slots scopes calls subRev)

||| Complete independent structural + type verifier for flat arena graphs.
||| Produces the sealed dense immutable `CheckedBody` paired with the erased
||| witness that its stored graph is the input `fg`.
checkBody : (ph : Phase) -> (ix : Declarations) -> (fg : FnGraph) ->
            Either VerifyError (Subset (CheckedBody ph ix) (\cb => checkedGraph cb = fg))
checkBody ph ix fg =
  case declaredTy ix fg.retTy of
    Left err => Left err
    Right () => case indexSchedule ix.families fg of
      Left err => Left err
      Right (Scheduled nodeMap rgnMap slots scopes yields) =>
        case checkRecipeGraph nodeMap slots fg.nodes of
          Left err => Left err
          Right () =>
            let env = MkInstructionEnv ix (\u => nodeAt u nodeMap) (\r => atId r rgnMap)
            in thenEither (checkBodyNodes ph ix nodeMap rgnMap env scopes slots [] fg.nodes)
                          (\calls => finishBody ph (ph == PhPreDefunc) ix fg nodeMap rgnMap slots scopes yields calls)

0 finishBodyUpgradePre : {0 ph0, ph1 : Phase} -> (isPre : Bool) ->
                         (ix : Declarations) -> (fg : FnGraph) ->
                         (nm : NodeMap) -> (rm : RgnMap) -> (sl : Positions) ->
                         (sc : Scopes) -> (ys : Bodies) -> (calls : List CallDemand) ->
                         {0 sub : Subset (CheckedBody ph0 ix) (\cb => checkedGraph cb = fg)} ->
                         finishBody ph0 isPre ix fg nm rm sl sc ys calls = Right sub ->
                         finishBody ph1 isPre ix fg nm rm sl sc ys calls = Right (rephaseSubset {ph1} sub)
finishBodyUpgradePre isPre ix fg nm rm sl sc ys calls eq with (atId fg.root rm)
  _ | Nothing = case eq of {}
  _ | Just rootRn with (walkBodyTree isPre ix fg.root fg.nodes (S (length fg.regions)) nm rm sc ys sl (foldl addParentEdge SM.empty fg.regions) rootRn emptyGuardFacts 0 [])
    _ | Left _ = case eq of {}
    _ | Right (_, subRev) = cong (map (rephaseSubset {ph1})) eq

0 rephaseCalls : (cb : CheckedBody ph0 ds) -> checkedCalls (rephaseBody {ph1} cb) = checkedCalls cb
rephaseCalls (MkCheckedBody _ _ _ _ _ _ _ _) = Refl

0 checkBodyOk : (ph : Phase) -> (ds : Declarations) -> CheckedBody ph ds -> Type
checkBodyOk ph ds cb = checkBody ph ds (checkedGraph cb) = Right (Element cb Refl)

carry : PhaseUpgrade ph0 ph1 -> CheckedBody ph0 ds -> CheckedBody ph1 ds
carry (UpgradeRefl _) cb = cb
carry UpgradeArrays cb = rephaseBody cb
carry UpgradeTRMC cb = rephaseBody cb
carry UpgradeFrames cb = rephaseBody cb

0 carryEq : (up : PhaseUpgrade ph0 ph1) -> (cb : CheckedBody ph0 ds) -> carry up cb = rephaseBody {ph1} cb
carryEq (UpgradeRefl _) (MkCheckedBody _ _ _ _ _ _ _ _) = Refl
carryEq UpgradeArrays cb = Refl
carryEq UpgradeTRMC cb = Refl
carryEq UpgradeFrames cb = Refl

0 carriedGraph : (up : PhaseUpgrade ph0 ph1) -> (cb : CheckedBody ph0 ds) -> checkedGraph (carry up cb) = checkedGraph cb
carriedGraph up cb = trans (cong checkedGraph (carryEq up cb)) (rephaseGraph {ph1} cb)

dropVal : Either e a -> Either e ()
dropVal (Left err) = Left err
dropVal (Right _)  = Right ()

-- Only here does a body meet the functions the module has now.
linkCalls : Callees -> (fg : FnGraph) ->
            Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = fg)) ->
            Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = fg))
linkCalls _ fg (Left err) = Left (ErrInFunction fg.fnName err)
linkCalls callees fg (Right (Element cb eq)) =
  case traverse_ (checkCall callees) (checkedCalls cb) of
    Left err => Left (ErrInFunction fg.fnName err)
    Right () => Right (Element cb eq)

checkChecked : (ph : Phase) -> (ds : Declarations) -> Callees -> (fg : FnGraph) ->
               Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = fg))
checkChecked ph ds callees fg = linkCalls callees fg (checkBody ph ds fg)

checkDefinition : Phase -> Declarations -> Callees -> FnGraph -> Either VerifyError ()
checkDefinition ph ds callees fg = dropVal (checkChecked ph ds callees fg)

||| A graph with the answer of its own check, worked out at most once. A
||| pass hands back the same function or makes one from a new graph, and a
||| new graph has no answer yet.
export
record Function (0 ph : Phase) (0 ds : Declarations) where
  constructor Holding
  body : FnGraph
  checked : Lazy (Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = body)))
  0 own : Force checked = checkBody ph ds body

export
(.graph) : Function ph ds -> FnGraph
(.graph) f = f.body

export
fresh : {ph : Phase} -> {ds : Declarations} -> FnGraph -> Function ph ds
fresh fg = Holding fg (delay (checkBody ph ds fg)) Refl

0 graphsOf : (ph : Phase) -> (ds : Declarations) -> (fs : List FnGraph) -> map (.graph) (map (fresh {ph} {ds}) fs) = fs
graphsOf _ _ [] = Refl
graphsOf ph ds (fg :: rest) = cong (fg ::) (graphsOf ph ds rest)

0 sameResults : {f : a -> Either e ()} -> {g : b -> Either e ()} -> (h : a -> b) ->
                ((x : a) -> f x = g (h x)) -> (xs : List a) -> firstResult f xs = firstResult g (map h xs)
sameResults h same [] = Refl
sameResults {f} h same (x :: xs) with (f x) proof fx
  _ | Left _ = rewrite sym (same x) in rewrite fx in Refl
  _ | Right () = rewrite sym (same x) in rewrite fx in sameResults h same xs

-- Closed lawful body-edit algebra anchored to verified `CheckedBody`s.
-- Every replacement requires a proved law over the exact old and new graphs —
-- never signature equality alone.
public export
record AddZeroRequest where
  constructor MkAddZeroRequest
  reqAddId  : UOpId
  reqKeepId : UOpId

public export
rewriteBatchNodes : ById UOpId UOpId -> List UOpNode -> List UOpNode
rewriteBatchNodes _ [] = []
rewriteBatchNodes subst (nd :: ns) =
  case atId nd.nodeId subst of
    Just _  => rewriteBatchNodes subst ns
    Nothing => withNodeSrc nd (remapSrc (\u => fromMaybe u (atId u subst)) nd.src)
               :: rewriteBatchNodes subst ns

public export
applyAddZeroBatch : ById UOpId UOpId -> FnGraph -> FnGraph
applyAddZeroBatch subst fg = { nodes := rewriteBatchNodes subst fg.nodes } fg

export
0 addZeroBatchSignature : (subst : ById UOpId UOpId) -> (fg : FnGraph) ->
                          graphSignature (applyAddZeroBatch subst fg) = graphSignature fg
addZeroBatchSignature _ (MkFnGraph _ _ _ _ _ _) = Refl

||| Sealed batch certificate minted solely by `admitAddZeroBatchMeasured`.
export
data AddZeroBatchSite : (0 ph : Phase) -> (0 ds : Declarations) -> (0 cb : CheckedBody ph ds) -> Type where
  MkAddZeroBatchSite :
    {0 ph : Phase} -> {0 ds : Declarations} -> {0 cb : CheckedBody ph ds} ->
    (subst : ById UOpId UOpId) -> AddZeroBatchSite ph ds cb

||| Closed, sealed family of lawful single-function graph edits.
||| Constructors are strictly private; callers can build laws only through
||| composition and `admitAddZeroBatchMeasured` / `admitAddZeroBatch`.
export
data BodyLaw : (0 ph : Phase) -> (0 before, after : FnGraph) -> Type where
  LawRefl         : {0 f : FnGraph} -> BodyLaw ph f f
  LawSeq          : {0 a, mid, b : FnGraph} ->
                    (0 first : BodyLaw ph a mid) -> (0 second : BodyLaw ph mid b) ->
                    BodyLaw ph a b
  LawAddZeroBatch : {0 ds : Declarations} -> {0 cb : CheckedBody ph ds} ->
                    (0 subst : ById UOpId UOpId) ->
                    (0 batch : AddZeroBatchSite ph ds cb) ->
                    BodyLaw ph (checkedGraph cb) (applyAddZeroBatch subst (checkedGraph cb))

export
0 lawSeq : {0 ph : Phase} -> {0 a, b, c : FnGraph} ->
           (0 _ : BodyLaw ph a b) -> (0 _ : BodyLaw ph b c) -> BodyLaw ph a c
lawSeq = LawSeq

export
0 lawSignature : {0 ph : Phase} -> {0 f, g : FnGraph} -> BodyLaw ph f g ->
                 graphSignature g = graphSignature f
lawSignature LawRefl = Refl
lawSignature (LawSeq a b) = trans (lawSignature b) (lawSignature a)
lawSignature (LawAddZeroBatch subst _) = addZeroBatchSignature subst _

public export
record LawfulGraphEdit (0 ph : Phase) (0 before : FnGraph) where
  constructor MkLawfulGraphEdit
  after : FnGraph
  0 law : BodyLaw ph before after

record EqWitness (0 p : Type) where
  constructor MkEqWitness
  0 witness : p

checkAddZeroSite : {0 ph : Phase} -> {0 ds : Declarations} -> (cb : CheckedBody ph ds) ->
                   (req : AddZeroRequest) -> Either VerifyError (UOpId, UOpId)
checkAddZeroSite cb req = do
  Just nd <- pure (bodyNode cb req.reqAddId) | Nothing => Left (ErrMissingNode req.reqAddId)
  unless (nd.nodeId == req.reqAddId) (Left (ErrMissingNode req.reqAddId))
  when (req.reqKeepId == nd.nodeId) (Left (ErrTypeMismatch req.reqAddId (TCRInvalidOp nd.op [nd.ty] nd.ty)))
  Just kDef <- pure (bodyDef cb req.reqKeepId) | Nothing => Left (ErrMissingNode req.reqKeepId)
  when (bodyHasPosition cb nd.nodeId) (Left (ErrFloatingStmt nd.op nd.nodeId))
  case (nd.ty, nd.instr, nd.src) of
    (TInt w s, InstAlu AluAdd, [x, y]) => do
      unless (defTy kDef == TInt w s) (Left (ErrTypeMismatch nd.nodeId (TCRInvalidOp nd.op [defTy kDef] nd.ty)))
      if (x == req.reqKeepId && isZeroConst w s y) || (y == req.reqKeepId && isZeroConst w s x)
        then Right (nd.nodeId, req.reqKeepId)
        else Left (ErrTypeMismatch nd.nodeId (TCRInvalidOp nd.op [nd.ty, nd.ty] nd.ty))
    _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidOp nd.op [] nd.ty))
  where
    isZeroConst : Width -> Signedness -> UOpId -> Bool
    isZeroConst w s u = case bodyNode cb u of
      Just z => case (z.ty, z.instr) of
        (TInt zw zs, InstConst (CBits cw cs raw)) =>
          z.nodeId == u && zw == w && zs == s && cw == w && cs == s && maskBits w raw == 0
        _ => False
      Nothing => False

record CompressState (0 cap : Nat) where
  constructor MkCompressState
  remEdges  : SM.SortedMap UOpId UOpId
  memoMap   : SM.SortedMap UOpId UOpId
  remBudget : Nat
  0 withinCap : LTE remBudget cap

cacheTrail : List UOpId -> UOpId -> SM.SortedMap UOpId UOpId -> SM.SortedMap UOpId UOpId
cacheTrail [] _ memo = memo
cacheTrail (x :: xs) root memo = cacheTrail xs root (SM.insert x root memo)

compressFrom : {0 cap : Nat} -> (rem : SM.SortedMap UOpId UOpId) ->
               (memo : SM.SortedMap UOpId UOpId) ->
               (budget : Nat) -> (0 ok : LTE budget cap) ->
               (active : SS.SortedSet UOpId) -> (trail : List UOpId) -> (u : UOpId) ->
               Either VerifyError (UOpId, CompressState cap)
compressFrom rem memo budget ok active trail u =
  case SM.lookup u memo of
    Just rt => Right (rt, MkCompressState rem (cacheTrail trail rt memo) budget ok)
    Nothing =>
      if SS.contains u active
        then Left (ErrCyclicPureDag u)
        else case SM.lookup u rem of
          Nothing => Right (u, MkCompressState rem (cacheTrail trail u memo) budget ok)
          Just next => case budget of
            Z   => Left (ErrCyclicPureDag u)
            S b => compressFrom (SM.delete u rem) memo b (lteSuccLeft ok)
                                (SS.insert u active) (u :: trail) next

||| Separate work metrics reported by `admitAddZeroBatchMeasured` so callers
||| can distinguish input-edge compression visits and body rebuilds from output
||| node count.
public export
record BatchEditMetrics where
  constructor MkBatchEditMetrics
  inputEdgeVisits, bodyRebuilds : Nat

public export
emptyBatchMetrics : BatchEditMetrics
emptyBatchMetrics = MkBatchEditMetrics 0 0

public export
addBatchMetrics : BatchEditMetrics -> BatchEditMetrics -> BatchEditMetrics
addBatchMetrics a b = MkBatchEditMetrics (a.inputEdgeVisits + b.inputEdgeVisits) (a.bodyRebuilds + b.bodyRebuilds)

public export
record MeasuredBatchEdit (0 ph : Phase) (0 before : FnGraph) where
  constructor MkMeasuredBatchEdit
  edit    : LawfulGraphEdit ph before
  metrics : BatchEditMetrics

||| Sole checked batched producer for `LawAddZeroBatch` (shared by HB2 05 and 08).
||| Validates every request in O(1) against `cb`, compresses the entire mapping
||| in one shared-budget memoized pass (each edge expanded at most once across
||| all `k` rows, immediate `SS.SortedSet` cycle refusal), and applies ONE fused
||| graph traversal (`rewriteBatchNodes`) per touched body.
export
admitAddZeroBatchMeasured : {0 ph : Phase} -> {0 ds : Declarations} ->
                            (cb : CheckedBody ph ds) -> (reqs : List AddZeroRequest) ->
                            Either VerifyError (MeasuredBatchEdit ph (checkedGraph cb))
admitAddZeroBatchMeasured cb [] =
  Right (MkMeasuredBatchEdit (MkLawfulGraphEdit (checkedGraph cb) LawRefl) emptyBatchMetrics)
admitAddZeroBatchMeasured cb reqs@(_ :: _) = do
  (ids, edges) <- validateList reqs SM.empty
  let cap = length ids
      st0 = MkCompressState edges SM.empty cap reflexive
  (pairs, stFinal) <- compressList st0 ids
  let table = byIdFromPairsWithSize cap pairs
      visits = minus cap stFinal.remBudget
  Right (MkMeasuredBatchEdit
          (MkLawfulGraphEdit (applyAddZeroBatch table (checkedGraph cb))
            (LawAddZeroBatch table (MkAddZeroBatchSite table)))
          (MkBatchEditMetrics visits 1))
  where
    validateList : List AddZeroRequest -> SM.SortedMap UOpId UOpId ->
                   Either VerifyError (List UOpId, SM.SortedMap UOpId UOpId)
    validateList [] edges = Right ([], edges)
    validateList (q :: qs) edges = case SM.lookup q.reqAddId edges of
      Just _ => Left (ErrDuplicateNodeId q.reqAddId)
      Nothing => do
        (addId, keepId) <- checkAddZeroSite cb q
        (rest, edges') <- validateList qs (SM.insert addId keepId edges)
        Right (addId :: rest, edges')

    compressList : {0 cap : Nat} -> CompressState cap -> List UOpId ->
                   Either VerifyError (List (UOpId, UOpId), CompressState cap)
    compressList st [] = Right ([], st)
    compressList st (u :: us) = do
      (rt, st1) <- compressFrom st.remEdges st.memoMap st.remBudget st.withinCap SS.empty [] u
      (more, st2) <- compressList st1 us
      Right ((u, rt) :: more, st2)

export
admitAddZeroBatch : {0 ph : Phase} -> {0 ds : Declarations} ->
                    (cb : CheckedBody ph ds) -> (reqs : List AddZeroRequest) ->
                    Either VerifyError (LawfulGraphEdit ph (checkedGraph cb))
admitAddZeroBatch cb reqs = map (.edit) (admitAddZeroBatchMeasured cb reqs)

-- A revision preserves every signature AND carries a closed lawful derivation
-- for every replaced body. Replacing a body necessarily puts that exact new
-- body in the residual check queue, in source order. Raw constructors are private.
export
data BodyEdits : (0 ph : Phase) -> (0 keep : FnGraph -> Type) -> (0 before, after, pending : List FnGraph) -> Type where
  Unedited     : BodyEdits ph keep [] [] []
  RetainedBody : {0 f : FnGraph} -> (0 stable : keep f) -> BodyEdits ph keep xs ys pending ->
                 BodyEdits ph keep (f :: xs) (f :: ys) pending
  ReplacedBody : {0 f, g : FnGraph} -> (0 law : BodyLaw ph f g) ->
                 BodyEdits ph keep xs ys pending -> BodyEdits ph keep (f :: xs) (g :: ys) (g :: pending)

export
emptyEdits : BodyEdits ph keep [] [] []
emptyEdits = Unedited

export
retainEdit : {0 f : FnGraph} -> (0 stable : keep f) -> BodyEdits ph keep xs ys pending ->
             BodyEdits ph keep (f :: xs) (f :: ys) pending
retainEdit = RetainedBody

export
replaceEdit : {0 f, g : FnGraph} -> (0 law : BodyLaw ph f g) ->
              BodyEdits ph keep xs ys pending -> BodyEdits ph keep (f :: xs) (g :: ys) (g :: pending)
replaceEdit = ReplacedBody

export
record BodyRevision (0 ph : Phase) (0 keep : FnGraph -> Type) (0 before : List FnGraph) where
  constructor Revised
  revBodies  : List FnGraph
  revPending : List FnGraph
  revEdits   : BodyEdits ph keep before revBodies revPending

export
(.bodies) : BodyRevision ph keep inputFns -> List FnGraph
(.bodies) (Revised bs _ _) = bs

export
(.pending) : BodyRevision ph keep inputFns -> List FnGraph
(.pending) (Revised _ ps _) = ps

export
(.edits) : (r : BodyRevision ph keep inputFns) -> BodyEdits ph keep inputFns r.bodies r.pending
(.edits) (Revised _ _ ed) = ed

export
sealRevision : (bodies, pending : List FnGraph) -> BodyEdits ph keep inputFns bodies pending ->
               BodyRevision ph keep inputFns
sealRevision = Revised

public export
revisedModule : (m : UIRModule) -> BodyRevision ph keep m.fns -> UIRModule
revisedModule m r = MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies

0 signaturesPreserved : BodyEdits ph keep xs ys todo ->
                        map UOp.Arena.graphSignature ys = map UOp.Arena.graphSignature xs
signaturesPreserved Unedited = Refl
signaturesPreserved (RetainedBody {f} _ rest) = cong (graphSignature f ::) (signaturesPreserved rest)
signaturesPreserved (ReplacedBody law rest) = cong2 (::) (lawSignature law) (signaturesPreserved rest)

0 sameCallees : (entry : List1 FnId) -> (next : Bound Functions) -> BodyEdits ph keep xs ys todo ->
                calleesFor entry next (map UOp.Arena.graphSignature ys) = calleesFor entry next (map UOp.Arena.graphSignature xs)
sameCallees entry next edits = cong (calleesFor entry next) (signaturesPreserved edits)

firstDuplicateLabel : List FnGraph -> Maybe FnGraph
firstDuplicateLabel = go SS.empty
  where
    go : SS.SortedSet String -> List FnGraph -> Maybe FnGraph
    go _ [] = Nothing
    go seen (f :: fs) = if SS.contains f.fnName seen then Just f else go (SS.insert f.fnName seen) fs

export
data LinkedProof : (0 ph : Phase) -> (0 imports : RustRegistry) -> (0 m : UIRModule) -> Type where
  MkLinkedProof : (ds : Declarations) -> (callees : Callees) ->
                  (indexed : ById FnId (CheckedBody ph ds)) ->
                  (ordered : List (CheckedBody ph ds)) ->
                  (0 orderedEq : map UOp.Arena.checkedGraph ordered = m.fns) ->
                  (0 orderedOk : All (checkBodyOk ph ds) ordered) ->
                  (0 declared : declare ph imports m.sums m.closures = Right ds) ->
                  (0 named : calleesFor m.roots m.nextFn (map UOp.Arena.graphSignature m.fns) = Right callees) ->
                  (0 checks : firstResult (checkDefinition ph ds callees) m.fns = Right ()) ->
                  (0 labelsOk : firstDuplicateLabel m.fns = Nothing) ->
                  LinkedProof ph imports m

||| The table used by ownership is the one used for linked admission.
export
linkedSignatures : LinkedProof ph imports m -> Callees
linkedSignatures (MkLinkedProof _ callees _ _ _ _ _ _ _ _) = callees

||| The declaration index built once at linked admission (carries precomputed
||| per-sum `ImmutableResult` facts for downstream consumers such as `Inline.Caf`).
export
linkedDeclarations : LinkedProof ph imports m -> Declarations
linkedDeclarations (MkLinkedProof ds _ _ _ _ _ _ _ _ _) = ds

||| Look up the sealed dense `CheckedBody` for one function in the verified module.
export
linkedBody : (lp : LinkedProof ph imports m) -> FnId -> Maybe (CheckedBody ph (linkedDeclarations lp))
linkedBody (MkLinkedProof _ _ indexed _ _ _ _ _ _ _) fn = atId fn indexed

||| All sealed dense `CheckedBody`s retained in the verified module, in exact `m.fns` order.
export
linkedBodies : (lp : LinkedProof ph imports m) -> List (CheckedBody ph (linkedDeclarations lp))
linkedBodies (MkLinkedProof _ _ _ ordered _ _ _ _ _ _) = ordered

export
0 linkedBodiesGraphs : (lp : LinkedProof ph imports m) ->
                       map UOp.Arena.checkedGraph (linkedBodies lp) = m.fns
linkedBodiesGraphs (MkLinkedProof _ _ _ _ orderedEq _ _ _ _ _) = orderedEq

export
0 linkedDeclaredSums : (lp : LinkedProof ph imports m) -> declaredSums (linkedDeclarations lp) = m.sums
linkedDeclaredSums (MkLinkedProof ds _ _ _ _ _ declared _ _ _) = declaredSumsEq _ _ _ _ ds declared

0 checkCheckedBodyOk : {0 ph : Phase} -> {0 ds : Declarations} -> {0 callees : Callees} ->
                       {0 fg : FnGraph} -> {0 sub : Subset (CheckedBody ph ds) (\cb => checkedGraph cb = fg)} ->
                       checkChecked ph ds callees fg = Right sub ->
                       checkBodyOk ph ds sub.fst
checkCheckedBodyOk {sub = Element cb Refl} eq with (checkBody ph ds (checkedGraph cb))
  _ | Left _ = case eq of {}
  _ | Right (Element cb' eq') with (traverse_ (checkCall callees) (checkedCalls cb'))
    _ | Left _ = case eq of {}
    _ | Right () = eq

0 linkCallsBodyOk : {0 ph : Phase} -> {0 ds : Declarations} -> {0 callees : Callees} ->
                    (f : Function ph ds) ->
                    {0 sub : Subset (CheckedBody ph ds) (\cb => checkedGraph cb = f.body)} ->
                    linkCalls callees f.body f.checked = Right sub ->
                    checkBodyOk ph ds sub.fst
linkCallsBodyOk (Holding fg chk own) eq =
  checkCheckedBodyOk (replace {p = \r => linkCalls callees fg r = Right sub} own eq)

0 checkCallOnlyOk : {0 ph : Phase} -> {0 ds : Declarations} -> {0 callees : Callees} ->
                    (cb : CheckedBody ph ds) ->
                    checkBodyOk ph ds cb ->
                    traverse_ (checkCall callees) (checkedCalls cb) = Right () ->
                    checkDefinition ph ds callees (checkedGraph cb) = Right ()
checkCallOnlyOk cb bodyOk callsOk =
  rewrite bodyOk in rewrite callsOk in Refl

0 consHead : {0 u, v : FnGraph} -> {0 us, vs : List FnGraph} -> (u :: us) = (v :: vs) -> u = v
consHead Refl = Refl

0 consTail : {0 u, v : FnGraph} -> {0 us, vs : List FnGraph} -> (u :: us) = (v :: vs) -> us = vs
consTail Refl = Refl

0 firstResultCons : {0 pred : a -> Either e ()} -> {0 x : a} -> {0 xs : List a} ->
                    pred x = Right () -> firstResult pred xs = Right () ->
                    firstResult pred (x :: xs) = Right ()
firstResultCons hx hxs = rewrite hx in hxs

0 CheckedRows : {0 a : Type} -> {0 ph : Phase} -> {0 ds : Declarations} ->
                (proj : a -> FnGraph) ->
                ((x : a) -> Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = proj x))) ->
                List a -> List (CheckedBody ph ds) -> Type
CheckedRows proj f xs ys =
  (map checkedGraph ys = map proj xs, All (checkBodyOk ph ds) ys,
   firstResult (\x => dropVal (f x)) xs = Right ())

-- Check in source order and stop at the first error. Only the reversed
-- bodies accumulate at runtime. The erased proof extends any checked suffix.
collectChecked : {0 a : Type} -> {0 ph : Phase} -> {0 ds : Declarations} -> {0 proj : a -> FnGraph} ->
                 (f : (x : a) -> Either VerifyError (Subset (CheckedBody ph ds) (\cb => checkedGraph cb = proj x))) ->
                 (0 elemOk : (x : a) -> {0 sub : Subset (CheckedBody ph ds) (\cb => checkedGraph cb = proj x)} ->
                             f x = Right sub -> checkBodyOk ph ds sub.fst) ->
                 (xs : List a) -> Either VerifyError (Subset (List (CheckedBody ph ds)) (CheckedRows proj f xs))
collectChecked f elemOk xs = go xs [] (\_, suffix => suffix)
  where
    go : (rest : List a) -> (rev : List (CheckedBody ph ds)) ->
         (0 finish : (zs : List (CheckedBody ph ds)) ->
                     CheckedRows proj f rest zs -> CheckedRows proj f xs (reverseOnto zs rev)) ->
         Either VerifyError (Subset (List (CheckedBody ph ds)) (CheckedRows proj f xs))
    go [] rev finish = Right (Element (reverseOnto [] rev) (finish [] (Refl, [], Refl)))
    go (x :: rest) rev finish with (f x) proof hx
      _ | Left err = Left err
      _ | Right (Element y eq) =
        go rest (y :: rev) (\zs, ok => finish (y :: zs)
          (cong2 (::) eq (fst ok), elemOk x hx :: fst (snd ok),
           snd (snd ok)))

0 noHead : {0 x : FnGraph} -> {0 xs : List FnGraph} -> [] = (x :: xs) -> Void
noHead Refl impossible

0 emptyPendingSame : BodyEdits ph keep xs ys [] -> ys = xs
emptyPendingSame Unedited = Refl
emptyPendingSame (RetainedBody {f} _ rest) = cong (f ::) (emptyPendingSame rest)

0 mapId : (zs : List FnGraph) -> map (\x => x) zs = zs
mapId [] = Refl
mapId (z :: zs) = cong (z ::) (mapId zs)

sealLinked : {0 ph : Phase} -> {0 imports : RustRegistry} ->
             (m : UIRModule) -> (ds : Declarations) -> (callees : Callees) ->
             (cbs : List (CheckedBody ph ds)) ->
             (0 cbsEq : map UOp.Arena.checkedGraph cbs = m.fns) ->
             (0 cbsOk : All (checkBodyOk ph ds) cbs) ->
             (0 declared : declare ph imports m.sums m.closures = Right ds) ->
             (0 named : calleesFor m.roots m.nextFn (map UOp.Arena.graphSignature m.fns) = Right callees) ->
             (0 checks : firstResult (checkDefinition ph ds callees) m.fns = Right ()) ->
             Either VerifyError (LinkedProof ph imports m)
sealLinked m ds callees cbs cbsEq cbsOk declared named checks with (firstDuplicateLabel m.fns) proof dupEq
  _ | Just dup = Left (ErrInFunction dup.fnName ErrDuplicateFnLabel)
  _ | Nothing  =
        let indexed = byIdFromKeyed (\cb => (checkedGraph cb).fnId) cbs
        in Right (MkLinkedProof ds callees indexed cbs cbsEq cbsOk declared named checks dupEq)

||| Linkage-only row alignment (kept, replaced, dropped, or appended functions).
||| Cannot by itself construct a `Revision` or `BodyLaw`.
public export
data DeltaRow : (0 before, after : List FnGraph) -> Type where
  DeltaNil     : DeltaRow [] []
  DeltaKeep    : {0 f : FnGraph} -> DeltaRow xs ys -> DeltaRow (f :: xs) (f :: ys)
  DeltaReplace : {0 f, g : FnGraph} -> DeltaRow xs ys -> DeltaRow (f :: xs) (g :: ys)
  DeltaDrop    : {0 f : FnGraph} -> DeltaRow xs ys -> DeltaRow (f :: xs) ys
  DeltaAdd     : {0 added : List FnGraph} -> DeltaRow [] added

editsDelta : BodyEdits ph keep xs ys todo -> DeltaRow xs ys
editsDelta Unedited = DeltaNil
editsDelta (RetainedBody _ rest) = DeltaKeep (editsDelta rest)
editsDelta (ReplacedBody _ rest) = DeltaReplace (editsDelta rest)

export
identityDelta : (fs : List FnGraph) -> DeltaRow fs fs
identityDelta [] = DeltaNil
identityDelta (_ :: fs) = DeltaKeep (identityDelta fs)

export
appendDelta : DeltaRow xs ys -> DeltaRow xs (ys ++ extra)
appendDelta DeltaNil = DeltaAdd
appendDelta (DeltaKeep rest) = DeltaKeep (appendDelta rest)
appendDelta (DeltaReplace rest) = DeltaReplace (appendDelta rest)
appendDelta (DeltaDrop rest) = DeltaDrop (appendDelta rest)
appendDelta DeltaAdd = DeltaAdd

export
composeDelta : DeltaRow xs ys -> DeltaRow ys zs -> DeltaRow xs zs
composeDelta DeltaNil DeltaNil = DeltaNil
composeDelta DeltaNil DeltaAdd = DeltaAdd
composeDelta (DeltaDrop a) b = DeltaDrop (composeDelta a b)
composeDelta (DeltaKeep a) (DeltaKeep b) = DeltaKeep (composeDelta a b)
composeDelta (DeltaKeep a) (DeltaReplace b) = DeltaReplace (composeDelta a b)
composeDelta (DeltaKeep a) (DeltaDrop b) = DeltaDrop (composeDelta a b)
composeDelta (DeltaReplace a) (DeltaKeep b) = DeltaReplace (composeDelta a b)
composeDelta (DeltaReplace a) (DeltaReplace b) = DeltaReplace (composeDelta a b)
composeDelta (DeltaReplace a) (DeltaDrop b) = DeltaDrop (composeDelta a b)
composeDelta DeltaAdd _ = DeltaAdd

0 firstResultHead : {0 pred : a -> Either e ()} -> {0 x : a} -> {0 xs : List a} ->
                    firstResult pred (x :: xs) = Right () -> pred x = Right ()
firstResultHead {pred} {x} eq with (pred x)
  _ | Left _ = case eq of {}
  _ | Right () = Refl

0 firstResultTail : {0 pred : a -> Either e ()} -> {0 x : a} -> {0 xs : List a} ->
                    firstResult pred (x :: xs) = Right () -> firstResult pred xs = Right ()
firstResultTail {pred} {x} eq with (pred x)
  _ | Left _ = case eq of {}
  _ | Right () = eq

public export
decEqList : ((x, y : a) -> Dec (x = y)) -> (xs, ys : List a) -> Dec (xs = ys)
decEqList _ [] [] = Yes Refl
decEqList _ [] (_ :: _) = No (\case Refl impossible)
decEqList _ (_ :: _) [] = No (\case Refl impossible)
decEqList dec (x :: xs) (y :: ys) =
  case dec x y of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEqList dec xs ys of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => Yes Refl

decEqList1 : ((x, y : a) -> Dec (x = y)) -> (xs, ys : List1 a) -> Dec (xs = ys)
decEqList1 dec (x ::: xs) (y ::: ys) =
  case dec x y of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEqList dec xs ys of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => Yes Refl

decEqBound : (a, b : Bound space) -> Dec (a = b)
decEqBound a b =
  case decNat a.size b.size of
    No bad => No (\eq => bad (cong (.size) eq))
    Yes eq => Yes (trans (sym (boundAtSize a)) (trans (cong boundAt eq) (boundAtSize b)))

public export
decEqMode : (a, b : OwnershipMode) -> Dec (a = b)
decEqMode = decEq

public export
decEqParam : (a, b : (Ty, OwnershipMode)) -> Dec (a = b)
decEqParam (t1, m1) (t2, m2) =
  case decEqTy t1 t2 of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEqMode m1 m2 of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => Yes Refl

public export
decEqParamList : (xs, ys : List (Ty, OwnershipMode)) -> Dec (xs = ys)
decEqParamList = decEqList decEqParam

public export
decEqFnSig : (a, b : FnSig) -> Dec (a = b)
decEqFnSig (MkFnSig i1 p1 r1) (MkFnSig i2 p2 r2) =
  case decEq i1 i2 of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEqParamList p1 p2 of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => case decEqTy r1 r2 of
        No bad => No (\case Refl => bad Refl)
        Yes Refl => Yes Refl

decEqFnSigs : (xs, ys : List FnSig) -> Dec (xs = ys)
decEqFnSigs = decEqList decEqFnSig

decEqCtorList : (xs, ys : List (List Ty)) -> Dec (xs = ys)
decEqCtorList = decEqList decEqTyList

decEqSumRow : (a, b : (Nat, List (List Ty))) -> Dec (a = b)
decEqSumRow (i1, c1) (i2, c2) =
  case decNat i1 i2 of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEqCtorList c1 c2 of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => Yes Refl

decEqSumRows : (xs, ys : SumRows) -> Dec (xs = ys)
decEqSumRows = decEqList decEqSumRow

decEqClosSig : (a, b : ClosSig) -> Dec (a = b)
decEqClosSig (MkClosSig p1 r1) (MkClosSig p2 r2) =
  case decEqParamList p1 p2 of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEqTy r1 r2 of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => Yes Refl

decEqClosEnv : (xs, ys : ClosEnv) -> Dec (xs = ys)
decEqClosEnv = decEqList decEqClosSig

0 bindRightUnit : {0 a : Type} -> {0 x : Either VerifyError ()} ->
                  {0 k : () -> Either VerifyError a} -> {0 v : a} ->
                  (x >>= k) = Right v -> (x = Right (), k () = Right v)
bindRightUnit {x = Left _} eq = case eq of {}
bindRightUnit {x = Right ()} eq = (Refl, eq)

0 buildSigsSame : (e1, e2 : Bound Functions) -> (sigs : List FnSig) ->
                  {0 c1, c2 : Callees} ->
                  buildSigs e1 sigs = Right c1 ->
                  buildSigs e2 sigs = Right c2 ->
                  c1 = c2
buildSigsSame e1 e2 sigs h1 h2 =
  let 0 t1 = snd (bindRightUnit h1)
      0 t2 = snd (bindRightUnit h2)
  in go {eqAB = Refl} t1 t2
  where
    0 go : {0 a, b : Either VerifyError (ById FnId (Maybe FnSig))} ->
           {0 eqAB : a = b} -> {0 c1, c2 : Callees} ->
           (a >>= (\entries => Right (MkCallees (MkFnFacts Nothing entries)))) = Right c1 ->
           (b >>= (\entries => Right (MkCallees (MkFnFacts Nothing entries)))) = Right c2 ->
           c1 = c2
    go {a = Left _} ha _ = case ha of {}
    go {eqAB = Refl} {a = Right _} ha hb = case trans (sym ha) hb of Refl => Refl

0 calleesForSame : (r1, r2 : List1 FnId) -> (e1, e2 : Bound Functions) -> (sigs : List FnSig) ->
                   {0 c1, c2 : Callees} ->
                   calleesFor r1 e1 sigs = Right c1 ->
                   calleesFor r2 e2 sigs = Right c2 ->
                   c1 = c2
calleesForSame r1 r2 e1 e2 sigs h1 h2 with (buildSigs e1 sigs) proof b1
  _ | Left _ = case h1 of {}
  _ | Right x1 with (buildSigs e2 sigs) proof b2
    _ | Left _ = case h2 of {}
    _ | Right x2 with (checkRoots (\fn => isJust (lookupCallee fn x1)) r1)
      _ | Left _ = case h1 of {}
      _ | Right () with (checkRoots (\fn => isJust (lookupCallee fn x2)) r2)
        _ | Left _ = case h2 of {}
        _ | Right () =
          case (h1, h2) of
            (Refl, Refl) => buildSigsSame e1 e2 sigs b1 b2

||| Check that an opcode is allowed to cross `PhPostArrays -> PhPostMemory`
||| without re-running `checkBody` (`OpMemoDelay` and `OpMemoForce` end at
||| `PhPostArrays`).
public export
isMemoFreeOp : Op -> Bool
isMemoFreeOp OpMemoDelay = False
isMemoFreeOp OpMemoForce = False
isMemoFreeOp _           = True

0 opMemoryMono : (o : Op) -> isMemoFreeOp o = True ->
                 allowedInPhase PhPostArrays o = True -> allowedInPhase PhPostMemory o = True
opMemoryMono OpConst       _ = id
opMemoryMono OpAlu         _ = id
opMemoryMono OpCast        _ = id
opMemoryMono OpWhere       _ = id
opMemoryMono OpJump        _ = id
opMemoryMono OpSwitch      _ = id
opMemoryMono OpReturn      _ = id
opMemoryMono OpCall        _ = id
opMemoryMono OpTailCall    _ = id
opMemoryMono OpGuard       _ = id
opMemoryMono OpCrash       _ = id
opMemoryMono OpCon         _ = id
opMemoryMono OpField       _ = id
opMemoryMono OpTag         _ = id
opMemoryMono OpLambda      _ = \case Refl impossible
opMemoryMono OpApply       _ = \case Refl impossible
opMemoryMono OpMemoDelay   h = absurd h
opMemoryMono OpMemoForce   h = absurd h
opMemoryMono OpArrayBuild  _ = id
opMemoryMono OpArrayIndex  _ = id
opMemoryMono OpArrayView   _ = id
opMemoryMono OpRange       _ = id
opMemoryMono OpReduce      _ = id
opMemoryMono OpSync        _ = id
opMemoryMono OpAlloc       _ = id
opMemoryMono OpLoad        _ = id
opMemoryMono OpStore       _ = id
opMemoryMono OpExchange    _ = id
opMemoryMono OpArrayUpdate _ = id
opMemoryMono OpShuffle     _ = id
opMemoryMono OpDup         _ = \case Refl impossible
opMemoryMono OpDrop        _ = \case Refl impossible
opMemoryMono OpIsUnique    _ = \case Refl impossible
opMemoryMono OpReset       _ = \case Refl impossible
opMemoryMono OpReuse       _ = \case Refl impossible
opMemoryMono OpHole        _ = \case Refl impossible
opMemoryMono OpFrameOp     _ = \case Refl impossible
opMemoryMono OpExtCall     _ = id

0 checkPhaseGateMemoryMono : (nd : UOpNode) -> (g : PhaseGate) ->
                             checkPhaseGate PhPostArrays nd g = Right () ->
                             checkPhaseGate PhPostMemory nd g = Right ()
checkPhaseGateMemoryMono _ (GateHole mask) eq with (mask /= 0)
  _ | False = Refl
  _ | True  = case eq of {}
checkPhaseGateMemoryMono _ GateOpenHole eq = case eq of {}
checkPhaseGateMemoryMono _ (GateMemo False) _ = Refl
checkPhaseGateMemoryMono _ (GateMemo True)  _ = Refl
checkPhaseGateMemoryMono _ (GateAlloc kind) eq with (allocMinPhase kind)
  _ | PhPreDefunc  = Refl
  _ | PhPostDefunc = Refl
  _ | PhPostArrays = Refl
  _ | PhPostMemory = case eq of {}
  _ | PhPostTRMC   = case eq of {}
  _ | PhPostFrames = case eq of {}
checkPhaseGateMemoryMono _ GateNone _ = Refl

0 checkNodePhaseMemoryMono : (nd : UOpNode) -> isMemoFreeOp nd.op = True ->
                             checkNodePhase PhPostArrays nd = Right () ->
                             checkNodePhase PhPostMemory nd = Right ()
checkNodePhaseMemoryMono nd mf eq with (allowedInPhase PhPostArrays nd.op) proof h0
  _ | False = case eq of {}
  _ | True  = rewrite opMemoryMono nd.op mf h0 in checkPhaseGateMemoryMono nd (phaseGate nd.instr) eq

public export
allNodesOk : (UOpNode -> Bool) -> List UOpNode -> Bool
allNodesOk _ [] = True
allNodesOk ok (n :: ns) = ok n && allNodesOk ok ns

0 allTrueNodes : (ns : List UOpNode) -> allNodesOk (const True) ns = True
allTrueNodes [] = Refl
allTrueNodes (_ :: ns) = allTrueNodes ns

||| Explicit recursion (via `allNodesOk`) so `allMemoFreeNodes (n :: ns) = True`
||| splits cleanly under `with (isMemoFreeOp n.op)`.
public export
allMemoFreeNodes : List UOpNode -> Bool
allMemoFreeNodes = allNodesOk (isMemoFreeOp . (.op))

0 checkNodeAtMono : {0 ph0, ph1 : Phase} -> {0 okNode : UOpNode -> Bool} ->
                    (0 phaseMono : (nd : UOpNode) -> okNode nd = True ->
                                   checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()) ->
                    (ix : Declarations) -> (nm : NodeMap) -> (rm : RgnMap) -> (env : InstructionEnv) ->
                    (scopes : Scopes) -> (slots : Positions) -> (nd : UOpNode) ->
                    {0 mcd : Maybe CallDemand} ->
                    okNode nd = True ->
                    checkNodeAt ph0 ix nm rm env scopes slots nd = Right mcd ->
                    checkNodeAt ph1 ix nm rm env scopes slots nd = Right mcd
checkNodeAtMono phaseMono ix nm rm env scopes slots nd ok eq with (checkNodeHeader ix nm rm scopes slots nd)
  _ | Left _ = case eq of {}
  _ | Right (rets, tys) with (checkNodePhase ph0 nd) proof p0
    _ | Left _ = case eq of {}
    _ | Right () = rewrite phaseMono nd ok p0 in eq

0 thenEitherRight : {0 e, a, b : Type} -> {0 x : a} -> {0 y : b} ->
                    (r : Either e a) -> (0 _ : r = Right x) ->
                    (k : a -> Either e b) -> (0 _ : k x = Right y) ->
                    thenEither r k = Right y
thenEitherRight _ Refl _ hk = hk

0 checkBodyNodesMono : {0 ph0, ph1 : Phase} -> {0 okNode : UOpNode -> Bool} ->
                       (0 phaseMono : (nd : UOpNode) -> okNode nd = True ->
                                      checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()) ->
                       (ix : Declarations) -> (nm : NodeMap) -> (rm : RgnMap) -> (env : InstructionEnv) ->
                       (scopes : Scopes) -> (slots : Positions) -> (acc : List CallDemand) -> (ns : List UOpNode) ->
                       {0 cs : List CallDemand} ->
                       allNodesOk okNode ns = True ->
                       checkBodyNodes ph0 ix nm rm env scopes slots acc ns = Right cs ->
                       checkBodyNodes ph1 ix nm rm env scopes slots acc ns = Right cs
checkBodyNodesMono _ _ _ _ _ _ _ _ [] _ eq = eq
checkBodyNodesMono {ph0} {ph1} {okNode} phaseMono ix nm rm env scopes slots acc (n :: ns) ok eq
  with (okNode n) proof hn
  _ | False = case ok of {}
  _ | True  with (checkNodeAt ph0 ix nm rm env scopes slots n) proof h0
    _ | Left _ = case eq of {}
    _ | Right mcd =
      thenEitherRight {e = VerifyError} {a = Maybe CallDemand} {b = List CallDemand}
        (checkNodeAt ph1 ix nm rm env scopes slots n)
        (checkNodeAtMono {ph0} {ph1} {okNode} {mcd} phaseMono ix nm rm env scopes slots n hn h0)
        (\m => checkBodyNodes ph1 ix nm rm env scopes slots (maybe acc (:: acc) m) ns)
        (checkBodyNodesMono {ph0} {ph1} {okNode} phaseMono ix nm rm env scopes slots (maybe acc (:: acc) mcd) ns ok eq)

0 checkBodyMono : {0 ph0, ph1 : Phase} -> {0 okNode : UOpNode -> Bool} ->
                  (0 phaseMono : (nd : UOpNode) -> okNode nd = True ->
                                 checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()) ->
                  (0 preEq : (ph0 == PhPreDefunc) = (ph1 == PhPreDefunc)) ->
                  (ix : Declarations) -> (fg : FnGraph) ->
                  {0 sub : Subset (CheckedBody ph0 ix) (\cb => checkedGraph cb = fg)} ->
                  allNodesOk okNode fg.nodes = True ->
                  checkBody ph0 ix fg = Right sub ->
                  checkBody ph1 ix fg = Right (rephaseSubset {ph1} sub)
checkBodyMono {ph0} {ph1} {okNode} phaseMono preEq ix fg {sub} ok eq with (declaredTy ix fg.retTy)
  _ | Left _ = case eq of {}
  _ | Right () with (indexSchedule ix.families fg)
    _ | Left _ = case eq of {}
    _ | Right (Scheduled nodeMap rgnMap slots scopes yields) with (checkRecipeGraph nodeMap slots fg.nodes)
      _ | Left _ = case eq of {}
      _ | Right () with (checkBodyNodes ph0 ix nodeMap rgnMap (MkInstructionEnv ix (\u => nodeAt u nodeMap) (\r => atId r rgnMap)) scopes slots [] fg.nodes) proof hNodes
        _ | Left _ = case eq of {}
        _ | Right calls =
          thenEitherRight {e = VerifyError} {a = List CallDemand} {b = Subset (CheckedBody ph1 ix) (\cb => checkedGraph cb = fg)}
            (checkBodyNodes ph1 ix nodeMap rgnMap (MkInstructionEnv ix (\u => nodeAt u nodeMap) (\r => atId r rgnMap)) scopes slots [] fg.nodes)
            (checkBodyNodesMono {ph0} {ph1} {okNode} {cs = calls} phaseMono ix nodeMap rgnMap (MkInstructionEnv ix (\u => nodeAt u nodeMap) (\r => atId r rgnMap)) scopes slots [] fg.nodes ok hNodes)
            (\cs => finishBody ph1 (ph1 == PhPreDefunc) ix fg nodeMap rgnMap slots scopes yields cs)
            (replace {p = \isP => finishBody ph1 isP ix fg nodeMap rgnMap slots scopes yields calls = Right (rephaseSubset {ph1} sub)}
               preEq (finishBodyUpgradePre {ph0} {ph1} (ph0 == PhPreDefunc) ix fg nodeMap rgnMap slots scopes yields calls {sub} eq))

0 checkBodyMonoOk : {0 ph0, ph1 : Phase} -> {0 okNode : UOpNode -> Bool} ->
                    (0 phaseMono : (nd : UOpNode) -> okNode nd = True ->
                                   checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()) ->
                    (0 preEq : (ph0 == PhPreDefunc) = (ph1 == PhPreDefunc)) ->
                    {0 ds : Declarations} -> (cb : CheckedBody ph0 ds) ->
                    allNodesOk okNode (checkedGraph cb).nodes = True ->
                    checkBodyOk ph0 ds cb ->
                    checkBodyOk ph1 ds (rephaseBody {ph1} cb)
checkBodyMonoOk {ph0} {ph1} {okNode} phaseMono preEq cb@(MkCheckedBody _ _ _ _ _ _ _ _) ok hOk =
  checkBodyMono {ph0} {ph1} {okNode} phaseMono preEq ds (checkedGraph cb) ok hOk

0 checkDefinitionMono : {0 ph0, ph1 : Phase} -> {0 okNode : UOpNode -> Bool} ->
                        (0 phaseMono : (nd : UOpNode) -> okNode nd = True ->
                                       checkNodePhase ph0 nd = Right () -> checkNodePhase ph1 nd = Right ()) ->
                        (0 preEq : (ph0 == PhPreDefunc) = (ph1 == PhPreDefunc)) ->
                        {0 ds : Declarations} -> {0 callees : Callees} ->
                        (fg : FnGraph) ->
                        allNodesOk okNode fg.nodes = True ->
                        checkDefinition ph0 ds callees fg = Right () ->
                        checkDefinition ph1 ds callees fg = Right ()
checkDefinitionMono {ph0} {ph1} {okNode} phaseMono preEq {ds} {callees} fg ok eq with (checkBody ph0 ds fg) proof b0
  _ | Left _ = case eq of {}
  _ | Right (Element cb eqG) with (traverse_ (checkCall callees) (checkedCalls cb)) proof c0
    _ | Left _ = case eq of {}
    _ | Right () =
      step (checkBody ph1 ds fg)
           (checkBodyMono {ph0} {ph1} {okNode} {sub = Element cb eqG} phaseMono preEq ds fg ok b0)
      where
        0 step : (b1 : Either VerifyError (Subset (CheckedBody ph1 ds) (\cb' => checkedGraph cb' = fg))) ->
                 b1 = Right (rephaseSubset {ph1} (Element cb eqG)) ->
                 dropVal (linkCalls callees fg b1) = Right ()
        step _ Refl =
          rewrite rephaseCalls {ph1} cb in
          rewrite c0 in Refl

0 declareMemoryMono : {0 imports : RustRegistry} -> {0 sums : SumRows} -> {0 closures : ClosEnv} -> {0 ds : Declarations} ->
                      declare PhPostArrays imports sums closures = Right ds ->
                      declare PhPostMemory imports sums closures = Right ds
declareMemoryMono eq = eq

record DeltaTransition (0 ph0, ph1 : Phase) where
  constructor MkDeltaTransition
  0 declareMono : {0 imports : RustRegistry} -> {0 sums : SumRows} -> {0 closures : ClosEnv} -> {0 ds : Declarations} ->
                  declare ph0 imports sums closures = Right ds ->
                  declare ph1 imports sums closures = Right ds
  canCarry      : {0 ds : Declarations} -> CheckedBody ph0 ds -> Bool
  carryBody     : {0 ds : Declarations} -> CheckedBody ph0 ds -> CheckedBody ph1 ds
  0 carryGraph  : {0 ds : Declarations} -> (cb : CheckedBody ph0 ds) -> checkedGraph (carryBody cb) = checkedGraph cb
  0 carryCalls  : {0 ds : Declarations} -> (cb : CheckedBody ph0 ds) -> checkedCalls (carryBody cb) = checkedCalls cb
  0 carryBodyOk : {0 ds : Declarations} -> (cb : CheckedBody ph0 ds) ->
                  canCarry cb = True -> checkBodyOk ph0 ds cb -> checkBodyOk ph1 ds (carryBody cb)
  0 carryDefOk  : {0 ds : Declarations} -> {0 callees : Callees} -> (cb : CheckedBody ph0 ds) ->
                  canCarry cb = True ->
                  checkDefinition ph0 ds callees (checkedGraph cb) = Right () ->
                  checkDefinition ph1 ds callees (checkedGraph cb) = Right ()

upgradeTransition : {0 ph0, ph1 : Phase} -> PhaseUpgrade ph0 ph1 -> DeltaTransition ph0 ph1
upgradeTransition {ph0} {ph1} up = MkDeltaTransition
  (declareUpgrade up)
  (const True)
  (carry up)
  (carriedGraph up)
  (\cb => trans (cong checkedCalls (carryEq up cb)) (rephaseCalls {ph1} cb))
  (\cb, _, ok => rewrite carryEq up cb in
                 checkBodyMonoOk {ph0} {ph1} {okNode = const True} (\nd, _ => checkNodePhaseUpgrade up nd) (isPreUpgrade up) cb
                   (allTrueNodes (checkedGraph cb).nodes) ok)
  (\cb, _, ok => checkDefinitionMono {ph0} {ph1} {okNode = const True} (\nd, _ => checkNodePhaseUpgrade up nd) (isPreUpgrade up)
                   (checkedGraph cb) (allTrueNodes (checkedGraph cb).nodes) ok)

memoryTransition : DeltaTransition PhPostArrays PhPostMemory
memoryTransition = MkDeltaTransition
  declareMemoryMono
  (\cb => allMemoFreeNodes (checkedGraph cb).nodes)
  (rephaseBody {ph1 = PhPostMemory})
  (rephaseGraph {ph1 = PhPostMemory})
  (rephaseCalls {ph1 = PhPostMemory})
  (checkBodyMonoOk {okNode = isMemoFreeOp . (.op)} checkNodePhaseMemoryMono Refl)
  (\cb, mf, ok => checkDefinitionMono {okNode = isMemoFreeOp . (.op)} checkNodePhaseMemoryMono Refl
                    (checkedGraph cb) mf ok)

recheckOne : {ph1 : Phase} -> (ds : Declarations) -> (newCallees : Callees) ->
             (g : FnGraph) -> {0 ys : List FnGraph} ->
             (verifyTail : Lazy (Either VerifyError (Subset (List (CheckedBody ph1 ds))
               (\out => (map UOp.Arena.checkedGraph out = ys,
                         All (checkBodyOk ph1 ds) out,
                         firstResult (checkDefinition ph1 ds newCallees) ys = Right ()))))) ->
             Either VerifyError (Subset (List (CheckedBody ph1 ds))
               (\out => (map UOp.Arena.checkedGraph out = g :: ys,
                         All (checkBodyOk ph1 ds) out,
                         firstResult (checkDefinition ph1 ds newCallees) (g :: ys) = Right ())))
recheckOne ds newCallees g verifyTail with (checkChecked ph1 ds newCallees g) proof hChk
  _ | Left err = Left err
  _ | Right (Element cb gEq) =
        case verifyTail of
          Left err => Left err
          Right (Element out outPrf) =>
            let 0 headOk : checkBodyOk ph1 ds cb
                headOk = checkCheckedBodyOk hChk
            in Right (Element (cb :: out) (cong2 (::) gEq (fst outPrf), headOk :: fst (snd outPrf), snd (snd outPrf)))

verifyDeltaWith : {0 ph0 : Phase} -> {ph1 : Phase} -> (tr : DeltaTransition ph0 ph1) ->
                  (ds : Declarations) -> (0 oldCallees : Callees) -> (newCallees : Callees) ->
                  (sameCallees : Maybe (EqWitness (newCallees = oldCallees))) ->
                  {0 xs : List FnGraph} -> (ys : List FnGraph) ->
                  DeltaRow xs ys ->
                  (old : List (CheckedBody ph0 ds)) ->
                  (0 oldEq : map UOp.Arena.checkedGraph old = xs) ->
                  (0 oldOk : All (checkBodyOk ph0 ds) old) ->
                  (0 oldChecks : firstResult (checkDefinition ph0 ds oldCallees) xs = Right ()) ->
                  Either VerifyError (Subset (List (CheckedBody ph1 ds))
                    (\out => (map UOp.Arena.checkedGraph out = ys,
                              All (checkBodyOk ph1 ds) out,
                              firstResult (checkDefinition ph1 ds newCallees) ys = Right ())))
verifyDeltaWith _ _ _ _ _ [] DeltaNil _ _ _ _ = Right (Element [] (Refl, [], Refl))
verifyDeltaWith tr ds oldCallees newCallees sameC ys (DeltaDrop rest) (_ :: old) oldEq (_ :: oldOk) oldChecks =
  verifyDeltaWith tr ds oldCallees newCallees sameC ys rest old (consTail oldEq) oldOk (firstResultTail oldChecks)
verifyDeltaWith tr ds oldCallees newCallees sameC (f :: ys) (DeltaKeep rest) (cb :: old) oldEq (ok :: oldOk) oldChecks
  with (tr.canCarry cb) proof carryOk
  _ | False = recheckOne ds newCallees f (verifyDeltaWith tr ds oldCallees newCallees sameC ys rest old (consTail oldEq) oldOk (firstResultTail oldChecks))
  _ | True  = keepCarried sameC
  where
    finishKept :
      (0 headDef : checkDefinition ph1 ds newCallees f = Right ()) ->
      Either VerifyError (Subset (List (CheckedBody ph1 ds))
        (\out => (map UOp.Arena.checkedGraph out = f :: ys,
                  All (checkBodyOk ph1 ds) out,
                  firstResult (checkDefinition ph1 ds newCallees) (f :: ys) = Right ())))
    finishKept headDef =
      let 0 cb'Ok : checkBodyOk ph1 ds (tr.carryBody cb)
          cb'Ok = tr.carryBodyOk cb carryOk ok
      in case verifyDeltaWith tr ds oldCallees newCallees sameC ys rest old (consTail oldEq) oldOk (firstResultTail oldChecks) of
           Left err => Left err
           Right (Element out outPrf) =>
             let 0 headEq : (checkedGraph (tr.carryBody cb) = f)
                 headEq = trans (tr.carryGraph cb) (consHead oldEq)
             in Right (Element (tr.carryBody cb :: out)
                  (cong2 (::) headEq (fst outPrf),
                   cb'Ok :: fst (snd outPrf),
                   firstResultCons {pred = checkDefinition ph1 ds newCallees} {xs = ys} headDef (snd (snd outPrf))))

    keepCheckCalls :
      Either VerifyError (Subset (List (CheckedBody ph1 ds))
        (\out => (map UOp.Arena.checkedGraph out = f :: ys,
                  All (checkBodyOk ph1 ds) out,
                  firstResult (checkDefinition ph1 ds newCallees) (f :: ys) = Right ())))
    keepCheckCalls with (traverse_ (checkCall newCallees) (checkedCalls cb)) proof callsOk
      _ | Left err = Left (ErrInFunction (checkedGraph cb).fnName err)
      _ | Right () =
            let 0 cb'Ok : checkBodyOk ph1 ds (tr.carryBody cb)
                cb'Ok = tr.carryBodyOk cb carryOk ok
                0 headEq : (checkedGraph (tr.carryBody cb) = f)
                headEq = trans (tr.carryGraph cb) (consHead oldEq)
                0 headDef : (checkDefinition ph1 ds newCallees f = Right ())
                headDef = replace {p = \g => checkDefinition ph1 ds newCallees g = Right ()} headEq
                            (checkCallOnlyOk (tr.carryBody cb) cb'Ok (rewrite tr.carryCalls cb in callsOk))
            in finishKept headDef

    keepCarried :
      Maybe (EqWitness (newCallees = oldCallees)) ->
      Either VerifyError (Subset (List (CheckedBody ph1 ds))
        (\out => (map UOp.Arena.checkedGraph out = f :: ys,
                  All (checkBodyOk ph1 ds) out,
                  firstResult (checkDefinition ph1 ds newCallees) (f :: ys) = Right ())))
    keepCarried (Just (MkEqWitness cEq)) =
      let 0 headOld : (checkDefinition ph0 ds oldCallees (checkedGraph cb) = Right ())
          headOld = replace {p = \g => checkDefinition ph0 ds oldCallees g = Right ()}
                      (sym (consHead oldEq)) (firstResultHead {pred = checkDefinition ph0 ds oldCallees} oldChecks)
          0 headDef : (checkDefinition ph1 ds newCallees f = Right ())
          headDef = rewrite cEq in
                    replace {p = \g => checkDefinition ph1 ds oldCallees g = Right ()}
                      (consHead oldEq) (tr.carryDefOk cb carryOk headOld)
      in finishKept headDef
    keepCarried Nothing = keepCheckCalls
verifyDeltaWith tr ds oldCallees newCallees sameC (g :: ys) (DeltaReplace rest) (_ :: old) oldEq (_ :: oldOk) oldChecks =
  recheckOne ds newCallees g (verifyDeltaWith tr ds oldCallees newCallees sameC ys rest old (consTail oldEq) oldOk (firstResultTail oldChecks))
verifyDeltaWith _ ds _ newCallees _ added DeltaAdd _ _ _ _
  with (collectChecked {proj = \x => x} (checkChecked ph1 ds newCallees) (\_, h => checkCheckedBodyOk h) added)
  _ | Left err = Left err
  _ | Right (Element cbs ok) = Right (Element cbs (trans (fst ok) (mapId added), snd ok))
verifyDeltaWith _ _ _ _ _ _ (DeltaKeep _) [] oldEq _ _ = void (noHead oldEq)
verifyDeltaWith _ _ _ _ _ _ (DeltaReplace _) [] oldEq _ _ = void (noHead oldEq)
verifyDeltaWith _ _ _ _ _ _ (DeltaDrop _) [] oldEq _ _ = void (noHead oldEq)

resolveCallees :
  (oldRoots, afterRoots : List1 FnId) ->
  (oldNext, afterNext : Bound Functions) ->
  (oldSigs, afterSigs : List FnSig) ->
  (oldCallees : Callees) ->
  (0 oldNamed : calleesFor oldRoots oldNext oldSigs = Right oldCallees) ->
  Either VerifyError (newCallees : Callees **
    (EqWitness (calleesFor afterRoots afterNext afterSigs = Right newCallees),
     Maybe (EqWitness (newCallees = oldCallees))))
resolveCallees oldRoots afterRoots oldNext afterNext oldSigs afterSigs oldCallees oldNamed =
  case decEqFnSigs afterSigs oldSigs of
    Yes sigsEq =>
      case decEqBound afterNext oldNext of
        Yes nextEq => case decEqList1 decEq afterRoots oldRoots of
          Yes rootsEq =>
            Right (oldCallees **
              (MkEqWitness (rewrite rootsEq in rewrite nextEq in rewrite sigsEq in oldNamed),
               Just (MkEqWitness Refl)))
          No _ => rebuild (Just (MkEqWitness sigsEq))
        No _ => rebuild (Just (MkEqWitness sigsEq))
    No _ => rebuild Nothing
  where
    finishRebuild : Maybe (EqWitness (afterSigs = oldSigs)) ->
                    (res : Either VerifyError Callees) ->
                    (0 named : calleesFor afterRoots afterNext afterSigs = res) ->
                    Either VerifyError (newCallees : Callees **
                      (EqWitness (calleesFor afterRoots afterNext afterSigs = Right newCallees),
                       Maybe (EqWitness (newCallees = oldCallees))))
    finishRebuild _ (Left err) _ = Left err
    finishRebuild mSigs (Right newCallees) named =
      let sameC : Maybe (EqWitness (newCallees = oldCallees))
          sameC = case mSigs of
            Nothing => Nothing
            Just (MkEqWitness sigsEq) =>
              Just (MkEqWitness (calleesForSame afterRoots oldRoots afterNext oldNext oldSigs
                (replace {p = \ss => calleesFor afterRoots afterNext ss = Right newCallees} sigsEq named)
                oldNamed))
      in Right (newCallees ** (MkEqWitness named, sameC))

    rebuild : Maybe (EqWitness (afterSigs = oldSigs)) ->
              Either VerifyError (newCallees : Callees **
                (EqWitness (calleesFor afterRoots afterNext afterSigs = Right newCallees),
                 Maybe (EqWitness (newCallees = oldCallees))))
    rebuild mSigs = finishRebuild mSigs (calleesFor afterRoots afterNext afterSigs) Refl

checkModuleDeltaWith :
  {0 ph0 : Phase} -> {ph1 : Phase} -> (tr : DeltaTransition ph0 ph1) ->
  (0 imports : RustRegistry) -> (m : UIRModule) ->
  LinkedProof ph0 imports m ->
  (afterRoots : List1 FnId) -> (afterNext : Bound Functions) ->
  (afterFns : List FnGraph) -> (delta : DeltaRow m.fns afterFns) ->
  Either VerifyError (LinkedProof ph1 imports (MkUIRModule afterRoots afterNext m.sums m.closures afterFns))
checkModuleDeltaWith tr imports (MkUIRModule oldRoots oldNext oldSums oldClosures oldFns)
  (MkLinkedProof ds oldCallees _ oldOrdered oldEq oldOk declared oldNamed oldChecks _)
  afterRoots afterNext afterFns delta =
  go (map graphSignature afterFns) Refl
  where
    go : (afterSigs : List FnSig) -> (0 sigsDef : afterSigs = map UOp.Arena.graphSignature afterFns) ->
         Either VerifyError (LinkedProof ph1 imports (MkUIRModule afterRoots afterNext oldSums oldClosures afterFns))
    go afterSigs sigsDef =
      case resolveCallees oldRoots afterRoots oldNext afterNext (map graphSignature oldFns) afterSigs oldCallees oldNamed of
        Left err => Left err
        Right (newCallees ** (MkEqWitness named, sameC)) =>
          case verifyDeltaWith tr ds oldCallees newCallees sameC afterFns delta oldOrdered oldEq oldOk oldChecks of
            Left err => Left err
            Right (Element cbs cbsPrf) =>
              sealLinked (MkUIRModule afterRoots afterNext oldSums oldClosures afterFns) ds newCallees cbs
                (fst cbsPrf) (fst (snd cbsPrf)) (tr.declareMono declared)
                (replace {p = \ss => calleesFor afterRoots afterNext ss = Right newCallees} sigsDef named)
                (snd (snd cbsPrf))

||| Incremental module linkage verifier over a `DeltaRow` (kept, replaced,
||| dropped, or added functions). Reuses `oldCallees` directly when roots,
||| function bound, and signatures match; skips BOTH `checkBody` and
||| `checkCall` on `DeltaKeep` rows whenever signatures are unchanged, and
||| always re-checks `checkCall` on `DeltaKeep` rows when signatures change.
export
checkModuleDelta : {0 ph0 : Phase} -> {ph1 : Phase} -> (up : PhaseUpgrade ph0 ph1) ->
                   (0 imports : RustRegistry) -> (m : UIRModule) ->
                   LinkedProof ph0 imports m ->
                   (afterRoots : List1 FnId) -> (afterNext : Bound Functions) ->
                   (afterFns : List FnGraph) -> (delta : DeltaRow m.fns afterFns) ->
                   Either VerifyError (LinkedProof ph1 imports (MkUIRModule afterRoots afterNext m.sums m.closures afterFns))
checkModuleDelta up = checkModuleDeltaWith (upgradeTransition up)

export
checkSameSpaceDelta : {0 ph0 : Phase} -> {ph1 : Phase} -> (up : PhaseUpgrade ph0 ph1) ->
                      (0 imports : RustRegistry) -> (m : UIRModule) ->
                      LinkedProof ph0 imports m ->
                      (afterFns : List FnGraph) -> (delta : DeltaRow m.fns afterFns) ->
                      Either VerifyError (LinkedProof ph1 imports (MkUIRModule m.roots m.nextFn m.sums m.closures afterFns))
checkSameSpaceDelta up imports m lp afterFns delta =
  checkModuleDelta up imports m lp m.roots m.nextFn afterFns delta

||| Incremental `PhPostArrays -> PhPostMemory` module linkage verifier over a
||| `DeltaRow`. Shares `verifyDeltaWith` / `checkModuleDeltaWith` with
||| `checkModuleDelta`. Untouched functions (`DeltaKeep`) that are memo-free
||| (`allMemoFreeNodes = True`) reuse their `CheckedBody` without re-running
||| `checkBody` (and skip `checkCall` too when signatures match); any
||| function with residual `OpMemoDelay`/`OpMemoForce` falls through to
||| `checkChecked PhPostMemory` and is rejected with `ErrPhaseViolation`.
export
checkMemoryDelta :
  (0 imports : RustRegistry) -> (m : UIRModule) ->
  LinkedProof PhPostArrays imports m ->
  (afterFns : List FnGraph) -> (delta : DeltaRow m.fns afterFns) ->
  Either VerifyError (LinkedProof PhPostMemory imports (MkUIRModule m.roots m.nextFn m.sums m.closures afterFns))
checkMemoryDelta imports m lp afterFns delta =
  checkModuleDeltaWith memoryTransition imports m lp m.roots m.nextFn afterFns delta

||| Transport one same-phase revision through `verifyDeltaWith` without
||| rebuilding declarations, signatures, or unchanged `CheckedBody`s.
||| Short-circuits in O(1) when `pending = []`.
export
checkRevision : (ph : Phase) -> (0 imports : RustRegistry) -> (m : UIRModule) ->
                LinkedProof ph imports m -> (r : BodyRevision ph keep m.fns) ->
                Either VerifyError (LinkedProof ph imports (revisedModule m r))
checkRevision ph imports (MkUIRModule entry next _ _ oldFns)
  (MkLinkedProof ds callees oldIndexed oldOrdered oldEq oldOk declared named checks oldLabelsOk)
  (Revised bodies [] edits) =
    let 0 same : (bodies = oldFns)
        same = emptyPendingSame edits
    in Right (MkLinkedProof ds callees oldIndexed oldOrdered (trans oldEq (sym same)) oldOk declared
         (trans (sameCallees entry next edits) named)
         (replace {p = \xs => firstResult (checkDefinition ph ds callees) xs = Right ()} (sym same) checks)
         (replace {p = \xs => firstDuplicateLabel xs = Nothing} (sym same) oldLabelsOk))
checkRevision ph imports (MkUIRModule entry next sums closures oldFns)
  (MkLinkedProof ds callees _ oldOrdered oldEq oldOk declared named checks _)
  (Revised bodies _ edits) =
    case verifyDeltaWith (upgradeTransition (UpgradeRefl ph)) ds callees callees (Just (MkEqWitness Refl))
           bodies (editsDelta edits) oldOrdered oldEq oldOk checks of
      Left err => Left err
      Right (Element cbs cbsPrf) =>
        sealLinked (MkUIRModule entry next sums closures bodies) ds callees cbs
          (fst cbsPrf) (fst (snd cbsPrf)) declared
          (trans (sameCallees entry next edits) named)
          (snd (snd cbsPrf))

||| Equal root lists, function bounds, and function signatures yield the
||| identical `Callees` table across any two `LinkedProof`s.
export
0 linkedSignaturesEq : {0 ph1, ph2 : Phase} -> {0 imports1, imports2 : RustRegistry} ->
                       {0 m1, m2 : UIRModule} ->
                       (0 rEq : m2.roots = m1.roots) ->
                       (0 nEq : m2.nextFn = m1.nextFn) ->
                       (0 sEq : map UOp.Arena.graphSignature m2.fns = map UOp.Arena.graphSignature m1.fns) ->
                       (0 lp1 : LinkedProof ph1 imports1 m1) ->
                       (0 lp2 : LinkedProof ph2 imports2 m2) ->
                       linkedSignatures lp2 = linkedSignatures lp1
linkedSignaturesEq {m1 = MkUIRModule r1 n1 _ _ fs1} {m2 = MkUIRModule r2 n2 _ _ fs2}
  _ _ sEq (MkLinkedProof _ c1 _ _ _ _ _ named1 _ _) (MkLinkedProof _ c2 _ _ _ _ _ named2 _ _) =
  calleesForSame r2 r1 n2 n1 (map graphSignature fs1)
    (replace {p = \ss => calleesFor r2 n2 ss = Right c2} sEq named2)
    named1

||| A module whose functions keep their checks from one round to the next.
public export
record Program (0 ph : Phase) (0 imports : RustRegistry) where
  constructor MkProgram
  roots : List1 FnId
  nextFn : Bound Functions
  sums : SumRows
  closures : ClosEnv
  declared : Declarations
  0 holds : declare ph imports sums closures = Right declared
  bodies : List (Function ph declared)

export
programModule : Program ph imports -> UIRModule
programModule p = MkUIRModule p.roots p.nextFn p.sums p.closures (map (.graph) p.bodies)

export
0 programRoots : (p : Program ph imports) -> (programModule p).roots = p.roots
programRoots _ = Refl

||| The same declarations around other functions. Those kept keep their checks.
public export
withBodies : (p : Program ph imports) -> Bound Functions -> List (Function ph p.declared) -> Program ph imports
withBodies p next fs = MkProgram p.roots next p.sums p.closures p.declared p.holds fs

export
openProgram : (ph : Phase) -> (imports : RustRegistry) -> UIRModule -> Either VerifyError (Program ph imports)
openProgram ph imports m with (declare ph imports m.sums m.closures) proof holds
  _ | Left err = Left err
  _ | Right ds = Right (MkProgram m.roots m.nextFn m.sums m.closures ds holds (map fresh m.fns))

export
0 openedGraph : (ph : Phase) -> (imports : RustRegistry) -> (m : UIRModule) ->
                {0 p : Program ph imports} -> openProgram ph imports m = Right p -> programModule p = m
openedGraph ph imports (MkUIRModule e n ss cs fs) eq with (declare ph imports ss cs) proof declared
  openedGraph ph imports (MkUIRModule e n ss cs fs) Refl | Left _ impossible
  openedGraph ph imports (MkUIRModule e n ss cs fs) Refl | Right ds =
    cong (MkUIRModule e n ss cs) (graphsOf ph ds fs)

linkBodies : (m : UIRModule) -> (ds : Declarations) -> (0 declared : declare ph imports m.sums m.closures = Right ds) ->
             (fs : List (Function ph ds)) -> (0 same : map (.graph) fs = m.fns) -> Either VerifyError (LinkedProof ph imports m)
linkBodies m ds declared fs same with (calleesFor m.roots m.nextFn (map graphSignature m.fns)) proof named
  _ | Left err = Left err
  _ | Right callees with (collectChecked {proj = (.graph)} (\f => linkCalls callees f.body f.checked) linkCallsBodyOk fs)
    _ | Left err = Left err
    _ | Right (Element cbs ok) =
        sealLinked m ds callees cbs (trans (fst ok) same) (fst (snd ok)) declared named
          (rewrite sym same in trans (sym (sameResults (.graph) (\(Holding fg _ own) => cong (\r => dropVal (linkCalls callees fg r)) own) fs))
            (snd (snd ok)))

||| Every call is compared with the functions of this module. A body is
||| checked only if no earlier module has asked it.
export
linkProgram : (p : Program ph imports) -> Either VerifyError (LinkedProof ph imports (programModule p))
linkProgram p = linkBodies (programModule p) p.declared p.holds p.bodies Refl

export
checkLinked : (ph : Phase) -> (imports : RustRegistry) -> (m : UIRModule) ->
              Either VerifyError (LinkedProof ph imports m)
checkLinked ph imports m with (declare ph imports m.sums m.closures) proof declared
  _ | Left err = Left err
  _ | Right ds with (calleesFor m.roots m.nextFn (map graphSignature m.fns)) proof named
    _ | Left err = Left err
    _ | Right callees with (collectChecked {proj = \x => x} (checkChecked ph ds callees) (\_, h => checkCheckedBodyOk h) m.fns)
      _ | Left err = Left err
      _ | Right (Element cbs ok) =
          sealLinked m ds callees cbs (trans (fst ok) (mapId m.fns)) (fst (snd ok)) declared named (snd (snd ok))

||| Verify a transition that may update `sums` or `closures`: reuses
||| `checkModuleDelta` (skipping untouched bodies and calls) whenever
||| `sums` and `closures` are unchanged, and re-checks against the new
||| `Declarations` otherwise.
export
checkDeclarationsExtension :
  {0 ph0 : Phase} -> {ph1 : Phase} -> (up : PhaseUpgrade ph0 ph1) ->
  (imports : RustRegistry) -> (m : UIRModule) ->
  LinkedProof ph0 imports m ->
  (afterRoots : List1 FnId) -> (afterNext : Bound Functions) ->
  (afterSums : SumRows) -> (afterClosures : ClosEnv) ->
  (afterFns : List FnGraph) -> (delta : DeltaRow m.fns afterFns) ->
  Either VerifyError (LinkedProof ph1 imports (MkUIRModule afterRoots afterNext afterSums afterClosures afterFns))
checkDeclarationsExtension up imports (MkUIRModule oldRoots oldNext oldSums oldClosures oldFns) lp
  afterRoots afterNext afterSums afterClosures afterFns delta =
  case decEqSumRows afterSums oldSums of
    No _ => checkLinked ph1 imports (MkUIRModule afterRoots afterNext afterSums afterClosures afterFns)
    Yes Refl => case decEqClosEnv afterClosures oldClosures of
      No _ => checkLinked ph1 imports (MkUIRModule afterRoots afterNext afterSums afterClosures afterFns)
      Yes Refl =>
        checkModuleDelta up imports (MkUIRModule oldRoots oldNext afterSums afterClosures oldFns) lp
          afterRoots afterNext afterFns delta

checkDeclaredSignatures : Declarations -> List FnSig -> Either VerifyError ()
checkDeclaredSignatures ds = traverse_ (\sig => traverse_ (declaredTy ds) (sig.retTy :: map Builtin.fst sig.params))

||| Without the provider registry, only direct import callers need to wait
||| for body checking. Their signatures and phase are already decidable.
export
inspectPreDefunc : (m : UIRModule) -> Either VerifyError (Maybe (LinkedProof PhPreDefunc UOp.ExtSym.noImports m))
inspectPreDefunc m =
  if any needsImports m.fns then do
    case firstDuplicateLabel m.fns of
      Just dup => Left (ErrInFunction dup.fnName ErrDuplicateFnLabel)
      Nothing  => Right ()
    ds <- declare PhPreDefunc noImports m.sums m.closures
    let sigs = map graphSignature m.fns
    callees <- calleesFor m.roots m.nextFn sigs
    checkDeclaredSignatures ds sigs
    traverse_ (inspect ds callees) m.fns
    Right Nothing
  else Just <$> checkLinked PhPreDefunc noImports m
  where
    needsImports : FnGraph -> Bool
    needsImports f = any (\n => case n.instr of InstExtCall (RustCall _) => True; _ => False) f.nodes

    inspect : Declarations -> Callees -> FnGraph -> Either VerifyError ()
    inspect ds callees f =
      if needsImports f
        then mapFst (ErrInFunction f.fnName) (traverse_ (checkNodePhase PhPreDefunc) f.nodes)
        else checkDefinition PhPreDefunc ds callees f

||| One function against declarations and signatures given by hand.
export
verifyFn : (ph : Phase) -> (tenv : TypeEnv) -> (closures : ClosEnv) -> (sigs : List FnSig) ->
           FnGraph -> Either VerifyError ()
verifyFn ph tenv closures sigs fg = do
  ds <- declare ph noImports (map (\sm => (sm.sumId, sm.ctors)) tenv.sums) closures
  callees <- buildSigs (spanning (.fnId) emptyBound sigs) sigs
  checkDeclaredSignatures ds sigs
  unless (maybe True (== graphSignature fg) (lookupCallee fg.fnId callees)) (Left (ErrDuplicateFunction fg.fnId))
  checkDefinition ph ds callees fg

-- Post-Memory Perceus Linear Ownership & Capability Checker

public export
data CreditFailure
  = CFUnknownCallee FnId
  | CFUnpackSlotMismatch
  | CFUnpackFieldCount
  | CFReleaseCarriesFields
  | CFResetMissingCell
  | CFReuseTagMismatch
  | CFReuseMaskUnchanged
  | CFUnloweredOp Op
  | CFInvalidExchange
  | CFInvalidStmt Op
  | CFInvalidTerminator
  | CFMissingInstruction
  | CFMissingSuspension
  | CFCallResultNotCapture
  | CFPathDependentCapture UOpId
  | CFMissingDestinationInstr
  | CFInvalidDestinationUse
  | CFMissingDestinationEntry
  | CFInvalidDestinationEntry
  | CFUnpairedDestinationLoad
  | CFDestinationEscapesScope
  | CFIncompleteDestinationTransfer
  | CFDestinationsNeedLinkedCheck
  | CFMissingSuspensionSource
  | CFFrameSlotCountChanged
  | CFBrokenFrameDestination
  | CFInvalidFrameRoute
  | CFUnmatchedFrameOp

public export
Eq CreditFailure where
  CFUnknownCallee a == CFUnknownCallee b = a == b
  CFUnpackSlotMismatch == CFUnpackSlotMismatch = True
  CFUnpackFieldCount == CFUnpackFieldCount = True
  CFReleaseCarriesFields == CFReleaseCarriesFields = True
  CFResetMissingCell == CFResetMissingCell = True
  CFReuseTagMismatch == CFReuseTagMismatch = True
  CFReuseMaskUnchanged == CFReuseMaskUnchanged = True
  CFUnloweredOp a == CFUnloweredOp b = a == b
  CFInvalidExchange == CFInvalidExchange = True
  CFInvalidStmt a == CFInvalidStmt b = a == b
  CFInvalidTerminator == CFInvalidTerminator = True
  CFMissingInstruction == CFMissingInstruction = True
  CFMissingSuspension == CFMissingSuspension = True
  CFCallResultNotCapture == CFCallResultNotCapture = True
  CFPathDependentCapture a == CFPathDependentCapture b = a == b
  CFMissingDestinationInstr == CFMissingDestinationInstr = True
  CFInvalidDestinationUse == CFInvalidDestinationUse = True
  CFMissingDestinationEntry == CFMissingDestinationEntry = True
  CFInvalidDestinationEntry == CFInvalidDestinationEntry = True
  CFUnpairedDestinationLoad == CFUnpairedDestinationLoad = True
  CFDestinationEscapesScope == CFDestinationEscapesScope = True
  CFIncompleteDestinationTransfer == CFIncompleteDestinationTransfer = True
  CFDestinationsNeedLinkedCheck == CFDestinationsNeedLinkedCheck = True
  CFMissingSuspensionSource == CFMissingSuspensionSource = True
  CFFrameSlotCountChanged == CFFrameSlotCountChanged = True
  CFBrokenFrameDestination == CFBrokenFrameDestination = True
  CFInvalidFrameRoute == CFInvalidFrameRoute = True
  CFUnmatchedFrameOp == CFUnmatchedFrameOp = True
  _ == _ = False

public export
Show CreditFailure where
  show (CFUnknownCallee fn) = "unknown callee f" ++ show fn
  show CFUnpackSlotMismatch = "unpack projection does not match the cell slot"
  show CFUnpackFieldCount = "unpack must transfer every tracked field once"
  show CFReleaseCarriesFields = "release carries fields"
  show CFResetMissingCell = "reset without a cell"
  show CFReuseTagMismatch = "reuse tag differs from reset"
  show CFReuseMaskUnchanged = "reuse mask lacks unchanged fields"
  show (CFUnloweredOp o) = "unlowered " ++ opName o
  show CFInvalidExchange = "invalid exchange"
  show (CFInvalidStmt o) = "invalid statement " ++ opName o
  show CFInvalidTerminator = "invalid terminator"
  show CFMissingInstruction = "missing instruction"
  show CFMissingSuspension = "missing suspension"
  show CFCallResultNotCapture = "call result is not a capture"
  show (CFPathDependentCapture u) = "path-dependent capture v" ++ show u
  show CFMissingDestinationInstr = "missing destination instruction"
  show CFInvalidDestinationUse = "invalid TRMC constructor or destination use"
  show CFMissingDestinationEntry = "missing destination entry"
  show CFInvalidDestinationEntry = "invalid TRMC entry or public worker"
  show CFUnpairedDestinationLoad = "unpaired destination load"
  show CFDestinationEscapesScope = "destination escapes its scope"
  show CFIncompleteDestinationTransfer = "incomplete TRMC destination transfer"
  show CFDestinationsNeedLinkedCheck = "destinations need a linked ownership check"
  show CFMissingSuspensionSource = "missing suspension source"
  show CFFrameSlotCountChanged = "frame slot changed reference count"
  show CFBrokenFrameDestination = "broken frame destination"
  show CFInvalidFrameRoute = "invalid frame save or restore"
  show CFUnmatchedFrameOp = "unmatched frame operation"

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
  | ErrShallowResetNotUnique UOpId UOpId | ErrShallowResetUnknownTag UOpId UOpId
  | ErrDropTokenNotNonNull UOpId UOpId | ErrUnshareOnKnownUnique UOpId UOpId | ErrUnshareNotShared UOpId UOpId
  | ErrReuseKnownNonNullBadTok UOpId UOpId
  | ErrUnverifiedCredit UOpId CreditFailure
  | ErrUnverifiedEntry RegionId CreditFailure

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
  ErrShallowResetNotUnique x y == ErrShallowResetNotUnique a b = x == a && y == b
  ErrShallowResetUnknownTag x y == ErrShallowResetUnknownTag a b = x == a && y == b
  ErrDropTokenNotNonNull x y == ErrDropTokenNotNonNull a b = x == a && y == b
  ErrUnshareOnKnownUnique x y == ErrUnshareOnKnownUnique a b = x == a && y == b
  ErrUnshareNotShared x y == ErrUnshareNotShared a b = x == a && y == b
  ErrReuseKnownNonNullBadTok x y == ErrReuseKnownNonNullBadTok a b = x == a && y == b
  ErrUnverifiedCredit x y == ErrUnverifiedCredit a b = x == a && y == b
  ErrUnverifiedEntry x y == ErrUnverifiedEntry a b = x == a && y == b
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

  show (ErrShallowResetNotUnique u c) = "shallow reset v" ++ show u ++ " non-unique v" ++ show c
  show (ErrShallowResetUnknownTag u c) = "shallow reset v" ++ show u ++ " unknown tag v" ++ show c
  show (ErrDropTokenNotNonNull u t) = "drop.token v" ++ show u ++ " non-proven v" ++ show t
  show (ErrUnshareOnKnownUnique u c) = "drop.unshare v" ++ show u ++ " on unique v" ++ show c
  show (ErrUnshareNotShared u c) = "drop.unshare v" ++ show u ++ " lacks sharing evidence for v" ++ show c
  show (ErrReuseKnownNonNullBadTok u t) = "reuse[nonnull] v" ++ show u ++ " non-proven v" ++ show t
  show (ErrUnverifiedCredit u why) = "unverified credit at v" ++ show u ++ " " ++ show why
  show (ErrUnverifiedEntry r why) = "unverified credit at r" ++ show r ++ " " ++ show why

||| Linkage certifies the exact signatures and graph list. Entry selection
||| is specific to an executable or library and belongs to lowering.
public export
record VerifiedModule (0 ph : Phase) (0 imports : RustRegistry) where
  constructor MkVerifiedModule
  mod : UIRModule
  0 linked : LinkedProof ph imports mod

export
verifyModule : (ph : Phase) -> (imports : RustRegistry) -> UIRModule -> Either VerifyError (VerifiedModule ph imports)
verifyModule ph imports m = do
  ok <- checkLinked ph imports m
  Right (MkVerifiedModule m ok)

public export
data ImageKind = ProgramImage | LibraryImage (List Bits8)

public export
data AdmitError
  = ErrAdmitVerify VerifyError
  | ErrUnterminatedBlock String
  | ErrInvalidPhi String String
  | ErrHelperArity String
  | ErrDuplicateLabel String
  | ErrProgramEntryNeedsNoArgs String
  | ErrInvalidContract String
  | ErrKernelOrigin String

public export
Eq AdmitError where
  ErrUnterminatedBlock a == ErrUnterminatedBlock b = a == b
  ErrInvalidPhi b r == ErrInvalidPhi c s = b == c && r == s
  ErrHelperArity a == ErrHelperArity b = a == b
  ErrAdmitVerify a             == ErrAdmitVerify b             = a == b
  ErrDuplicateLabel a          == ErrDuplicateLabel b          = a == b
  ErrProgramEntryNeedsNoArgs a == ErrProgramEntryNeedsNoArgs b = a == b
  ErrInvalidContract a         == ErrInvalidContract b         = a == b
  ErrKernelOrigin a            == ErrKernelOrigin b            = a == b
  _                            == _                            = False

public export
Show AdmitError where
  show (ErrUnterminatedBlock b) = "unterminated block " ++ b
  show (ErrInvalidPhi b r) = "invalid incoming values for " ++ r ++ " in " ++ b
  show (ErrHelperArity name) = "physical operands disagree with the declared ABI of " ++ name
  show (ErrAdmitVerify e)             = show e
  show (ErrDuplicateLabel name)       = "duplicate function name @" ++ name ++ " in UIRModule"
  show (ErrProgramEntryNeedsNoArgs n) = "program entry @" ++ n ++ " requires arguments"
  show (ErrInvalidContract msg)       = "invalid library contract: " ++ msg
  show (ErrKernelOrigin msg)          = "invalid kernel origin: " ++ msg

||| Only programs enter through a nullary call. Libraries keep the parameter
||| and result types of the first export, checked against the ABI at emission.
export
imageEntry : ImageKind -> FnId -> (a -> FnGraph) -> Maybe a -> Either AdmitError a
imageEntry _ entry _ Nothing = Left (ErrAdmitVerify (ErrMissingEntryFn entry))
imageEntry ProgramImage _ graph (Just fn) =
  if null (graph fn).params then Right fn else Left (ErrProgramEntryNeedsNoArgs (graph fn).fnName)
imageEntry (LibraryImage _) _ _ (Just fn) = Right fn

||| Admit every ordered root of an image, rejecting duplicate/missing roots and
||| multi-root program images.
export
imageEntries : ImageKind -> List1 FnId -> (a -> FnGraph) -> (FnId -> Maybe a) -> Either AdmitError (List1 a)
imageEntries ProgramImage (r ::: []) graph lookup = map (::: []) (imageEntry ProgramImage r graph (lookup r))
imageEntries ProgramImage (_ ::: (dup :: _)) _ _ = Left (ErrAdmitVerify (ErrDuplicateFunction dup))
imageEntries (LibraryImage _) (r ::: rs) graph lookup = do
  first <- imageEntry (LibraryImage []) r graph (lookup r)
  rest <- go (SS.singleton r) rs
  Right (first ::: rest)
  where
    go : SS.SortedSet FnId -> List FnId -> Either AdmitError (List a)
    go _ [] = Right []
    go seen (fn :: more) =
      if SS.contains fn seen then Left (ErrAdmitVerify (ErrDuplicateFunction fn))
      else do
        item <- imageEntry (LibraryImage []) fn graph (lookup fn)
        map (item ::) (go (SS.insert fn seen) more)

||| Two functions with one label would become one symbol for the linker.
export
distinctLabels : List FnGraph -> Either AdmitError ()
distinctLabels fs = maybe (Right ()) (Left . ErrDuplicateLabel . (.fnName)) (firstDuplicateLabel fs)

||| Erase redundant `distinctLabels m.fns` scans for downstream emitters
||| already holding a `LinkedProof`.
export
0 linkedDistinctLabels : (lp : LinkedProof ph imports m) -> distinctLabels m.fns = Right ()
linkedDistinctLabels (MkLinkedProof _ _ _ _ _ _ _ _ _ labelsOk) =
  rewrite labelsOk in Refl
