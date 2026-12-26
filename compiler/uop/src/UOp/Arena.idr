-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat arena representation, typed scoped
||| hash-consing builder, total lowering from intrinsically typed IR, full
||| structural/type verifier, and post-memory Perceus linear ownership checker.
module UOp.Arena

import Array
import Concurrent.Parallel
import Data.Bits
import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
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
import UOp.HashName
import public UOp.Id
import public UOp.Switch

%hide Linear.Notation.(.)
%default total

-- A reset either releases the old payload or transfers ownership of
-- its tracked fields to the projections named after the cell operand.
public export
data ResetMode = ReleaseFields | TakeFields Nat Nat

||| Each instruction determines both its opcode and its operands on the wire.
public export
data Instruction : Type where
  InstConst : ConstVal -> Instruction
  InstAlu : AluOp -> Instruction
  InstCast : CastOp -> Instruction
  InstWhere : Instruction
  InstGuard : GuardKind -> CrashCause -> Loc -> Instruction
  InstSwitch : List (Integer, RegionId) -> RegionId -> Instruction
  InstCon : (sumId : Nat) -> (ctorId : Nat) -> Formation -> Instruction
  InstField : (sumId : Nat) -> (ctorId : Nat) -> (fieldIdx : Nat) -> Instruction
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
  InstReuse : Nat -> Nat -> ReusePlan -> Instruction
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

public export
src : UOpNode -> List UOpId
src = (.src)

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
data NodeReadError = ErrIncorrectOperandCount Op | ErrUnknownFunction String | ErrRepeatedFunction FnId

public export
Eq NodeReadError where
  ErrIncorrectOperandCount a == ErrIncorrectOperandCount b = a == b
  ErrUnknownFunction a       == ErrUnknownFunction b       = a == b
  ErrRepeatedFunction a      == ErrRepeatedFunction b      = a == b
  _                          == _                          = False

public export
Show NodeReadError where
  show (ErrIncorrectOperandCount o) = "incorrect operand count for " ++ opName o
  show (ErrUnknownFunction name) = "no function is named @" ++ name
  show (ErrRepeatedFunction fn) = "function f" ++ show fn ++ " has the name of an earlier one"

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
remapSrc f xs = Remapped (map f xs) (count xs)
  where
    0 count : (us : List UOpId) -> length (map f us) = length us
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

mapArms : (RegionId -> RegionId) -> List (Integer, RegionId) -> List (Integer, RegionId)
mapArms _ [] = []
mapArms f ((k, r) :: rs) = (k, f r) :: mapArms f rs

public export
armRegions : List (Integer, RegionId) -> List RegionId -> List RegionId
armRegions [] tail = tail
armRegions ((_, r) :: rs) tail = r :: armRegions rs tail

public export
mapNodeRegions : (RegionId -> RegionId) -> UOpNode -> UOpNode
mapNodeRegions f (BindNode u t h xs (InstJump r) ty ar) =
  BindNode u t h xs (InstJump (f r)) ty ar
mapNodeRegions f (BindNode u t h xs (InstSwitch arms d) ty ar) =
  BindNode u t h xs (InstSwitch (mapArms f arms) (f d)) ty ar
mapNodeRegions f (BindNode u t h xs (InstLambda cid r) ty ar) =
  BindNode u t h xs (InstLambda cid (f r)) ty ar
mapNodeRegions f (BindNode u t h xs (InstMemoDelay caf r) ty ar) =
  BindNode u t h xs (InstMemoDelay caf (f r)) ty ar
mapNodeRegions f (BindNode u t h xs (InstArrayBuild rank r) ty ar) =
  BindNode u t h xs (InstArrayBuild rank (f r)) ty ar
mapNodeRegions f (BindNode u t h xs (InstArrayUpdate r) ty ar) =
  BindNode u t h xs (InstArrayUpdate (f r)) ty ar
mapNodeRegions f (BindNode u t h xs (InstRange ax r) ty ar) =
  BindNode u t h xs (InstRange ax (f r)) ty ar
mapNodeRegions f (BindNode u t h xs (InstReduce ac fp r) ty ar) =
  BindNode u t h xs (InstReduce ac fp (f r)) ty ar
mapNodeRegions _ n = n

public export
viewNode : UOpNode -> (Ty, List UOpId, Instruction)
viewNode n = (n.ty, n.src, n.instr)

public export
instrRegions : Instruction -> List RegionId
instrRegions (InstSwitch arms d)  = armRegions arms [d]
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

-- These borrows retain a managed copy in a mutable slot. Exchange instead
-- transfers the replacement and returns the previous owner.
public export
retainsInSlot : Instruction -> Bool
retainsInSlot (InstAlloc AllocIORef) = True
retainsInSlot (InstAlloc AllocCaf) = True
retainsInSlot InstStore = True
retainsInSlot _ = False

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

-- A compacted body can have different argument numbers. Index the
-- agreement by precisely the ordered rows used to build the call table.
0 sameHead : {0 x, y : a} -> {0 xs, ys : List a} -> x :: xs = y :: ys -> x = y
sameHead Refl = Refl

0 sameTail : {0 x, y : a} -> {0 xs, ys : List a} -> x :: xs = y :: ys -> xs = ys
sameTail Refl = Refl

export
argumentAgreement : (xs,ys : List BlockArg) ->
                    ErasedDec (map UOp.Arena.argSpec xs = map UOp.Arena.argSpec ys)
argumentAgreement [] [] = EYes Refl
argumentAgreement [] (_ :: _) = ENo (\Refl impossible)
argumentAgreement (_ :: _) [] = ENo (\Refl impossible)
argumentAgreement (a :: xs) (b :: ys) =
  case decEqTy a.argTy b.argTy of
    No bad => ENo (\eq => bad (cong fst (sameHead eq)))
    Yes ty => case sameOwnership a.argMode b.argMode of
      ENo bad => ENo (\eq => bad (cong snd (sameHead eq)))
      EYes mode => case argumentAgreement xs ys of
        ENo bad => ENo (\eq => bad (sameTail eq))
        EYes tail => EYes (cong2 (::) (cong2 MkPair ty mode) tail)

||| Binder identities are local to their block, the transfer contract is not.
export
sameArgumentSpecs : List BlockArg -> List BlockArg -> Bool
sameArgumentSpecs xs ys = bit (argumentAgreement xs ys)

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

export
indexArgs : List RegionNode -> SM.SortedMap UOpId (RegionId, Nat, BlockArg)
indexArgs = foldl (\m, r => go r.rgnId m 0 r.args) SM.empty
  where
    go : RegionId -> SM.SortedMap UOpId (RegionId, Nat, BlockArg) -> Nat ->
         List BlockArg -> SM.SortedMap UOpId (RegionId, Nat, BlockArg)
    go _ acc _ [] = acc
    go r acc i (a :: rest) = go r (SM.insert a.argId (r, i, a) acc) (S i) rest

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
    shift : Nat -> Nat -> List UOpId -> List UOpId -> List (Nat, RegionId) -> List (Nat, RegionId)
    shift _ _ _ _ [] = []
    shift _ j _ [] ds = map (\(_, r) => (j, r)) ds
    shift i j old (u :: rest) ds = case old of
      v :: vs => if u == v
        then let (here, later) = span (\(pos, _) => pos == i) ds in
             map (\(_, r) => (j, r)) here ++ shift (S i) (S j) vs rest later
        else shift i (S j) old rest ds
      [] => map (\(_, r) => (S j + length rest, r)) ds

-- Keep the declarations at the same cuts when removing statements.
export
retainBindings : RegionNode -> List UOpId -> RegionNode
retainBindings rn us =
  { stmts := us, decls := thin 0 0 rn.stmts us rn.decls } rn
  where
    thin : Nat -> Nat -> List UOpId -> List UOpId -> List (Nat, RegionId) -> List (Nat, RegionId)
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
  entry    : FnId
  ||| Above every id given out so far, those of deleted functions included.
  nextFn   : Bound Functions
  sums     : List (Nat, List (List Ty))
  closures : ClosEnv
  fns      : List FnGraph

public export
Eq UIRModule where
  a == b = a.entry == b.entry && a.nextFn.size == b.nextFn.size && a.sums == b.sums &&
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

||| Functions built on their own, the entry first. It keeps its id.
export
kernelModule : FnGraph -> List FnGraph -> UIRModule
kernelModule entry others =
  let (end, rows) = foldl adopt (widen emptyBound entry.fnId, []) others
  in MkUIRModule entry.fnId end [] [] (entry :: reverse rows)
  where
    adopt : (Bound Functions, List FnGraph) -> FnGraph -> (Bound Functions, List FnGraph)
    adopt (end, rows) g =
      let (fn, end') = allot end
      in (end', { fnId := fn, nodes $= map (\n => retargetCall n fn n.src) } g :: rows)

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

cmpTy : Ty -> Ty -> Ordering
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

constTag : ConstVal -> Bits8
constTag CUnit         = 0
constTag (CBool _)     = 1
constTag (CBits _ _ _) = 2
constTag (CF64 _)      = 3
constTag (CChar _)     = 4
constTag (CBig _)      = 5
constTag (CStr _)      = 6
constTag (CAtom _ _)   = 7
constTag (CFin _ _)    = 8

cmpConstVal : ConstVal -> ConstVal -> Ordering
cmpConstVal a b = case compare (constTag a) (constTag b) of
  EQ => case (a, b) of
    (CBool x, CBool y) => compare x y
    (CBits w1 s1 x, CBits w2 s2 y) =>
      compare (widthCode w1) (widthCode w2)
        <+> compare (signedCode s1) (signedCode s2)
        <+> compare (maskBits w1 x) (maskBits w2 y)
    (CF64 x, CF64 y) => compare x y
    (CChar x, CChar y) => compare x y
    (CBig x, CBig y) => compare x y
    (CStr x, CStr y) => compare x y
    (CAtom s1 c1, CAtom s2 c2) => compare s1 s2 <+> compare c1 c2
    (CFin b1 v1, CFin b2 v2) => compare b1 b2 <+> compare v1 v2
    _ => EQ
  ord => ord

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
      (PKConst x, PKConst y) => cmpConstVal x y
      (PKAlu o1 t1 s1, PKAlu o2 t2 s2) => cmpAluOp o1 o2 <+> cmpTy t1 t2 <+> compare s1 s2
      (PKCast c1 t1 u1, PKCast c2 t2 u2) => compare (castOpCode c1) (castOpCode c2) <+> cmpTy t1 t2 <+> compare u1 u2
      (PKWhere t1 c1 a1 b1, PKWhere t2 c2 a2 b2) => cmpTy t1 t2 <+> compare c1 c2 <+> compare a1 a2 <+> compare b1 b2
      _ => EQ
    ord => ord

public export
isRecipe : Ty -> Instruction -> Bool
isRecipe t (InstCast op) = scalarCast op t
isRecipe t InstWhere = not (isManagedTy t)
isRecipe _ i = opCanHashCons (instructionOp i)

public export
floatingRecipe : UOpNode -> Bool
floatingRecipe n = isRecipe n.ty n.instr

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

-- Skipping an available prefix leaves the first error and the final
-- state unchanged. A missed operand still owes the entire suffix.
export
0 readyPrefix : (inventory : List UOpNode) -> (fetch : UOpId -> Maybe UOpNode) ->
                (ready : st -> UOpId -> Bool) -> (missing : UOpId -> err) ->
                (bind : UOpNode -> st -> Either err st) -> (xs : List UOpId) -> (seed : st) ->
                foldRecipes inventory fetch ready missing bind (dropWhile (ready seed) xs) seed =
                foldRecipes inventory fetch ready missing bind xs seed
readyPrefix _ _ _ _ _ [] _ = Refl
readyPrefix inventory fetch ready missing bind (u :: us) seed with (ready seed u) proof hit
  _ | False = rewrite hit in Refl
  _ | True = readyPrefix inventory fetch ready missing bind us seed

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

vectExact : (k : Nat) -> (xs : List a) -> (0 exact : k = length xs) -> Vect k a
vectExact Z     []        _  = []
vectExact Z     (_ :: _)  Refl impossible
vectExact (S _) []        Refl impossible
vectExact (S k) (x :: xs) eq = x :: vectExact k xs (predEq eq)

export
viewLayout : UOpNode -> Maybe StridedView
viewLayout (BindNode _ _ _ xs (InstArrayView rank) _ count) = Just (layout xs count)
  where
    layout : (ids : List UOpId) -> (0 exact : S (S (rank + rank)) = length ids) -> StridedView
    layout [] Refl impossible
    layout [_] Refl impossible
    layout (buf :: off :: rest) eq =
      let (es, Element tail tailEq) = splitExact rank rest (predEq (predEq eq))
          ss = vectExact rank tail tailEq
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
setScopes : ScopedTable -> BuildState -> BuildState
setScopes sc (MkBuildState nn nr ns rs _) = MkBuildState nn nr ns rs sc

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
instInvalidatesHeapReads : Instruction -> Bool
instInvalidatesHeapReads (InstHole HoleRoot)      = False
instInvalidatesHeapReads (InstHole (HoleField _)) = False
instInvalidatesHeapReads (InstHole HoleTake)      = False
instInvalidatesHeapReads (InstHole HoleFill)      = True
instInvalidatesHeapReads InstDup                  = False
instInvalidatesHeapReads (InstExtCall (BuiltinCall s)) = extSymInvalidatesHeapReads (builtinExtSym s)
instInvalidatesHeapReads (InstExtCall (RustCall _)) = True
instInvalidatesHeapReads ins = retainsInSlot ins || opInvalidatesHeapReads (instructionOp ins)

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

-- Lookup helpers

public export
lookupNode : UOpId -> List UOpNode -> Maybe UOpNode
lookupNode _ [] = Nothing
lookupNode u (n :: ns) = if n.nodeId == u then Just n else lookupNode u ns

||| Dominance check on verified acyclic region trees.
public export
climb : (table, bound : List RegionNode) -> (anc, r : RegionId) -> Bool
climb _ [] anc r = r == anc
climb table (_ :: rest) anc r = r == anc || climbOn (lookupRegion r table >>= (.parent))
  where
    climbOn : Maybe RegionId -> Bool
    climbOn Nothing = False
    climbOn (Just p) = climb table rest anc p

public export
dominates : List RegionNode -> RegionId -> RegionId -> Bool
dominates rgns = climb rgns rgns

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
  | TCRInvalidMemoDelay
  | TCRInvalidArrayBuild
  | TCRInvalidArrayUpdate
  | TCRSwitchKeyOutOfRange Integer Ty
  | TCRCallSigMismatch CallTarget
  | TCRUnknownCallee FnId
  | TCRUnscheduledBodyOwner
  | TCRUnprovedVariant Ty Integer UOpId
  | TCRUnprovedNonZero UOpId UOpId
  | TCRUnprovedFinite UOpId UOpId
  | TCRWrongScheduledRegion RegionId
  | TCRInvalidBufferAccess Op (List Ty) Ty
  | TCRUnprovedRustPrefix UOpId UOpId
  | TCRMissingRustBufferLen
  | TCRNonNullaryAtom Ty Integer
  | TCRInvalidAlu AluOp (List Ty) Ty
  | TCRInvalidCast CastOp (List Ty) Ty
  | TCRInvalidWhere (List Ty) Ty
  | TCRInvalidGuard GuardKind (List Ty) Ty
  | TCRInvalidSwitchScrutinee (List Ty)
  | TCRStaticConDynamicInput UOpId
  | TCRUnknownCtor Ty Integer
  | TCRHoleMaskOverflow Ty Integer
  | TCRConFieldMismatch Ty Integer (List Ty) (List Ty)
  | TCRInvalidFieldProj Ty Integer (List Ty) Ty
  | TCRInvalidTag (List Ty)
  | TCRInvalidApplyTarget (List Ty)
  | TCRSharedMemoHasCaptures
  | TCRInvalidMemoForce (List Ty) Ty
  | TCRInvalidArrayIndex (List Ty) Ty
  | TCRInvalidArrayView (List Ty) Ty
  | TCRInvalidRange (List Ty)
  | TCRInvalidReduce (List Ty) Ty
  | TCRInvalidAlloc AllocKind (List Ty) Ty
  | TCRInvalidCafInit
  | TCRInvalidShuffle (List Ty) Ty
  | TCRDupStrictlyLinear Ty
  | TCRInvalidDup (List Ty)
  | TCRInvalidDrop DropKind (List Ty)
  | TCRInvalidReset (List Ty)
  | TCRReuseMaskOverflow Ty Integer
  | TCRInvalidReuse Ty Integer (List Ty)
  | TCRInvalidHoleRoot (List Ty) Ty
  | TCRInvalidHoleField (List Ty) Ty
  | TCRInvalidHoleFill (List Ty)
  | TCRInvalidHoleTake (List Ty) Ty
  | TCRInvalidFrameOp FrameKind (List Ty) Ty
  | TCRExternal ExtSymError
  | TCRReturnMismatch Ty Ty
  | TCRReturnArity (List Ty) Ty
  | TCRInvalidCrash CrashCause (List Ty)
  | TCRArrayViewEscapes
  | TCRUnownedRegion RegionKind RegionId
  | TCRInvalidUpdateBuffer RegionId
  | TCRRegionArgMismatch RegionId
  | TCRMalformed Op

public export
Eq TypeCheckReason where
  TCRMultipleBodyOwners a == TCRMultipleBodyOwners b = a == b
  TCRInvalidMemoDelay == TCRInvalidMemoDelay = True
  TCRInvalidArrayBuild == TCRInvalidArrayBuild = True
  TCRInvalidArrayUpdate == TCRInvalidArrayUpdate = True
  TCRSwitchKeyOutOfRange k1 t1 == TCRSwitchKeyOutOfRange k2 t2 = k1 == k2 && t1 == t2
  TCRCallSigMismatch t1 == TCRCallSigMismatch t2 = t1 == t2
  TCRUnknownCallee a == TCRUnknownCallee b = a == b
  TCRUnscheduledBodyOwner == TCRUnscheduledBodyOwner = True
  TCRUnprovedVariant t1 c1 u1 == TCRUnprovedVariant t2 c2 u2 = t1 == t2 && c1 == c2 && u1 == u2
  TCRUnprovedNonZero d1 u1 == TCRUnprovedNonZero d2 u2 = d1 == d2 && u1 == u2
  TCRUnprovedFinite v1 u1 == TCRUnprovedFinite v2 u2 = v1 == v2 && u1 == u2
  TCRWrongScheduledRegion a == TCRWrongScheduledRegion b = a == b
  TCRInvalidBufferAccess o1 ts1 t1 == TCRInvalidBufferAccess o2 ts2 t2 = o1 == o2 && ts1 == ts2 && t1 == t2
  TCRUnprovedRustPrefix n1 b1 == TCRUnprovedRustPrefix n2 b2 = n1 == n2 && b1 == b2
  TCRMissingRustBufferLen == TCRMissingRustBufferLen = True
  TCRNonNullaryAtom t1 c1 == TCRNonNullaryAtom t2 c2 = t1 == t2 && c1 == c2
  TCRInvalidAlu o1 ts1 t1 == TCRInvalidAlu o2 ts2 t2 = o1 == o2 && ts1 == ts2 && t1 == t2
  TCRInvalidCast o1 ts1 t1 == TCRInvalidCast o2 ts2 t2 = o1 == o2 && ts1 == ts2 && t1 == t2
  TCRInvalidWhere ts1 t1 == TCRInvalidWhere ts2 t2 = ts1 == ts2 && t1 == t2
  TCRInvalidGuard g1 ts1 t1 == TCRInvalidGuard g2 ts2 t2 = g1 == g2 && ts1 == ts2 && t1 == t2
  TCRInvalidSwitchScrutinee a == TCRInvalidSwitchScrutinee b = a == b
  TCRStaticConDynamicInput a == TCRStaticConDynamicInput b = a == b
  TCRUnknownCtor t1 c1 == TCRUnknownCtor t2 c2 = t1 == t2 && c1 == c2
  TCRHoleMaskOverflow t1 c1 == TCRHoleMaskOverflow t2 c2 = t1 == t2 && c1 == c2
  TCRConFieldMismatch t1 c1 e1 g1 == TCRConFieldMismatch t2 c2 e2 g2 = t1 == t2 && c1 == c2 && e1 == e2 && g1 == g2
  TCRInvalidFieldProj t1 c1 ts1 r1 == TCRInvalidFieldProj t2 c2 ts2 r2 = t1 == t2 && c1 == c2 && ts1 == ts2 && r1 == r2
  TCRInvalidTag a == TCRInvalidTag b = a == b
  TCRInvalidApplyTarget a == TCRInvalidApplyTarget b = a == b
  TCRSharedMemoHasCaptures == TCRSharedMemoHasCaptures = True
  TCRInvalidMemoForce ts1 t1 == TCRInvalidMemoForce ts2 t2 = ts1 == ts2 && t1 == t2
  TCRInvalidArrayIndex ts1 t1 == TCRInvalidArrayIndex ts2 t2 = ts1 == ts2 && t1 == t2
  TCRInvalidArrayView ts1 t1 == TCRInvalidArrayView ts2 t2 = ts1 == ts2 && t1 == t2
  TCRInvalidRange a == TCRInvalidRange b = a == b
  TCRInvalidReduce ts1 t1 == TCRInvalidReduce ts2 t2 = ts1 == ts2 && t1 == t2
  TCRInvalidAlloc k1 ts1 t1 == TCRInvalidAlloc k2 ts2 t2 = k1 == k2 && ts1 == ts2 && t1 == t2
  TCRInvalidCafInit == TCRInvalidCafInit = True
  TCRInvalidShuffle ts1 t1 == TCRInvalidShuffle ts2 t2 = ts1 == ts2 && t1 == t2
  TCRDupStrictlyLinear a == TCRDupStrictlyLinear b = a == b
  TCRInvalidDup a == TCRInvalidDup b = a == b
  TCRInvalidDrop k1 ts1 == TCRInvalidDrop k2 ts2 = k1 == k2 && ts1 == ts2
  TCRInvalidReset a == TCRInvalidReset b = a == b
  TCRReuseMaskOverflow t1 c1 == TCRReuseMaskOverflow t2 c2 = t1 == t2 && c1 == c2
  TCRInvalidReuse t1 c1 ts1 == TCRInvalidReuse t2 c2 ts2 = t1 == t2 && c1 == c2 && ts1 == ts2
  TCRInvalidHoleRoot ts1 t1 == TCRInvalidHoleRoot ts2 t2 = ts1 == ts2 && t1 == t2
  TCRInvalidHoleField ts1 t1 == TCRInvalidHoleField ts2 t2 = ts1 == ts2 && t1 == t2
  TCRInvalidHoleFill a == TCRInvalidHoleFill b = a == b
  TCRInvalidHoleTake ts1 t1 == TCRInvalidHoleTake ts2 t2 = ts1 == ts2 && t1 == t2
  TCRInvalidFrameOp k1 ts1 t1 == TCRInvalidFrameOp k2 ts2 t2 = k1 == k2 && ts1 == ts2 && t1 == t2
  TCRExternal a == TCRExternal b = a == b
  TCRReturnMismatch a1 b1 == TCRReturnMismatch a2 b2 = a1 == a2 && b1 == b2
  TCRReturnArity ts1 t1 == TCRReturnArity ts2 t2 = ts1 == ts2 && t1 == t2
  TCRInvalidCrash c1 ts1 == TCRInvalidCrash c2 ts2 = c1 == c2 && ts1 == ts2
  TCRArrayViewEscapes == TCRArrayViewEscapes = True
  TCRUnownedRegion k1 r1 == TCRUnownedRegion k2 r2 = k1 == k2 && r1 == r2
  TCRInvalidUpdateBuffer a == TCRInvalidUpdateBuffer b = a == b
  TCRRegionArgMismatch a == TCRRegionArgMismatch b = a == b
  TCRMalformed a == TCRMalformed b = a == b
  _ == _ = False

public export
Show TypeCheckReason where
  show (TCRMultipleBodyOwners r) = "region body r" ++ show r ++ " has multiple owners"
  show TCRInvalidMemoDelay = "memo needs a delayed result"
  show TCRInvalidArrayBuild = "invalid array_build result or extents"
  show TCRInvalidArrayUpdate = "invalid array_update operands or element"
  show (TCRSwitchKeyOutOfRange k t) = "switch key " ++ show k ++ " outside " ++ show t
  show (TCRCallSigMismatch ct) = show ct.kind ++ " f" ++ show ct.callee ++ " signature mismatch"
  show (TCRUnknownCallee fn) = "unknown callee f" ++ show fn
  show TCRUnscheduledBodyOwner = "indexed body has no scheduled owner"
  show (TCRUnprovedVariant t c v) = "constructor " ++ show t ++ "." ++ show c ++ " not established for projection of v" ++ show v
  show (TCRUnprovedNonZero d u) = "divisor v" ++ show d ++ " not established nonzero at demand v" ++ show u
  show (TCRUnprovedFinite v u) = "unproved finite input v" ++ show v ++ " at demand v" ++ show u
  show (TCRWrongScheduledRegion r) = "wrong scheduled region r" ++ show r
  show (TCRInvalidBufferAccess o ts t) = opName o ++ " cannot access " ++ show ts ++ " with result " ++ show t
  show (TCRUnprovedRustPrefix n b) = "Rust prefix v" ++ show n ++ " not established for buffer v" ++ show b
  show TCRMissingRustBufferLen = "missing Rust buffer length"
  show (TCRNonNullaryAtom t c) = "atom " ++ show t ++ "." ++ show c ++ " requires a nullary constructor"
  show (TCRInvalidAlu o ts t) = "bad alu types for " ++ show o ++ ": " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidCast o ts t) = "bad cast " ++ show o ++ ": " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidWhere ts t) = "invalid where types: " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidGuard g ts t) = "bad guard types for " ++ show g ++ ": " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidSwitchScrutinee ts) = "invalid switch scrutinee " ++ show ts
  show (TCRStaticConDynamicInput u) = "static constructor depends on dynamic v" ++ show u
  show (TCRUnknownCtor t c) = "unknown constructor " ++ show t ++ "." ++ show c
  show (TCRHoleMaskOverflow t c) = "hole mask exceeds arity of " ++ show t ++ "." ++ show c
  show (TCRConFieldMismatch t c exp got) = "constructor " ++ show t ++ "." ++ show c ++ " expects " ++ show exp ++ ", got " ++ show got
  show (TCRInvalidFieldProj t c ts r) = "invalid field projection on " ++ show t ++ "." ++ show c ++ ": " ++ show ts ++ " -> " ++ show r
  show (TCRInvalidTag ts) = "tag expects sum, got " ++ show ts
  show (TCRInvalidApplyTarget ts) = "apply expects closure, got " ++ show ts
  show TCRSharedMemoHasCaptures = "shared memo cannot have local captures"
  show (TCRInvalidMemoForce ts t) = "invalid memo_force " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidArrayIndex ts t) = "invalid array_index " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidArrayView ts t) = "invalid array_view " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidRange ts) = "range expects i64 extent, got " ++ show ts
  show (TCRInvalidReduce ts t) = "invalid reduce " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidAlloc k ts t) = "invalid allocation " ++ allocKindName k ++ " " ++ show ts ++ " -> " ++ show t
  show TCRInvalidCafInit = "caf requires a nullary constant atom initializer"
  show (TCRInvalidShuffle ts t) = "invalid shuffle " ++ show ts ++ " -> " ++ show t
  show (TCRDupStrictlyLinear t) = "cannot dup strictly linear type " ++ show t
  show (TCRInvalidDup ts) = "invalid dup operands " ++ show ts
  show (TCRInvalidDrop k ts) = "invalid drop." ++ dropKindName k ++ " operands " ++ show ts
  show (TCRInvalidReset ts) = "invalid reset operands " ++ show ts
  show (TCRReuseMaskOverflow t c) = "reuse mask exceeds arity of " ++ show t ++ "." ++ show c
  show (TCRInvalidReuse t c ts) = "invalid reuse for " ++ show t ++ "." ++ show c ++ ": " ++ show ts
  show (TCRInvalidHoleRoot ts t) = "invalid hole.root " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidHoleField ts t) = "invalid hole.field " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidHoleFill ts) = "invalid hole.fill " ++ show ts
  show (TCRInvalidHoleTake ts t) = "invalid hole.take " ++ show ts ++ " -> " ++ show t
  show (TCRInvalidFrameOp k ts t) = "invalid frame." ++ frameKindName k ++ " signature " ++ show ts ++ " -> " ++ show t
  show (TCRExternal e) = show e
  show (TCRReturnMismatch got exp) = "return type " ++ show got ++ " != region result " ++ show exp
  show (TCRReturnArity ts exp) = "return operands " ++ show ts ++ " do not match region result " ++ show exp
  show (TCRInvalidCrash c ts) = "invalid operand for " ++ crashCauseName c ++ ": " ++ show ts
  show TCRArrayViewEscapes = "array view escapes its backing"
  show (TCRUnownedRegion k r) = "unowned " ++ rgnKindName k ++ " region r" ++ show r
  show (TCRInvalidUpdateBuffer r) = "update body r" ++ show r ++ " needs a typed buffer"
  show (TCRRegionArgMismatch r) = "region r" ++ show r ++ " argument signature mismatch"
  show (TCRMalformed o) = "malformed " ++ show o

public export
data VerifyError
  = ErrInFunction String VerifyError
  | ErrDuplicateFunction FnId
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

checkAll : (a -> Either VerifyError ()) -> List a -> Either VerifyError ()
checkAll _ [] = Right ()
checkAll f (x :: xs) = case f x of
  Left err => Left err
  Right () => checkAll f xs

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
record ById k a where
  constructor Indexed
  count : Nat
  slots : Vector count (Maybe a)
  high  : SM.SortedMap k a

atId : Key k => k -> ById k a -> Maybe a
atId k (Indexed n slots high) = case checkIndex n (slot k) of
  Just i => index1 slots i
  Nothing => SM.lookup k high

NodeMap : Type
NodeMap = ById UOpId Definition

nodeAt : UOpId -> NodeMap -> Maybe UOpNode
nodeAt k nodes = case atId k nodes of
  Just (Result n) => Just n
  _ => Nothing

operandTypes : NodeMap -> List UOpId -> Either VerifyError (List Ty)
operandTypes nodes = traverse (\u => maybe (Left (ErrMissingNode u)) (Right . defTy) (atId u nodes))

-- Dense ordinals come from the declaration spine itself. Keep the
-- original row for complete signature checks, and index it once.
record Ranked a where
  constructor RankedBy
  rankedSpine : List a
  rankedSlots : Vector (length rankedSpine) a
  0 rankedExact : rankedSlots = Array.fromList rankedSpine

ranked : List a -> Ranked a
ranked xs = RankedBy xs (Array.fromList xs) Refl

rankCount : Ranked a -> Nat
rankCount row = width (shape row.rankedSlots)
  where
    width : Extents [<n] -> Nat
    width [<n] = n

atRank : Nat -> Ranked a -> Maybe a
atRank i row = get row.rankedSlots (shape row.rankedSlots)
  where
    get : {0 n : Nat} -> Vector n a -> Extents [<n] -> Maybe a
    get xs [<n] = map (index1 xs) (checkIndex n i)

ClosureTable : Type
ClosureTable = Ranked ClosSig

data BodySignature = TransferTarget RegionId Nat Nat | IndexBody Nat Ty UOpId | UpdateBody UOpId | CapturedBody UOpId (List (Ty, OwnershipMode)) Ty

Bodies : Type
Bodies = SM.SortedMap RegionId BodySignature

bodyResult : NodeMap -> BodySignature -> Maybe Ty
bodyResult _ (TransferTarget _ _ _) = Nothing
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
  InstLambda cid body => case atRank cid families of
    Nothing => Left (ErrClosureSigMismatch nd.nodeId cid ClosUndeclaredLambda)
    Just sig => bindBody nd.nodeId body (CapturedBody nd.nodeId sig.argParams sig.resTy) seen
  InstMemoDelay _ body => case nd.ty of
    TMemo t => bindBody nd.nodeId body (CapturedBody nd.nodeId [] t) seen
    _ => Left (ErrTypeMismatch nd.nodeId TCRInvalidMemoDelay)
  InstReduce step _ body => bindBody nd.nodeId body (IndexBody 1 step.stateTy nd.nodeId) seen
  InstRange _ body => bindBody nd.nodeId body (IndexBody 1 TUnit nd.nodeId) seen
  InstArrayBuild _ body => case arrayBuildOutput nd.ty of
    Just (rank, t) => bindBody nd.nodeId body (IndexBody rank t nd.nodeId) seen
    _ => Left (ErrTypeMismatch nd.nodeId TCRInvalidArrayBuild)
  InstArrayUpdate body => case nd.src of
    [buf, _] => bindBody nd.nodeId body (UpdateBody buf) seen
    _ => Left (ErrTypeMismatch nd.nodeId TCRInvalidArrayUpdate)
  _ => Right seen

-- Count every instruction exactly once. Only value owners can add to
-- the body table, and a nullary constant cannot start a dependency cycle.
-- This is also the complete size needed by the dense definition index.
data Need = OwnsBody | RecipeEdges | PlainNode

needs : Instruction -> Need
needs (InstLambda _ _) = OwnsBody
needs (InstMemoDelay _ _) = OwnsBody
needs (InstReduce _ _ _) = OwnsBody
needs (InstRange _ _) = OwnsBody
needs (InstArrayBuild _ _) = OwnsBody
needs (InstArrayUpdate _) = OwnsBody
needs (InstAlu _) = RecipeEdges
needs (InstCast _) = RecipeEdges
needs InstWhere = RecipeEdges
needs _ = PlainNode

-- A literal's Fits premise fixes its list of operands to []. It cannot
-- close a cycle, even when reached from several otherwise dead recipes.
cycleRoot : UOpNode -> Bool
cycleRoot n = floatingRecipe n && not (isNil n.src)

-- The executable classification has a catch-all for cheap tags. Its
-- erased justification is exhaustive, so a new tag must pay both folds.
0 IdleBody : UOpNode -> Type
IdleBody n = (families : ClosureTable) -> (labels : Bodies) ->
             valueBody families labels n = Right labels

0 Accounted : UOpNode -> Need -> Type
Accounted n OwnsBody = cycleRoot n = False
Accounted n RecipeEdges = IdleBody n
Accounted n PlainNode = (IdleBody n, cycleRoot n = False)

0 account : (n : UOpNode) -> Accounted n (needs n.instr)
account (BindNode u t h xs i result count) = paid i result count
  where
    literal : (us : List UOpId) -> Z = length us -> not (isNil us) = False
    literal [] _ = Refl
    literal (_ :: _) Refl impossible

    paid : (op : Instruction) -> (fixed : Concludes op t) -> (size : Fits op xs) ->
           Accounted (BindNode u t h xs op fixed size) (needs op)
    paid (InstConst _) _ arity = (\_, _ => Refl, literal xs arity)
    paid (InstAlu _) _ _ = \_, _ => Refl
    paid (InstCast _) _ _ = \_, _ => Refl
    paid InstWhere _ _ = \_, _ => Refl
    paid (InstGuard _ _ _) _ _ = (\_, _ => Refl, Refl)
    paid (InstSwitch _ _) _ _ = (\_, _ => Refl, Refl)
    paid (InstCon _ _ _) _ _ = (\_, _ => Refl, Refl)
    paid (InstField _ _ _) _ _ = (\_, _ => Refl, Refl)
    paid InstTag _ _ = (\_, _ => Refl, Refl)
    paid (InstLambda _ _) _ _ = Refl
    paid InstApply _ _ = (\_, _ => Refl, Refl)
    paid (InstMemoDelay _ _) _ _ = Refl
    paid (InstMemoForce _) _ _ = (\_, _ => Refl, Refl)
    paid (InstArrayBuild _ _) _ _ = Refl
    paid InstArrayIndex _ _ = (\_, _ => Refl, Refl)
    paid (InstArrayView _) _ _ = (\_, _ => Refl, Refl)
    paid (InstRange _ _) _ _ = Refl
    paid (InstReduce _ _ _) _ _ = Refl
    paid (InstSync _) _ _ = (\_, _ => Refl, Refl)
    paid (InstAlloc _) _ _ = (\_, _ => Refl, Refl)
    paid InstLoad _ _ = (\_, _ => Refl, Refl)
    paid InstStore _ _ = (\_, _ => Refl, Refl)
    paid (InstExchange _ _) _ _ = (\_, _ => Refl, Refl)
    paid (InstArrayUpdate _) _ _ = Refl
    paid (InstShuffle _) _ _ = (\_, _ => Refl, Refl)
    paid InstDup _ _ = (\_, _ => Refl, Refl)
    paid (InstDrop _) _ _ = (\_, _ => Refl, Refl)
    paid InstIsUnique _ _ = (\_, _ => Refl, Refl)
    paid (InstReset _) _ _ = (\_, _ => Refl, Refl)
    paid (InstReuse _ _ _) _ _ = (\_, _ => Refl, Refl)
    paid (InstHole _) _ _ = (\_, _ => Refl, Refl)
    paid (InstFrameOp _ _) _ _ = (\_, _ => Refl, Refl)
    paid (InstCall _) _ _ = (\_, _ => Refl, Refl)
    paid (InstTailCall _) _ _ = (\_, _ => Refl, Refl)
    paid (InstExtCall _) _ _ = (\_, _ => Refl, Refl)
    paid InstReturn _ _ = (\_, _ => Refl, Refl)
    paid (InstJump _) _ _ = (\_, _ => Refl, Refl)
    paid (InstCrash _ _) _ _ = (\_, _ => Refl, Refl)

data Measure = Measured Nat Nat Nat

measure : Nat -> Nat -> Nat -> List UOpNode -> Measure
measure a b c [] = Measured a b c
measure a b c (n :: rest) = case needs n.instr of
  OwnsBody => measure (S a) b c rest
  RecipeEdges => measure a (S b) c rest
  PlainNode => measure a b (S c) rest

nodeCount : Measure -> Nat
nodeCount (Measured a b c) = a + (b + c)

0 measuredSize : (a,b,c : Nat) -> (xs : List UOpNode) ->
                 nodeCount (measure a b c xs) = length xs + (a + (b + c))
measuredSize a b c [] = Refl
measuredSize a b c (n :: rest) with (needs n.instr)
  _ | OwnsBody = trans (measuredSize (S a) b c rest)
                       (sym (plusSuccRightSucc (length rest) (a + (b + c))))
  _ | RecipeEdges =
    rewrite measuredSize a (S b) c rest in
    rewrite sym (plusSuccRightSucc a (b + c)) in
    sym (plusSuccRightSucc (length rest) (a + (b + c)))
  _ | PlainNode =
    rewrite measuredSize a b (S c) rest in
    rewrite sym (plusSuccRightSucc b c) in
    rewrite sym (plusSuccRightSucc a (b + c)) in
    sym (plusSuccRightSucc (length rest) (a + (b + c)))

-- Counting starts at an arbitrary prefix. A zero at the end pays
-- every omitted occurrence and implies the prefix was already empty.
0 Quiet : (UOpNode -> Type) -> Nat -> Nat -> List UOpNode -> Type
Quiet p lo hi xs = hi = 0 -> (lo = 0, All p xs)

0 quietCons : (n : UOpNode) -> p n -> Quiet p a b xs -> Quiet p a b (n :: xs)
quietCons n valid tail zero = let (start, rest) = tail zero in (start, valid :: rest)

0 NoRoot : UOpNode -> Type
NoRoot n = cycleRoot n = False

0 savings : (a,b,c : Nat) -> (xs : List UOpNode) ->
            measure a b c xs = Measured i j k ->
            (Quiet IdleBody a i xs, Quiet NoRoot b j xs)
savings a b c [] Refl = (\eq => (eq, []), \eq => (eq, []))
savings a b c (n :: ns) counts with (needs n.instr) proof bill
  _ | OwnsBody =
    let (owners, roots) = savings (S a) b c ns counts in
    (\z => absurd (fst (owners z)), quietCons n (replace {p = Accounted n} bill (account n)) roots)
  _ | RecipeEdges =
    let (owners, roots) = savings a (S b) c ns counts in
    (quietCons n (replace {p = Accounted n} bill (account n)) owners, \z => absurd (fst (roots z)))
  _ | PlainNode =
    let (owners, roots) = savings a b (S c) ns counts
        (idle, plain) = replace {p = Accounted n} bill (account n) in
    (quietCons n idle owners, quietCons n plain roots)

0 idleFold : (step : st -> UOpNode -> Either VerifyError st) -> (seed : st) ->
             ((n : UOpNode) -> p n -> step seed n = Right seed) ->
             (xs : List UOpNode) -> All p xs -> foldlM step seed xs = Right seed
idleFold _ _ _ [] [] = Refl
idleFold step seed neutral (x :: xs) (ok :: rest) =
  rewrite neutral x ok in idleFold step seed neutral xs rest

-- The erased argument binds a skipped fold to its exact entering state.
omit : (0 run : Either VerifyError st) -> (seed : st) -> (0 same : run = Right seed) ->
       Either VerifyError st
omit _ seed _ = Right seed

buildNodeMap : (fg : FnGraph) -> (size : Nat) -> (0 exact : size = length fg.nodes) ->
               Either VerifyError NodeMap
buildNodeMap fg size _ =
  let n = foldl (\k, r => k + length r.args) size fg.regions
  in unrestricted (LArray.withArray [<n] Nothing (fill n fg.nodes fg.regions [] SM.empty))
  where
    fill : (n : Nat) -> List UOpNode -> List RegionNode -> List Definition ->
           SM.SortedMap UOpId Definition -> (1 arr : LArray [<n] (Maybe Definition)) ->
           !* (Either VerifyError NodeMap)
    fill n (nd :: ns) rs [] high arr = fill n ns rs [Result nd] high arr
    fill n [] (r :: rs) [] high arr = fill n [] rs (map (Argument r.rgnId) r.args) high arr
    fill n [] [] [] high arr = case LArray.freeze arr of
      MkBang slots => MkBang (Right (Indexed n slots high))
    fill n ns rs (v :: pending) high arr =
      let k = defId v in case checkIndex n k.ordinal of
        Just i => case LArray.exchange arr [<i] (Just v) of
          Just _ # next => reject k next
          Nothing # next => fill n ns rs pending high next
        Nothing => case SM.lookup k high of
          Just _ => reject k arr
          Nothing => fill n ns rs pending (SM.insert k v high) arr
      where
        reject : UOpId -> (1 xs : LArray [<n] (Maybe Definition)) -> !* (Either VerifyError NodeMap)
        reject k xs = case LArray.freeze xs of
          MkBang _ => MkBang (Left (ErrDuplicateNodeId k))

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
  Right nodes <- pure (buildNodeMap fg (length fg.nodes) Refl) | _ => Nothing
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

positions : Nat -> List RegionNode -> Either VerifyError Positions
positions n rs = unrestricted (LArray.withArray [<n] Nothing (fill n rs [] 0 SM.empty))
  where
    fill : (n : Nat) -> List RegionNode -> List UOpId -> Nat ->
           SM.SortedMap UOpId Nat -> (1 arr : LArray [<n] (Maybe Nat)) ->
           !* (Either VerifyError Positions)
    fill n [] [] _ high arr = case LArray.freeze arr of
      MkBang slots => MkBang (Right (Indexed n slots high))
    fill n (r :: rs) [] _ high arr = fill n rs r.stmts 0 high arr
    fill n rs (u :: us) i high arr = case checkIndex n u.ordinal of
      Just k => case LArray.exchange arr [<k] (Just i) of
        Just _ # next => reject u next
        Nothing # next => fill n rs us (S i) high next
      Nothing => case SM.lookup u high of
        Just _ => reject u arr
        Nothing => fill n rs us (S i) (SM.insert u i high) arr
      where
        reject : UOpId -> (1 xs : LArray [<n] (Maybe Nat)) -> !* (Either VerifyError Positions)
        reject k xs = case LArray.freeze xs of
          MkBang _ => MkBang (Left (ErrDuplicateEffectfulStmt k))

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
||| One fact for each function of a module. In a verified module `absent` is
||| never read for a callee: `checkCall` found a row for it, below `nextFn`.
export
record FnFacts a where
  constructor MkFnFacts
  absent : a
  end    : Bound Functions
  slots  : Vector end.size a

export
factsFrom : (absent : a) -> (end : Bound Functions) -> List (FnId, a) -> FnFacts a
factsFrom absent end rows =
  unrestricted (LArray.withArray [<end.size] absent (fill end rows))
  where
    fill : (end : Bound Functions) -> List (FnId, a) -> (1 arr : LArray [<end.size] a) -> !* (FnFacts a)
    fill end [] arr = case LArray.freeze arr of
      MkBang slots => MkBang (MkFnFacts absent end slots)
    fill end ((fn, x) :: rest) arr = case checkIndex end.size fn.ordinal of
      Just i => case LArray.exchange arr [<i] x of
        _ # next => fill end rest next
      Nothing => fill end rest arr

export
factAt : FnFacts a -> FnId -> a
factAt (MkFnFacts absent end slots) fn = maybe absent (index1 slots) (checkIndex end.size fn.ordinal)

||| Where a table holds the function of each name.
export
data FnNames = MkFnNames (StrMap FnId)

export
nameTable : List String -> Either NodeReadError FnNames
nameTable = go emptyBound smEmpty
  where
    go : Bound Functions -> StrMap FnId -> List String -> Either NodeReadError FnNames
    go _   rows []              = Right (MkFnNames rows)
    go end rows (name :: names) =
      let (fn, next) = allot end
      in maybe (go next (smInsert name fn rows) names) (const (Left (ErrRepeatedFunction fn))) (smLookup name rows)

export
functionNamed : FnNames -> String -> Either NodeReadError FnId
functionNamed (MkFnNames rows) name = maybe (Left (ErrUnknownFunction name)) Right (smLookup name rows)

export
data Callees : Type where
  MkCallees : FnFacts (Maybe FnSig) -> Callees

export
lookupCallee : FnId -> Callees -> Maybe FnSig
lookupCallee fn (MkCallees rows) = factAt rows fn

SumFields : Type
SumFields = ById Nat (Ranked (Ranked Ty))

export
record VerifyIndex where
  constructor MkVerifyIndex
  callees : Callees
  sumFields : SumFields
  families : ClosureTable
  externals : RustRegistry

public export
graphSignature : FnGraph -> FnSig
graphSignature fg = MkFnSig fg.fnId fg.params fg.retTy

export
signatureAt : VerifyIndex -> FnId -> Maybe FnSig
signatureAt ix fn = lookupCallee fn ix.callees

-- Close every declaration against the complete tables. An edge needs
-- only one lookup even in mutually recursive storage and call families.
declaredTy : VerifyIndex -> Ty -> Either VerifyError ()
declaredTy ix t = case inspectTy (Undeclared (< rankCount ix.families)) declared t () of
  Just () => Right ()
  Nothing => Left (ErrOpenType t)
  where
    declared : Nat -> () -> Maybe ()
    declared sid _ = case atId sid ix.sumFields of
      Just _ => Just ()
      Nothing => Nothing

-- Only the sum identifiers may be sparse. As for definitions, size
-- the dense prefix by population and preserve all higher identifiers.
buildSums : List (Nat, List (List Ty)) -> Either VerifyError SumFields
buildSums sums =
  let n = length sums
  in unrestricted (LArray.withArray [<n] Nothing (fill n sums SM.empty))
  where
    fill : (n : Nat) -> List (Nat, List (List Ty)) -> SM.SortedMap Nat (Ranked (Ranked Ty)) ->
           (1 arr : LArray [<n] (Maybe (Ranked (Ranked Ty)))) ->
           !* (Either VerifyError SumFields)
    fill n [] high arr = case LArray.freeze arr of
      MkBang slots => MkBang (Right (Indexed n slots high))
    fill n ((sid, cs) :: rest) high arr =
      let row = ranked (map ranked cs) in case checkIndex n sid of
        Just i => case LArray.exchange arr [<i] (Just row) of
          Nothing # next => fill n rest high next
          Just _ # next => reject next
        Nothing => case SM.lookup sid high of
          Nothing => fill n rest (SM.insert sid row high) arr
          Just _ => reject arr
      where
        reject : (1 xs : LArray [<n] (Maybe (Ranked (Ranked Ty)))) ->
                 !* (Either VerifyError SumFields)
        reject xs = case LArray.freeze xs of
          MkBang _ => MkBang (Left (ErrDuplicateSum sid))

-- Each signature takes a slot of its own below the next id.
buildSigs : Bound Functions -> List FnSig -> Either VerifyError Callees
buildSigs end sigs =
  unrestricted (LArray.withArray [<end.size] Nothing (fill end sigs))
  where
    fill : (end : Bound Functions) -> List FnSig -> (1 arr : LArray [<end.size] (Maybe FnSig)) ->
           !* (Either VerifyError Callees)
    fill end [] arr = case LArray.freeze arr of
      MkBang slots => MkBang (Right (MkCallees (MkFnFacts Nothing end slots)))
    fill end (sig :: rest) arr = case checkIndex end.size sig.fnId.ordinal of
      Nothing => reject (ErrUnissuedFunction sig.fnId) arr
      Just i => case LArray.exchange arr [<i] (Just sig) of
        Nothing # next => fill end rest next
        Just _ # next => reject (ErrDuplicateFunction sig.fnId) next
      where
        reject : VerifyError -> (1 xs : LArray [<end.size] (Maybe FnSig)) ->
                 !* (Either VerifyError Callees)
        reject err xs = case LArray.freeze xs of
          MkBang _ => MkBang (Left err)

finishIndex : RustRegistry -> List (Nat, List (List Ty)) -> ClosEnv ->
              SumFields -> Either VerifyError Callees ->
              Either VerifyError VerifyIndex
finishIndex imports sums closures fields signatures = do
  sigs <- signatures
  let ix = MkVerifyIndex sigs fields (ranked closures) imports
  checkAll (checkAll (checkAll (declaredTy ix)) . snd) sums
  checkAll (\sig => do
    declaredTy ix sig.resTy
    checkAll (declaredTy ix . fst) sig.argParams) closures
  Right ix

buildIndex : RustRegistry -> List (Nat, List (List Ty)) -> ClosEnv -> Bound Functions -> List FnSig ->
             Either VerifyError VerifyIndex
buildIndex imports sums closures next sigs = case buildSums sums of
  Left err => Left err
  Right fields => finishIndex imports sums closures fields (buildSigs next sigs)

hasEntry : FnId -> VerifyIndex -> Either VerifyError VerifyIndex
hasEntry entry ix = maybe (Left (ErrMissingEntryFn entry)) (const (Right ix)) (signatureAt ix entry)

||| No two signatures or sum definitions can shadow one another.
export
moduleVerifyIndex : RustRegistry -> UIRModule -> Either VerifyError VerifyIndex
moduleVerifyIndex imports m =
  buildIndex imports m.sums m.closures m.nextFn (map graphSignature m.fns) >>= hasEntry m.entry

-- A revision preserves every signature in place. Replacing a body
-- necessarily puts that exact new body in the residual input, in order.
public export
data BodyEdits : (0 keep : FnGraph -> Type) -> List FnGraph -> List FnGraph -> List FnGraph -> Type where
  Unedited : BodyEdits keep [] [] []
  RetainedBody : (0 stable : keep f) -> BodyEdits keep xs ys pending ->
                 BodyEdits keep (f :: xs) (f :: ys) pending
  ReplacedBody : (0 same : graphSignature g = graphSignature f) ->
                 BodyEdits keep xs ys pending -> BodyEdits keep (f :: xs) (g :: ys) (g :: pending)

public export
record BodyRevision (0 keep : FnGraph -> Type) (0 before : List FnGraph) where
  constructor Revised
  bodies : List FnGraph
  pending : List FnGraph
  0 edits : BodyEdits keep before bodies pending

public export
revisedModule : (m : UIRModule) -> BodyRevision keep m.fns -> UIRModule
revisedModule m r = { fns := r.bodies } m

0 signaturesPreserved : BodyEdits keep xs ys todo ->
                        map UOp.Arena.graphSignature ys = map UOp.Arena.graphSignature xs
signaturesPreserved Unedited = Refl
signaturesPreserved (RetainedBody {f} _ rest) = cong (graphSignature f ::) (signaturesPreserved rest)
signaturesPreserved (ReplacedBody same rest) = cong2 (::) same (signaturesPreserved rest)

0 sameIndex : (imports : RustRegistry) -> (m : UIRModule) ->
              (r : BodyRevision keep m.fns) ->
              moduleVerifyIndex imports (revisedModule m r) = moduleVerifyIndex imports m
sameIndex imports (MkUIRModule entry next sums cs fs) (Revised _ _ exact) =
  cong (\sigs => buildIndex imports sums cs next sigs >>= hasEntry entry) (signaturesPreserved exact)

ctorFieldsAt : VerifyIndex -> Nat -> Nat -> Maybe (Ranked Ty)
ctorFieldsAt ix sid cid = atId sid ix.sumFields >>= atRank cid

export
checkSignature : UOpId -> FnSig -> List Ty -> Ty -> CallKind -> Either VerifyError ()
checkSignature uid sig tys ret kind =
  if tys == map Builtin.fst sig.params && ret == sig.retTy then Right ()
  else Left (ErrTypeMismatch uid (TCRCallSigMismatch (MkCallTarget kind sig.fnId)))

checkCall : Callees -> UOpId -> CallTarget -> List Ty -> Ty -> Either VerifyError ()
checkCall targets uid ct tys ret = case lookupCallee ct.callee targets of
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
data Point = AtExit | AtBinding Nat | AtDeclaration Nat Nat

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

checkAllReachesRoot : SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> Ty ->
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
                 then case sig of
                   Nothing => Left (ErrTypeMismatch rn.term (TCRUnownedRegion rn.kind rn.rgnId))
                   Just s@(UpdateBody _) => case bodyResult nodes s of
                     Just ret => Right (InRegion rn.rgnId path rn.rgnId ret)
                     Nothing  => Left (ErrTypeMismatch rn.term (TCRInvalidUpdateBuffer rn.rgnId))
                   Just s => case bodyResult nodes s of
                     Just ret => Right (InRegion rn.rgnId path rn.rgnId ret)
                     Nothing  => Left (ErrTypeMismatch rn.term (TCRUnownedRegion rn.kind rn.rgnId))
                 else Right (InRegion rn.rgnId path parent.destination parent.returns)
      extend (SM.insert rn.rgnId scope verified) scope rs

    walk : Nat -> Scopes -> SS.SortedSet RegionId -> List RegionNode -> RegionId ->
           Either VerifyError Scopes
    walk Z _ _ _ c = Left (ErrCyclicRegionTree c)
    walk (S k) verified seen trail c =
      case SM.lookup c verified of
        Just parent => extend verified parent trail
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

-- These tables belong to one exact body. They witness placement and
-- visibility only. Instruction types and ownership are checked separately.
export
data Schedule : (0 g : FnGraph) -> Type where
  Scheduled : NodeMap -> SM.SortedMap RegionId RegionNode -> Positions -> Scopes -> Bodies -> Schedule g

indexSchedule : ClosureTable -> (g : FnGraph) -> (summary : Measure) ->
                (0 exact : measure 0 0 0 g.nodes = summary) -> Either VerifyError (Schedule g)
indexSchedule families fg summary@(Measured owners _ _) exact = do
  rgnMap  <- buildRgnMap fg.regions SM.empty
  -- Root region must exist with parent = Nothing and kind = RgnFnBody
  case SM.lookup fg.root rgnMap of
    Nothing => Left (ErrMissingRegion fg.root)
    Just rootRn =>
      if rootRn.parent == Nothing && rootRn.kind == RgnFnBody
        then Right ()
        else Left (ErrBadRootRegion fg.root)
  let 0 sized = trans (cong nodeCount (sym exact))
                 (trans (measuredSize 0 0 0 fg.nodes) (plusZeroRightNeutral (length fg.nodes)))
  nodeMap <- buildNodeMap fg (nodeCount summary) sized
  labels <- foldlM declarations SM.empty fg.regions
  yields <- case owners of
    Z => omit (foldlM (valueBody families) labels fg.nodes) labels
           (idleFold (valueBody families) labels (\_, inert => inert families labels)
             fg.nodes (snd (fst (savings 0 0 0 fg.nodes exact) Refl)))
    S _ => foldlM (valueBody families) labels fg.nodes
  let rgnCount = length fg.regions
  slots <- positions nodeMap.count fg.regions
  scopes <- checkAllReachesRoot rgnMap rgnCount fg.root fg.retTy nodeMap yields slots fg.regions
  Right (Scheduled nodeMap rgnMap slots scopes yields)

-- The guard is an ordered source event. A floating integer division is
-- defined only where its divisor is known nonzero. An unchecked demand
-- is malformed IR, not a new source crash.
data DivisorFact
  = LiteralBits Width Integer
  | PassedNonZero
  | SelectedArm (List (Integer, RegionId)) RegionId RegionId

nonzero : DivisorFact -> Bool
nonzero (LiteralBits w n) = nonZeroLiteral (CBits w Unsigned n)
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
  UOp.Switch.apart (dispatch 0 cases def).ordinal arm.ordinal ok (cong (.ordinal) eq)

-- A guard establishes its own result. A literal establishes precisely
-- those unary checks justified by its represented value.
public export
establishesUnary : GuardKind -> UOpNode -> Bool
establishesUnary needed n = case n.instr of
  InstConst c => case (needed, c) of
    (GuardNonZero, CBits w _ v) => nonzero (LiteralBits w v)
    (GuardNonZero, CBig v) => v /= 0
    (GuardFinite, CF64 bits) => isFiniteF64Bits bits
    _ => False
  InstGuard kind _ _ => (needed == GuardNonZero || needed == GuardFinite) && kind == needed
  _ => False

-- Lexical guard facts propagated top-down across the verified region tree
-- in O(N log N) instead of rescanning ancestor spines at each demand.
record GuardFacts where
  constructor MkGuardFacts
  nonZero   : SS.SortedSet UOpId
  finite    : SS.SortedSet UOpId
  knownTags : SS.SortedSet (UOpId, Integer)

emptyGuardFacts : GuardFacts
emptyGuardFacts = MkGuardFacts SS.empty SS.empty SS.empty

recordStmtFact : NodeMap -> GuardFacts -> UOpNode -> GuardFacts
recordStmtFact nodes facts n = case (n.instr, n.src) of
  (InstGuard GuardNonZero _ _, [v]) => {nonZero $= SS.insert v} facts
  (InstGuard GuardFinite  _ _, [v]) => {finite  $= SS.insert v} facts
  (InstGuard GuardTag     _ _, [v, k]) =>
    case (nodeAt v nodes, nodeAt k nodes) of
      (Just tn, Just kn) => case (tn.instr, tn.src, kn.instr) of
        (InstTag, [subj], InstConst (CBits W32 Unsigned i)) =>
          {knownTags $= SS.insert (subj, maskBits W32 i)} facts
        _ => facts
      _ => facts
  _ => facts

record SwitchContext where
  constructor MkSwitchContext
  scrutinee : UOpId
  entryMap  : SM.SortedMap RegionId SwitchFact
  tagInfo   : Maybe (UOpId, Ranked (Ranked Ty), Maybe Integer)
  defArm    : RegionId

buildSwitchContext : VerifyIndex -> NodeMap -> UOpId -> Maybe SwitchContext
buildSwitchContext ix nodes termId = do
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
  Just (MkSwitchContext v entryMap tagInfo def)

applySwitchFacts : Maybe SwitchContext -> RegionId -> GuardFacts -> GuardFacts
applySwitchFacts Nothing _ facts = facts
applySwitchFacts (Just sc) child facts =
  let f1 = case SM.lookup child sc.entryMap of
             Just (SoleKey k)  => if k /= 0 then {nonZero $= SS.insert sc.scrutinee} facts else facts
             Just ExcludesZero => {nonZero $= SS.insert sc.scrutinee} facts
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
checkRecipeGraph : NodeMap -> Positions -> (inventory : List UOpNode) -> (edges : Nat) ->
                   (0 free : Quiet NoRoot 0 edges inventory) -> Either VerifyError ()
checkRecipeGraph nodes slots inventory edges free = case edges of
  Z => omit (finish (foldlM root SS.empty inventory)) ()
         (cong finish (idleFold root SS.empty inert inventory (snd (free Refl))))
  S _ => finish (foldlM root SS.empty inventory)
  where
    finish : Either VerifyError (SS.SortedSet UOpId) -> Either VerifyError ()
    finish (Left err) = Left err
    finish (Right _) = Right ()

    known : SS.SortedSet UOpId -> UOpId -> Bool
    known seen u = SS.contains u seen || isJust (atId u slots) || isNothing (nodeAt u nodes)

    root : SS.SortedSet UOpId -> UOpNode -> Either VerifyError (SS.SortedSet UOpId)
    root seen n = if cycleRoot n then
        foldRecipes inventory (\u => nodeAt u nodes) known ErrCyclicPureDag
                    (\nd, prior => Right (SS.insert nd.nodeId prior)) [n.nodeId] seen
      else Right seen

    0 inert : (n : UOpNode) -> NoRoot n -> root SS.empty n = Right SS.empty
    inert n plain = rewrite plain in Refl

-- Each entry has independent dynamic demands. A scheduled scalar is an
-- established value, never a recipe to re-execute at its consumer.
-- Returns the direct child regions paired with their exact entry guard facts.
checkDemands : Phase -> VerifyIndex -> NodeMap -> Positions -> Bodies -> RegionScope ->
               List UOpNode -> RegionNode -> GuardFacts -> List RegionNode ->
               Either VerifyError (List (RegionNode, GuardFacts))
checkDemands ph ix nodes slots bodies scope inventory rn factsIn kids = do
  let (isoRev, byPos, exitRev) = foldl addChild ([], SM.empty, []) kids
  (_, seen, endFacts, remPending, readyRev) <- foldlM stepStmt (0, SS.empty, factsIn, byPos, []) rn.stmts
  _ <- execute AtExit True seen endFacts rn.term
  let remKids = concatMap (map (, endFacts) . reverse . snd) (SM.toList remPending)
      swCtx = buildSwitchContext ix nodes rn.term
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

    hasNonZero : GuardFacts -> UOpId -> Bool
    hasNonZero facts d =
      maybe False (establishesUnary GuardNonZero) (nodeAt d nodes) || SS.contains d facts.nonZero

    hasFinite : GuardFacts -> UOpId -> Bool
    hasFinite facts d =
      maybe False (establishesUnary GuardFinite) (nodeAt d nodes) || SS.contains d facts.finite

    hasVariant : GuardFacts -> Integer -> UOpId -> Bool
    hasVariant facts c d =
      (case nodeAt d nodes of
         Just n => case n.instr of
           InstCon _ actual _ => cast actual == c
           _ => False
         Nothing => False)
      || SS.contains (d, c) facts.knownTags

    require : GuardFacts -> UOpId -> UOpNode -> Either VerifyError ()
    require facts use n = case (n.instr, n.src) of
      -- Source images must justify the exact constructor before any
      -- transformation can erase its discriminator or move the load.
      (InstField t c _, [v]) => when (ph == PhPreDefunc) $ case atId t ix.sumFields of
        Just ctors => unless (rankCount ctors == 1 || hasVariant facts (cast c) v)
          (Left (ErrTypeMismatch n.nodeId (TCRUnprovedVariant (TSum t) (cast c) v)))
        Nothing => Left (ErrOpenType (TSum t))
      (InstAlu op, [_, d]) =>
        when (aluRequiresNonZero op && not (hasNonZero facts d))
          (Left (ErrTypeMismatch n.nodeId (TCRUnprovedNonZero d use)))
      (InstCast op, [v]) =>
        when (castNeedsFinite op && not (hasFinite facts v))
          (Left (ErrTypeMismatch n.nodeId (TCRUnprovedFinite v use)))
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
      Right (S pos, seen', recordStmtFact nodes facts nd, pending', acc')

record InstructionEnv where
  constructor MkInstructionEnv
  index : VerifyIndex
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
  Nothing => Left (ErrTypeMismatch nd.nodeId (TCRInvalidBufferAccess nd.op tys nd.ty))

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

-- A node already fixes the intrinsic result. Lexical resolution supplies
-- exactly one type per operand before this contextual decision.
checkInstruction : Phase -> InstructionEnv -> Ty -> UOpNode -> List Ty -> Either VerifyError ()
checkInstruction ph env returns nd tys = do
  unless (allowedInPhase ph nd.op) (Left (ErrPhaseViolation ph nd.op nd.nodeId))
  case nd.instr of
    InstConst (CAtom sid cid) => case ctorFieldsAt env.index sid cid of
      Just (RankedBy [] _ _) => Right ()
      _ => Left (ErrTypeMismatch nd.nodeId (TCRNonNullaryAtom (TSum sid) (cast cid)))
    InstConst _ => Right ()
    InstAlu aop =>
      if aluTypesOk aop tys nd.ty then Right ()
      else Left (ErrTypeMismatch nd.nodeId (TCRInvalidAlu aop tys nd.ty))
    InstCast cop =>
      case tys of
        [tIn] => if castTypesOk cop tIn nd.ty then Right ()
                 else Left (ErrTypeMismatch nd.nodeId (TCRInvalidCast cop tys nd.ty))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidCast cop tys nd.ty))
    InstWhere =>
      case tys of
        [TBool, t1, t2] => if t1 == t2 && nd.ty == t1 then Right ()
                           else Left (ErrTypeMismatch nd.nodeId (TCRInvalidWhere tys nd.ty))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidWhere tys nd.ty))
    InstGuard gk cause _ =>
      if guardTypesOk gk cause tys nd.ty then Right ()
      else Left (ErrTypeMismatch nd.nodeId (TCRInvalidGuard gk tys nd.ty))
    InstSwitch arms defR => do
      case tys of
        [st] => if isScrutTyBool st then checkSwitchKeys nd.nodeId st SS.empty arms
                else Left (ErrTypeMismatch nd.nodeId (TCRInvalidSwitchScrutinee tys))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidSwitchScrutinee tys))
      checkAll (\(_, ar) => checkChild env nd.home RgnSwitchArm ar) arms
      checkChild env nd.home RgnSwitchArm defR
    InstCon sid cid kind => do
      let hmask = holeMask kind
      if kind /= StaticCell then Right ()
        else checkAll (\u => case env.resultFor u of
          Just src => if isImmortalVal src then Right ()
            else Left (ErrTypeMismatch nd.nodeId (TCRStaticConDynamicInput u))
          Nothing => Left (ErrMissingNode u)) nd.src
      if hmask /= 0 && not (allowedInPhase ph OpHole)
        then Left (ErrPhaseViolation ph OpHole nd.nodeId)
        else Right ()
      Just (RankedBy allF _ _) <- pure (ctorFieldsAt env.index sid cid)
        | Nothing => Left (ErrTypeMismatch nd.nodeId (TCRUnknownCtor (TSum sid) (cast cid)))
      Just expectedSrc <- pure (initializedTys hmask allF)
        | Nothing => Left (ErrTypeMismatch nd.nodeId (TCRHoleMaskOverflow (TSum sid) (cast cid)))
      if tys == expectedSrc
        then Right ()
        else Left (ErrTypeMismatch nd.nodeId (TCRConFieldMismatch (TSum sid) (cast cid) expectedSrc tys))
    InstField sid cid fidx =>
      case (tys, ctorFieldsAt env.index sid cid >>= atRank fidx) of
        ([TSum s'], Just fty) =>
          if s' == sid && nd.ty == fty then Right ()
          else Left (ErrTypeMismatch nd.nodeId (TCRInvalidFieldProj (TSum sid) (cast cid) tys nd.ty))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidFieldProj (TSum sid) (cast cid) tys nd.ty))
    InstTag =>
      case tys of
        [TSum _] => Right ()
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidTag tys))
    InstLambda _ lamR => checkChild env nd.home RgnLambda lamR
    InstApply =>
      case tys of
        (TClosure cid :: args) => case atRank cid env.index.families of
          Nothing => Left (ErrClosureSigMismatch nd.nodeId cid ClosUndeclaredApply)
          Just sig => unless (args == map fst sig.argParams && nd.ty == sig.resTy)
                         (Left (ErrClosureSigMismatch nd.nodeId cid ClosApplyMismatch))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidApplyTarget tys))
    InstMemoDelay caf memoR => do
      checkChild env nd.home RgnMemo memoR
      unless (memoCapturesOk caf tys) (Left (ErrTypeMismatch nd.nodeId TCRSharedMemoHasCaptures))
    InstMemoForce _ =>
      case tys of
        [TMemo a] => if nd.ty == a then Right ()
                     else Left (ErrTypeMismatch nd.nodeId (TCRInvalidMemoForce tys nd.ty))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidMemoForce tys nd.ty))
    InstArrayBuild rk bR => do
      checkChild env nd.home RgnArrayBody bR
      Just (rank, _) <- pure (arrayBuildOutput nd.ty)
        | Nothing => Left (ErrTypeMismatch nd.nodeId TCRInvalidArrayBuild)
      unless (rk == rank && all (== TInt W64 Signed) tys)
        (Left (ErrTypeMismatch nd.nodeId TCRInvalidArrayBuild))
    InstArrayIndex =>
      case tys of
        (TArray rk elemT :: idxs) =>
          if length idxs == rk && all (== TInt W64 Signed) idxs && nd.ty == elemT && slotElementOk MoveSlot elemT then Right ()
          else Left (ErrTypeMismatch nd.nodeId (TCRInvalidArrayIndex tys nd.ty))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidArrayIndex tys nd.ty))
    InstArrayView outRk =>
      case (tys, nd.ty) of
        (TArray _ elemT :: rest, TArray outRk' elemT') =>
          if outRk == outRk' && elemT == elemT' && slotElementOk MoveSlot elemT && all (== TInt W64 Signed) rest
            then Right ()
            else Left (ErrTypeMismatch nd.nodeId (TCRInvalidArrayView tys nd.ty))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidArrayView tys nd.ty))
    InstRange _ bR => do
      checkChild env nd.home RgnRangeBody bR
      if tys == [TInt W64 Signed]
        then Right ()
        else Left (ErrTypeMismatch nd.nodeId (TCRInvalidRange tys))
    InstReduce _ _ _ => do
      Just red <- pure (viewReduction nd)
        | Nothing => Left (ErrTypeMismatch nd.nodeId (TCRInvalidReduce tys nd.ty))
      checkChild env nd.home RgnReduceBody red.bodyId
      if tys == [TInt W64 Signed, red.accTy] then Right ()
         else Left (ErrTypeMismatch nd.nodeId (TCRInvalidReduce tys nd.ty))
    InstSync _ => Right ()
    InstAlloc kind => do
      unless (allocTypesOk kind tys nd.ty) $
        Left (ErrTypeMismatch nd.nodeId (TCRInvalidAlloc kind tys nd.ty))
      unless (isJust (decidePhaseLe (allocMinPhase kind) ph)) $ Left (ErrPhaseViolation ph nd.op nd.nodeId)
      when (kind == AllocCaf) $ do
        Just (sid, cid) <- pure (cafIdentity env.resultFor nd)
          | Nothing => Left (ErrTypeMismatch nd.nodeId TCRInvalidCafInit)
        unless (map rankedSpine (ctorFieldsAt env.index sid cid) == Just []) $
          Left (ErrTypeMismatch nd.nodeId TCRInvalidCafInit)
    InstLoad => checkAccess nd tys
    InstStore => checkAccess nd tys
    InstExchange _ _ => checkAccess nd tys
    InstArrayUpdate uR => do
      checkChild env nd.home RgnUpdateBody uR
      case tys of
        [TLArray 1 t, TInt W64 Signed] => unless (slotElementOk MoveSlot t) (Left (ErrTypeMismatch nd.nodeId TCRInvalidArrayUpdate))
        _ => Left (ErrTypeMismatch nd.nodeId TCRInvalidArrayUpdate)
    InstShuffle _ =>
      case tys of
        [valT, TInt _ _] =>
          if nd.ty == valT then Right () else Left (ErrTypeMismatch nd.nodeId (TCRInvalidShuffle tys nd.ty))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidShuffle tys nd.ty))
    InstDup =>
      case tys of
        [t] => if isStrictlyLinearTy t
                 then Left (ErrTypeMismatch nd.nodeId (TCRDupStrictlyLinear t))
                 else Right ()
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidDup tys))
    InstDrop dk =>
      case decideDropTyping dk tys of
        Just _  => Right ()
        Nothing => Left (ErrTypeMismatch nd.nodeId (TCRInvalidDrop dk tys))
    InstIsUnique => Right ()
    InstReset mode =>
      case (mode, tys) of
        (ReleaseFields, [TSum _]) => Right ()
        (TakeFields sid cid, TSum s :: _) =>
          if sid == s && isJust (ctorFieldsAt env.index sid cid) then Right ()
          else Left (ErrTypeMismatch nd.nodeId (TCRInvalidReset tys))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidReset tys))
    InstReuse sid cid plan =>
      case (tys, ctorFieldsAt env.index sid cid) of
        (TReuseTok :: fTys, Just (RankedBy expF _ _)) =>
          let keep = reuseMask plan
              holes = reuseHoleMask plan
          in if prim__and_Bits64 keep holes /= 0 || not (isJust (initializedTys keep expF))
               then Left (ErrTypeMismatch nd.nodeId (TCRReuseMaskOverflow (TSum sid) (cast cid)))
               else case initializedTys holes expF of
                 Nothing => Left (ErrTypeMismatch nd.nodeId (TCRReuseMaskOverflow (TSum sid) (cast cid)))
                 Just expPresent =>
                   if fTys == expPresent then Right ()
                   else Left (ErrTypeMismatch nd.nodeId (TCRInvalidReuse (TSum sid) (cast cid) tys))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidReuse (TSum sid) (cast cid) tys))
    InstHole HoleRoot =>
      case (tys, nd.ty) of
        ([], THolePtr holeTy) =>
          if slotElementOk MoveSlot holeTy then Right ()
          else Left (ErrTypeMismatch nd.nodeId (TCRInvalidHoleRoot tys nd.ty))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidHoleRoot tys nd.ty))
    InstHole (HoleField fidx) =>
      case (tys, nd.ty) of
        ([TSum sid], THolePtr holeTy) =>
          if fidx < 64 && slotElementOk MoveSlot holeTy
            then case atId sid env.index.sumFields of
              Just ctors =>
                if any (\fields => atRank fidx fields == Just holeTy) ctors.rankedSpine
                  then Right ()
                  else Left (ErrTypeMismatch nd.nodeId (TCRInvalidHoleField tys nd.ty))
              Nothing => Left (ErrOpenType (TSum sid))
            else Left (ErrTypeMismatch nd.nodeId (TCRInvalidHoleField tys nd.ty))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidHoleField tys nd.ty))
    InstHole HoleFill =>
      case tys of
        [THolePtr a, v] => if a == v then Right ()
                           else Left (ErrTypeMismatch nd.nodeId (TCRInvalidHoleFill tys))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidHoleFill tys))
    InstHole HoleTake =>
      case tys of
        [THolePtr a] => if nd.ty == a then Right ()
                        else Left (ErrTypeMismatch nd.nodeId (TCRInvalidHoleTake tys nd.ty))
        _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidHoleTake tys nd.ty))
    InstFrameOp fk n =>
      unless (frameSignature fk n nd.ty tys)
        (Left (ErrTypeMismatch nd.nodeId (TCRInvalidFrameOp fk tys nd.ty)))
    InstCall fn => checkCall env.index.callees nd.nodeId (MkCallTarget DirectCall fn) tys nd.ty
    InstTailCall fn =>
      checkCall env.index.callees nd.nodeId (MkCallTarget TailCall fn) tys returns
    InstExtCall target => case checkExternal env.index.externals target tys nd.ty of
      Left err => Left (ErrTypeMismatch nd.nodeId (TCRExternal err))
      Right () => case target of
        RustCall _ => checkPrefixes nd.nodeId env.resultFor (zip tys nd.src)
        BuiltinCall _ => Right ()
    InstReturn => case (tys, returns) of
      ([], TUnit) => Right ()
      ([t], result) => unless (t == result) (Left (ErrTypeMismatch nd.nodeId (TCRReturnMismatch t result)))
      _ => Left (ErrTypeMismatch nd.nodeId (TCRReturnArity tys returns))
    InstJump toR => do
      Just target <- pure (env.regionFor toR) | Nothing => Left (ErrMissingRegion toR)
      unless (tys == map argTy target.args) (Left (ErrJumpArgMismatch nd.home toR))
    InstCrash cause _ => unless (crashTypesOk cause tys)
      (Left (ErrTypeMismatch nd.nodeId (TCRInvalidCrash cause tys)))

||| Complete independent structural + type verifier for flat arena graphs.
checkMeasured : Phase -> VerifyIndex -> (fg : FnGraph) -> (summary : Measure) ->
                (0 exact : measure 0 0 0 fg.nodes = summary) -> Either VerifyError ()
checkMeasured ph ix fg summary@(Measured _ edges _) exact = do
  declaredTy ix fg.retTy
  (Scheduled nodeMap rgnMap slots scopes yields) <- indexSchedule ix.families fg summary exact
  checkRecipeGraph nodeMap slots fg.nodes edges (snd (savings 0 0 0 fg.nodes exact))
  -- Check every node (phase, scheduling, types, dominance, isolation, children)
  let env = MkInstructionEnv ix (\u => nodeAt u nodeMap) (\r => SM.lookup r rgnMap)
  checkAll (checkNode nodeMap env scopes slots) fg.nodes
  -- Walk the verified region tree top-down, propagating lexical GuardFacts
  let childrenMap = foldl addParentEdge SM.empty fg.regions
  Just rootRn <- pure (SM.lookup fg.root rgnMap) | Nothing => Left (ErrMissingRegion fg.root)
  walkTree (S (length fg.regions)) nodeMap rgnMap scopes yields slots childrenMap rootRn emptyGuardFacts
  where
    addParentEdge : SM.SortedMap RegionId (List RegionNode) -> RegionNode ->
                    SM.SortedMap RegionId (List RegionNode)
    addParentEdge acc rn = case rn.parent of
      Nothing => acc
      Just p  => SM.insert p (rn :: fromMaybe [] (SM.lookup p acc)) acc

    checkNode : NodeMap -> InstructionEnv ->
                Scopes -> Positions -> UOpNode -> Either VerifyError ()
    checkNode nodeMap env scopes slots nd = do
      declaredTy ix nd.ty
      if opRole nd.op /= RoleTerm && not (floatingRecipe nd) && isNothing (atId nd.nodeId slots)
        then Left (ErrFloatingStmt nd.op nd.nodeId)
        else Right ()
      Just scope <- pure (SM.lookup nd.home scopes) | Nothing => Left (ErrMissingRegion nd.home)
      tys <- operands scope (nd.op == OpArrayIndex || nd.op == OpArrayView) nd.src
      checkInstruction ph env scope.returns nd tys
      where
        -- A view describes how to address its backing. Only a subsequent
        -- index or view consumes that description without storing a pointer.
        operands : RegionScope -> Bool -> List UOpId -> Either VerifyError (List Ty)
        operands _ _ [] = Right []
        operands scope base (s :: rest) = do
          Just sn <- pure (atId s nodeMap) | Nothing => Left (ErrMissingNode s)
          case sn of
            Result src => when (src.op == OpArrayView && not base)
                            (Left (ErrTypeMismatch nd.nodeId TCRArrayViewEscapes))
            Argument _ _ => Right ()
          case visibleAt scope AtExit (defHome sn) of
            Nothing => Left (ErrOperandNotDominating s (defHome sn) nd.home)
            Just _ => map (defTy sn ::) (operands scope False rest)

    checkJump : SM.SortedMap RegionId RegionNode -> Scopes -> Bodies ->
                RegionScope -> RegionId -> Either VerifyError ()
    checkJump regions scopes bodies scope target = do
      Just dest <- pure (SM.lookup target scopes) | Nothing => Left (ErrMissingRegion target)
      Just rn <- pure (SM.lookup target regions) | Nothing => Left (ErrMissingRegion target)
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

    checkRegion : NodeMap -> SM.SortedMap RegionId RegionNode ->
                  Scopes -> Bodies -> Positions ->
                  RegionNode -> GuardFacts -> List RegionNode ->
                  Either VerifyError (List (RegionNode, GuardFacts))
    checkRegion nodeMap rgnMap scopes bodies slots rn factsIn kids = do
      Just scope <- pure (SM.lookup rn.rgnId scopes) | Nothing => Left (ErrMissingRegion rn.rgnId)
      checkAll (declaredTy ix . argTy) rn.args
      checkAll (checkDeclaration rgnMap) rn.decls
      case SM.lookup rn.rgnId bodies of
        Just (TransferTarget owner _ _) =>
          unless (rn.parent == Just owner && isLabelKind rn.kind) missingOwner
        Just (CapturedBody u ps _) => do
          Just alloc <- pure (nodeAt u nodeMap) | Nothing => Left (ErrMissingNode u)
          captures <- operandTypes nodeMap alloc.src
          require (ps ++ map (\t => (t, Owned)) captures)
        Just (IndexBody n _ _) => require (replicate n (TInt W64 Signed, Borrow))
        Just (UpdateBody _) => require [(scope.returns, Owned)]
        Nothing => case rn.kind of
          RgnFnBody => unless (rn.rgnId == fg.root) (Left (ErrBadRootRegion rn.rgnId))
          RgnSwitchArm => require []
          _ => missingOwner
      childWork <- checkDemands ph ix nodeMap slots bodies scope fg.nodes rn factsIn kids
      Just tn <- pure (nodeAt rn.term nodeMap) | Nothing => Left (ErrMissingNode rn.term)
      case tn.instr of
        InstJump toR => checkJump rgnMap scopes bodies scope toR
        _ => Right ()
      Right childWork
      where
        missingOwner : Either VerifyError ()
        missingOwner = Left (ErrTypeMismatch rn.term (TCRUnownedRegion rn.kind rn.rgnId))

        require : List (Ty, OwnershipMode) -> Either VerifyError ()
        require specs = unless (map argSpec rn.args == specs)
          (Left (ErrTypeMismatch rn.term (TCRRegionArgMismatch rn.rgnId)))

        checkDeclaration : SM.SortedMap RegionId RegionNode -> (Nat, RegionId) -> Either VerifyError ()
        checkDeclaration regions (_, dest) = case SM.lookup dest regions of
          Nothing => Left (ErrMissingRegion dest)
          Just child => unless (child.parent == Just rn.rgnId && isLabelKind child.kind)
                          (Left (ErrBadChildRegion rn.rgnId dest))

    walkTree : Nat -> NodeMap -> SM.SortedMap RegionId RegionNode ->
               Scopes -> Bodies -> Positions ->
               SM.SortedMap RegionId (List RegionNode) ->
               RegionNode -> GuardFacts -> Either VerifyError ()
    walkTree Z _ _ _ _ _ _ rn _ = Left (ErrCyclicRegionTree rn.rgnId)
    walkTree (S k) nodeMap rgnMap scopes bodies slots childrenMap rn factsIn = do
      let kids = reverse (fromMaybe [] (SM.lookup rn.rgnId childrenMap))
      childWork <- checkRegion nodeMap rgnMap scopes bodies slots rn factsIn kids
      checkAll (\(c, f) => walkTree k nodeMap rgnMap scopes bodies slots childrenMap c f) childWork

checkFnAt : Phase -> VerifyIndex -> FnGraph -> Either VerifyError ()
checkFnAt ph ix fg = checkMeasured ph ix fg (measure 0 0 0 fg.nodes) Refl

-- Each definition is checked in the same declaration environment.
checkDefinition : Phase -> VerifyIndex -> FnGraph -> Either VerifyError ()
checkDefinition ph ix fg = case checkFnAt ph ix fg of
  Left err => Left (ErrInFunction fg.fnName err)
  Right () => Right ()

-- Keep the original verifier equation as an erased specification.
0 checkFunctions : Phase -> VerifyIndex -> List FnGraph -> Either VerifyError ()
checkFunctions _ _ [] = Right ()
checkFunctions ph ix (fg :: rest) = case checkFnAt ph ix fg of
  Left err => Left (ErrInFunction fg.fnName err)
  Right () => checkFunctions ph ix rest

0 originalOrder : (ph : Phase) -> (ix : VerifyIndex) -> (fs : List FnGraph) ->
                  firstResult (checkDefinition ph ix) fs = checkFunctions ph ix fs
originalOrder ph ix [] = Refl
originalOrder ph ix (fg :: rest) with (checkFnAt ph ix fg)
  _ | Left _ = Refl
  _ | Right () = originalOrder ph ix rest

0 oneDefinition : (p : Phase) -> (ix : VerifyIndex) -> (fg : FnGraph) ->
                  checkDefinition p ix fg = checkFunctions p ix [fg]
oneDefinition p ix fg with (checkFnAt p ix fg)
  _ | Left _ = Refl
  _ | Right () = Refl

0 checkProgram : Phase -> VerifyIndex -> UIRModule -> Either VerifyError ()
checkProgram ph ix m = do
  unless (allowedInPhase ph OpLambda || isNil m.closures) (Left ErrResidualClosures)
  checkFunctions ph ix m.fns

-- The old acceptance discharges only syntactically retained occurrences
-- in the same environment. Even an equal-looking replacement is checked.
0 notAccepted : {0 err : e} -> the (Either e ()) (Left err) = Right () -> Void
notAccepted Refl impossible

-- Different phases can use different diagnostics. The only transport
-- allowed is from a proved success through this edit's retained fact.
export
0 residual : (before : FnGraph -> Either e ()) -> (after : FnGraph -> Either h ()) ->
             {0 keep : FnGraph -> Type} ->
             ((f : FnGraph) -> keep f -> before f = Right () -> after f = Right ()) ->
             BodyEdits keep xs ys todo -> firstResult before xs = Right () ->
             firstResult after todo = firstResult after ys
residual before after preserve Unedited _ = Refl
residual before after preserve (RetainedBody {f} stable rest) ok with (before f) proof paid
  _ | Left _ = void (notAccepted ok)
  _ | Right () = rewrite preserve f stable paid in residual before after preserve rest ok
residual before after preserve (ReplacedBody {f} {g} same rest) ok with (before f)
  _ | Left _ = void (notAccepted ok)
  _ | Right () with (after g)
    _ | Left _ = Refl
    _ | Right () = residual before after preserve rest ok

0 revisionExact : (ph : Phase) -> (ix : VerifyIndex) -> (m : UIRModule) ->
                  (r : BodyRevision keep m.fns) -> checkProgram ph ix m = Right () ->
                  checkFunctions ph ix r.pending = checkProgram ph ix (revisedModule m r)
revisionExact ph ix (MkUIRModule entry next sums cs fs) r ok with (allowedInPhase ph OpLambda || isNil cs)
  _ | False = void (notAccepted ok)
  _ | True = trans (sym (originalOrder ph ix r.pending))
               (trans (residual (checkDefinition ph ix) (checkDefinition ph ix)
                 (\_, _, valid => valid) r.edits (trans (originalOrder ph ix fs) ok))
                 (originalOrder ph ix r.bodies))

export
data LinkedProof : (0 ph : Phase) -> (0 imports : RustRegistry) -> (0 m : UIRModule) -> Type where
  MkLinkedProof : (ix : VerifyIndex) ->
                  (0 indexed : moduleVerifyIndex imports m = Right ix) ->
                  (0 checks : checkProgram ph ix m = Right ()) ->
                  LinkedProof ph imports m

||| The table used by ownership is the one used for linked admission.
export
linkedSignatures : LinkedProof ph imports m -> Callees
linkedSignatures (MkLinkedProof ix _ _) = ix.callees

export
0 revisedSignatures : (m : UIRModule) -> (r : BodyRevision keep m.fns) ->
                      (old : LinkedProof ph imports m) ->
                      (new : LinkedProof ph imports (revisedModule m r)) ->
                      linkedSignatures new = linkedSignatures old
revisedSignatures {imports} m r (MkLinkedProof a old _) (MkLinkedProof b new _) =
  same (trans (sym new) (trans (sameIndex imports m r) old))
  where
    same : {0 u, v : VerifyIndex} ->
           the (Either VerifyError VerifyIndex) (Right u) = Right v -> u.callees = v.callees
    same Refl = Refl

-- A complete scan and a revision use the same ordered checker. Its
-- agreement applies to precisely the rows still owed in this index.
linkRows : (ph : Phase) -> (0 imports : RustRegistry) -> (m : UIRModule) -> (ix : VerifyIndex) ->
           (0 indexed : moduleVerifyIndex imports m = Right ix) ->
           (work : List FnGraph) -> (0 exact : checkFunctions ph ix work = checkProgram ph ix m) ->
           Either VerifyError (LinkedProof ph imports m)
linkRows ph imports m ix indexed work exact with (firstResult (checkDefinition ph ix) work) proof answer
  _ | Left err = Left err
  _ | Right () = Right (MkLinkedProof ix indexed
      (trans (sym (trans (originalOrder ph ix work) exact)) answer))

||| Transport one revision without rebuilding the unchanged declaration
||| index. A phase, order, signature or import change cannot take this path.
export
checkRevision : (ph : Phase) -> (0 imports : RustRegistry) -> (m : UIRModule) ->
                LinkedProof ph imports m -> (r : BodyRevision keep m.fns) ->
                Either VerifyError (LinkedProof ph imports (revisedModule m r))
checkRevision ph imports m (MkLinkedProof ix indexed checks) r =
  linkRows ph imports (revisedModule m r) ix (trans (sameIndex imports m r) indexed)
           r.pending (revisionExact ph ix m r checks)

export
checkIndexed : (ph : Phase) -> (imports : RustRegistry) -> (m : UIRModule) -> (ix : VerifyIndex) ->
               (0 indexed : moduleVerifyIndex imports m = Right ix) ->
               Either VerifyError (LinkedProof ph imports m)
checkIndexed ph imports m ix indexed with (allowedInPhase ph OpLambda || isNil m.closures) proof ok
  _ | False = Left ErrResidualClosures
  _ | True = linkRows ph imports m ix indexed m.fns (rewrite ok in Refl)

export
checkLinked : (ph : Phase) -> (imports : RustRegistry) -> (m : UIRModule) ->
              Either VerifyError (LinkedProof ph imports m)
checkLinked ph imports m with (moduleVerifyIndex imports m) proof eq
  _ | Left err = Left err
  _ | Right ix = checkIndexed ph imports m ix eq

export
data VerifiedFn : (0 ph : Phase) -> (0 tenv : TypeEnv) -> (0 cenv : ClosEnv) -> (0 sigs : List FnSig) -> Type where
  MkVerifiedFn : (0 ix : VerifyIndex) -> (fg : FnGraph) ->
                 (0 indexed : buildIndex noImports (map (\sm => (sm.sumId, sm.ctors)) tenv.sums) cenv (spanning (.fnId) emptyBound sigs) sigs = Right ix) ->
                 (0 checked : checkFunctions ph ix [fg] = Right ()) -> VerifiedFn ph tenv cenv sigs

export
(.graph) : VerifiedFn ph tenv cenv sigs -> FnGraph
(.graph) (MkVerifiedFn _ fg _ _) = fg

export
verifyFn : (ph : Phase) -> (tenv : TypeEnv) -> (closures : ClosEnv) -> (sigs : List FnSig) ->
           FnGraph -> Either VerifyError (VerifiedFn ph tenv closures sigs)
verifyFn ph tenv closures sigs fg = do
  unless (allowedInPhase ph OpLambda || isNil closures) (Left ErrResidualClosures)
  go
  where
    single : (ix : VerifyIndex) ->
             (0 indexed : buildIndex noImports (map (\sm => (sm.sumId, sm.ctors)) tenv.sums) closures (spanning (.fnId) emptyBound sigs) sigs = Right ix) ->
             Either VerifyError (VerifiedFn ph tenv closures sigs)
    single ix indexed with (checkDefinition ph ix fg) proof ok
      _ | Left err = Left err
      _ | Right () = Right (MkVerifiedFn ix fg indexed (trans (sym (oneDefinition ph ix fg)) ok))

    go : Either VerifyError (VerifiedFn ph tenv closures sigs)
    go with (buildIndex noImports (map (\sm => (sm.sumId, sm.ctors)) tenv.sums) closures (spanning (.fnId) emptyBound sigs) sigs) proof indexed
      _ | Left err = Left err
      _ | Right ix = do
        checkAll (\sig => do
          declaredTy ix sig.retTy
          checkAll (declaredTy ix . fst) sig.params) sigs
        case signatureAt ix fg.fnId of
          Just sig => unless (sig == graphSignature fg) (Left (ErrDuplicateFunction fg.fnId))
          Nothing => Right ()
        single ix indexed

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
||| is specific to an executable or library and is checked by admitSource.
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
  | ErrDuplicateLabel String
  | ErrProgramEntryNeedsNoArgs String

public export
Eq AdmitError where
  ErrAdmitVerify a             == ErrAdmitVerify b             = a == b
  ErrDuplicateLabel a          == ErrDuplicateLabel b          = a == b
  ErrProgramEntryNeedsNoArgs a == ErrProgramEntryNeedsNoArgs b = a == b
  _                            == _                            = False

public export
Show AdmitError where
  show (ErrAdmitVerify e)             = show e
  show (ErrDuplicateLabel name)       = "duplicate function name @" ++ name ++ " in UIRModule"
  show (ErrProgramEntryNeedsNoArgs n) = "program entry @" ++ n ++ " requires arguments"

||| Only programs enter through a nullary call. Libraries keep the parameter
||| and result types of the first export, checked against the ABI at emission.
export
imageEntry : ImageKind -> FnId -> (a -> FnGraph) -> Maybe a -> Either AdmitError a
imageEntry _ entry _ Nothing = Left (ErrAdmitVerify (ErrMissingEntryFn entry))
imageEntry ProgramImage _ graph (Just fn) =
  if null (graph fn).params then Right fn else Left (ErrProgramEntryNeedsNoArgs (graph fn).fnName)
imageEntry (LibraryImage _) _ _ (Just fn) = Right fn

||| Two functions with one label would become one symbol for the linker.
export
distinctLabels : List FnGraph -> Either AdmitError ()
distinctLabels = go SS.empty
  where
    go : SS.SortedSet String -> List FnGraph -> Either AdmitError ()
    go _ [] = Right ()
    go seen (f :: fs) =
      if SS.contains f.fnName seen then Left (ErrDuplicateLabel f.fnName) else go (SS.insert f.fnName seen) fs

||| Both lowering and replay use the actual import registry and the same
||| function index for resolving the entry, calls and closure families.
export
data SourceGraph : (0 imports : RustRegistry) -> Type where
  Admitted : ImageKind -> String -> FnGraph -> VerifiedModule PhPreDefunc imports -> SourceGraph imports

export
(.product) : SourceGraph imports -> ImageKind
(.product) (Admitted p _ _ _) = p

export
(.origin) : SourceGraph imports -> String
(.origin) (Admitted _ name _ _) = name

export
(.entryFn) : SourceGraph imports -> FnGraph
(.entryFn) (Admitted _ _ entry _) = entry

export
(.input) : SourceGraph imports -> VerifiedModule PhPreDefunc imports
(.input) (Admitted _ _ _ m) = m

export
admitSource : (imports : RustRegistry) -> ImageKind -> String -> UIRModule ->
              Either AdmitError (SourceGraph imports)
admitSource imports product source m with (moduleVerifyIndex imports m) proof indexed
  _ | Left e = Left (ErrAdmitVerify e)
  _ | Right ix = do
    distinctLabels m.fns
    entry <- imageEntry product m.entry id (find (\f => f.fnId == m.entry) m.fns)
    Right linked <- pure (checkIndexed PhPreDefunc imports m ix indexed)
      | Left e => Left (ErrAdmitVerify e)
    Right (Admitted product source entry (MkVerifiedModule m linked))
