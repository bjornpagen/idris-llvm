-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat arena representation, typed scoped
||| hash-consing builder, total lowering from intrinsically typed IR, full
||| structural/type verifier, and post-memory Perceus linear ownership checker.
module UOp.Arena

import Array
import Concurrent.Parallel
import Control.Applicative.Const
import Control.Monad.Identity
import Data.Bits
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
import public UOp.Switch

%hide Linear.Notation.(.)
%default total

public export
UOpId : Type
UOpId = Nat

public export
RegionId : Type
RegionId = Nat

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
  InstBarrier : MemScope -> Instruction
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
  InstCall : String -> Instruction
  InstTailCall : String -> Instruction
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
instructionOp (InstBarrier _) = OpBarrier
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
  InstBarrier s1 == InstBarrier s2 = s1 == s2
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
intrinsicResult (InstBarrier _) = Just TUnit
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
operandCount (InstBarrier _) = Just 0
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

arityOf : (a : Maybe Nat) -> (ss : List UOpId) -> Dec (fromMaybe (length ss) a = length ss)
arityOf Nothing _ = Yes Refl
arityOf (Just k) ss = decNat k (length ss)

public export
readNode : UOpId -> Ty -> RegionId -> List UOpId -> Instruction -> Either String UOpNode
readNode u t h ss i = case arityOf (operandCount i) ss of
  No _ => Left "incorrect operand count"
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
           Right {a = String} (BindNode u a h ss i p l) = Right (BindNode u b h ss i q r)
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
traverseRegionEdges : Applicative f => (child, target : RegionId -> f RegionId) ->
                      UOpNode -> f UOpNode
traverseRegionEdges _ target (BindNode u t h xs (InstJump r) ty ar) =
  (\p => BindNode u t h xs (InstJump p) ty ar) <$> target r
traverseRegionEdges f _ (BindNode u t h xs (InstSwitch arms d) ty ar) =
  (\as, z => BindNode u t h xs (InstSwitch as z) ty ar) <$> traverseArms f arms <*> f d
traverseRegionEdges f _ (BindNode u t h xs (InstLambda cid r) ty ar) =
  (\p => BindNode u t h xs (InstLambda cid p) ty ar) <$> f r
traverseRegionEdges f _ (BindNode u t h xs (InstMemoDelay caf r) ty ar) =
  (\p => BindNode u t h xs (InstMemoDelay caf p) ty ar) <$> f r
traverseRegionEdges f _ (BindNode u t h xs (InstArrayBuild rank r) ty ar) =
  (\p => BindNode u t h xs (InstArrayBuild rank p) ty ar) <$> f r
traverseRegionEdges f _ (BindNode u t h xs (InstArrayUpdate r) ty ar) =
  (\p => BindNode u t h xs (InstArrayUpdate p) ty ar) <$> f r
traverseRegionEdges f _ (BindNode u t h xs (InstRange ax r) ty ar) =
  (\p => BindNode u t h xs (InstRange ax p) ty ar) <$> f r
traverseRegionEdges f _ (BindNode u t h xs (InstReduce ac fp r) ty ar) =
  (\p => BindNode u t h xs (InstReduce ac fp p) ty ar) <$> f r
traverseRegionEdges _ _ n = pure n

public export
traverseNodeRegions : Applicative f => (RegionId -> f RegionId) -> UOpNode -> f UOpNode
traverseNodeRegions f = traverseRegionEdges f f

public export
mapNodeRegions : (RegionId -> RegionId) -> UOpNode -> UOpNode
mapNodeRegions f n = runIdentity (traverseNodeRegions (Id . f) n)

public export
viewNode : UOpNode -> (Ty, List UOpId, Instruction)
viewNode n = (n.ty, n.src, n.instr)

export
nodeRefRegions : UOpNode -> List RegionId
nodeRefRegions n = runConst (traverseNodeRegions (\r => MkConst [r]) n)

export
childRegionsOfNode : UOpNode -> List RegionId
childRegionsOfNode n = runConst (traverseRegionEdges (\r => MkConst [r]) pure n)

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

||| Direct and tail transfers have the same callee identity.
public export
directCallee : UOpNode -> Maybe String
directCallee n = case n.instr of
  InstCall name => Just name
  InstTailCall name => Just name
  _ => Nothing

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

||| A declaration sits between statements. Repeated offsets preserve lexical
||| order, including for a block whose only executable action is its exit.
public export
orderedSpine : RegionNode -> Either String (List SpineItem)
orderedSpine r = go r.decls r.stmts 0 []
  where
    go : List (Nat, RegionId) -> List UOpId -> Nat -> List SpineItem -> Either String (List SpineItem)
    go [] ss _ acc = Right (reverseOnto (map Execute ss) acc)
    go ds@((at, k) :: rest) ss i acc =
      if at == i then go rest ss i (Declare k :: acc)
      else case ss of
        [] => Left ("invalid declaration offset in region " ++ show r.rgnId)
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
    shift : Nat -> Nat -> List Nat -> List Nat -> List (Nat, RegionId) -> List (Nat, RegionId)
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

public export
record FnGraph where
  constructor MkFnGraph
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
regionCapacity : FnGraph -> Nat
regionCapacity fg = foldl (\m, r => max m (S r.rgnId)) (S fg.root) fg.regions

public export
foldDefinitions : (a -> UOpId -> Ty -> a) -> a -> FnGraph -> a
foldDefinitions step z g =
  foldl (\n, r => foldl (\m, a => step m a.argId a.argTy) n r.args)
        (foldl (\n, u => step n u.nodeId u.ty) z g.nodes) g.regions

public export
definitionCapacity : FnGraph -> Nat
definitionCapacity = foldDefinitions (\n, u, _ => max n (S u)) 0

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
  a == b = a.fnName  == b.fnName
        && a.retTy   == b.retTy
        && a.root    == b.root
        && a.nodes   == b.nodes
        && a.regions == b.regions

||| A closure ID is a slot in the source module's signature table.
||| Only modules before defunctionalization may carry these declarations.
public export
record UIRModule where
  constructor MkUIRModule
  entryName : String
  sums      : List (Nat, List (List Ty))
  closures  : ClosEnv
  fns       : List FnGraph

public export
Eq UIRModule where
  a == b = a.entryName == b.entryName && a.sums == b.sums &&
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
public export
record StridedView where
  constructor MkStridedView
  base    : UOpId
  offset  : UOpId
  origins : List UOpId
  extents : List UOpId
  strides : List UOpId

export
viewLayout : UOpNode -> Maybe StridedView
viewLayout (BindNode _ _ _ xs (InstArrayView rank) _ count) = Just (layout xs count)
  where
    layout : (ids : List UOpId) -> (0 exact : S (S (rank + rank)) = length ids) -> StridedView
    layout [] Refl impossible
    layout [_] Refl impossible
    layout (buf :: off :: rest) _ =
      let (es, ss) = splitAt rank rest in MkStridedView buf off [] es ss
viewLayout _ = Nothing

export
attachParent : StridedView -> Maybe StridedView -> StridedView
attachParent v Nothing = v
attachParent v (Just p) = {base := p.base, origins := v.origins ++ (p.offset :: p.origins)} v

public export
data IndexAddress = Address UOpId (List UOpId) (List (UOpId, UOpId))

export
indexAddress : Maybe StridedView -> UOpId -> List UOpId -> Either String IndexAddress
indexAddress (Just v) _ indices = do
  unless (length indices == length v.strides) (Left "array_index rank mismatch")
  pure (Address v.base (v.offset :: v.origins) (zip indices v.strides))
indexAddress Nothing buf [] = Right (Address buf [] [])
indexAddress Nothing buf [i] = Right (Address buf [i] [])
indexAddress Nothing buf _ = Left ("buffer v" ++ show buf ++ " needs an explicit strided view")

public export
recipeNode : UOpId -> RegionId -> PureKey -> UOpNode
recipeNode u r (PKConst c) = allocatedNode u (constTy c) r [] (InstConst c)
recipeNode u r (PKAlu op t xs {size}) = allocatedNode u t r xs (InstAlu op) {arity = size}
recipeNode u r (PKCast op t x) = allocatedNode u t r [x] (InstCast op)
recipeNode u r (PKWhere t c a b) = allocatedNode u t r [c,a,b] InstWhere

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

public export
finishRegionState : RegionNode -> BuildState -> BuildState
finishRegionState rn st = finishRegionWithScopes (popScope st.scopes) rn st

public export
finishRegionRestoreScopes : ScopedTable -> RegionNode -> BuildState -> BuildState
finishRegionRestoreScopes = finishRegionWithScopes

public export
allocNode : Ty -> RegionId -> (ss : List UOpId) -> (ins : Instruction) ->
            {auto 0 arity : Fits ins ss} -> BuildState -> (UOpId, BuildState)
allocNode t r ss ins {arity} (MkBuildState nn nr ns rs sc) =
  (nn, MkBuildState (S nn) nr (allocatedNode nn t r ss ins {arity} :: ns) rs sc)

emitConsed : RegionId -> PureKey -> BuildState -> (UOpId, Bool, BuildState)
emitConsed r key st = case lookupScope key st.scopes of
  Just u => (u, False, st)
  Nothing =>
    let u = st.nextNode
    in (u, False, { nextNode := S u, nodesRev $= (recipeNode u r key ::),
                    scopes $= insertScope key u } st)

-- The internal intern operation can leave the builder unchanged or add
-- exactly the requested recipe. Only the erased state is observable here.
public export
0 recipeState : RegionId -> PureKey -> BuildState -> BuildState
recipeState r k st = snd (snd (emitConsed r k st))

export
0 onRecipeState : (r : RegionId) -> (k : PureKey) -> (st : BuildState) ->
                  (p : BuildState -> Type) -> p st ->
                  p (MkBuildState (S st.nextNode) st.nextRgn (recipeNode st.nextNode r k :: st.nodesRev)
                                  st.rgnsRev (insertScope k st.nextNode st.scopes)) ->
                  p (recipeState r k st)
onRecipeState r k (MkBuildState nn nr ns rs sc) p hit miss with (lookupScope k sc)
  _ | Just _ = hit
  _ | Nothing = miss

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
      (us, envRest, st2) = allocParamsEnv rest ({nextNode := S u} st)
  in (MkBlockArg u t m :: us, ECons u envRest, st2)

public export
allocUniform : OwnershipMode -> (ts : List Ty) -> BuildState ->
               (List BlockArg, Env ts UOpId, BuildState)
allocUniform _ [] st = ([], ENil, st)
allocUniform m (t :: ts) st =
  let u = st.nextNode
      (us, envRest, st2) = allocUniform m ts ({nextNode := S u} st)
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

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SCall fv fnName resTy args k) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode resTy r us (InstCall fnName) st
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

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SMemoForce a thunk k) st =
    let ut = lookupVar vEnv thunk
        (u, st1) = allocNode a r [ut] (InstMemoForce (MkLoc "" 0 0)) st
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

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SBarrier sc k) st =
    let (u, st1) = allocNode TUnit r [] (InstBarrier sc) st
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

  lowerRegionBody r jEnv lEnv vEnv stmtsRev (SReuse tok sid cid mask _ fields k) st =
    let ut = lookupVar vEnv tok
        us = lookupAllVars vEnv fields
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

  lowerRegionBody r _ _ vEnv stmtsRev (TTailCall fv fnName args) st =
    let us = lookupAllVars vEnv args
        (u, st1) = allocNode TUnit r us (InstTailCall fnName) st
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
  let rid = initBuild.nextRgn
      st0 = enterRegionState initBuild
      (pIds, pEnv, st1) = allocParamsEnv fn.params st0
      (bStmts, bTerm, st2) = lowerRegionBody rid ENil ENil pEnv [] fn.body st1
      rNode = regionFromSpine rid Nothing RgnFnBody pIds bStmts bTerm
      st3 = finishRegionState rNode st2
  in MkFnGraph fn.fnName fn.retTy rid (reverse st3.nodesRev) (reverse st3.rgnsRev)

-- Lookup helpers

public export
lookupNode : UOpId -> List UOpNode -> Maybe UOpNode
lookupNode _ [] = Nothing
lookupNode u (n :: ns) = if n.nodeId == u then Just n else lookupNode u ns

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
  | ErrOpenType Ty
  | ErrResidualClosures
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
  | ErrTypeMismatch UOpId String
  | ErrClosureSigMismatch UOpId Nat String

public export
Eq VerifyError where
  ErrInFunction f a == ErrInFunction g b = f == g && a == b
  ErrDuplicateFunction f == ErrDuplicateFunction g = f == g
  ErrResidualClosures == ErrResidualClosures = True
  ErrOpenType a == ErrOpenType b = a == b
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
  ErrTypeMismatch u1 s1 == ErrTypeMismatch u2 s2 = u1 == u2 && s1 == s2
  ErrClosureSigMismatch u1 c1 s1 == ErrClosureSigMismatch u2 c2 s2 = u1 == u2 && c1 == c2 && s1 == s2
  _ == _ = False

public export
Show VerifyError where
  show (ErrInFunction fn err) = "@" ++ fn ++ ": " ++ show err
  show (ErrDuplicateFunction fn) = "duplicate function name @" ++ fn ++ " in UIRModule"
  show ErrResidualClosures = "closure declarations after defunctionalization"
  show (ErrOpenType t) = "undeclared sum or closure in " ++ show t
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
  show (ErrTypeMismatch u msg) = "type error at v" ++ show u ++ ": " ++ msg
  show (ErrClosureSigMismatch u cid msg) = "closure #" ++ show cid ++ " signature mismatch at v" ++ show u ++ ": " ++ msg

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
record ById a where
  constructor Indexed
  count : Nat
  slots : Vector count (Maybe a)
  high  : SM.SortedMap UOpId a

atId : UOpId -> ById a -> Maybe a
atId k (Indexed n slots high) = case checkIndex n k of
  Just i => index1 slots i
  Nothing => SM.lookup k high

NodeMap : Type
NodeMap = ById Definition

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
  Just _ => Left (ErrTypeMismatch u "region body has multiple owners")
  Nothing => Right (SM.insert body sig seen)

declarations : Bodies -> RegionNode -> Either VerifyError Bodies
declarations seen r = go 0 0 r.decls seen
  where
    size : Nat
    size = length r.stmts

    go : Nat -> Nat -> List (Nat, RegionId) -> Bodies -> Either VerifyError Bodies
    go _ _ [] acc = Right acc
    go prev ordinal ((pos, dest) :: ds) acc = do
      unless (prev <= pos && pos <= size) (Left (ErrBadChildRegion r.rgnId dest))
      more <- bindBody r.term dest (TransferTarget r.rgnId pos ordinal) acc
      go pos (S ordinal) ds more

valueBody : ClosureTable -> Bodies -> UOpNode -> Either VerifyError Bodies
valueBody families seen nd = case nd.instr of
  InstLambda cid body => case atRank cid families of
    Nothing => Left (ErrClosureSigMismatch nd.nodeId cid "undeclared lambda")
    Just sig => bindBody nd.nodeId body (CapturedBody nd.nodeId sig.argParams sig.resTy) seen
  InstMemoDelay _ body => case nd.ty of
    TMemo t => bindBody nd.nodeId body (CapturedBody nd.nodeId [] t) seen
    _ => Left (ErrTypeMismatch nd.nodeId "memo needs a delayed result")
  InstReduce step _ body => bindBody nd.nodeId body (IndexBody 1 step.stateTy nd.nodeId) seen
  InstRange _ body => bindBody nd.nodeId body (IndexBody 1 TUnit nd.nodeId) seen
  InstArrayBuild _ body => case arrayBuildOutput nd.ty of
    Just (rank, t) => bindBody nd.nodeId body (IndexBody rank t nd.nodeId) seen
    _ => Left (ErrTypeMismatch nd.nodeId "array build needs an array result")
  InstArrayUpdate body => case nd.src of
    [buf, _] => bindBody nd.nodeId body (UpdateBody buf) seen
    _ => Left (ErrTypeMismatch nd.nodeId "array update needs a buffer and index")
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
    paid (InstBarrier _) _ _ = (\_, _ => Refl, Refl)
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
      let k = defId v in case checkIndex n k of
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
Positions = ById Nat

positions : Nat -> List RegionNode -> Either VerifyError Positions
positions n rs = unrestricted (LArray.withArray [<n] Nothing (fill n rs [] 0 SM.empty))
  where
    fill : (n : Nat) -> List RegionNode -> List UOpId -> Nat ->
           SM.SortedMap UOpId Nat -> (1 arr : LArray [<n] (Maybe Nat)) ->
           !* (Either VerifyError Positions)
    fill n [] [] _ high arr = case LArray.freeze arr of
      MkBang slots => MkBang (Right (Indexed n slots high))
    fill n (r :: rs) [] _ high arr = fill n rs r.stmts 0 high arr
    fill n rs (u :: us) i high arr = case checkIndex n u of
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
  if not (represents ty k) then Left (ErrTypeMismatch u ("switch key " ++ show k ++ " outside " ++ show ty))
  else if SS.contains k seen then Left (ErrDuplicateSwitchKey u k)
  else checkSwitchKeys u ty (SS.insert k seen) ks
  where
    represents : Ty -> Integer -> Bool
    represents TBool x = x == 0 || x == 1
    represents (TInt w s) x = interpBits w s x == x
    represents TChar x = isUnicodeScalar x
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
public export
Callees : Type
Callees = SM.SortedMap String FnSig

export
record VerifyIndex where
  constructor MkVerifyIndex
  callees : Callees
  sumFields : ById (Ranked (Ranked Ty))
  families : ClosureTable
  externals : RustRegistry

public export
graphSignature : FnGraph -> FnSig
graphSignature fg = MkFnSig fg.fnName fg.params fg.retTy

export
signatureAt : VerifyIndex -> String -> Maybe FnSig
signatureAt ix name = SM.lookup name ix.callees

-- Close every declaration against the complete tables. An edge needs
-- only one lookup even in mutually recursive storage and call families.
declaredTy : VerifyIndex -> Ty -> Either VerifyError ()
declaredTy ix t = case inspectTy (Undeclared known) declared t () of
  Just () => Right ()
  Nothing => Left (ErrOpenType t)
  where
    known : Nat -> Bool
    known cid = cid < rankCount ix.families

    declared : Nat -> () -> Maybe ()
    declared sid _ = case atId sid ix.sumFields of
      Just _ => Just ()
      Nothing => Nothing

-- Only the sum identifiers may be sparse. As for definitions, size
-- the dense prefix by population and preserve all higher identifiers.
buildSums : List (Nat, List (List Ty)) -> Either VerifyError (ById (Ranked (Ranked Ty)))
buildSums sums =
  let n = length sums
  in unrestricted (LArray.withArray [<n] Nothing (fill n sums SM.empty))
  where
    fill : (n : Nat) -> List (Nat, List (List Ty)) -> SM.SortedMap Nat (Ranked (Ranked Ty)) ->
           (1 arr : LArray [<n] (Maybe (Ranked (Ranked Ty)))) ->
           !* (Either VerifyError (ById (Ranked (Ranked Ty))))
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
                 !* (Either VerifyError (ById (Ranked (Ranked Ty))))
        reject xs = case LArray.freeze xs of
          MkBang _ => MkBang (Left (ErrDuplicateSum sid))

buildSigs : (a -> FnSig) -> Callees -> List a -> Either VerifyError Callees
buildSigs signature acc [] = Right acc
buildSigs signature acc (d :: rest) =
  let sig = signature d in case SM.lookup sig.fnName acc of
    Just _ => Left (ErrDuplicateFunction sig.fnName)
    Nothing => buildSigs signature (SM.insert sig.fnName sig acc) rest

finishIndex : RustRegistry -> List (Nat, List (List Ty)) -> ClosEnv ->
              ById (Ranked (Ranked Ty)) -> Either VerifyError Callees ->
              Either VerifyError VerifyIndex
finishIndex imports sums closures fields signatures = do
  sigs <- signatures
  let ix = MkVerifyIndex sigs fields (ranked closures) imports
  checkAll (checkAll (checkAll (declaredTy ix)) . snd) sums
  checkAll (\sig => do
    declaredTy ix sig.resTy
    checkAll (declaredTy ix . fst) sig.argParams) closures
  Right ix

buildIndex : RustRegistry -> List (Nat, List (List Ty)) -> ClosEnv -> (a -> FnSig) -> List a ->
             Either VerifyError VerifyIndex
buildIndex imports sums closures signature decls = case buildSums sums of
  Left err => Left err
  Right fields => finishIndex imports sums closures fields (buildSigs signature SM.empty decls)

||| No two signatures or sum definitions can shadow one another.
export
moduleVerifyIndex : RustRegistry -> UIRModule -> Either VerifyError VerifyIndex
moduleVerifyIndex imports m = buildIndex imports m.sums m.closures graphSignature m.fns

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
revisedModule m r = MkUIRModule m.entryName m.sums m.closures r.bodies

0 signaturesPreserved : BodyEdits keep xs ys todo ->
                        map UOp.Arena.graphSignature ys = map UOp.Arena.graphSignature xs
signaturesPreserved Unedited = Refl
signaturesPreserved (RetainedBody {f} _ rest) = cong (graphSignature f ::) (signaturesPreserved rest)
signaturesPreserved (ReplacedBody same rest) = cong2 (::) same (signaturesPreserved rest)

-- This projection exists only in proofs. The executable index walks
-- the source directly and never allocates a list of signatures.
0 projectedSigs : (acc : Callees) -> (fs : List FnGraph) ->
                  buildSigs UOp.Arena.graphSignature acc fs =
                    buildSigs Prelude.id acc (map UOp.Arena.graphSignature fs)
projectedSigs acc [] = Refl
projectedSigs acc (f :: fs) with (SM.lookup (graphSignature f).fnName acc)
  _ | Just _ = Refl
  _ | Nothing = projectedSigs (SM.insert f.fnName (graphSignature f) acc) fs

0 sameIndex : (imports : RustRegistry) -> (m : UIRModule) ->
              (r : BodyRevision keep m.fns) ->
              moduleVerifyIndex imports (revisedModule m r) = moduleVerifyIndex imports m
sameIndex imports (MkUIRModule name sums cs fs) (Revised rows todo exact)
    with (buildSums sums)
  _ | Left _ = Refl
  _ | Right table =
    cong (finishIndex imports sums cs table)
      (trans (projectedSigs SM.empty rows)
        (trans (cong (buildSigs id SM.empty) (signaturesPreserved exact))
               (sym (projectedSigs SM.empty fs))))

ctorFieldsAt : VerifyIndex -> Nat -> Nat -> Maybe (Ranked Ty)
ctorFieldsAt ix sid cid = atId sid ix.sumFields >>= atRank cid

export
checkSignature : UOpId -> FnSig -> List Ty -> Maybe Ty -> String -> Either VerifyError ()
checkSignature uid sig tys mRet kind =
  let retOk = case mRet of Nothing => True; Just r => r == sig.retTy
  in if tys == map Builtin.fst sig.params && retOk then Right ()
     else Left (ErrTypeMismatch uid (kind ++ " @" ++ sig.fnName ++ " signature mismatch"))

checkCall : Callees -> UOpId -> String -> List Ty -> Maybe Ty -> String -> Either VerifyError ()
checkCall targets uid nm tys mRet kind = case SM.lookup nm targets of
  Just sig => checkSignature uid sig tys mRet kind
  Nothing => Left (ErrTypeMismatch uid ("unknown callee @" ++ nm))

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
  returns : Maybe Ty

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
  Nothing => Left (ErrTypeMismatch u "indexed body has no scheduled owner")
entryPoint _ _ = Right AtExit

checkAllReachesRoot : SM.SortedMap RegionId RegionNode -> Nat -> RegionId -> Ty ->
                      NodeMap -> Bodies -> Positions -> List RegionNode -> Either VerifyError Scopes
checkAllReachesRoot rgnMap rgnCount root retTy nodes yields slots =
  goAll (SM.insert root (InRegion root [] root (Just retTy)) SM.empty)
  where
    extend : Scopes -> RegionScope -> List RegionNode -> Either VerifyError Scopes
    extend verified _ [] = Right verified
    extend verified parent (rn :: rs) = do
      let sig = SM.lookup rn.rgnId yields
      site <- entryPoint slots sig
      let path = if isIsolatedKind rn.kind then [] else (parent.here, site) :: parent.inherited
          scope = if isValueSubRgnKind rn.kind
                     then InRegion rn.rgnId path rn.rgnId (sig >>= bodyResult nodes)
                     else InRegion rn.rgnId path parent.destination parent.returns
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
  UOp.Switch.apart (dispatch 0 cases def) arm ok eq

-- A guard establishes its own result. A literal establishes precisely
-- those unary checks justified by its represented value.
public export
establishesUnary : GuardKind -> UOpNode -> Bool
establishesUnary needed n = case n.instr of
  InstConst c => case (needed, c) of
    (GuardNonZero, CBits w _ v) => nonzero (LiteralBits w v)
    (GuardFinite, CF64 bits) => isFiniteF64Bits bits
    _ => False
  InstGuard kind _ _ => (needed == GuardNonZero || needed == GuardFinite) && kind == needed
  _ => False

-- A statement or switch establishes a fact only until the point
-- where the use leaves its parent. Captures see no later statements.
data Requirement = Numeric GuardKind | Variant Nat Nat

guardedAt : Requirement -> NodeMap -> SM.SortedMap RegionId RegionNode ->
            RegionScope -> RegionNode -> Point -> UOpId -> Bool
guardedAt needed nodes regions scope rn point d =
  maybe False established (nodeAt d nodes) ||
  outer rn.rgnId scope.inherited || prior 0 point rn.stmts
  where
    established : UOpNode -> Bool
    established n = case needed of
      Numeric k => establishesUnary k n
      Variant _ c => case n.instr of
        InstCon _ actual _ => c == actual
        _ => False

    tagOfSubject : UOpId -> Bool
    tagOfSubject u = case nodeAt u nodes of
      Just t => t.instr == InstTag && t.src == [d]
      Nothing => False

    establishes : UOpNode -> Bool
    establishes n = case (needed, n.instr, n.src) of
      (Numeric k, InstGuard a _ _, [v]) => k == a && v == d
      (Variant _ c, InstGuard GuardTag _ _, [v,k]) => tagOfSubject v &&
        case map (.instr) (nodeAt k nodes) of
          Just (InstConst (CBits W32 Unsigned i)) => maskBits W32 i == cast c
          _ => False
      _ => False

    prior : Nat -> Point -> List UOpId -> Bool
    prior _ _ [] = False
    prior i stop (u :: us) = before i stop &&
      (maybe False establishes (nodeAt u nodes) || prior (S i) stop us)

    -- A declaration is not a switch transfer. Only the actual exit
    -- can tell us which constructors or divisors reach this region.
    selected : Point -> RegionId -> RegionNode -> Bool
    selected AtExit child parent = case map viewNode (nodeAt parent.term nodes) of
      Just (_, [v], InstSwitch arms def) => case needed of
        Numeric GuardNonZero => v == d && (def == child || any ((== child) . snd) arms)
                                && nonzero (SelectedArm arms def child)
        Variant size c => tagOfSubject v && armCtor size child arms def == Just c
        _ => False
      _ => False
    selected _ _ _ = False

    outer : RegionId -> List (RegionId, Point) -> Bool
    outer _ [] = False
    outer child ((p, stop) :: ps) = case SM.lookup p regions of
      Nothing => False
      Just parent => selected stop child parent || outer p ps || prior 0 stop parent.stmts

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
checkDemands : Phase -> VerifyIndex -> NodeMap -> SM.SortedMap RegionId RegionNode ->
               Positions -> RegionScope -> List UOpNode -> RegionNode -> Either VerifyError ()
checkDemands ph ix nodes regions slots scope inventory rn = do
  (_, seen) <- foldlM statement (0, SS.empty) rn.stmts
  _ <- execute AtExit True seen rn.term
  Right ()
  where
    Seen : Type
    Seen = SS.SortedSet UOpId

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

    require : Point -> UOpId -> UOpNode -> Either VerifyError ()
    require site use n = case (n.instr, n.src) of
      -- Source images must justify the exact constructor before any
      -- transformation can erase its discriminator or move the load.
      (InstField t c _, [v]) => when (ph == PhPreDefunc) $ case atId t ix.sumFields of
        Just ctors => unless (rankCount ctors == 1 || guardedAt (Variant (rankCount ctors) c) nodes regions scope rn site v)
          (Left (ErrTypeMismatch n.nodeId ("constructor " ++ show t ++ "." ++ show c ++
                   " not established for projection of v" ++ show v)))
        Nothing => Left (ErrOpenType (TSum t))
      (InstAlu op, [_, d]) =>
        when (aluRequiresNonZero op && not (guardedAt (Numeric GuardNonZero) nodes regions scope rn site d))
          (Left (ErrTypeMismatch n.nodeId ("divisor v" ++ show d ++ " not established nonzero at demand v" ++ show use)))
      (InstCast op, [v]) =>
        when (castNeedsFinite op && not (guardedAt (Numeric GuardFinite) nodes regions scope rn site v))
          (Left (ErrTypeMismatch n.nodeId ("unproved finite input v" ++ show v ++ " at demand v" ++ show use)))
      _ => Right ()

    execute : Point -> Bool -> Seen -> UOpId -> Either VerifyError Seen
    execute site terminal seen u = do
      Just n <- pure (nodeAt u nodes) | Nothing => Left (ErrMissingNode u)
      unless (n.home == rn.rgnId) (Left (ErrTypeMismatch u ("wrong scheduled region r" ++ show rn.rgnId)))
      unless (terminal == (opRole n.op == RoleTerm))
             (Left (if terminal then ErrNonTerminatorAsTerm n.op u else ErrTerminatorInStmts n.op u))
      live <- case dropWhile (ready site seen) n.src of
        [] => Right seen
        rest => foldRecipes inventory fetch (ready site) (\v => ErrUseBeforeDef u v rn.rgnId)
                   (\v, prev => require site u v $> SS.insert v.nodeId prev) rest seen
      require site u n
      Right live

    statement : (Nat, Seen) -> UOpId -> Either VerifyError (Nat, Seen)
    statement (pos, seen) u = map (S pos,) (execute (AtBinding pos) False seen u)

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
  Nothing => Left (ErrTypeMismatch nd.nodeId
    (opName nd.op ++ " cannot access " ++ show tys ++ " with result " ++ show nd.ty))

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
    Left (ErrTypeMismatch call ("Rust prefix v" ++ show n ++ " not established for buffer v" ++ show buf))
  checkPrefixes call fetch rest
checkPrefixes call _ [(TBuffer, _)] = Left (ErrTypeMismatch call "missing Rust buffer length")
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
checkInstruction : Phase -> InstructionEnv -> Maybe Ty -> UOpNode -> List Ty -> Either VerifyError ()
checkInstruction ph env returns nd tys = do
  unless (allowedInPhase ph nd.op) (Left (ErrPhaseViolation ph nd.op nd.nodeId))
  case nd.instr of
    InstConst (CAtom sid cid) => case ctorFieldsAt env.index sid cid of
      Just (RankedBy [] _ _) => Right ()
      _ => Left (ErrTypeMismatch nd.nodeId ("atom " ++ show sid ++ "." ++ show cid ++ " requires a nullary constructor"))
    InstConst _ => Right ()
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
    InstGuard gk cause _ =>
      if guardTypesOk gk cause tys nd.ty then Right ()
      else Left (ErrTypeMismatch nd.nodeId ("bad guard types for " ++ show gk))
    InstSwitch arms defR => do
      case tys of
        [st] => if isScrutTyBool st then checkSwitchKeys nd.nodeId st SS.empty arms
                else Left (ErrTypeMismatch nd.nodeId "switch scrutinee must be int/bool/char")
        _ => Left (ErrTypeMismatch nd.nodeId "switch expects 1 scrutinee")
      checkAll (\(_, ar) => checkChild env nd.home RgnSwitchArm ar) arms
      checkChild env nd.home RgnSwitchArm defR
    InstCon sid cid kind => do
      let hmask = holeMask kind
      if kind /= StaticCell then Right ()
        else checkAll (\u => case env.resultFor u of
          Just src => if isImmortalVal src then Right ()
            else Left (ErrTypeMismatch nd.nodeId ("static constructor depends on dynamic v" ++ show u))
          Nothing => Left (ErrMissingNode u)) nd.src
      if hmask /= 0 && not (allowedInPhase ph OpHole)
        then Left (ErrPhaseViolation ph OpHole nd.nodeId)
        else Right ()
      Just (RankedBy allF _ _) <- pure (ctorFieldsAt env.index sid cid)
        | Nothing => Left (ErrTypeMismatch nd.nodeId "unknown sum/ctor in con")
      Just expectedSrc <- pure (initializedTys hmask allF)
        | Nothing => Left (ErrTypeMismatch nd.nodeId "hole mask exceeds constructor arity")
      if tys == expectedSrc
        then Right ()
        else Left (ErrTypeMismatch nd.nodeId
             ("constructor " ++ show sid ++ "." ++ show cid ++
              " expects " ++ show expectedSrc ++ " -> " ++ show (TSum sid) ++
              ", got " ++ show tys ++ " -> " ++ show nd.ty ++
              " from " ++ show nd.src))
    InstField sid cid fidx =>
      case (tys, ctorFieldsAt env.index sid cid >>= atRank fidx) of
        ([TSum s'], Just fty) =>
          if s' == sid && nd.ty == fty then Right ()
          else Left (ErrTypeMismatch nd.nodeId "field projection type mismatch")
        _ => Left (ErrTypeMismatch nd.nodeId "invalid field projection")
    InstTag =>
      case tys of
        [TSum _] => Right ()
        _ => Left (ErrTypeMismatch nd.nodeId "tag expects sum")
    InstLambda _ lamR => checkChild env nd.home RgnLambda lamR
    InstApply =>
      case tys of
        (TClosure cid :: args) => case atRank cid env.index.families of
          Nothing => Left (ErrClosureSigMismatch nd.nodeId cid "undeclared application")
          Just sig => unless (args == map fst sig.argParams && nd.ty == sig.resTy)
                         (Left (ErrClosureSigMismatch nd.nodeId cid "application differs from declaration"))
        _ => Left (ErrTypeMismatch nd.nodeId "apply expects closure")
    InstMemoDelay caf memoR => do
      checkChild env nd.home RgnMemo memoR
      unless (memoCapturesOk caf tys) (Left (ErrTypeMismatch nd.nodeId "shared memo cannot have local captures"))
    InstMemoForce _ =>
      case tys of
        [TMemo a] => if nd.ty == a then Right ()
                     else Left (ErrTypeMismatch nd.nodeId "memo_force return mismatch")
        _ => Left (ErrTypeMismatch nd.nodeId "memo_force expects memo")
    InstArrayBuild rk bR => do
      checkChild env nd.home RgnArrayBody bR
      Just (rank, _) <- pure (arrayBuildOutput nd.ty)
        | Nothing => Left (ErrTypeMismatch nd.nodeId "invalid array_build result")
      unless (rk == rank && all (== TInt W64 Signed) tys)
        (Left (ErrTypeMismatch nd.nodeId "array_build rank/extents mismatch"))
    InstArrayIndex =>
      case tys of
        (TArray rk elemT :: idxs) =>
          if length idxs == rk && all (== TInt W64 Signed) idxs && nd.ty == elemT && slotElementOk MoveSlot elemT then Right ()
          else Left (ErrTypeMismatch nd.nodeId "array_index rank/elem mismatch")
        _ => Left (ErrTypeMismatch nd.nodeId "array_index expects TArray")
    InstArrayView outRk =>
      case (tys, nd.ty) of
        (TArray _ elemT :: rest, TArray outRk' elemT') =>
          if outRk == outRk' && elemT == elemT' && slotElementOk MoveSlot elemT && all (== TInt W64 Signed) rest
            then Right ()
            else Left (ErrTypeMismatch nd.nodeId "array_view rank/stride mismatch")
        _ => Left (ErrTypeMismatch nd.nodeId "array_view type mismatch")
    InstRange _ bR => do
      checkChild env nd.home RgnRangeBody bR
      if tys == [TInt W64 Signed]
        then Right ()
        else Left (ErrTypeMismatch nd.nodeId "range expects i64 extent and unit result")
    InstReduce _ _ _ => do
      Just red <- pure (viewReduction nd)
        | Nothing => Left (ErrTypeMismatch nd.nodeId "invalid reduction step, arity or result")
      checkChild env nd.home RgnReduceBody red.bodyId
      if tys == [TInt W64 Signed, red.accTy] then Right ()
         else Left (ErrTypeMismatch nd.nodeId "reduce expects (i64, acc)")
    InstBarrier _ => Right ()
    InstAlloc kind => do
      unless (allocTypesOk kind tys nd.ty) $
        Left (ErrTypeMismatch nd.nodeId ("invalid allocation " ++ allocKindName kind ++ " " ++ show tys ++ " -> " ++ show nd.ty))
      when (kind == AllocCaf) $ do
        when (phaseOrd ph < phaseOrd PhPostArrays) $ Left (ErrPhaseViolation ph nd.op nd.nodeId)
        Just (sid, cid) <- pure (cafIdentity env.resultFor nd)
          | Nothing => Left (ErrTypeMismatch nd.nodeId "caf requires a constant atom initializer")
        unless (map rankedSpine (ctorFieldsAt env.index sid cid) == Just []) $
          Left (ErrTypeMismatch nd.nodeId "caf initializer must be nullary")
    InstLoad => checkAccess nd tys
    InstStore => checkAccess nd tys
    InstExchange _ _ => checkAccess nd tys
    InstArrayUpdate uR => do
      checkChild env nd.home RgnUpdateBody uR
      case tys of
        [TLArray 1 t, TInt W64 Signed] => unless (slotElementOk MoveSlot t) (Left (ErrTypeMismatch nd.nodeId "invalid array update element or result"))
        _ => Left (ErrTypeMismatch nd.nodeId "array_update expects (larr, i64)")
    InstShuffle _ =>
      case tys of
        [valT, TInt _ _] =>
          if nd.ty == valT then Right () else Left (ErrTypeMismatch nd.nodeId "shuffle result type must match value")
        _ => Left (ErrTypeMismatch nd.nodeId "shuffle expects (val, laneOrMask)")
    InstDup => Right ()
    InstDrop dk =>
      case dropInputError dk tys of
        Nothing => Right ()
        Just why => Left (ErrTypeMismatch nd.nodeId why)
    InstIsUnique => Right ()
    InstReset mode =>
      case (mode, tys) of
        (ReleaseFields, [TSum _]) => Right ()
        (TakeFields sid cid, TSum s :: _) =>
          if sid == s && isJust (ctorFieldsAt env.index sid cid) then Right ()
          else Left (ErrTypeMismatch nd.nodeId "unpack constructor does not belong to cell")
        _ => Left (ErrTypeMismatch nd.nodeId "invalid reset operands or result")
    InstReuse sid cid plan =>
      case (tys, ctorFieldsAt env.index sid cid) of
        (TReuseTok :: fTys, Just (RankedBy expF _ _)) =>
          if not (isJust (initializedTys (reuseMask plan) expF))
            then Left (ErrTypeMismatch nd.nodeId "reuse mask exceeds constructor arity")
            else if fTys == expF then Right ()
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
        [THolePtr a, v] => if a == v then Right ()
                           else Left (ErrTypeMismatch nd.nodeId "hole.fill type mismatch")
        _ => Left (ErrTypeMismatch nd.nodeId "hole.fill expects (THolePtr a, a)")
    InstHole HoleTake =>
      case tys of
        [THolePtr a] => if nd.ty == a then Right ()
                        else Left (ErrTypeMismatch nd.nodeId "hole.take type mismatch")
        _ => Left (ErrTypeMismatch nd.nodeId "hole.take expects THolePtr a")
    InstFrameOp fk n =>
      unless (frameSignature fk n nd.ty tys)
        (Left (ErrTypeMismatch nd.nodeId ("invalid frame." ++ frameKindName fk ++ " signature")))
    InstCall nm => checkCall env.index.callees nd.nodeId nm tys (Just nd.ty) "call"
    InstTailCall nm =>
      checkCall env.index.callees nd.nodeId nm tys returns "tail_call"
    InstExtCall target => case checkExternal env.index.externals target tys nd.ty of
      Left msg => Left (ErrTypeMismatch nd.nodeId msg)
      Right () => case target of
        RustCall _ => checkPrefixes nd.nodeId env.resultFor (zip tys nd.src)
        BuiltinCall _ => Right ()
    InstReturn => case (tys, returns) of
      ([], Nothing) => Right ()
      ([], Just TUnit) => Right ()
      ([t], result) => unless (maybe True (== t) result) (Left (ErrTypeMismatch nd.nodeId "return type != region result"))
      _ => Left (ErrTypeMismatch nd.nodeId "return does not match region result")
    InstJump toR => do
      Just target <- pure (env.regionFor toR) | Nothing => Left (ErrMissingRegion toR)
      unless (tys == map argTy target.args) (Left (ErrJumpArgMismatch nd.home toR))
    InstCrash cause _ => unless (crashTypesOk cause tys)
      (Left (ErrTypeMismatch nd.nodeId ("invalid operand for " ++ crashCauseName cause)))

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
  -- Check every region (params, stmts causal order, terminator, jumps)
  checkAll (checkRegion nodeMap rgnMap scopes yields slots) fg.regions
  where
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
                            (Left (ErrTypeMismatch nd.nodeId "array view escapes its backing"))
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
                  Scopes -> Bodies -> Positions -> RegionNode -> Either VerifyError ()
    checkRegion nodeMap rgnMap scopes bodies slots rn = do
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
        Just (UpdateBody _) => case scope.returns of
          Just t => require [(t, Owned)]
          Nothing => Left (ErrTypeMismatch rn.term "update body needs a typed buffer")
        Nothing => case rn.kind of
          RgnFnBody => unless (rn.rgnId == fg.root) (Left (ErrBadRootRegion rn.rgnId))
          RgnSwitchArm => require []
          _ => missingOwner
      checkDemands ph ix nodeMap rgnMap slots scope fg.nodes rn
      Just tn <- pure (nodeAt rn.term nodeMap) | Nothing => Left (ErrMissingNode rn.term)
      case tn.instr of
        InstJump toR => checkJump rgnMap scopes bodies scope toR
        _ => Right ()
      where
        missingOwner : Either VerifyError ()
        missingOwner = Left (ErrTypeMismatch rn.term ("unowned " ++ rgnKindName rn.kind ++ " region r" ++ show rn.rgnId))

        require : List (Ty, OwnershipMode) -> Either VerifyError ()
        require specs = unless (map argSpec rn.args == specs)
          (Left (ErrTypeMismatch rn.term "region argument signature mismatch"))

        checkDeclaration : SM.SortedMap RegionId RegionNode -> (Nat, RegionId) -> Either VerifyError ()
        checkDeclaration regions (_, dest) = case SM.lookup dest regions of
          Nothing => Left (ErrMissingRegion dest)
          Just child => unless (child.parent == Just rn.rgnId && isLabelKind child.kind)
                          (Left (ErrBadChildRegion rn.rgnId dest))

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
revisionExact ph ix (MkUIRModule name sums cs fs) r ok with (allowedInPhase ph OpLambda || isNil cs)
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

-- Compiler scheduling policy. Group independent function summaries into
-- pieces of up to 256 rows. The reactor grants capacity and drains each
-- submission before its caller consumes the ordered result.
public export
functionBatch : Bits32
functionBatch = 255

-- Consume the independent measurements at the matching source position.
-- A failed row is returned once. No zipped graph or success list is built.
measures : List FnGraph -> List Measure
measures fs = mapChunks functionBatch (\f => measure Z Z Z f.nodes) fs

0 splitMeasurements : {0 a,b : Measure} -> {0 xs,ys : List Measure} ->
                      a :: xs = b :: ys -> (a = b, xs = ys)
splitMeasurements Refl = (Refl, Refl)

measuredRows : Phase -> VerifyIndex -> (work : List FnGraph) -> (batch : List Measure) ->
               (0 exact : measures work = batch) -> Either VerifyError ()
measuredRows _ _ [] [] _ = Right ()
measuredRows _ _ [] (_ :: _) Refl impossible
measuredRows _ _ (_ :: _) [] Refl impossible
measuredRows ph ix (f :: fs) (cost :: rest) exact =
  case checkMeasured ph ix f cost (fst (splitMeasurements exact)) of
    Left err => Left (ErrInFunction f.fnName err)
    Right () => measuredRows ph ix fs rest (snd (splitMeasurements exact))

0 inOrder : (ph : Phase) -> (ix : VerifyIndex) -> (fs : List FnGraph) ->
            measuredRows ph ix fs (measures fs) Refl = firstResult (checkDefinition ph ix) fs
inOrder ph ix [] = Refl
inOrder ph ix (f :: fs) with (checkFnAt ph ix f)
  _ | Left _ = Refl
  _ | Right () = inOrder ph ix fs

-- A complete scan and a revision use the same ordered checker. Its
-- agreement applies to precisely the rows still owed in this index.
linkRows : (ph : Phase) -> (0 imports : RustRegistry) -> (m : UIRModule) -> (ix : VerifyIndex) ->
           (0 indexed : moduleVerifyIndex imports m = Right ix) ->
           (work : List FnGraph) -> (0 exact : checkFunctions ph ix work = checkProgram ph ix m) ->
           Either VerifyError (LinkedProof ph imports m)
linkRows ph imports m ix indexed [] exact = Right (MkLinkedProof ix indexed (sym exact))
linkRows ph imports m ix indexed (f :: fs) exact with (measuredRows ph ix (f :: fs) (measures (f :: fs)) Refl) proof answer
  _ | Left err = Left err
  _ | Right () = Right (MkLinkedProof ix indexed
      (trans (sym (trans (inOrder ph ix (f :: fs))
                         (trans (originalOrder ph ix (f :: fs)) exact))) answer))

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
data VerifiedFn : Type where
  MkVerifiedFn : (0 ph : Phase) -> (0 ix : VerifyIndex) -> (fg : FnGraph) ->
                 (0 checked : checkFunctions ph ix [fg] = Right ()) -> VerifiedFn

export
(.graph) : VerifiedFn -> FnGraph
(.graph) (MkVerifiedFn _ _ fg _) = fg

export
verifyFn : Phase -> TypeEnv -> ClosEnv -> List FnSig -> FnGraph -> Either VerifyError VerifiedFn
verifyFn ph tenv closures sigs fg = do
  unless (allowedInPhase ph OpLambda || isNil closures) (Left ErrResidualClosures)
  ix <- buildIndex noImports (map (\sm => (sm.sumId, sm.ctors)) tenv.sums) closures id sigs
  checkAll (\sig => do
    declaredTy ix sig.retTy
    checkAll (declaredTy ix . fst) sig.params) sigs
  case signatureAt ix fg.fnName of
    Just sig => unless (sig == graphSignature fg) (Left (ErrDuplicateFunction fg.fnName))
    Nothing => Right ()
  single ix
  where
    single : VerifyIndex -> Either VerifyError VerifiedFn
    single ix with (checkDefinition ph ix fg) proof ok
      _ | Left err = Left err
      _ | Right () = Right (MkVerifiedFn ph ix fg (trans (sym (oneDefinition ph ix fg)) ok))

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
  | ErrShallowResetNotUnique UOpId UOpId | ErrShallowResetUnknownTag UOpId UOpId
  | ErrDropTokenNotNonNull UOpId UOpId | ErrUnshareOnKnownUnique UOpId UOpId | ErrUnshareNotShared UOpId UOpId
  | ErrReuseKnownNonNullBadTok UOpId UOpId
  | ErrUnverifiedCredit UOpId String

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
  show (ErrUnverifiedCredit u why) = "unverified credit at v" ++ show u ++ " " ++ why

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

||| Only programs enter through a nullary call. Libraries keep the parameter
||| and result types of the first export, checked against the ABI at emission.
export
imageEntry : ImageKind -> String -> (a -> List (Ty, OwnershipMode)) -> Maybe a -> Either String a
imageEntry _ "" _ _ = Left "missing entry name"
imageEntry _ name _ Nothing = Left ("missing entry function @" ++ name)
imageEntry ProgramImage name params (Just fn) =
  case params fn of
    [] => Right fn
    _ => Left ("program entry @" ++ name ++ " requires arguments")
imageEntry (LibraryImage _) _ _ (Just fn) = Right fn

||| Both lowering and replay use the actual import registry and the same
||| function index for resolving the entry, calls and closure families.
export
data SourceGraph : (0 imports : RustRegistry) -> Type where
  Admitted : ImageKind -> String -> VerifiedModule PhPreDefunc imports -> SourceGraph imports

export
(.product) : SourceGraph imports -> ImageKind
(.product) (Admitted p _ _) = p

export
(.origin) : SourceGraph imports -> String
(.origin) (Admitted _ name _) = name

export
(.input) : SourceGraph imports -> VerifiedModule PhPreDefunc imports
(.input) (Admitted _ _ m) = m

export
admitSource : (imports : RustRegistry) -> ImageKind -> String -> UIRModule ->
              Either String (SourceGraph imports)
admitSource imports product source m with (moduleVerifyIndex imports m) proof indexed
  _ | Left e = Left (show e)
  _ | Right ix = do
    _ <- imageEntry product m.entryName (.params) (signatureAt ix m.entryName)
    Right linked <- pure (checkIndexed PhPreDefunc imports m ix indexed)
      | Left e => Left (show e)
    Right (Admitted product source (MkVerifiedModule m linked))
