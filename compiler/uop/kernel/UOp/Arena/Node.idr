-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat instructions, their intrinsic constraints and typed operand views.
module UOp.Arena.Node

import Control.Monad.Identity
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.Vect
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import public UOp.Id
import UOp.Literal
import UOp.Op
import UOp.Types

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

public export
Eq UOpNode where
  a == b = a.nodeId == b.nodeId
        && a.ty     == b.ty
        && a.home   == b.home
        && a.src    == b.src
        && a.instr  == b.instr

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
