-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tail-call promotion, Tail Recursion Modulo Cons (TRMC via
||| `OpHole` and a loop label), associative/commutative accumulator loop lowering
||| (`AccumLoop` over closed `AccumOp` + `BuiltinSym`, zero string comparisons),
||| and self-recursive `OpTailCall` -> a loop label with `OpJump` promotion in flat
||| O(N + E) `Linear.ST` (`STTables`).
module UOp.Pass.Tail

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Borrow
import UOp.Pass.InlineGraph
import UOp.Pass.Ordered
import UOp.Pass.STTables
import public UOp.Pass.TailLoop
import public UOp.Pass.TailTrmc

%hide Prelude.(>>)
%default total

-- Tail pass statistics

public export
record TailStats where
  constructor MkTailStats
  tailCallsMarked   : Nat
  selfLoopsLowered  : Nat
  trmcLoopsLowered  : Nat
  accumLoopsLowered : Nat

public export
Eq TailStats where
  a == b = a.tailCallsMarked   == b.tailCallsMarked
        && a.selfLoopsLowered  == b.selfLoopsLowered
        && a.trmcLoopsLowered  == b.trmcLoopsLowered
        && a.accumLoopsLowered == b.accumLoopsLowered

public export
Show TailStats where
  show s = "TailStats{musttail=" ++ show s.tailCallsMarked
        ++ ", selfLoops=" ++ show s.selfLoopsLowered
        ++ ", trmc=" ++ show s.trmcLoopsLowered
        ++ ", accum=" ++ show s.accumLoopsLowered ++ "}"

-- 1. Trailing `Call + Return` -> `OpTailCall` promotion

buildFnSigMap : List FnGraph -> StrMap (FnGraph, Nat) -> StrMap (FnGraph, Nat)
buildFnSigMap [] acc = acc
buildFnSigMap (fg :: rest) acc =
  let acc1 = case smLookup fg.fnName acc of
               Just _  => acc
               Nothing => smInsert fg.fnName (fg, fg.paramCount) acc
  in buildFnSigMap rest acc1

calleeCompatibleMap : StrMap (FnGraph, Nat) -> Ty -> UOpNode -> Bool
calleeCompatibleMap sigMap callerRet callNd =
  case callNd.instr of
    InstCall nm => compatible nm
    _ => False
  where
    compatible : String -> Bool
    compatible nm = case smLookup nm sigMap of
      Just (callee, arity) => callee.retTy == callerRet && length callNd.src == arity
      Nothing => False

lastElem : List a -> Maybe a
lastElem [] = Nothing
lastElem [x] = Just x
lastElem (_ :: xs) = lastElem xs

-- An empty join returning its sole owned parameter is the same exit.
-- Cache each answer, marking a pending chain false so cycles never qualify.
returnsValueST : STFnArena s -> STNatMap s Bool -> List RegionNode -> Instruction -> ST s Bool
returnsValueST arena seen rs InstReturn = pure True
returnsValueST arena seen (_ :: rs) (InstJump j) = do
  Nothing <- lookupNatMap seen j | Just result => pure result
  insertNatMap seen j False
  Just join <- lookupRegionST arena j | Nothing => pure False
  let (RgnJoin, [MkBlockArg p _ Owned], [], []) =
        (join.kind, join.args, join.decls, join.stmts) | _ => pure False
  Just exit <- lookupNodeST arena join.term | Nothing => pure False
  let True = exit.src == [p] | False => pure False
  result <- returnsValueST arena seen rs exit.instr
  insertNatMap seen j result
  pure result
returnsValueST _ _ _ _ = pure False

markTailCallsInFnST : StrMap (FnGraph, Nat) -> FnGraph -> ST s FnGraph
markTailCallsInFnST sigMap fg0 =
  ifST (not (any (\n => n.op == OpCall) fg0.nodes)) (pure fg0) $ do
    arena   <- loadFnArenaST fg0
    nCap0   <- readSTRef arena.nextNode
    rCap0   <- readSTRef arena.nextRgn
    let nCap = max 1 nCap0
    let rCap = max 1 rCap0
    uses      <- countNodeUsesTableST nCap fg0.nodes
    fnRetBS   <- computeFnRetRgnsST arena.rgnMap fg0.regions rCap
    seen      <- newSTNatMap 4
    removedBS <- newSTBitSet nCap
    hasRemRef <- newSTRef False
    forEachST fg0.regions (\rn0 => do
      isFr <- testBitST fnRetBS rn0.rgnId
      whenST isFr $ do
        mRn <- lookupRegionST arena rn0.rgnId
        whenJustST mRn (\rn => do
          mTerm <- lookupNodeST arena rn.term
          whenJustST mTerm (\termNd =>
            case termNd.src of
              [retVal] => do
                True <- returnsValueST arena seen fg0.regions termNd.instr | False => pure ()
                uCnt <- readIdTableOr uses retVal 0
                whenST (lastElem rn.stmts == Just retVal && uCnt == 1) $ do
                  mCall <- lookupNodeST arena retVal
                  whenJustST mCall (\callNd =>
                    whenST (calleeCompatibleMap sigMap fg0.retTy callNd) $ do
                      InstCall nm <- pure callNd.instr | _ => pure ()
                      putNodeST arena (mkTermNode termNd.nodeId termNd.home callNd.src (InstTailCall nm)).node
                      setBitST removedBS retVal
                      writeSTRef hasRemRef True)
              _ => pure ())))
    hasRem <- readSTRef hasRemRef
    ifST hasRem (compactFnArenaST arena removedBS) (freezeFnArenaST arena)

export
exposeTailCalls : UIRModule -> UIRModule
exposeTailCalls mod = runST (\s => do
  let sigMap = buildFnSigMap mod.fns smEmpty
  outVec <- newSTVec (max 4 (length mod.fns))
  forEachST mod.fns (\fg => do
    fg1 <- case retainAddressed mod sigMap fg of
      Just joined => pure joined
      Nothing => markTailCallsInFnST {s} sigMap fg
    _ <- pushSTVec outVec fg1
    pure ())
  fns' <- toListSTVec outVec
  pure ({ fns := fns' } mod))

-- Machine accumulators consume the same license to merge and pad as
-- scheduled reductions. Big integers instead use the runtime's exact ops.
wordIdentity : Width -> Signedness -> AluOp -> Maybe Integer
wordIdentity w s alu = do
  ac <- case alu of
    AluAdd => Just AcAdd
    AluMul => Just AcMul
    AluMin => Just AcMin
    AluMax => Just AcMax
    AluAnd => Just AcAnd
    AluOr  => Just AcOr
    AluXor => Just AcXor
    _ => Nothing
  let step = MkScalarStep ac (TInt w s) ReduceInt
  case mergeIdentity (foldPermission step fpContractStrict) of
    Just AddZero => Just 0
    Just NoBits  => Just 0
    Just MulOne  => Just 1
    Just AllBits => Just (maskBits w (-1))
    Just DomainMin => Just (if s == Signed then widthSignBit w else 0)
    Just DomainMax => Just ((if s == Signed then widthSignBit w else widthMod w) - 1)
    _ => Nothing

export
data AccumOp : Type where
  WordAccum : (w : Width) -> (s : Signedness) -> (alu : AluOp) -> (bits : Integer) ->
              (0 valid : wordIdentity w s alu = Just bits) -> {0 binary : aluArity alu = 2} -> AccumOp
  AccBigAdd : AccumOp
  AccBigMul : AccumOp

export
Eq AccumOp where
  WordAccum w s a _ _ == WordAccum v t b _ _ = w == v && s == t && a == b
  AccBigAdd == AccBigAdd = True
  AccBigMul == AccBigMul = True
  _ == _ = False

export
isBigAccum : AccumOp -> Bool
isBigAccum (WordAccum _ _ _ _ _) = False
isBigAccum _ = True

export
accumInstr : AccumOp -> Instruction
accumInstr (WordAccum _ _ alu _ _) = InstAlu alu
accumInstr AccBigAdd = InstExtCall (BuiltinCall SymBigAdd)
accumInstr AccBigMul = InstExtCall (BuiltinCall SymBigMul)

export
accumTy : AccumOp -> Ty
accumTy (WordAccum w s _ _ _) = TInt w s
accumTy _ = TBig

export
accumNode : (op : AccumOp) -> UOpId -> RegionId -> UOpId -> UOpId ->
            CheckedNode (if isBigAccum op then RoleStmt else RolePure)
accumNode (WordAccum w sign alu _ _ {binary}) u r a b =
  mkPureNode u (TInt w sign) r [a,b] (InstAlu alu) {arity = binary}
accumNode AccBigAdd u r a b = mkStmtNode u TBig r [a,b] (accumInstr AccBigAdd)
accumNode AccBigMul u r a b = mkStmtNode u TBig r [a,b] (accumInstr AccBigMul)

accumIdentityConst : AccumOp -> ConstVal
accumIdentityConst (WordAccum w s _ bits _) = CBits w s bits
accumIdentityConst AccBigAdd = CBig 0
accumIdentityConst AccBigMul = CBig 1

export
accumBigUsesBuiltinSym : (op : AccumOp) -> isBigAccum op = True ->
                         Either (accumInstr op = InstExtCall (BuiltinCall SymBigAdd))
                                (accumInstr op = InstExtCall (BuiltinCall SymBigMul))
accumBigUsesBuiltinSym AccBigAdd _ = Left Refl
accumBigUsesBuiltinSym AccBigMul _ = Right Refl
accumBigUsesBuiltinSym (WordAccum _ _ _ _ _) h = absurd h

export
accumIdentityTy : (op : AccumOp) -> constTy (accumIdentityConst op) = accumTy op
accumIdentityTy (WordAccum _ _ _ _ _) = Refl
accumIdentityTy AccBigAdd = Refl
accumIdentityTy AccBigMul = Refl

wordAccum : Width -> Signedness -> (alu : AluOp) -> (0 binary : aluArity alu = 2) -> Maybe AccumOp
wordAccum w s alu binary with (wordIdentity w s alu) proof law
  _ | Just bits = Just (WordAccum w s alu bits law {binary})
  _ | Nothing = Nothing

export
classifyAccumComb : UOpNode -> Ty -> Maybe AccumOp
classifyAccumComb nd retTy = if nd.ty /= retTy then Nothing else
  select retTy nd.instr nd.src (fixedArity nd)
  where
    select : Ty -> (i : Instruction) -> (xs : List UOpId) -> (0 fits : Fits i xs) -> Maybe AccumOp
    select (TInt w s) (InstAlu alu) [_,_] fits = wordAccum w s alu fits
    select TBig (InstExtCall (BuiltinCall SymBigAdd)) [_,_] _ = Just AccBigAdd
    select TBig (InstExtCall (BuiltinCall SymBigMul)) [_,_] _ = Just AccBigMul
    select _ _ _ _ = Nothing

-- Exactly one operand is the recursive result. The other operand stays
-- in its original position as the loop substitutes the pending state.
data Operand a = Before a | After a

fill : (a -> a -> b) -> Operand a -> a -> b
fill f (Before w) x = f x w
fill f (After w) x = f w x

0 advance : (f : a -> a -> a) ->
            (assoc : (x,y,z : a) -> f x (f y z) = f (f x y) z) ->
            (comm : (x,y : a) -> f x y = f y x) ->
            (edge : Operand a) -> (state, result : a) ->
            f state (fill f edge result) = f (fill f edge state) result
advance f assoc comm (Before w) state result =
  trans (cong (f state) (comm result w)) (assoc state w result)
advance f assoc comm (After w) state result =
  trans (assoc state w result) (cong (\x => f x result) (comm state w))

record AccumArm where
  constructor MkAccumArm
  term : UOpId
  call : UOpNode
  consumer : UOpNode
  operand : Operand UOpId
  result : UOpId
  release : Maybe UOpNode

-- A word combine is a floating recipe. A big combine borrows its inputs.
-- Before counting, the loop owns its observer seed and the ordinary
-- counting pass will place releases. Afterwards a release must exist.
data Basis = CountedResult | ObservedBase ConstVal

-- A counted big combine may end in releases of both operands. Only the
-- recursive result's release changes owner. Keep the other in its exact
-- position if it ends the private lifetime of a pure big intermediate.
suffixST : STFnArena s -> STIdTable s Nat -> Basis -> AccumOp -> UOpId ->
           List UOpId -> ST s (Maybe (UOpNode, Maybe UOpNode))
suffixST arena uses basis op result spine = do
  Just (last, rest) <- previous (reverse spine) | Nothing => pure Nothing
  ifST (not (isBigAccum op)) (pure (Just (last, Nothing))) $ case basis of
    ObservedBase _ => do
      let True = last.nodeId == result | False => pure Nothing
      Just (call, _) <- previous rest | Nothing => pure Nothing
      pure (Just (call, Nothing))
    CountedResult => do
      (InstDrop DropFull, [x]) <- pure (last.instr, last.src) | _ => pure Nothing
      Just (n, ns) <- previous rest | Nothing => pure Nothing
      ifST (n.nodeId == result)
        (do Just (call, _) <- previous ns | Nothing => pure Nothing
            pure (if x == call.nodeId then Just (call, Just last) else Nothing)) $ do
        (InstDrop DropFull, [y]) <- pure (n.instr, n.src) | _ => pure Nothing
        Just (combine, more) <- previous ns | Nothing => pure Nothing
        let True = combine.nodeId == result && x /= y &&
                   (combine.src == [x,y] || combine.src == [y,x])
              | False => pure Nothing
        Just (call, _) <- previous more | Nothing => pure Nothing
        let (peer, release) = if x == call.nodeId then (y, last) else (x, n)
        Just value <- lookupNodeST arena peer | Nothing => pure Nothing
        2 <- readIdTableOr uses peer 0 | _ => pure Nothing
        let True = value.home == combine.home && isJust (classifyAccumComb value TBig)
                   && release.src == [call.nodeId]
        | False => pure Nothing
        pure (Just (call, Just release))
  where
    previous : List UOpId -> ST s (Maybe (UOpNode, List UOpId))
    previous [] = pure Nothing
    previous (u :: us) = do
      Just n <- lookupNodeST arena u | Nothing => pure Nothing
      ifST (floatingRecipe n) (previous us) (pure (Just (n, us)))

-- Find the one edge carrying the recursive result through the returned
-- expression. Every traversed combine belongs to the same region, has the
-- same law and occurs once, so even a shared DAG visits at most |nodes|
-- combines. Non-path operands stay where the original program bound them.
consumerST : STFnArena s -> STIdTable s Nat -> AccumOp -> UOpNode -> UOpId ->
             List UOpNode -> ST s (Maybe (UOpNode, Operand UOpId))
consumerST arena uses op top call inventory = walk inventory [top]
  where
    push : UOpId -> List UOpNode -> ST s (List UOpNode)
    push u rest = do
      Just n <- lookupNodeST arena u | Nothing => pure rest
      1 <- readIdTableOr uses u 0 | _ => pure rest
      pure (if n.home == top.home && classifyAccumComb n arena.retTy == Just op then n :: rest else rest)

    walk : List UOpNode -> List UOpNode -> ST s (Maybe (UOpNode, Operand UOpId))
    walk _ [] = pure Nothing
    walk [] (_ :: _) = pure Nothing
    walk (_ :: fuel) (n :: ns) = do
      [x,y] <- pure n.src | _ => pure Nothing
      ifST (x == call) (pure (Just (n, Before y))) $
        ifST (y == call) (pure (Just (n, After x))) $
          ifST (isBigAccum op) (pure Nothing) $ do
            more <- push y ns
            next <- push x more
            walk fuel next

armST : STFnArena s -> Basis -> STIdTable s Nat -> List UOpNode -> Nat -> RegionNode ->
        ST s (Maybe (AccumOp, AccumArm))
armST arena basis uses inventory arity r = do
  Just t <- lookupNodeST arena r.term | Nothing => pure Nothing
  (InstReturn, [u]) <- pure (t.instr, t.src) | _ => pure Nothing
  Just top <- lookupNodeST arena u | Nothing => pure Nothing
  1 <- readIdTableOr uses u 0 | _ => pure Nothing
  let True = top.home == r.rgnId | False => pure Nothing
  let Just op = classifyAccumComb top arena.retTy | Nothing => pure Nothing
  Just (call, release) <- suffixST arena uses basis op u r.stmts | Nothing => pure Nothing
  let InstCall name = call.instr | _ => pure Nothing
  count <- readIdTableOr uses call.nodeId 0
  let True = name == arena.fnName && call.home == r.rgnId && call.ty == arena.retTy &&
             length call.src == arity && count == (if isJust release then 2 else 1)
      | False => pure Nothing
  Just (parent, edge) <- consumerST arena uses op top call.nodeId inventory | Nothing => pure Nothing
  pure (Just (op, MkAccumArm r.term call parent edge u release))

selectArmsST : STFnArena s -> Basis -> STIdTable s Nat -> STBitSet s -> List UOpNode -> Nat ->
               List RegionNode -> ST s (Maybe (AccumOp, List AccumArm))
selectArmsST arena basis uses returns inventory arity = go Nothing
  where
    -- An observed exit may return the state unchanged only at its
    -- literal base. All other returns must pass the recurrence check.
    unchanged : RegionNode -> ST s Bool
    unchanged r = case basis of
      CountedResult => pure True
      ObservedBase seed => do
        Just t <- lookupNodeST arena r.term | Nothing => pure False
        case t.instr of
          InstSwitch _ _ => pure True
          InstTailCall name => pure (name == arena.fnName && length t.src == arity)
          InstReturn => do
            [v] <- pure t.src | _ => pure False
            Just n <- lookupNodeST arena v | Nothing => pure False
            pure (n.instr == InstConst seed)
          _ => pure False

    go : Maybe (AccumOp, List AccumArm) -> List RegionNode -> ST s (Maybe (AccumOp, List AccumArm))
    go plan [] = pure plan
    go plan (r :: rs) = do
      True <- testBitST returns r.rgnId | False => go plan rs
      Just (op, arm) <- armST arena basis uses inventory arity r
        | Nothing => do True <- unchanged r | False => pure Nothing
                        go plan rs
      case plan of
        Nothing => go (Just (op, [arm])) rs
        Just (prior, arms) =>
          ifST (op == prior) (go (Just (prior, arm :: arms)) rs) (pure Nothing)

finishAccumST : Basis -> STFnArena s -> AccumOp -> UOpId -> RegionId -> UOpId -> Bool -> ST s UOpId
finishAccumST (ObservedBase _) _ _ state _ _ _ = pure state
finishAccumST CountedResult arena op state rid val fromCall = do
  nid <- allocFreshNodeIdST arena
  finalId <- appendCheckedNodeST arena (accumNode op nid rid state val)
  whenST (isBigAccum op) $ do
    dropAcc <- appendFreshStmtST arena TUnit rid [state] (InstDrop DropFull)
    value <- lookupNodeST arena val
    drops <- ifST (fromCall || not (maybe False isImmortalVal value))
      (do dv <- appendFreshStmtST arena TUnit rid [val] (InstDrop DropFull); pure [dv])
      (pure [])
    Just rn <- lookupRegionST arena rid | Nothing => pure ()
    putRegionST arena ({ stmts := rn.stmts ++ (finalId :: dropAcc :: drops) } rn)
  pure finalId

lowerAccumInFnST : Basis -> FnGraph -> ST s (Maybe (AccumOp, FnGraph))
lowerAccumInFnST basis fg = do
  let True = case fg.retTy of TInt _ _ => True; TBig => True; _ => False
      | False => pure Nothing
  let False = hasLoopBlockingOps fg | True => pure Nothing
  arena <- loadFnArenaST fg
  Just body <- lookupRegionST arena fg.root | Nothing => pure Nothing
  nCap <- readSTRef arena.nextNode
  rCap <- readSTRef arena.nextRgn
  uses <- countNodeUsesTableST nCap fg.nodes
  returns <- computeFnRetRgnsST arena.rgnMap fg.regions rCap
  Just (op, arms) <- selectArmsST arena basis uses returns fg.nodes (length body.args) fg.regions
    | Nothing => pure Nothing
  let initial = case basis of CountedResult => accumIdentityConst op; ObservedBase seed => seed
  lp <- wrapFnBodyInStateLoopST arena body (IdentityValue initial
          (if isBigAccum op then Owned else Borrow))
  changed <- newSTBitSet rCap
  removed <- newSTBitSet nCap
  forEachST arms (\arm => do
    let combine = \x, y => (accumNode op arm.consumer.nodeId arm.consumer.home x y).node
    putNodeST arena (fill combine arm.operand lp.loopStateId)
    whenJustST arm.release (\d => putNodeST arena
      (mkStmtNode d.nodeId TUnit d.home [lp.loopStateId] (InstDrop DropFull)).node)
    rewriteTermToJumpST arena arm.term arm.result arm.call.src lp.loopR
    setBitST changed arm.call.home
    setBitST removed arm.call.nodeId)
  rewriteStateLoopExitsST arena returns lp (testBitST changed) (finishAccumST basis arena op lp.loopStateId)
  result <- compactFnArenaST arena removed
  pure (Just (op, result))

export
isClosedLoop : FnGraph -> Bool
isClosedLoop g = not (any (\n => elem n.op [OpFrameOp, OpCall, OpTailCall, OpExtCall, OpCon, OpReuse]) g.nodes)

-- Only a completely observed body may start at its base. An unhandled
-- recursive edge would need the original result, not a new base.
export
closeFold : AccumOp -> ConstVal -> FnGraph -> Maybe FnGraph
closeFold wanted seed g = do
  _ <- guard (constTy seed == g.retTy && all (\r => elem r.kind [RgnFnBody, RgnSwitchArm]) g.regions)
  (op, result) <- runST (\s => lowerAccumInFnST {s} (ObservedBase seed) g)
  _ <- guard (wanted == op && all (\n => maybe True (\ct => ct.callee /= g.fnName) (directCall n)) result.nodes)
  pure result

-- 2b. Boolean associative/commutative foldr loops (`BoolOr` / `BoolAnd`)
--
-- Handles self-recursive boolean functions where a self-call is followed by
-- pure/read-only work and combined at a single exit with `where(b, True, r)`
-- (`BoolOr`) or `where(b, r, False)` (`BoolAnd`). When all parameters are
-- borrowed or scalar and recursion is structurally decreasing on a sum
-- argument, lowers directly to a short-circuiting `RgnLoop` with no extra
-- accumulator; otherwise lowers to an accumulator `RgnLoop`.

data BoolAccumOp = BoolOr | BoolAnd

Eq BoolAccumOp where
  BoolOr  == BoolOr  = True
  BoolAnd == BoolAnd = True
  _ == _ = False

boolIdentity : BoolAccumOp -> Bool
boolIdentity BoolOr  = False
boolIdentity BoolAnd = True

boolAbsorbing : BoolAccumOp -> Bool
boolAbsorbing BoolOr  = True
boolAbsorbing BoolAnd = False

record BoolArm where
  constructor MkBoolArm
  op     : BoolAccumOp
  call   : UOpNode
  retRgn : RegionId
  retNd  : UOpNode
  comb   : UOpNode
  peer   : UOpId

isPureReadNode : UOpNode -> Bool
isPureReadNode nd = case nd.instr of
  InstConst _ => True
  InstAlu op => not (elem op [AluUDiv, AluURem, AluEuclidDiv, AluEuclidMod])
  InstCast c => not (castNeedsFinite c)
  InstWhere => True
  InstTag => True
  InstField _ _ _ => True
  InstIsUnique => True
  InstCon _ _ _ => True
  InstDup => True
  InstDrop _ => True
  InstReset _ => True
  InstReuse _ _ _ => True
  InstSwitch _ _ => True
  InstJump _ => True
  InstReturn => True
  InstExtCall (BuiltinCall bs) =>
    let sym = builtinExtSym bs
    in canEliminate sym.effects && not (extSymInvalidatesHeapReads sym)
  _ => False

computeTotalPureFnsST : UIRModule -> STBitSet s -> StrMap Nat -> Nat -> ST s (STBitSet s)
computeTotalPureFnsST mod multi fnIds nFns = do
  totalBS <- newSTBitSet (max 1 nFns)
  callDeps <- newSTIdTable (max 1 nFns) (the (List Nat) [])
  idxRef <- newSTRef (the Nat 0)
  forEachST mod.fns (\fg => do
    i <- readSTRef idxRef
    writeSTRef idxRef (S i)
    let bad = any (\nd => case nd.instr of
          InstCall _ => False
          InstTailCall _ => False
          _ => not (isPureReadNode nd)) fg.nodes
    unlessST bad $ do
      okRef <- newSTRef True
      forEachST fg.nodes (\nd => whenST !(readSTRef okRef) $ case directCall nd of
        Nothing => pure ()
        Just ct => case smLookup ct.callee fnIds of
          Just ci => whenST (ci /= i) (modifyIdTable callDeps i (ci ::))
          Nothing => writeSTRef okRef False)
      whenST !(readSTRef okRef) $ do
        inM <- testBitST multi i
        unlessST (inM || any (\r => r.kind == RgnLoop) fg.regions) $ do
          let selfNodes = filter (\nd => maybe False (\ct => ct.callee == fg.fnName) (directCall nd)) fg.nodes
          ifST (null selfNodes) (setBitST totalBS i) $
            whenJustST (fastRootRegion fg) (\root => do
              ns <- loadNodeTblST fg.nodes
              let decAt : Nat -> UOpId -> Nat -> UOpNode -> ST s Bool
                  decAt k pId sid sc = case drop k sc.src of
                    u :: _ => do
                      Just nd <- lookupST ns u | Nothing => pure False
                      case (nd.instr, nd.src) of
                        (InstField fSid _ _, [src0]) => pure (fSid == sid && src0 == pId)
                        _ => pure False
                    [] => pure False
                  anyDec : Nat -> List BlockArg -> ST s Bool
                  anyDec _ [] = pure False
                  anyDec k (a :: rest) = case a.argTy of
                    TSum sid => do
                      ok <- allListST (decAt k a.argId sid) selfNodes
                      ifST ok (pure True) (anyDec (S k) rest)
                    _ => anyDec (S k) rest
              okDec <- anyDec 0 root.args
              whenST okDec (setBitST totalBS i)))
  whileFuelST (S nFns) $ do
    changed <- newSTRef False
    forRangeST 0 nFns (\i => whenST !(testBitST totalBS i) $ do
      deps <- readIdTableOr callDeps i []
      bad <- anyListST (\d => map not (testBitST totalBS d)) deps
      whenST bad $ do clearBitST totalBS i; writeSTRef changed True)
    readSTRef changed
  pure totalBS

matchBoolWhereST : STFnArena s -> UOpNode -> UOpId -> ST s (Maybe (BoolAccumOp, UOpId))
matchBoolWhereST arena comb callId = case (comb.instr, comb.ty, comb.src) of
  (InstWhere, TBool, [x, y, z]) => do
    my <- lookupNodeST arena y
    mz <- lookupNodeST arena z
    case my of
      Just yn => case yn.instr of
        InstConst (CBool True) =>
          if x == callId then pure (Just (BoolOr, z))
          else if z == callId then pure (Just (BoolOr, x))
          else pure Nothing
        _ => checkAnd mz x y
      Nothing => checkAnd mz x y
  _ => pure Nothing
  where
    checkAnd : Maybe UOpNode -> UOpId -> UOpId -> ST s (Maybe (BoolAccumOp, UOpId))
    checkAnd (Just zn) x y = case zn.instr of
      InstConst (CBool False) =>
        if x == callId then pure (Just (BoolAnd, y))
        else if y == callId then pure (Just (BoolAnd, x))
        else pure Nothing
      _ => pure Nothing
    checkAnd Nothing _ _ = pure Nothing

stmtsAfter : UOpId -> List UOpId -> List UOpId
stmtsAfter _ [] = []
stmtsAfter target (u :: us) = if u == target then us else stmtsAfter target us

lowerBoolAccumInFnST : STBitSet s -> StrMap Nat -> FnGraph -> ST s (Maybe FnGraph)
lowerBoolAccumInFnST totalFns fnIds fg = do
  let True = fg.retTy == TBool && not (any (\r => r.kind == RgnLoop || isValueSubRgnKind r.kind) fg.regions)
             && not (any (\n => elem n.op [OpHole, OpFrameOp, OpTailCall]) fg.nodes)
      | False => pure Nothing
  let selfCalls = filter (\n => n.instr == InstCall fg.fnName) fg.nodes
  let True = not (null selfCalls) | False => pure Nothing
  arena <- loadFnArenaST fg
  Just body <- lookupRegionST arena fg.root | Nothing => pure Nothing
  let arity = length body.args
  nCap <- readSTRef arena.nextNode
  rCap <- readSTRef arena.nextRgn
  uses <- countNodeUsesTableST nCap fg.nodes
  returns <- computeFnRetRgnsST arena.rgnMap fg.regions rCap
  let canMove : UOpNode -> ST s Bool
      canMove nd = case nd.instr of
        InstCall nm => case smLookup nm fnIds of
          Just ci => testBitST totalFns ci
          Nothing => pure False
        _ => pure (isPureReadNode nd)
  let checkCall : UOpNode -> ST s (Maybe BoolArm)
      checkCall c = do
        1 <- readIdTableOr uses c.nodeId 0 | _ => pure Nothing
        let True = length c.src == arity && c.ty == TBool | False => pure Nothing
        subBS <- computeDescRgnsST arena.rgnMap fg.regions rCap c.home
        -- Disallow another self-call in the same subtree.
        otherSelf <- anyListST (\sc =>
          if sc.nodeId == c.nodeId then pure False else testBitST subBS sc.home) selfCalls
        False <- pure otherSelf | True => pure Nothing
        -- Find all returns inside subBS; require exactly one.
        retListRef <- newSTRef (the (List UOpNode) [])
        badRef <- newSTRef False
        Just callRn <- lookupRegionST arena c.home | Nothing => pure Nothing
        let afterInCall = stmtsAfter c.nodeId callRn.stmts
        afterSet <- newSTBitSet nCap
        forEachST afterInCall (setBitST afterSet)
        forEachST fg.nodes (\nd => whenST !(testBitST subBS nd.home) $ do
          let isPost = nd.home /= c.home || nd.nodeId == callRn.term
          inAfter <- ifST isPost (pure True) (testBitST afterSet nd.nodeId)
          whenST inAfter $ do
            whenST (nd.op == OpReturn) (modifySTRef retListRef (nd ::))
            ok <- canMove nd
            unlessST ok (writeSTRef badRef True)
            whenST (nd.op == OpDrop || nd.op == OpReset) $
              whenST (any (\u => elem u c.src) nd.src) (writeSTRef badRef True))
        False <- readSTRef badRef | True => pure Nothing
        [retNd] <- readSTRef retListRef | _ => pure Nothing
        True <- testBitST returns retNd.home | False => pure Nothing
        (InstReturn, [combId]) <- pure (retNd.instr, retNd.src) | _ => pure Nothing
        1 <- readIdTableOr uses combId 0 | _ => pure Nothing
        Just comb <- lookupNodeST arena combId | Nothing => pure Nothing
        let True = comb.home == retNd.home | False => pure Nothing
        Just (op, peer) <- matchBoolWhereST arena comb c.nodeId | Nothing => pure Nothing
        pure (Just (MkBoolArm op c retNd.home retNd comb peer))
  Just arms <- mapStrictST checkCall selfCalls | Nothing => pure Nothing
  let first :: rest = arms | [] => pure Nothing
  let op = first.op
  let True = all (\a => a.op == op) rest | False => pure Nothing
  -- Mode A: short-circuiting direct loop when borrow-only, total/pure, and structurally decreasing.
  let borrowOnly = all (\a => a.argMode == Borrow || not (isManagedTy a.argTy)) body.args
  allPure <- ifST borrowOnly
    (allListST (\nd => case nd.instr of
       InstCall nm => if nm == fg.fnName then pure True
                      else case smLookup nm fnIds of
                        Just ci => testBitST totalFns ci
                        Nothing => pure False
       _ => pure (isPureReadNode nd)) fg.nodes)
    (pure False)
  structDec <- ifST allPure (checkStructDec body.args arms arena) (pure False)
  ifST structDec
    (do _ <- enterLoopST arena body [] []
        let loopR = body.rgnId
        removed <- newSTBitSet nCap
        forEachST arms (\arm => do
          rHit <- readSTRef arena.nextRgn
          writeSTRef arena.nextRgn (S rHit)
          rMiss <- readSTRef arena.nextRgn
          writeSTRef arena.nextRgn (S rMiss)
          cAbs <- appendFreshPureST arena TBool rHit [] (InstConst (CBool (boolAbsorbing op)))
          hitRet <- appendFreshTermST arena rHit [cAbs] InstReturn
          missJmp <- appendFreshTermST arena rMiss arm.call.src (InstJump loopR)
          putRegionST arena (MkRegionNode rHit (Just arm.retRgn) RgnSwitchArm [] [] [] hitRet)
          putRegionST arena (MkRegionNode rMiss (Just arm.retRgn) RgnSwitchArm [] [] [] missJmp)
          let swKey : Integer = case op of BoolOr => 1; BoolAnd => 0
          putNodeST arena (mkTermNode arm.retNd.nodeId arm.retRgn [arm.peer] (InstSwitch [(swKey, rHit)] rMiss)).node
          setBitST removed arm.call.nodeId
          setBitST removed arm.comb.nodeId)
        Just <$> compactFnArenaST arena removed)
    (do lp <- wrapFnBodyInStateLoopST arena body (IdentityValue (CBool (boolIdentity op)) Owned)
        changed <- newSTBitSet rCap
        removed <- newSTBitSet nCap
        let emitCombine : RegionId -> UOpId -> UOpId -> ST s UOpId
            emitCombine rid a b = do
              cAbs <- appendFreshPureST arena TBool rid [] (InstConst (CBool (boolAbsorbing op)))
              case op of
                BoolOr  => appendFreshPureST arena TBool rid [a, cAbs, b] InstWhere
                BoolAnd => appendFreshPureST arena TBool rid [a, b, cAbs] InstWhere
        forEachST arms (\arm => do
          cAbs <- appendFreshPureST arena TBool arm.comb.home [] (InstConst (CBool (boolAbsorbing op)))
          let combNd = case op of
                BoolOr  => (mkPureNode arm.comb.nodeId TBool arm.comb.home [lp.loopStateId, cAbs, arm.peer] InstWhere).node
                BoolAnd => (mkPureNode arm.comb.nodeId TBool arm.comb.home [lp.loopStateId, arm.peer, cAbs] InstWhere).node
          putNodeST arena combNd
          rewriteTermToJumpST arena arm.retNd.nodeId arm.comb.nodeId arm.call.src lp.loopR
          setBitST changed arm.retRgn
          setBitST removed arm.call.nodeId)
        rewriteStateLoopExitsST arena returns lp (testBitST changed)
          (\rid, val, _ => emitCombine rid lp.loopStateId val)
        Just <$> compactFnArenaST arena removed)
  where
    checkStructDec : List BlockArg -> List BoolArm -> STFnArena s -> ST s Bool
    checkStructDec params as ar = anyParam 0 params
      where
        decAt : Nat -> UOpId -> Nat -> BoolArm -> ST s Bool
        decAt k pId sid arm = case drop k arm.call.src of
          u :: _ => do
            Just nd <- lookupNodeST ar u | Nothing => pure False
            case (nd.instr, nd.src) of
              (InstField fSid _ _, [src0]) => pure (fSid == sid && src0 == pId)
              _ => pure False
          [] => pure False

        anyParam : Nat -> List BlockArg -> ST s Bool
        anyParam _ [] = pure False
        anyParam k (a :: rest) = case a.argTy of
          TSum sid => do
            ok <- allListST (decAt k a.argId sid) as
            ifST ok (pure True) (anyParam (S k) rest)
          _ => anyParam (S k) rest

-- 3. Top-level Tail pass orchestration

public export
runTailPassWithNotes : OptNotesConfig -> UIRModule -> LayoutTable -> (UIRModule, TailStats, List OptNote)
runTailPassWithNotes noteCfg mod1 layouts = runST (\s => do
    cg@(MkSTCallGraph count names marked _ _ _) <- computeCallGraphST {s} mod1
    multi <- newSTBitSet (max 1 count)
    forSuspendingST cg (\scc => case scc of
      _ :: _ :: _ => forEachST scc (setBitST multi)
      _ => pure ())
    totalFns <- computeTotalPureFnsST mod1 multi names count
    usedRef <- newSTRef names
    indexRef <- newSTRef (the Nat 0)
    outVec  <- newSTVec (max 4 count)
    selfRef <- newSTRef (the Nat 0)
    trmcRef <- newSTRef (the Nat 0)
    accRef  <- newSTRef (the Nat 0)
    noteLog <- newOptNoteLog noteCfg
    forEachST mod1.fns (\fg => do
      -- Both membership and name reservations refer to the source row.
      -- A split appends another result without shifting later source IDs.
      i <- readSTRef indexRef
      writeSTRef indexRef (S i)
      inMulti <- testBitST multi i
      used <- readSTRef usedRef
      plan <- ifST inMulti (pure Nothing) (lowerTrmcPlanInFnWithNotesST noteLog used layouts fg)
      case plan of
        Just (TrmcSingleLoop fgT) => do
          _ <- pushSTVec outVec fgT
          modifySTRef trmcRef S
        Just (TrmcSplitWorker fgE fgW) => do
          writeSTRef usedRef (smInsert fgW.fnName i used)
          _ <- pushSTVec outVec fgE
          _ <- pushSTVec outVec fgW
          modifySTRef trmcRef S
        Nothing => do
          mAcc <- lowerAccumInFnST CountedResult fg
          case mAcc of
            Just (_, fgA) => do _ <- pushSTVec outVec fgA; modifySTRef accRef S
            Nothing => do
              mBool <- ifST inMulti (pure Nothing) (lowerBoolAccumInFnST totalFns names fg)
              case mBool of
                Just fgB => do _ <- pushSTVec outVec fgB; modifySTRef accRef S
                Nothing =>
                  case (if inMulti then Nothing else lowerSelfTailLoopInFn fg) of
                    Just fgS => do _ <- pushSTVec outVec fgS; modifySTRef selfRef S
                    Nothing  => do _ <- pushSTVec outVec fg; pure ())
    fns'    <- toListSTVec outVec
    selfCnt <- readSTRef selfRef
    trmcCnt <- readSTRef trmcRef
    accCnt  <- readSTRef accRef
    notes   <- readOptNotesST noteLog
    pure ({ fns := fns' } mod1, MkTailStats marked selfCnt trmcCnt accCnt, notes))

public export
runTailPassWithStats : UIRModule -> LayoutTable -> (UIRModule, TailStats)
runTailPassWithStats mod1 layouts =
  let (m, st, _) = runTailPassWithNotes OptNotesOff mod1 layouts
  in (m, st)
