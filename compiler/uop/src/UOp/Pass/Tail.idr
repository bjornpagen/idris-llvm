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
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Borrow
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
               Nothing => smInsert fg.fnName (fg, length fg.params) acc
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
accumInstr AccBigAdd = InstExtCall (symId SymBigAdd) (symName SymBigAdd)
accumInstr AccBigMul = InstExtCall (symId SymBigMul) (symName SymBigMul)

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
                         Either (accumInstr op = InstExtCall (symId SymBigAdd) (symName SymBigAdd))
                                (accumInstr op = InstExtCall (symId SymBigMul) (symName SymBigMul))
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
    select TBig (InstExtCall sid nm) [_,_] _ = case resolveBuiltinSym sid nm of
      Just SymBigAdd => Just AccBigAdd
      Just SymBigMul => Just AccBigMul
      _ => Nothing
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
  _ <- guard (wanted == op && all (\n => directCallee n /= Just g.fnName) result.nodes)
  pure result

-- 3. Top-level Tail pass orchestration

public export
runTailPassWithStats : UIRModule -> LayoutTable -> (UIRModule, TailStats)
runTailPassWithStats mod1 layouts =
  let multiSccMap    = computeMultiFnSccSet mod1
      usedNames0     = foldl (\m, f => smInsert f.fnName () m) smEmpty mod1.fns
  in runST (\s => do
    usedRef <- newSTRef usedNames0
    outVec  <- newSTVec (max 4 (length mod1.fns))
    markedRef <- newSTRef (the Nat 0)
    selfRef <- newSTRef (the Nat 0)
    trmcRef <- newSTRef (the Nat 0)
    accRef  <- newSTRef (the Nat 0)
    forEachST mod1.fns (\fg => do
      -- Count surviving transfers. A borrowed argument with a local owner
      -- may have required a continuation during reference counting.
      forEachCallST fg (\_, tail => whenST tail (modifySTRef markedRef S))
      let inMulti = isJust (smLookup fg.fnName multiSccMap)
      ifST inMulti
        (do mAcc <- lowerAccumInFnST CountedResult fg
            case mAcc of
              Just (_, fgA) => do _ <- pushSTVec outVec fgA; modifySTRef accRef S
              Nothing  => do _ <- pushSTVec outVec fg; pure ())
        (do used <- readSTRef usedRef
            mPlan <- lowerTrmcPlanInFnST used layouts fg
            case mPlan of
              Just (TrmcSingleLoop fgT) => do
                _ <- pushSTVec outVec fgT
                modifySTRef trmcRef S
              Just (TrmcSplitWorker fgE fgW) => do
                writeSTRef usedRef (smInsert fgW.fnName () used)
                _ <- pushSTVec outVec fgE
                _ <- pushSTVec outVec fgW
                modifySTRef trmcRef S
              Nothing  => do
                mAcc <- lowerAccumInFnST CountedResult fg
                case mAcc of
                  Just (_, fgA) => do _ <- pushSTVec outVec fgA; modifySTRef accRef S
                  Nothing  =>
                    case lowerSelfTailLoopInFn fg of
                      Just fgS => do _ <- pushSTVec outVec fgS; modifySTRef selfRef S
                      Nothing  => do _ <- pushSTVec outVec fg; pure ()))
    fns'    <- toListSTVec outVec
    marked <- readSTRef markedRef
    selfCnt <- readSTRef selfRef
    trmcCnt <- readSTRef trmcRef
    accCnt  <- readSTRef accRef
    pure ({ fns := fns' } mod1, MkTailStats marked selfCnt trmcCnt accCnt))
