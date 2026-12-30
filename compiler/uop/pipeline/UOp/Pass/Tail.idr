-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Tail Recursion Modulo Cons (TRMC via
||| `OpHole` and a loop label), associative/commutative accumulator loop lowering
||| (`AccumLoop` over closed `AccumOp` + `BuiltinSym`, zero string comparisons),
||| and self-recursive `OpTailCall` -> a loop label with `OpJump` promotion in flat
||| O(N + E) `Linear.ST` (`STTables`).
module UOp.Pass.Tail

import Data.List
import Data.Maybe
import Data.SortedSet
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Body
import UOp.Pass.Carrier
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.ExpandReuse
import UOp.Pass.Graph
import UOp.Pass.STTables
import public UOp.Pass.Tail.Loop
import UOp.Pass.Tail.Trmc

%hide Prelude.(>>)
%default total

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

isBigAccum : AccumOp -> Bool
isBigAccum (WordAccum _ _ _ _ _) = False
isBigAccum _ = True

accumInstr : AccumOp -> Instruction
accumInstr (WordAccum _ _ alu _ _) = InstAlu alu
accumInstr AccBigAdd = InstExtCall (BuiltinCall SymBigAdd)
accumInstr AccBigMul = InstExtCall (BuiltinCall SymBigMul)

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
suffixST : STFnArena s -> STIdTable UOpId s Nat -> Basis -> AccumOp -> UOpId ->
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
        Just 2 <- readIdTable uses peer | _ => pure Nothing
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
consumerST : STFnArena s -> STIdTable UOpId s Nat -> AccumOp -> UOpNode -> UOpId ->
             List UOpNode -> ST s (Maybe (UOpNode, Operand UOpId))
consumerST arena uses op top call inventory = walk empty inventory [top]
  where
    push : UOpId -> List UOpNode -> ST s (List UOpNode)
    push u rest = do
      Just n <- lookupNodeST arena u | Nothing => pure rest
      Just 1 <- readIdTable uses u | _ => pure rest
      pure (if n.home == top.home && classifyAccumComb n arena.retTy == Just op then n :: rest else rest)

    walk : SortedSet UOpId -> List UOpNode -> List UOpNode -> ST s (Maybe (UOpNode, Operand UOpId))
    walk _ _ [] = pure Nothing
    walk _ [] (_ :: _) = pure Nothing
    walk seen (_ :: fuel) (n :: ns) =
      if contains n.nodeId seen then walk seen fuel ns else do
        [x,y] <- pure n.src | _ => pure Nothing
        ifST (x == call) (pure (Just (n, Before y))) $
          ifST (y == call) (pure (Just (n, After x))) $
            ifST (isBigAccum op) (pure Nothing) $ do
              more <- push y ns
              next <- push x more
              walk (insert n.nodeId seen) fuel next

armST : STFnArena s -> Basis -> STIdTable UOpId s Nat -> List UOpNode -> Nat -> RegionNode ->
        ST s (Maybe (AccumOp, AccumArm))
armST arena basis uses inventory arity r = do
  Just t <- lookupNodeST arena r.term | Nothing => pure Nothing
  (InstReturn, [u]) <- pure (t.instr, t.src) | _ => pure Nothing
  Just top <- lookupNodeST arena u | Nothing => pure Nothing
  Just 1 <- readIdTable uses u | _ => pure Nothing
  let True = top.home == r.rgnId | False => pure Nothing
  let Just op = classifyAccumComb top arena.retTy | Nothing => pure Nothing
  Just (call, release) <- suffixST arena uses basis op u r.stmts | Nothing => pure Nothing
  let InstCall fn = call.instr | _ => pure Nothing
  count <- readIdTable uses call.nodeId
  let True = fn == arena.fnId && call.home == r.rgnId && call.ty == arena.retTy &&
             length call.src == arity && count == Just (if isJust release then 2 else 1)
      | False => pure Nothing
  Just (parent, edge) <- consumerST arena uses op top call.nodeId inventory | Nothing => pure Nothing
  pure (Just (op, MkAccumArm r.term call parent edge u release))

selectArmsST : STFnArena s -> Basis -> STIdTable UOpId s Nat -> STSet RegionId s -> List UOpNode -> Nat ->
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
          InstTailCall fn => pure (fn == arena.fnId && length t.src == arity)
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
  nid <- allotST arena.nextNode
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

openAccumArenaST : FnGraph -> ST s (Maybe (STFnArena s, RegionNode, Bound Definitions, Bound Regions, STIdTable UOpId s Nat, STSet RegionId s))
openAccumArenaST fg = do
  arena <- loadFnArenaST fg
  Just body <- lookupRegionST arena fg.root | Nothing => pure Nothing
  nCap <- readSTRef arena.nextNode
  rCap <- readSTRef arena.nextRgn
  uses <- countNodeUsesTableST nCap fg.nodes
  returns <- computeFnRetRgnsST arena.rgnMap fg.regions rCap
  pure (Just (arena, body, nCap, rCap, uses, returns))

lowerAccumInFnST : Basis -> FnGraph -> ST s (Maybe (AccumOp, FnGraph))
lowerAccumInFnST basis fg = do
  let True = case fg.retTy of TInt _ _ => True; TBig => True; _ => False
      | False => pure Nothing
  let True = anyList (\n => n.instr == InstCall fg.fnId) fg.nodes | False => pure Nothing
  let False = hasLoopBlockingOps fg | True => pure Nothing
  Just (arena, body, nCap, rCap, uses, returns) <- openAccumArenaST fg | Nothing => pure Nothing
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
  let crashDrops = case basis of
        CountedResult => if isBigAccum op then [lp.loopStateId] else []
        ObservedBase _ => []
  rewriteStateLoopExitsST arena returns lp (testBitST changed) crashDrops (finishAccumST basis arena op lp.loopStateId)
  result <- compactFnArenaST arena removed
  pure (Just (op, result))

export
isClosedLoop : FnGraph -> Bool
isClosedLoop g =
  anyList (\r => r.kind == RgnLoop) g.regions &&
  not (anyList (\n => elem n.op [OpFrameOp, OpCall, OpTailCall, OpExtCall, OpCon, OpReuse, OpAlloc, OpHole, OpDup, OpDrop]) g.nodes)

public export
record FoldLowering (0 source : FnGraph) where
  constructor LoweredFold
  loop : FnGraph
  0 preservesABI : graphSignature loop = graphSignature source
  0 discharged : allList (\n => maybe True (\ct => ct.callee /= source.fnId) (directCall n)) loop.nodes = True

export
closeFold : AccumOp -> ConstVal -> (g : FnGraph) -> Maybe (FoldLowering g)
closeFold wanted seed g = do
  _ <- guard (constTy seed == g.retTy && allList (\r => elem r.kind [RgnFnBody, RgnSwitchArm]) g.regions)
  (op, result) <- runST (\s => lowerAccumInFnST {s} (ObservedBase seed) g)
  _ <- guard (wanted == op)
  Yes abi <- pure (sameSignatureDec result g) | No _ => Nothing
  IsTrue done <- pure (decideBool (allList (\n => maybe True (\ct => ct.callee /= g.fnId) (directCall n)) result.nodes))
    | IsFalse _ => Nothing
  pure (LoweredFold result abi done)

-- Progress analysis: prove which recursive calls return and which reads can move across them.

-- A discardable query of the world can still change across a call.
immutableValuesST : UIRModule -> ST s (KeyIndex Nat)
immutableValuesST m = do
  let reuseDeps = \sm => inspectSum (FirstOrder SharedCall) (\sid, ids => Just (sid :: ids)) sm []
  good <- filterListST !(closedSumsST reuseDeps (moduleTypeEnvOf m) []) (map fst m.sums)
  pure (ranks id good)

safeBuiltin : BuiltinSym -> Bool
safeBuiltin SymBigAdd         = True
safeBuiltin SymBigSub         = True
safeBuiltin SymBigMul         = True
safeBuiltin SymBigNeg         = True
safeBuiltin SymBigAnd         = True
safeBuiltin SymBigOr          = True
safeBuiltin SymBigXor         = True
safeBuiltin SymBigCmp         = True
safeBuiltin SymBigPred        = True
safeBuiltin SymNatFromBig     = True
safeBuiltin SymBigFromIntS    = True
safeBuiltin SymBigFromIntU    = True
safeBuiltin SymBigToInt       = True
safeBuiltin SymBigToDouble    = True
safeBuiltin SymBigFromStr     = True
safeBuiltin SymSmallWord      = True
safeBuiltin SymStrLength      = True
safeBuiltin SymStrBytesLength = True
safeBuiltin SymStrScalarBytes = True
safeBuiltin SymStrCmp         = True
safeBuiltin SymStrConcat      = True
safeBuiltin SymStrReverse     = True
safeBuiltin SymStrToInt       = True
safeBuiltin SymStrToDouble    = True
safeBuiltin _                 = False

data Mobility = StableRead | ReadsState | LocalCredits

combineReads : Mobility -> Mobility -> Mobility
combineReads StableRead x = x
combineReads ReadsState LocalCredits = LocalCredits
combineReads ReadsState _ = ReadsState
combineReads LocalCredits _ = LocalCredits

localRead : UOpNode -> Maybe Mobility
localRead n = case n.instr of
  InstConst _ => Just StableRead
  InstAlu op => if aluRequiresNonZero op then Nothing else Just StableRead
  InstCast c => if castNeedsGuard c n.ty then Nothing else Just StableRead
  InstWhere => Just StableRead
  InstTag => Just StableRead
  InstField _ _ _ => Just StableRead
  InstDup => Just LocalCredits
  InstDrop DropFull => Just LocalCredits
  InstCon _ _ FreshCell => Just StableRead
  InstCon _ _ StaticCell => Just StableRead
  InstSwitch _ _ => Just StableRead
  InstJump _ => Just StableRead
  InstReturn => Just StableRead
  InstExtCall (BuiltinCall bs) =>
    let sym = builtinExtSym bs
    in if not (canEliminate sym.effects) then Nothing else case sym.mem of
      MemWrite => Nothing
      MemRead => Just (if safeBuiltin bs then StableRead else ReadsState)
      _ => Just StableRead
  _ => Nothing

-- Track one column through an entire call component. Removing strict field steps
-- must leave a DAG, so every trip around the component consumes a constructor.
record Transfers (0 s : Type) where
  constructor Edges
  source : Nat
  params : List BlockArg
  nodes : STMap UOpId s UOpNode
  calls : List (Nat, List UOpId)

descending : List (Transfers s) -> ST s Bool
descending [] = pure True
descending rows@(first :: _) = anyListST column (indexFrom 0 first.params)
  where
    step : STIdTable Nat s (List Nat) -> Nat -> Transfers s -> UOpId -> Nat ->
           (Nat, List UOpId) -> ST s Bool
    step same k row p sid (dest, inputs) = do
      let Just u = listNth k inputs | Nothing => pure False
      let False = u == p
            | True => ifST (row.source == dest) (pure False) (modifyIdTable same row.source (dest ::) >> pure True)
      Just nd <- lookupST row.nodes u | Nothing => pure False
      pure (case (nd.instr, nd.src) of
        (InstField from _ _, [x]) => from == sid && x == p
        _ => False)

    column : (Nat, BlockArg) -> ST s Bool
    column (k, a) = do
      let TSum _ = a.argTy | _ => pure False
      same <- newSTIdTable (length rows) (the (List Nat) [])
      True <- allListST (\row => do
        let Just b = listNth k row.params | Nothing => pure False
        let TSum sid = b.argTy | _ => pure False
        allListST (step same k row b.argId sid) row.calls) rows | False => pure False
      ifST (null (drop 1 rows)) (pure True)
        (map (allList (\case [_] => True; _ => False)) (strongComponentsST same))

data Progress = Unproven | Inside Nat | Returns Mobility

returned : STIdTable FnId s Progress -> FnId -> ST s (Maybe Mobility)
returned facts fn = do
  Just (Returns reads) <- readIdTable facts fn | _ => pure Nothing
  pure (Just reads)

finiteTransfers : FnGraph -> Bool
finiteTransfers f = not (any (\r => r.kind == RgnLoop) f.regions) &&
                    (not (any (\n => n.op == OpJump) f.nodes) || acyclicTransfers f)

data Motion : Type -> Type where
  NoFolds : Motion s
  Summary : UIRModule -> STRef s (Maybe (KeyIndex Nat)) -> STIdTable FnId s Progress -> Motion s

plainTyST : UIRModule -> STRef s (Maybe (KeyIndex Nat)) -> ST s (Ty -> Bool)
plainTyST mod ref = do
  mKeys <- readSTRef ref
  keys <- case mKeys of
    Just ks => pure ks
    Nothing => do
      ks <- immutableValuesST mod
      writeSTRef ref (Just ks)
      pure ks
  pure (\t => isJust (inspectTy (FirstOrder SharedCall) (\sid, _ => () <$ lookupKey sid keys) t ()))

computeMotionST : UIRModule -> STCallGraph s -> ST s (Motion s)
computeMotionST mod cg = do
  let seeds = map (.fnId) $ filter (\f =>
        f.retTy == TBool
        && not (anyList (\r => r.kind == RgnLoop || isValueSubRgnKind r.kind) f.regions)
        && not (anyList (\n => n.op == OpHole || n.op == OpFrameOp || n.op == OpTailCall) f.nodes)
        && anyList (\n => n.instr == InstCall f.fnId) f.nodes) mod.fns
  let False = null seeds | True => pure NoFolds
  bodies <- indexFnsST mod
  Right needed <- visitOnceCheckedST mod.nextFn (filter (\fn => fn.ordinal < mod.nextFn.size) seeds) (\fn => do
    Just f <- lookupST bodies fn | Nothing => pure []
    ns <- newSTVec 4
    forEachST f.nodes (\nd => whenJustST (directCall nd) (\ct =>
      whenST (ct.callee.ordinal < mod.nextFn.size) (ignore (pushSTVec ns ct.callee))))
    toListSTVec ns)
    | Left _ => pure NoFolds
  facts <- newSTIdTable mod.nextFn Unproven
  forEachST cg.sccs $ \ids => case ids of
    [] => pure ()
    (firstId :: _) => do
      True <- memberVisited needed firstId | False => pure ()
      Just fs <- mapStrictST (lookupST bodies) ids | Nothing => pure ()
      let group = indexFrom 0 fs
      forEachST group (\(k, f) => writeIdTable facts f.fnId (Inside k))
      answer <- solve facts StableRead [] group
      forEachST ids (\id => writeIdTable facts id answer)
  plainRef <- newSTRef (the (Maybe (KeyIndex Nat)) Nothing)
  pure (Summary mod plainRef facts)
  where
    scan : STIdTable FnId s Progress -> Mobility -> List (Nat, List UOpId) ->
           List UOpNode -> ST s (Maybe (Mobility, List (Nat, List UOpId)))
    scan _ m calls [] = pure (Just (m, calls))
    scan facts m calls (n :: ns) = case directCall n of
      Just edge => do
        status <- readIdTable facts edge.callee
        case status of
          Just (Inside k) => scan facts m ((k, n.src) :: calls) ns
          Just (Returns r) => scan facts (combineReads m r) calls ns
          _ => pure Nothing
      Nothing => case localRead n of
        Just r => scan facts (combineReads m r) calls ns
        Nothing => pure Nothing

    solve : STIdTable FnId s Progress -> Mobility -> List (Transfers s) -> List (Nat, FnGraph) -> ST s Progress
    solve _ m rows [] = do
      True <- descending rows | False => pure Unproven
      pure (Returns m)
    solve facts m rows ((k, f) :: fs) = do
      Just (reads, calls) <- scan facts m [] f.nodes | Nothing => pure Unproven
      let True = finiteTransfers f | False => pure Unproven
      let False = null calls | True => ifST (null rows && null fs) (pure (Returns reads)) (pure Unproven)
      let Just root = fastRootRegion f | Nothing => pure Unproven
      ns <- loadNodeTblST f.nodes
      solve facts reads (Edges k root.args ns calls :: rows) fs

moveAcrossCallST : Motion s -> FnGraph -> RegionNode ->
                   ST s (Maybe (Bool, STSet RegionId s -> UOpNode -> ST s Bool))
moveAcrossCallST NoFolds _ _ = pure Nothing
moveAcrossCallST (Summary mod plainRef totalFns) fg body = do
  reads <- returned totalFns fg.fnId
  safe <- case reads of
    Nothing => pure False
    Just LocalCredits =>
      if allList (\a => a.argMode == Borrow) body.args then pure True
      else do
        plain <- plainTyST mod plainRef
        pure (allList (\a => a.argMode == Borrow || plain a.argTy) body.args)
    _ => pure True
  let True = safe || finiteTransfers fg | False => pure Nothing
  let permit : Maybe Mobility -> Bool
      permit Nothing = False
      permit (Just StableRead) = True
      permit (Just _) = safe
      canMove : STSet RegionId s -> UOpNode -> ST s Bool
      canMove inside nd = case nd.instr of
        InstJump to => testBitST inside to
        InstCall fn => map permit (returned totalFns fn)
        _ => pure (permit (localRead nd))
  pure (Just (safe, canMove))

-- For both x || r and x && r the absorbing bit determines the operation,
-- its identity and the short-circuit branch. The recursive input may
-- occur on either side of the combiner.
data ExitScan = NoExit | OneExit UOpNode | BlockedExit

record BoolArm where
  constructor MkBoolArm
  absorbing : Bool
  call   : UOpNode
  retNd  : UOpNode
  comb   : UOpNode
  peer   : UOpId

matchBoolWhereST : STFnArena s -> UOpNode -> UOpId -> ST s (Maybe (Bool, UOpId))
matchBoolWhereST arena comb callId = case (comb.instr, comb.ty, comb.src) of
  (InstWhere, TBool, [x,y,z]) => do
    let other : Bool -> UOpId -> Maybe (Bool, UOpId)
        other bit v = if x == callId then Just (bit,v) else if v == callId then Just (bit,x) else Nothing
    Just (InstConst (CBool True)) <- map (map (.instr)) (lookupNodeST arena y)
      | _ => do
          Just (InstConst (CBool False)) <- map (map (.instr)) (lookupNodeST arena z) | _ => pure Nothing
          pure (other False y)
    pure (other True z)
  _ => pure Nothing

stmtsAfter : UOpId -> List UOpId -> List UOpId
stmtsAfter _ [] = []
stmtsAfter target (u :: us) = if u == target then us else stmtsAfter target us

lowerBoolAccumInFnST : LayoutTable -> Motion s -> FnGraph -> ST s (Maybe FnGraph)
lowerBoolAccumInFnST layouts motion fg = do
  let True = fg.retTy == TBool && not (any (\r => r.kind == RgnLoop || isValueSubRgnKind r.kind) fg.regions)
             && not (any (\n => elem n.op [OpHole, OpFrameOp, OpTailCall]) fg.nodes)
      | False => pure Nothing
  let selfCalls = filter (\n => n.instr == InstCall fg.fnId) fg.nodes
  let True = not (null selfCalls) | False => pure Nothing
  Just (arena, body, nCap, rCap, uses, returns) <- openAccumArenaST fg | Nothing => pure Nothing
  let arity = length body.args
  Just (safe, canMove) <- moveAcrossCallST motion fg body | Nothing => pure Nothing
  let checkCall : UOpNode -> ST s (Maybe BoolArm)
      checkCall c = do
        Just 1 <- readIdTable uses c.nodeId | _ => pure Nothing
        let True = length c.src == arity && c.ty == TBool | False => pure Nothing
        subBS <- computeDescRgnsST arena.rgnMap fg.regions rCap c.home
        Just callRn <- lookupRegionST arena c.home | Nothing => pure Nothing
        let (beforeStmts, tailStmts) = case break (== c.nodeId) callRn.stmts of
              (bs, _ :: ts) => (bs, ts)
              _             => ([], stmtsAfter c.nodeId callRn.stmts)
        beforeSet <- newSTBitSet nCap
        forEachST beforeStmts (setBitST beforeSet)
        seedVec <- newSTVec 16
        forEachST (callRn.term :: tailStmts) (ignore . pushSTVec seedVec)
        forEachST fg.nodes (\n =>
          whenST (n.home /= c.home && !(testBitST subBS n.home)) $
            forEachST n.src (ignore . pushSTVec seedVec))
        seeds <- toListSTVec seedVec
        Right afterUsed <- visitOnceCheckedST nCap seeds (\u =>
          ifST (u == c.nodeId || !(testBitST beforeSet u)) (pure []) $ do
            Just n <- lookupNodeST arena u | Nothing => pure []
            pure (if n.home == c.home then n.src else []))
          | Left _ => pure Nothing
        -- Another self-call anywhere in the subtree blocks the arm.
        -- Only the part after this call (and any floating c.home node used
        -- after it) must move and have a unique exit.
        let inspect : ExitScan -> UOpNode -> ST s ExitScan
            inspect BlockedExit _ = pure BlockedExit
            inspect seen nd = do
              True <- testBitST subBS nd.home | False => pure seen
              let False = nd.nodeId == c.nodeId | True => pure seen
              let False = nd.instr == InstCall fg.fnId | True => pure BlockedExit
              -- An earlier binding can supply a value to the suffix without
              -- moving the operation that computed it across the call.
              True <- ifST (nd.home /= c.home)
                           (pure True)
                           (ifST !(testBitST beforeSet nd.nodeId)
                                 (pure False)
                                 (memberVisited afterUsed nd.nodeId))
                | False => pure seen
              True <- canMove subBS nd | False => pure BlockedExit
              let OpReturn = nd.op | _ => pure seen
              pure (case seen of NoExit => OneExit nd; _ => BlockedExit)
        OneExit retNd <- foldListST inspect NoExit fg.nodes | _ => pure Nothing
        True <- testBitST returns retNd.home | False => pure Nothing
        (InstReturn, [combId]) <- pure (retNd.instr, retNd.src) | _ => pure Nothing
        Just 1 <- readIdTable uses combId | _ => pure Nothing
        Just comb <- lookupNodeST arena combId | Nothing => pure Nothing
        let True = comb.home == retNd.home | False => pure Nothing
        Just (bit, peer) <- matchBoolWhereST arena comb c.nodeId | Nothing => pure Nothing
        pure (Just (MkBoolArm bit c retNd comb peer))
  Just arms <- mapStrictST checkCall selfCalls | Nothing => pure Nothing
  let first :: rest = arms | [] => pure Nothing
  let absorbing = first.absorbing
  let True = all (\a => a.absorbing == absorbing) rest | False => pure Nothing
  -- A call can rely on a local owner until it returns. The replacement
  -- jump must support every loan after those credits have gone away.
  let support = prepareSplit layouts fg
      checkLoan : () -> UOpId -> OwnershipMode -> Maybe ()
      checkLoan _ u Borrow = guard (readableAtSplit support u)
      checkLoan _ _ _ = Just ()
      pinned : BoolArm -> Bool
      pinned arm = isJust (foldOperandModes checkLoan () (ByArguments body.args) arm.call.src)
  let True = all pinned arms | False => pure Nothing
  -- The call closure already checked shrinking on these same self edges.
  -- No tail transfers or pre-existing loops reach this point.
  let borrowOnly = all (\a => a.argMode == Borrow || not (isTrackedLayoutTy a.argTy layouts)) body.args
  removed <- newSTBitSet nCap
  ifST (borrowOnly && safe)
    (do root <- allotST arena.nextRgn
        enterLoopST arena root body [] []
        let loopR = body.rgnId
        forEachST arms (\arm => do
          rHit <- allotST arena.nextRgn
          rMiss <- allotST arena.nextRgn
          cAbs <- appendFreshPureST arena TBool rHit [] (InstConst (CBool absorbing))
          hitRet <- appendFreshTermST arena rHit [cAbs] InstReturn
          missJmp <- appendFreshTermST arena rMiss arm.call.src (InstJump loopR)
          putRegionST arena (MkRegionNode rHit (Just arm.retNd.home) RgnSwitchArm [] [] [] hitRet)
          putRegionST arena (MkRegionNode rMiss (Just arm.retNd.home) RgnSwitchArm [] [] [] missJmp)
          let swKey : Integer = if absorbing then 1 else 0
          putNodeST arena (mkTermNode arm.retNd.nodeId arm.retNd.home [arm.peer] (InstSwitch [(swKey, rHit)] rMiss)).node
          setBitST removed arm.call.nodeId
          setBitST removed arm.comb.nodeId))
    (do lp <- wrapFnBodyInStateLoopST arena body (IdentityValue (CBool (not absorbing)) Owned)
        changed <- newSTBitSet rCap
        let inputs : RegionId -> UOpId -> ST s (UOpId, UOpId)
            inputs rid peer = do
              k <- appendFreshPureST arena TBool rid [] (InstConst (CBool absorbing))
              pure (if absorbing then (k, peer) else (peer, k))
        forEachST arms (\arm => do
          (x, y) <- inputs arm.comb.home arm.peer
          putNodeST arena (mkPureNode arm.comb.nodeId TBool arm.comb.home [lp.loopStateId, x, y] InstWhere).node
          rewriteTermToJumpST arena arm.retNd.nodeId arm.comb.nodeId arm.call.src lp.loopR
          setBitST changed arm.retNd.home
          setBitST removed arm.call.nodeId)
        rewriteStateLoopExitsST arena returns lp (testBitST changed) []
          (\rid, val, _ => do (x, y) <- inputs rid val; appendFreshPureST arena TBool rid [lp.loopStateId, x, y] InstWhere))
  Just <$> compactFnArenaST arena removed

-- Every lowering and the TRMC decline note require a direct self edge.
-- Include tail transfers even when the SCC projection omits them.
public export
recurs : FnGraph -> Bool
recurs f = any (\n => map (.callee) (directCall n) == Just f.fnId) f.nodes

public export
data Recurrent : (0 f : FnGraph) -> Type where
  SelfEdge : (0 present : recurs f = True) -> Recurrent f

tailGate : (f : FnGraph) -> ST s (Verdict (recurs f = False) (Recurrent f))
tailGate f = pure (case decideBool (recurs f) of
  IsFalse none => Reuse none
  IsTrue edge => Run (SelfEdge edge))

data Route = Enter FnId | Worker FnId UOpId UOpId | Loop RegionId UOpId

-- Take the field address while the fresh cell is still owned here.
-- Every enclosing constructor consumes its child, right up to the fill.
openArms : STFnArena s -> List TrmcArm -> Route -> ST s ()
openArms arena arms route = forEachST arms (\a => do
  let rid = a.call.home
  Just r <- lookupRegionST arena rid | Nothing => pure ()
  putNodeST arena a.cell
  dest <- appendFreshStmtST arena (THolePtr arena.retTy) rid [a.cell.nodeId] (InstHole (HoleField a.field))
  region <- expandStmtsST (\u => pure (if u == a.cell.nodeId then [u, dest] else [u])) r
  let transfer = \fn, root =>
        putNodeST arena (mkTermNode r.term rid (root :: dest :: a.call.src) (InstTailCall fn)).node
      fill = \slot => do
        u <- appendFreshStmtST arena TUnit rid [slot, a.topId] (InstHole HoleFill)
        putRegionST arena ({stmts $= (++ [u])} region)
  case route of
    Enter fn => putRegionST arena region >> transfer fn a.topId
    Worker fn root slot => fill slot >> transfer fn root
    Loop target slot => fill slot >> rewriteTermToJumpST arena r.term dest a.call.src target)

-- Promotion slots are strictly increasing. The leading destination
-- parameter is outside their numbering.
promoteLoopArgs : List Nat -> Nat -> List BlockArg -> List BlockArg
promoteLoopArgs [] _ args = args
promoteLoopArgs _ _ [] = []
promoteLoopArgs slots@(slot :: rest) i (a :: args) =
  if i == slot then { argMode := Owned } a :: promoteLoopArgs rest (S i) args
               else a :: promoteLoopArgs slots (S i) args

-- Allocate each pair in slot order but retain all new values before
-- releasing any old ones. A consumed post-call drop pays for the new value.
promoteArm : TrmcPlan s f -> List Nat -> TrmcArm -> ST s ()
promoteArm an slots arm = do
  forEachST arm.postDrops (\(u, _) => setBitST an.removed u)
  let rid = arm.call.home
      paid = map snd arm.postDrops
      step : (List UOpId, List UOpId) -> Nat -> ST s (List UOpId, List UOpId)
      step acc@(dups, drops) slot = do
        Just arg <- pure (listNth slot an.body.args) | Nothing => pure acc
        Just val <- pure (listNth slot arm.call.src) | Nothing => pure acc
        False <- pure (val == arg.argId) | True => pure acc
        ds <- ifST (elem val paid) (pure dups)
                (do u <- appendFreshStmtST an.arena TUnit rid [val] InstDup
                    pure (u :: dups))
        d <- appendFreshStmtST an.arena TUnit rid [arg.argId] (InstDrop DropFull)
        pure (ds, d :: drops)
  (dups, drops) <- foldListST step ([], []) slots
  unlessST (null drops) $ do
    Just r <- lookupRegionST an.arena rid | Nothing => pure ()
    let before = reverseOnto (reverseOnto [arm.cell.nodeId] drops) dups
    r' <- expandStmtsST (\u => pure (if u == arm.cell.nodeId then before else [u])) r
    putRegionST an.arena r'

lowerSingleST : (f : FnGraph) -> TrmcPlan s f -> List Nat -> ST s FnGraph
lowerSingleST f an slots = do
  lp <- wrapFnBodyInStateLoopST an.arena an.body (Destination f.retTy)
  let promoted : List BlockArg -> List UOpId
      promoted args = mapMaybe (\i => map argId (listNth i args)) slots
  unlessST (null slots) $ do
    Just root <- lookupRegionST an.arena lp.newRootR | Nothing => pure ()
    dups <- mapListST (\u => appendFreshStmtST an.arena TUnit lp.newRootR [u] InstDup) (promoted root.args)
    putRegionST an.arena ({ stmts $= (++ dups), decls := [(length root.stmts + length dups, lp.loopR)] } root)
    Just body <- lookupRegionST an.arena lp.loopR | Nothing => pure ()
    let (h :: args) = body.args | [] => pure ()
    putRegionST an.arena ({args := h :: promoteLoopArgs slots 0 args} body)
  openArms an.arena an.arms (Loop lp.loopR lp.loopStateId)
  unlessST (null slots) (forEachST an.arms (promoteArm an slots))
  let exits = promoted an.body.args
  rewriteStateLoopExitsST an.arena an.fnRetBS lp (testBitST an.armRgnBS) exits (\rid, val, _ => do
    drops <- mapListST (\u => appendFreshStmtST an.arena TUnit rid [u] (InstDrop DropFull)) exits
    fill <- appendFreshStmtST an.arena TUnit rid [lp.loopStateId, val] (InstHole HoleFill)
    takeId <- appendFreshStmtST an.arena f.retTy rid [lp.initStateId] (InstHole HoleTake) {result = Refl}
    Just rn <- lookupRegionST an.arena rid | Nothing => pure takeId
    putRegionST an.arena ({ stmts := rn.stmts ++ drops ++ [fill, takeId] } rn)
    pure takeId)
  compactFnArenaST an.arena an.removed

-- Peel the entry and carry (root, destination) through the tail worker.
-- Opening a field changes statements only, so the original region order
-- still lists every exit. Fetch the current header including its new args.
lowerSplitST : UIRModule -> STRef s (Maybe (SortedSet String)) -> STRef s (Bound Functions) ->
               (f : FnGraph) -> TrmcPlan s f -> ST s (FnGraph, FnGraph)
lowerSplitST mod1 labels next f an = do
  used <- case !(readSTRef labels) of
    Just s  => pure s
    Nothing => pure (moduleLabels mod1)
  let label = freshLabel used ("__trmc_" ++ f.fnName)
  writeSTRef labels (Just (insert label used))
  writer <- allotST next
  openArms an.arena an.arms (Enter writer)
  entry <- compactFnArenaST an.arena an.removed
  w <- loadFnArenaST ({ fnId := writer, fnName := label } f)
  root <- freshArgST w f.retTy Owned
  slot <- freshArgST w (THolePtr f.retTy) Owned
  putRegionST w ({args $= (root ::) . (slot ::)} an.body)
  openArms w an.arms (Worker writer root.argId slot.argId)
  let arity = length an.body.args
  forEachST f.regions (\r => do
    let rid = r.rgnId
    False <- testBitST an.armRgnBS rid | True => pure ()
    True <- testBitST an.fnRetBS rid | False => pure ()
    Just rn <- lookupRegionST w rid | Nothing => pure ()
    Just tc <- lookupNodeST w rn.term | Nothing => pure ()
    let finish : List UOpId -> UOpId -> ST s ()
        finish extra val = do
          u <- appendFreshStmtST w TUnit rid [slot.argId, val] (InstHole HoleFill)
          putRegionST w ({ stmts := rn.stmts ++ extra ++ [u] } rn)
          putNodeST w (mkTermNode tc.nodeId tc.home [root.argId] InstReturn).node
    case (tc.instr, tc.src) of
      (InstReturn, [v]) => finish [] v
      (InstTailCall fn, args) =>
        if fn == f.fnId && length args == arity
          then putNodeST w (mkTermNode rn.term rid (root.argId :: slot.argId :: args) (InstTailCall writer)).node
          else do u <- appendFreshStmtST w f.retTy rid args (InstCall fn) {result = Refl}
                  finish [u] u
      _ => pure ())
  pure (entry, !(compactFnArenaST w an.removed))

-- A linked tail transfer is its home region's terminator. Keep its actual
-- operands, and open an arena only once a complete loop is possible.
lowerSelfST : (f : FnGraph) -> Recurrent f -> ST s (Maybe FnGraph)
lowerSelfST f _ = do
  let False = any (\r => r.kind == RgnLoop) f.regions | True => pure Nothing
  let Just body = fastRootRegion f | Nothing => pure Nothing
  leaves <- leavesFnST f
  let arity = length body.args
      collect : Maybe (List UOpNode) -> UOpNode -> ST s (Maybe (List UOpNode))
      collect Nothing _ = pure Nothing
      collect found@(Just edges) n = case n.instr of
        InstHole _ => pure Nothing
        InstCall fn => ifST (fn == f.fnId && !(leaves n.home)) (pure Nothing) (pure found)
        InstTailCall fn => ifST (fn == f.fnId && length n.src == arity && !(leaves n.home))
          (pure (Just (n :: edges))) (pure found)
        _ => pure found
  Just edges@(_ :: _) <- foldListST collect (Just []) f.nodes | _ => pure Nothing
  arena <- loadFnArenaST f
  root <- allotST arena.nextRgn
  enterLoopST arena root body [] []
  forEachST edges (\n => putNodeST arena (mkTermNode n.nodeId n.home n.src (InstJump body.rgnId)).node)
  Just <$> freezeFnArenaST arena

public export
record TailOutput (0 input : UIRModule) where
  constructor MkTailOutput
  nextFn : Bound Functions
  outFns : List FnGraph
  delta  : DeltaRow input.fns outFns

public export
tailModule : (m : UIRModule) -> TailOutput m -> UIRModule
tailModule m out = MkUIRModule m.roots out.nextFn m.sums m.closures out.outFns

export
runTailPassWithNotes : OptNotesConfig -> LayoutTable -> (mod1 : UIRModule) ->
                       Either VerifyError (TailOutput mod1, TailStats, List OptNote)
runTailPassWithNotes cfg layouts mod1 = runST (\s => do
    cg <- computeCallGraphST {s} mod1
    multi <- newSTBitSet mod1.nextFn
    forSuspendingST cg (\scc => case scc of
      _ :: _ :: _ => forEachST scc (setBitST multi)
      _ => pure ())
    motion <- computeMotionST mod1 cg
    labels <- newSTRef (the (Maybe (SortedSet String)) Nothing)
    next <- newSTRef mod1.nextFn
    workers <- newSTRef (the (List FnGraph) [])
    stats <- newSTRef (MkTailStats cg.tailTransfers 0 0 0)
    noteLog <- newOptNoteLog cfg
    let lower : (f : FnGraph) -> Recurrent f -> ST s (Maybe FnGraph)
        lower f edge = do
          let emit : (TailStats -> TailStats) -> FnGraph -> ST s (Maybe FnGraph)
              emit bump g = modifySTRef stats bump >> pure (Just g)
          inMulti <- testBitST multi f.fnId
          let hasDirectSelf = anyList (\n => n.instr == InstCall f.fnId) f.nodes
          plan <- ifST (inMulti || not hasDirectSelf) (pure Nothing) (planTrmcST noteLog layouts f)
          case plan of
            Just an => do
              g <- case an.shape of
                TrmcSingleLoop slots => do
                  loop <- lowerSingleST f an slots
                  emitOptNoteST noteLog PassTrmc f.fnName SubjFn (OptApplied AppTrmcLoop)
                  pure loop
                TrmcSplitWorker => do
                  (entry, worker) <- lowerSplitST mod1 labels next f an
                  emitOptNoteST noteLog PassTrmc f.fnName SubjFn (OptApplied AppTrmcWorker)
                  modifySTRef workers (worker ::)
                  pure entry
              emit ({ trmcLoopsLowered $= S }) g
            Nothing => do
              False <- pure inMulti | True => pure Nothing
              Nothing <- ifST hasDirectSelf (lowerAccumInFnST CountedResult f) (pure Nothing)
                | Just (_, g) => emit ({ accumLoopsLowered $= S }) g
              Nothing <- ifST hasDirectSelf (lowerBoolAccumInFnST layouts motion f) (pure Nothing)
                | Just g => emit ({ accumLoopsLowered $= S }) g
              maybe (pure Nothing) (emit ({ selfLoopsLowered $= S })) !(lowerSelfST f edge)
        walk : (fs : List FnGraph) -> ST s (Either VerifyError (outFns : List FnGraph ** DeltaRow fs outFns))
        walk [] = do
          extra <- readSTRef workers
          pure $ case extra of
            [] => Right ([] ** DeltaNil)
            _  => Right (reverse extra ** DeltaAdd)
        walk (f :: fs) = do
          mEdited <- case !(tailGate f) of
            Reuse _ => pure Nothing
            Run edge => lower f edge
          case mEdited of
            Nothing => do
              Right (ys ** tl) <- walk fs | Left err => pure (Left err)
              pure (Right (f :: ys ** DeltaKeep tl))
            Just g => case sameSignatureDec g f of
              No _ => pure (Left (ErrInFunction f.fnName (ErrBadRootRegion g.root)))
              Yes _ => do
                Right (ys ** tl) <- walk fs | Left err => pure (Left err)
                pure (Right (g :: ys ** DeltaReplace tl))
    Right (outFns ** delta) <- walk mod1.fns | Left err => pure (Left err)
    end <- readSTRef next
    pure (Right (MkTailOutput end outFns delta, !(readSTRef stats), !(readOptNotesST noteLog))))
