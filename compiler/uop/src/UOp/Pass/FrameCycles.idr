-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Interprocedural call-graph Tarjan SCC detection for non-tail recursive call
||| cycles, thin sentinel-frame entry wrappers, return dispatchers
||| (`__idr_ret_s<N>_r<M>`) with pure-continuation inlining, and cyclic SCC
||| orchestration in flat O(1) `Linear.ST` (`STTables`).
module UOp.Pass.FrameCycles

import Data.Bits
import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.Vect
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.InlineGraph
import UOp.Pass.Destination
import UOp.Pass.ExpandReuse
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import public UOp.Pass.FrameTransform

%hide Prelude.(>>)
%default total

-- Frame-cycle planning statistics

public export
record FrameStats where
  constructor MkFrameStats
  frameCyclesFound : Nat
  frameOpsMarked   : Nat

public export
Eq FrameStats where
  a == b = a.frameCyclesFound == b.frameCyclesFound
        && a.frameOpsMarked   == b.frameOpsMarked

public export
Show FrameStats where
  show s = "FrameStats{cycles=" ++ show s.frameCyclesFound
        ++ ", frameOps=" ++ show s.frameOpsMarked ++ "}"

-- Keep restoration rights attached to the generated dispatcher, even
-- while removing inlined continuations and renumbering functions.
plain : FnGraph -> Fragment
plain f = Built f [] []

||| What a function is for in a component that uses the frame stack.
||| `Overflow` takes the calls beyond the native bound, `Shadowed` runs only
||| below it, and `Shared` also serves a member that has no native entry.
public export
data FrameRole = Direct | Overflow | Shadowed | Shared

export
data FrameLoans : (0 table : LayoutTable) -> (0 originalGraph : UIRModule) ->
                  (0 credits : Counted table originalGraph) -> (0 m : UIRModule) -> Type where
  Delivered : List Activation -> FnFacts FrameRole -> (rows : List Fragment) ->
              (0 exact : map Fragment.graph rows = m.fns) -> FrameLoans table originalGraph credits m

export
activations : FrameLoans table originalGraph credits m -> List Activation
activations (Delivered xs _ _ _) = xs

export
frameRoles : FrameLoans table originalGraph credits m -> FnFacts FrameRole
frameRoles (Delivered _ roles _ _) = roles

export
fragments : FrameLoans table originalGraph credits m -> List Fragment
fragments (Delivered _ _ rows _) = rows

-- Helpers

retDispName : Nat -> Nat -> String
retDispName sccId rtIdx = "__idr_ret_s" ++ show sccId ++ "_r" ++ show rtIdx

-- A result owns one dispatcher. Its callers share the exact sentinel
-- layout, and a continuation can accept only that dispatcher's value.
Entry : FnId -> ResultFrame -> Type
Entry dispatcher reply = Subset SccMember (\m => (m.dispatcher = dispatcher, m.result = reply))

record ReturnGroup (0 s : Type) where
  constructor Returns
  dispatcher : FnId
  name : String
  reply : ResultFrame
  callers : STRef s (List (Entry dispatcher reply))
  resumes : STRef s (List (Subset ContRec (\c => c.retTy = resultType reply), FnGraph))

Results : Type -> Type
Results s = SM.SortedMap (Nat, Nat) (List (ReturnGroup s))

-- The key narrows the search. Only equality of the full types admits
-- an arm, including for widths or products with a common discriminant.
resultKey : Ty -> (Nat, Nat)
resultKey ty = (tyTag ty, case ty of TSum sid => sid; _ => 0)

matching : (ty : Ty) -> List (ReturnGroup s) ->
           Maybe (Subset (ReturnGroup s) (\r => ty = resultType r.reply))
matching ty [] = Nothing
matching ty (r :: rs) = case decEqTy ty (resultType r.reply) of
  Yes same => Just (Element r same)
  No _ => matching ty rs

ensureResultST : Nat -> STRef s (Bound Functions) -> LayoutTable -> STVec s (ReturnGroup s) -> STRef s (Results s) ->
                 Ty -> ST s (Maybe (ReturnGroup s))
ensureResultST sccId next layouts vec index ty = do
  known <- readSTRef index
  let key = resultKey ty
      rows = fromMaybe [] (SM.lookup key known)
  case matching ty rows of
    Just (Element r _) => pure (Just r)
    Nothing => do
      let Just result = sentinel layouts ty | Nothing => pure Nothing
      n <- lenSTVec vec
      let row = Returns !(allotST next) (retDispName sccId n) result !(newSTRef []) !(newSTRef [])
      _ <- pushSTVec vec row
      writeSTRef index (SM.insert key (row :: rows) known)
      pure (Just row)

-- 1. Entry wrapper: pushes sentinel frame (tag=0), calls `__fr`, loads return slot, pops sentinel

||| Bounded native-stack fast-path budget for non-tail cycles.
||| Covers balanced trees and typical compiler traversals on the hardware stack
||| while keeping per-SCC native stack demand statically verified in `Driver`.
public export
nativeFastBudget : Nat
nativeFastBudget = 192

hasHoleRoot : UOpNode -> Bool
hasHoleRoot nd = nd.instr == InstHole HoleRoot

canRunNativeFast : FnGraph -> Bool
canRunNativeFast fg =
  isJust (fastRootRegion fg)
  && not (any (\nd => hasHoleRoot nd || nd.op == OpFrameOp) fg.nodes)
  && not (any (isValueSubRgnKind . (.kind)) fg.regions)

buildEntryWrapperST : SccMember -> ST s (FnGraph, UOpId, List UOpId)
buildEntryWrapperST m = do
  arena <- newEmptyFnArenaST m.overflow (maybe m.name (const (m.name ++ "__slow")) m.fast) (resultType m.result)
  initArg <- case m.loopInit of
    Nothing => pure (the (List UOpId) [])
    Just iCv => do
      ic <- appendFreshPureST arena (constTy iCv) rootId [] (InstConst iCv)
      pure [ic]
  (call, loads) <- callWorkerST arena m initArg
  pure (!(freezeFnArenaST arena), call, loads)

-- The bounded native entry of a member. Its framed entry then takes the
-- calls that exceed the bound.
buildFastTrampolineST : SccMember -> FnId -> ST s FnGraph
buildFastTrampolineST m fast = do
  arena <- newEmptyFnArenaST m.self m.name (resultType m.result)
  params <- frameArgsST arena m.origParams
  cId <- appendFreshPureST arena (TInt W32 Unsigned) rootId []
           (InstConst (CBits W32 Unsigned (maskBits W32 (cast nativeFastBudget))))
  tcId <- appendFreshTermST arena rootId (map argId params ++ [cId]) (InstTailCall fast)
  putRegionST arena (MkRegionNode rootId Nothing RgnFnBody params [] [] tcId)
  freezeFnArenaST arena

-- LLVM TailCallElim only introduces an accumulator when an associative
-- scalar/vector binary op consumes a self-call result; pointer and
-- aggregate-struct returns can never trigger accumulator introduction.
canAccumulateInLlvm : LayoutTable -> Ty -> Bool
canAccumulateInLlvm lays ty = case ty of
  TStr           => False
  TBuffer        => False
  TIOArray _     => False
  TIORef _       => False
  TArray _ _     => False
  TLArray _ _    => False
  TReuseTok      => False
  TBuilder       => False
  TProd (_ :: _) => False
  TSum sid => case findSum sid lays of
    Just si => case si.repr of
      SLZeroWord                 => True
      SLPureEnum _               => True
      SLScalarNiche _ _ _ _ _ _  => True
      SLScalarEither _ _ _ _ _ _ _ => True
      SLBitPacked _ _ _          => True
      SLNullPtrOption _ _ _ TBig => True
      _                          => False
    Nothing => False
  _ => True

buildFastWorker : LayoutTable -> FnGraph -> SccMember -> SM.SortedMap FnId FnId -> Maybe FnGraph
buildFastWorker layouts source m fastMap = do
  fast <- m.fast
  oldRoot <- fastRootRegion source
  let ([bId, swId, slowCallId, slowRetId, oneId, decId], capN) = allotAll 6 (definitionCapacity source)
      ([rEntry, rSlow], _) = allotAll 2 (regionCapacity source)
      -- LLVM's TailCallElim accumulator rewrite can insert arithmetic before
      -- `ret` even after `musttail`, breaking the verifier when an SCC member
      -- returning an LLVM scalar/vector has a non-tail call into the SCC
      -- (either directly or exposed by LLVM inlining a mutual SCC callee)
      -- alongside a `musttail` exit. Keep `musttail` (and zero budget burn on
      -- tail transfers) for pointer/struct returns and TRMC workers.
      isTrmcWorker = any (\nd => nd.op == OpHole) source.nodes
      avoidMustTail = not isTrmcWorker && canAccumulateInLlvm layouts source.retTy
      rBody = source.root
      origArgs = oldRoot.args
      budgetArg = MkBlockArg bId (TInt W32 Unsigned) Owned
      entryRgn = MkRegionNode rEntry Nothing RgnFnBody (origArgs ++ [budgetArg]) [] [] swId
      swNode = (mkTermNode swId rEntry [bId] (InstSwitch [(0, rSlow)] rBody)).node
      (slowRgn, slowNodes) =
        if avoidMustTail then
          let cNd = (mkStmtNode slowCallId source.retTy rSlow (map argId origArgs) (InstCall m.overflow) {result = Refl}).node
              rNd = (mkTermNode slowRetId rSlow [slowCallId] InstReturn).node
          in (MkRegionNode rSlow (Just rEntry) RgnSwitchArm [] [] [slowCallId] slowRetId, the (List UOpNode) [cNd, rNd])
        else
          let tNd = (mkTermNode slowCallId rSlow (map argId origArgs) (InstTailCall m.overflow)).node
          in (MkRegionNode rSlow (Just rEntry) RgnSwitchArm [] [] [] slowCallId, [tNd])
      oneNode = (mkPureNode oneId (TInt W32 Unsigned) rBody [] (InstConst (CBits W32 Unsigned 1))).node
      decNode = (mkPureNode decId (TInt W32 Unsigned) rBody [bId, oneId] (InstAlu AluSub)).node
      usesDec = any (\nd => case directCall nd of
        Just (MkCallTarget TailCall fn)   => avoidMustTail && isJust (SM.lookup fn fastMap)
        Just (MkCallTarget DirectCall fn) => isJust (SM.lookup fn fastMap)
        Nothing => False) source.nodes
      goNodes : Bound Definitions -> List UOpNode -> List UOpNode -> SM.SortedMap UOpId UOpId ->
                (List UOpNode, SM.SortedMap UOpId UOpId)
      goNodes _ [] acc terms = (reverse acc, terms)
      goNodes nxt (nd :: rest) acc terms = case nd.instr of
        InstCall fn => case SM.lookup fn fastMap of
          Just worker => goNodes nxt rest (retargetCall nd worker (nd.src ++ [decId]) :: acc) terms
          Nothing => goNodes nxt rest (nd :: acc) terms
        InstTailCall fn =>
          if avoidMustTail then
            let (call, next) = allot nxt
                (callee, args) = case SM.lookup fn fastMap of
                  Just worker => (worker, nd.src ++ [decId])
                  Nothing => (fn, nd.src)
                cNd = (mkStmtNode call source.retTy nd.home args (InstCall callee) {result = Refl}).node
                rNd = (mkTermNode nd.nodeId nd.home [call] InstReturn).node
            in goNodes next rest (rNd :: cNd :: acc) (SM.insert nd.nodeId call terms)
          else case SM.lookup fn fastMap of
            Just worker => goNodes nxt rest (retargetCall nd worker (nd.src ++ [bId]) :: acc) terms
            Nothing => goNodes nxt rest (nd :: acc) terms
        _ => goNodes nxt rest (nd :: acc) terms
      (bodyNodes, termCalls) := goNodes capN source.nodes [] SM.empty
      rewriteRgn : RegionNode -> RegionNode
      rewriteRgn rn =
        let rn1 = case SM.lookup rn.term termCalls of
              Nothing => rn
              Just cid => { stmts $= (++ [cid]) } rn
        in if rn1.rgnId == rBody
             then { parent := Just rEntry, kind := RgnSwitchArm, args := [] } rn1
             else rn1
      extra = if usesDec
                then (swNode :: slowNodes) ++ [oneNode, decNode]
                else swNode :: slowNodes
  Just (MkFnGraph fast (m.name ++ "__fast") source.retTy rEntry (extra ++ bodyNodes)
                  (entryRgn :: slowRgn :: map rewriteRgn source.regions))

-- 2. Pure single-region continuation inlining directly into return dispatcher switch arm

tryInlinePureContST : RegionId -> List UOpId -> FnGraph -> STFnArena s ->
                       ST s (Either VerifyError (Maybe UOpId))
tryInlinePureContST rArm contArgs cfg dfgArena = do
  let kept = pureST {s} (the (Either VerifyError (Maybe UOpId)) (Right Nothing))
  let [root] = cfg.regions | _ => kept
  let True = null root.stmts && null root.decls && length root.args == length contArgs | False => kept
  let body = cfg.nodes
  let Just exit = lookupNode root.term body | Nothing => pure (Left (ErrMissingNode root.term))
  let True = exit.op == OpTailCall && all (\n => n.nodeId == root.term || opRole n.op == RolePure) body
    | False => kept

  -- Assign the whole body before resolving uses. Until every source is
  -- mapped, no node enters the dispatcher.
  names <- fromListNatMap (definitionCapacity cfg) (zip root.params contArgs)
  forEachST body (numberValueST dfgArena.nextNode names . (.nodeId))
  scopes <- fromListNatMap (regionCapacity cfg) [(root.rgnId, rArm)]
  Right code <- mapCheckedST (relocateNodeST names scopes) body | Left err => pure (Left err)
  forEachST code (putNodeST dfgArena)
  map (map Just) (orMissing ErrMissingNode (lookupNatMap names) root.term)

-- 3. Return dispatcher `__idr_ret_s<sccId>_r<rtIdx>(vVal : Owned retTy) -> Unit`

buildRetDispatcherST : ReturnGroup s -> STMap FnId s Fragment ->
                       STNatMap s ReturnPoint -> STVec s Activation -> ST s (Either FrameError Fragment)
buildRetDispatcherST group fns arms evidence = do
  let result = group.reply
      retTy = resultType result
  conts <- map reverse (readSTRef group.resumes)
  dfgArena <- newEmptyFnArenaST group.dispatcher group.name TUnit
  arg <- freshArgST dfgArena retTy Owned
  let vVal = arg.argId
  top <- beginDispatchST dfgArena

  -- Arm 0: external caller sentinel frame
  rSent <- allotST dfgArena.nextRgn
  stores <- storeResultST dfgArena rSent top result vVal
  entries <- map reverse (readSTRef group.callers)
  forEachST entries (\(Element m _) => do
    (wrapper, call, loads) <- buildEntryWrapperST m
    whenJustST m.fast (\fast => insertST fns m.self (plain !(buildFastTrampolineST m fast)))
    insertST fns m.overflow (plain wrapper)
    _ <- pushSTVec evidence (initialActivation group.dispatcher rSent result vVal stores m.overflow m.self call loads)
    pure ())
  uConst  <- emitConstUnitST dfgArena rSent
  sentRet <- appendFreshTermST dfgArena rSent [uConst] InstReturn
  putRegionST dfgArena (MkRegionNode rSent (Just rootId) RgnSwitchArm [] [] stores sentRet)

  -- Continuation arms
  restored <- newSTRef []
  Right contArms <- mapCheckedST (\(Element cr _, body) => do
    rArm <- allotST dfgArena.nextRgn
    (loaded, pop, pins) <- restoreCapturesST dfgArena rArm top cr
    let contArgs = loaded ++ [vVal]
    Right target <- ifST (canInline cr) (tryInlinePureContST rArm contArgs body dfgArena) (pure (Right Nothing))
      | Left err => pure (Left (BrokenFrame cr.contName err))
    (exit, action) <- case target of
      Just t => do
        deleteST fns cr.resume
        pure (t, Inlined)
      Nothing => do
        t <- emitFrameTailCallST dfgArena rArm contArgs cr.resume
        pure (t, Continue cr.resume)
    putRegionST dfgArena (MkRegionNode rArm (Just rootId) RgnSwitchArm [] [] (loaded ++ [pop]) exit)
    modifySTRef restored (resumeAt exit pins)
    insertNatMap arms cr.tag (Arm group.dispatcher rArm action loaded)
    pure (Right (cast cr.tag, rArm))) conts | Left err => pure (Left err)

  rDef <- allotST dfgArena.nextRgn
  failure <- appendFreshTermST dfgArena rDef []
               (InstCrash CrashNoClauseMatched (MkLoc dfgArena.fnName 0 0))
  putRegionST dfgArena (MkRegionNode rDef (Just rootId) RgnSwitchArm [] [] [] failure)
  finishDispatchST dfgArena top arg ((0, rSent) :: contArms) rDef
  pure (Right (Built !(freezeFnArenaST dfgArena) !(readSTRef restored) []))

-- 4. A closed accumulator loop can become the worker's entry.

matchPeelHeaderST : STFnArena s -> FnGraph -> ST s (Maybe (RegionId, RegionNode, ConstVal))
matchPeelHeaderST arena frFg = do
  Just root <- lookupRegionST arena frFg.root | Nothing => pure Nothing
  let ([], [(0, body)]) = (root.stmts, root.decls) | _ => pure Nothing
  Just jump <- lookupNodeST arena root.term | Nothing => pure Nothing
  Just loop <- lookupRegionST arena body | Nothing => pure Nothing
  let Just EnterLoop = transferClass frFg.root [] loop | _ => pure Nothing
  let (InstJump target, ini :: rest) = (jump.instr, jump.src) | _ => pure Nothing
  let acc :: args = loop.args | _ => pure Nothing
  let True = target == body && rest == root.params && sameArgumentSpecs args root.args
    | False => pure Nothing
  Just value <- lookupNodeST arena ini | Nothing => pure Nothing
  let InstConst literal = value.instr | _ => pure Nothing
  pure (if value.ty == acc.argTy && isImmortalVal value
          then Just (body, loop, literal) else Nothing)

peelAccumLoopInPlaceST : FnGraph -> ST s (FnGraph, Maybe ConstVal)
peelAccumLoopInPlaceST frFg =
  ifST (any (\nd => nd.op == OpHole) frFg.nodes) (pure (frFg, Nothing)) $ do
    arena <- loadFnArenaST frFg
    mHdr  <- matchPeelHeaderST arena frFg
    case mHdr of
      Nothing => pure (frFg, Nothing)
      Just (loopR, loopRn, initCv) => do
        nCap <- readSTRef arena.nextNode
        rCap <- readSTRef arena.nextRgn
        inLoopRgnBS <- computeDescRgnsST arena.rgnMap frFg.regions rCap loopR
        inLoopNdBS  <- newSTBitSet nCap
        forEachST frFg.regions (\r => do
          inR <- testBitST inLoopRgnBS r.rgnId
          whenST inR (forEachST r.args (setBitST inLoopNdBS . argId)))
        forEachST frFg.nodes (\nd => do
          inR <- testBitST inLoopRgnBS nd.home
          whenST inR (setBitST inLoopNdBS nd.nodeId))
        closedRef <- newSTRef True
        forEachST frFg.nodes (\nd => do
          ok0 <- readSTRef closedRef
          whenST ok0 $ do
            inN <- testBitST inLoopNdBS nd.nodeId
            whenST inN $ do
              forEachST nd.src (\u => do
                ok1 <- readSTRef closedRef
                whenST ok1 $ do
                  sIn <- testBitST inLoopNdBS u
                  unlessST sIn (writeSTRef closedRef False))
              forEachST (nodeRefRegions nd) (\t => do
                ok2 <- readSTRef closedRef
                whenST ok2 $ do
                  tIn <- testBitST inLoopRgnBS t
                  unlessST tIn (writeSTRef closedRef False)))
        closed <- readSTRef closedRef
        ifST (not closed) (pure (frFg, Nothing)) $ do
          forEachST frFg.nodes (\nd => do
            let InstJump target = nd.instr | _ => pure ()
            whenST (target == loopR) $ do
              inN <- testBitST inLoopNdBS nd.nodeId
              whenST inN $
                putNodeST arena (mkTermNode nd.nodeId
                  nd.home nd.src (InstTailCall frFg.fnId)).node)
          forEachST frFg.regions (\r => do
            inR <- testBitST inLoopRgnBS r.rgnId
            ifST inR
              (whenST (r.rgnId == loopR) $
                putRegionST arena ({ parent := Nothing, kind := RgnFnBody } r))
              (deleteRegionST arena r.rgnId))
          writeSTRef arena.rootRef loopR
          -- Keep original IDs: call credits are indexed before peeling.
          forEachST frFg.nodes (\n => do
            live <- testBitST inLoopNdBS n.nodeId
            unlessST live (deleteNodeST arena n.nodeId))
          pure (!(freezeFnArenaST arena), Just initCv)

-- 5. Rewrite one cyclic SCC onto the contiguous LIFO frame stack

rewriteFrReturnsST : SccMember -> SM.SortedMap FnId SccMember -> FnGraph -> ST s FnGraph
rewriteFrReturnsST selfMem memMap frFg0 = do
  arena   <- loadFnArenaST frFg0
  rCap    <- readSTRef arena.nextRgn
  fnRetBS <- computeFnRetRgnsST arena.rgnMap frFg0.regions rCap
  forEachST frFg0.regions (\rn0 => do
    let rid = rn0.rgnId
    isFr <- testBitST fnRetBS rid
    whenST isFr $ do
      mRn <- lookupRegionST arena rid
      whenJustST mRn (\rn => do
        mTn <- lookupNodeST arena rn.term
        whenJustST mTn (\tn =>
          case tn.instr of
            InstReturn => do
              retArg <- case tn.src of
                          (v :: _) => pure v
                          []       => emitConstUnitST arena rid
              putNodeST arena (mkTermNode rn.term rid [retArg] (InstTailCall selfMem.dispatcher)).node
            InstTailCall fn =>
              case SM.lookup fn memMap of
                Just callee => do
                  newSrc <- case callee.loopInit of
                    Nothing => pure tn.src
                    Just iCv => do
                      ic <- appendFreshPureST arena (constTy iCv) rid [] (InstConst iCv)
                      pure (ic :: tn.src)
                  putNodeST arena (mkTermNode tn.nodeId
                    rid newSrc (InstTailCall callee.framed)).node
                Nothing =>
                  unlessST (fn == selfMem.framed) $ do
                    putNodeST arena (mkStmtNode tn.nodeId
                      (resultType selfMem.result) rid tn.src (InstCall fn)).node
                    tcId <- emitFrameTailCallST arena rid [rn.term] selfMem.dispatcher
                    putRegionST arena ({ stmts := rn.stmts ++ [rn.term], term := tcId } rn)
            _ => pure ())))
  freezeFnArenaST arena

-- A declaration may be shared by several suffixes. Finish the body before
-- any predecessor can copy it. Calls in one spine run last-to-first in the
-- planner: a split preserves the IDs of all preceding statements.
inCycle : SM.SortedMap FnId SccMember -> UOpNode -> Bool
inCycle members n = case directCall n of
  Just ct => isJust (SM.lookup ct.callee members)
  Nothing => False

-- Children come before their parents. A region that is still waiting at the
-- end waits for itself.
splitOrderST : SM.SortedMap FnId SccMember -> FnGraph -> ST s (Either VerifyError (List UOpId))
splitOrderST members fg = do
  arena <- loadFnArenaST fg
  cap <- readSTRef arena.nextRgn
  fnRet <- computeFnRetRgnsST arena.rgnMap fg.regions cap
  loops <- computeInLoopRgnsST arena.rgnMap fg.regions cap
  let regionAt = orMissing ErrMissingRegion (lookupRegionST arena)
  pending <- newSTIdTable cap (the Nat 0)
  users <- newSTNatMap cap
  calls <- newSTNatMap cap
  ready <- newVisitWorklist cap
  Right _ <- mapCheckedST (\r => do
    Right nodes <- mapCheckedST (orMissing ErrMissingNode (lookupNodeST arena)) (r.term :: r.stmts)
      | Left err => pure (Left err)
    Right entered <- mapCheckedST regionAt (concatMap (\n => case n.instr of InstJump to => [to]; _ => []) nodes)
      | Left err => pure (Left err)
    Right owned <- mapCheckedST regionAt (map snd r.decls ++ concatMap childRegionsOfNode nodes)
      | Left err => pure (Left err)
    -- The loop's declaration supplies the ownership edge. A backedge
    -- to an active loop does not introduce another region to split.
    let needs = filter ((/= RgnLoop) . (.kind)) entered ++ owned
    forEachST needs (\child => consNatMap users child.rgnId r.rgnId)
    writeIdTable pending r.rgnId (length needs)
    stage <- testBitST fnRet r.rgnId
    loop <- testBitST loops r.rgnId
    insertNatMap calls r.rgnId
      (if stage && not loop then map (.nodeId) (filter (inCycle members) (reverse (drop 1 nodes))) else [])
    whenST (null needs) (ignore (pushWorklist ready r.rgnId))
    pure (Right ())) fg.regions | Left err => pure (Left err)
  order <- newSTRef []
  drainVisitOnce ready (\rid => do
    modifySTRef order (rid ::)
    parents <- lookupNatMapOr users rid []
    forEachST parents (\p => do
      modifyIdTable pending p pred
      Just Z <- readIdTable pending p | _ => pure ()
      ignore (pushWorklist ready p)))
  Right _ <- mapCheckedST (\r => map (\seen => if seen then Right () else Left (ErrCyclicRegionTree r.rgnId))
                                     (isVisited ready r.rgnId)) fg.regions | Left err => pure (Left err)
  map (map concat) (mapCheckedST (orMissing ErrMissingRegion (lookupNatMap calls)) (reverse !(readSTRef order)))

-- A tail in a value body still returns to this activation. Function
-- tails already target internal workers, so neither form of direct call
-- may re-enter this component through an original entry wrapper.
record Finished (0 members : SM.SortedMap FnId SccMember) where
  constructor Closed
  body : Fragment
  0 clear : find (inCycle members) body.graph.nodes = Nothing

finish : (members : SM.SortedMap FnId SccMember) -> Fragment -> Either FrameError (Finished members)
finish members row with (find (inCycle members) row.graph.nodes) proof present
  _ | Just n = Left (BrokenFrame row.graph.fnName (ErrPhaseViolation PhPostFrames n.op n.nodeId))
  _ | Nothing = Right (Closed row present)

data Pieces : (0 members : SM.SortedMap FnId SccMember) -> (0 sites : List UOpId) -> Type where
  Worker : Finished members -> Pieces members []
  Resume : ContRec -> Finished members -> Pieces members more -> Pieces members (u :: more)

splitAllST : Nat -> Nat -> STRef s (Bound Functions) -> (members : SM.SortedMap FnId SccMember) -> (layouts : LayoutTable) ->
             (source : FnGraph) -> CallCredits layouts source -> SplitReads layouts source -> Fragment ->
             (sites : List UOpId) -> ST s (Either FrameError (Pieces members sites))
splitAllST _ _ _ members _ _ _ _ row [] = pure (map Worker (finish members row))
splitAllST scc tag next members layouts source credit reads row (u :: us) = do
  Right split <- splitOneCyclicCallSiteST scc tag next members layouts row source credit reads u
    | Left e => pure (Left e)
  let Right cont = finish members split.newContFn | Left e => pure (Left e)
  Right tail <- splitAllST scc (S tag) next members layouts source credit reads split.updatedCaller us
    | Left e => pure (Left e)
  pure (Right (Resume split.newContRec cont tail))

-- Keep global continuation numbering in split order. The per-result
-- lists are reversed once on consumption, preserving the arm order.
installST : (Fragment -> ST s ()) -> Results s -> Nat -> Pieces members todo -> ST s (Either FrameError Nat)
installST add _ next (Worker worker) = do
  add worker.body
  pure (Right next)
installST add index next (Resume row cont rest) = do
  let Just (Element target same) = matching row.retTy (fromMaybe [] (SM.lookup (resultKey row.retTy) index))
    | Nothing => pure (Left (UnpaidFrame row.contName (ErrUnverifiedCredit row.callId CFInvalidFrameRoute)))
  modifySTRef target.resumes ((Element row same, cont.body.graph) ::)
  add cont.body
  installST add index (S next) rest

-- These members call each other's fast workers.
shareFast : STRef s (Bound Functions) -> STMap FnId s (SM.SortedMap FnId FnId) -> List FnId -> ST s ()
shareFast next fastPlan fns = do
  workers <- SM.fromList <$> mapListST (\fn => map (fn,) (allotST next)) fns
  forEachST fns (\fn => insertST fastPlan fn workers)

-- Every member arrives with its original body and the credits of its calls.
-- Components are disjoint, so all of them write to one `fastPlan`.
lowerCyclicSccST : Nat -> (layouts : LayoutTable) -> List (g : FnGraph ** CallCredits layouts g) ->
                   STMap FnId s (SM.SortedMap FnId FnId) -> STRef s (Bound Functions) -> STMap FnId s Fragment -> STRef s (List (FnId, FrameRole)) -> STVec s Activation ->
                   ST s (Either FrameError Nat)
lowerCyclicSccST sccId layouts cycle fastPlan next fns roles evidence = do
  results   <- newSTVec 4
  registry  <- newSTRef SM.empty
  -- Compute per-member bounded native-stack fast workers. When every member of
  -- the SCC qualifies, one shared fast subgraph covers all of them. When an SCC
  -- mixes fast-eligible and framed-only members, partition the fast-eligible
  -- subset into its own Tarjan SCCs: each cyclic subcomponent gets a closed
  -- countdown-bounded fast graph whose outgoing calls target either downstream
  -- trampolines (constant budget) or framed-only sentinel wrappers (which never
  -- re-enter any trampoline or fast worker).
  let eligible = filter canRunNativeFast (map (\(source ** _) => source) cycle)
  if length eligible == length cycle
    then shareFast next fastPlan (map (.fnId) eligible)
    else do
      let place = SM.fromList (map (\(i, g) => (g.fnId, i)) (indexFrom 0 eligible))
      ids <- fromListSTVec (map (.fnId) eligible)
      adj <- newSTIdTable (length eligible) (the (List Nat) [])
      forEachST (indexFrom 0 eligible) (\(i, g) =>
        writeIdTable adj i (mapMaybe (\ct => SM.lookup ct.callee place) (mapMaybe directCall g.nodes)))
      forEachST !(strongComponentsST adj) (\comp => do
        cyclic <- case comp of
          [i] => maybe False (elem i) <$> readIdTable adj i
          _   => pure True
        whenST cyclic (mapListST (readSTVec ids) comp >>= shareFast next fastPlan . catMaybes))
  Right members <- mapCheckedST (\paid@(fg ** _) => do
    framed <- allotST next
    (frPeeled, mInit) <- peelAccumLoopInPlaceST ({ fnId := framed, fnName $= (++ "__fr"), retTy := TUnit } fg)
    Just group <- ensureResultST sccId next layouts results registry fg.retTy
      | Nothing => pure (Left (FrameTooWide fg.fnName))
    fast <- map (>>= SM.lookup fg.fnId) (lookupST fastPlan fg.fnId)
    overflow <- maybe (pure fg.fnId) (const (allotST next)) fast
    let entry : Entry group.dispatcher group.reply
        entry = Element (MkSccMember fg.fnId fg.fnName framed overflow fast fg.params group.reply group.dispatcher mInit)
                        (Refl, Refl)
    let Element mem _ = entry
    modifySTRef group.callers (entry ::)
    whenJustST fast (\_ => modifySTRef roles ((framed, Shadowed) ::) >> modifySTRef roles ((overflow, Overflow) ::))
    pure (Right (mem, frPeeled, paid))) cycle | Left err => pure (Left err)
  let memMap = SM.fromList (map (\(mem, _, _) => (mem.self, mem)) members)
      common = if all (\(mem, _, _) => isJust mem.fast) members then Shadowed else Shared
  index <- readSTRef registry
  made <- newSTVec 4
  counter <- newSTRef 0
  Right _ <- mapCheckedST (\(mem, fr, (source ** credit)) => do
    worker <- rewriteFrReturnsST mem memMap fr
    Right order <- splitOrderST memMap worker | Left err => pure (Left (BrokenFrame worker.fnName err))
    tag <- readSTRef counter
    let reads = prepareSplit layouts source
    Right code <- splitAllST sccId tag next memMap layouts source credit reads (plain worker) order
      | Left err => pure (Left err)
    let add : Fragment -> ST s ()
        add row = do
          insertST fns row.graph.fnId row
          ignore (pushSTVec made row)
          unlessST (row.graph.fnId == mem.framed) (modifySTRef roles ((row.graph.fnId, common) ::))
    Right issued <- installST add index tag code | Left err => pure (Left err)
    map Right (writeSTRef counter issued)) members
    | Left err => pure (Left err)
  count <- readSTRef counter
  arms <- newSTNatMap (S count)
  rows <- toListSTVec results
  Right _ <- mapCheckedST (\group => do
    Right disp <- buildRetDispatcherST group fns arms evidence | Left err => pure (Left err)
    modifySTRef roles ((group.dispatcher, common) ::)
    map Right (insertST fns group.dispatcher disp)) rows | Left err => pure (Left err)
  -- Emit bounded-depth native-stack fast workers after the sentinel wrappers.
  Right _ <- mapCheckedST (\(mem, _, (source ** _)) => do
    Just workers <- lookupST fastPlan mem.self | Nothing => pure (Right ())
    let Just fw = buildFastWorker layouts source mem workers
      | Nothing => pure (Left (BrokenFrame mem.name (ErrMissingRegion source.root)))
    map Right (insertST fns fw.fnId (plain fw))) members | Left err => pure (Left err)
  -- A shared join can duplicate a physical save, but all copies resolve
  -- to the same typed dispatcher arm. Key the receipts by actual terminal.
  Right _ <- mapCheckedST (\row =>
    mapCheckedST (\grant => do
      Right act <- activationST arms row.graph.fnId grant
        | Left err => pure (Left (UnpaidFrame row.graph.fnName err))
      map Right (ignore (pushSTVec evidence act))) row.loans) !(toListSTVec made) | Left err => pure (Left err)
  pure (Right count)

-- 6. Top-level frame-cycle planning

||| Plan and lower every non-tail recursive call cycle onto the contiguous LIFO
||| frame stack with explicit frame operations and mandatory tail transfers.
public export
runFrameCyclePlanningWithStats : (source : UIRModule) -> (layouts : LayoutTable) ->
  (counted : Counted layouts source) ->
  Either FrameError (m : UIRModule ** (FrameStats, FrameLoans layouts source counted m))
runFrameCyclePlanningWithStats mod0 layouts counted = runST (\s => do
  let end = mod0.nextFn
  fns          <- fromListNatMap {s} end (map (\f => (f.fnId, plain f)) mod0.fns)
  sources      <- fromListNatMap end (map (\paid@(g ** _) => (g.fnId, paid)) (countedRows counted))
  next         <- newSTRef end
  fastPlan     <- newSTTable end
  roles        <- newSTRef []
  evidence     <- newSTVec 4
  cyclesRef    <- newSTRef (the Nat 0)
  opsRef       <- newSTRef (the Nat 0)
  Right _ <- mapCheckedST (\scc => do
    Right cycle <- mapCheckedST (orMissing MissingMember (lookupST sources)) scc
      | Left err => pure (Left err)
    sccId <- readSTRef cyclesRef
    Right added <- lowerCyclicSccST sccId layouts cycle fastPlan next fns roles evidence
      | Left err => pure (Left err)
    writeSTRef cyclesRef (S sccId)
    map Right (modifySTRef opsRef (+ added))) (frameGroups counted) | Left err => pure (Left err)
  rows     <- valuesNatMap fns
  cycles   <- readSTRef cyclesRef
  ops      <- readSTRef opsRef
  acts     <- toListSTVec evidence
  last     <- readSTRef next
  parts    <- readSTRef roles
  pure (Right (MkUIRModule mod0.entry last mod0.sums mod0.closures (map graph rows) **
               (MkFrameStats cycles ops, Delivered acts (factsFrom Direct last parts) rows Refl))))
