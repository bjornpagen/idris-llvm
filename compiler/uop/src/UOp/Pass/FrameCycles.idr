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
import UOp.Pass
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

-- Checks that only install into the current component need no result list.
visitST : (a -> ST s (Either e ())) -> List a -> ST s (Either e ())
visitST _ [] = pure (Right ())
visitST step (x :: xs) = do
  Right () <- step x | Left err => pure (Left err)
  visitST step xs

-- The suspending SCCs partition their members. Before its group is
-- visited a slot owns the original paid body. Afterwards the same slot
-- owns its replacement. Acyclic originals go straight to the output.
data FrameSlot : (0 table : LayoutTable) -> Type where
  Original : (g : FnGraph ** CallCredits table g) -> FrameSlot table
  Generated : Fragment -> FrameSlot table

install : STMap FnId s (FrameSlot table) -> Fragment -> ST s ()
install fns row = insertST fns row.graph.fnId (Generated row)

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

canRunNativeFast : FnGraph -> Bool
canRunNativeFast fg =
  isJust (fastRootRegion fg)
  && not (anyList (\nd => nd.instr == InstHole HoleRoot || nd.op == OpFrameOp) fg.nodes)
  && not (anyList (isValueSubRgnKind . (.kind)) fg.regions)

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

buildFastWorker : LayoutTable -> FnGraph -> SccMember -> NativeEntry -> SM.SortedMap FnId SccMember -> Maybe FnGraph
buildFastWorker layouts source m own members = do
  oldRoot <- fastRootRegion source
  let ([bId, swId, slowCallId, slowRetId, oneId, decId], capN) = allotAll 6 (definitionCapacity source)
      ([rEntry, rSlow], _) = allotAll 2 (regionCapacity source)
      -- LLVM's TailCallElim accumulator rewrite can insert arithmetic before
      -- `ret` even after `musttail`, breaking the verifier when an SCC member
      -- returning an LLVM scalar/vector has a non-tail call into the SCC
      -- (either directly or exposed by LLVM inlining a mutual SCC callee)
      -- alongside a `musttail` exit. Keep `musttail` (and zero budget burn on
      -- tail transfers) for pointer/struct returns and TRMC workers.
      isTrmcWorker = anyList (\nd => nd.op == OpHole) source.nodes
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
      -- A call that keeps this frame pays one unit. A transfer hands on the rest.
      callee : UOpId -> FnId -> List UOpId -> (FnId, List UOpId)
      callee budget fn args = case SM.lookup fn members >>= (.fast) of
        Just peer => if peer.group == own.group then (peer.worker, args ++ [budget]) else (fn, args)
        Nothing => (fn, args)
      goNodes : Bound Definitions -> List UOpNode -> List UOpNode -> SM.SortedMap UOpId UOpId ->
                (List UOpNode, SM.SortedMap UOpId UOpId)
      goNodes _ [] acc terms = (reverse acc, terms)
      goNodes nxt (nd :: rest) acc terms = case nd.instr of
        InstCall fn => goNodes nxt rest (uncurry (retargetCall nd) (callee decId fn nd.src) :: acc) terms
        InstTailCall fn =>
          if avoidMustTail then
            let (call, next) = allot nxt
                (target, args) = callee decId fn nd.src
                cNd = (mkStmtNode call source.retTy nd.home args (InstCall target) {result = Refl}).node
                rNd = (mkTermNode nd.nodeId nd.home [call] InstReturn).node
            in goNodes next rest (rNd :: cNd :: acc) (SM.insert nd.nodeId call terms)
          else goNodes nxt rest (uncurry (retargetCall nd) (callee bId fn nd.src) :: acc) terms
        _ => goNodes nxt rest (nd :: acc) terms
      (bodyNodes, termCalls) := goNodes capN source.nodes [] SM.empty
      usesDec = anyList (elem decId . (.src)) bodyNodes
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
  Just (MkFnGraph own.worker (m.name ++ "__fast") source.retTy rEntry (extra ++ bodyNodes)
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
  let True = exit.op == OpTailCall && allList (\n => n.nodeId == root.term || floatingRecipe n) body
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

buildRetDispatcherST : ReturnGroup s -> STMap FnId s (FrameSlot table) ->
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
    whenJustST m.fast (\native => install fns (plain !(buildFastTrampolineST m native.worker)))
    install fns (plain wrapper)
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

peelAccumLoopInPlaceST : FnGraph -> ST s (FnGraph, Maybe ConstVal)
peelAccumLoopInPlaceST fg = do
  let keep = pureST {s} (fg, the (Maybe ConstVal) Nothing)
  let Just root = fastRootRegion fg | Nothing => keep
  let ([], [(0, body)]) = (root.stmts, root.decls) | _ => keep
  let Just loop = lookupRegion body fg.regions | Nothing => keep
  let Just EnterLoop = transferClass fg.root [] loop | _ => keep
  let acc :: args = loop.args | _ => keep
  let Just jump = lookupNode root.term fg.nodes | Nothing => keep
  let (InstJump target, ini :: rest) = (jump.instr, jump.src) | _ => keep
  let True = target == body && rest == root.params && sameArgumentSpecs args root.args | False => keep
  let Just value = lookupNode ini fg.nodes | Nothing => keep
  let InstConst literal = value.instr | _ => keep
  let True = value.ty == acc.argTy && isImmortalVal value && not (anyList (\n => n.op == OpHole) fg.nodes)
    | False => keep
  -- Only a matched header needs the descendant sets. Keep original IDs:
  -- call credits are indexed before peeling.
  regions <- loadRgnTblST fg.regions
  inside <- computeDescRgnsST regions fg.regions (regionCapacity fg) body
  defined <- newSTBitSet (definitionCapacity fg)
  forEachST fg.regions (\r => whenST !(testBitST inside r.rgnId) (forEachST r.params (setBitST defined)))
  forEachST fg.nodes (\n => whenST !(testBitST inside n.home) (setBitST defined n.nodeId))
  True <- allListST (\n => do
    True <- testBitST defined n.nodeId | False => pure True
    True <- allListST (testBitST defined) n.src | False => pure False
    allListST (testBitST inside) (nodeRefRegions n)) fg.nodes | False => keep
  nodes <- filterListST (testBitST defined . (.nodeId)) fg.nodes
  kept <- filterListST (testBitST inside . (.rgnId)) fg.regions
  let retarget : UOpNode -> UOpNode
      retarget n = case n.instr of
        InstJump dest => if dest == body then (mkTermNode n.nodeId n.home n.src (InstTailCall fg.fnId)).node else n
        _ => n
      promote : RegionNode -> RegionNode
      promote r = if r.rgnId == body then {parent := Nothing, kind := RgnFnBody} r else r
  pure ({ root := body, nodes := map retarget nodes, regions := map promote kept } fg, Just literal)

-- 5. Rewrite one cyclic SCC onto the contiguous LIFO frame stack

-- Return rewriting changes instructions and spines only. Splitting uses
-- this same arena and the unchanged enclosing return scopes.
rewriteFrReturnsST : SccMember -> SM.SortedMap FnId SccMember -> FnGraph -> ST s (STFnArena s, STSet RegionId s)
rewriteFrReturnsST selfMem memMap frFg0 = do
  arena   <- loadFnArenaST frFg0
  rCap    <- readSTRef arena.nextRgn
  fnRetBS <- computeFnRetRgnsST arena.rgnMap frFg0.regions rCap
  forEachST frFg0.regions (\rn => do
    let rid = rn.rgnId
    True <- testBitST fnRetBS rid | False => pure ()
    Just tn <- lookupNodeST arena rn.term | Nothing => pure ()
    case tn.instr of
      InstReturn => do
        retArg <- case tn.src of
          v :: _ => pure v
          [] => emitConstUnitST arena rid
        putNodeST arena (mkTermNode rn.term rid [retArg] (InstTailCall selfMem.dispatcher)).node
      InstTailCall fn => case SM.lookup fn memMap of
        Just callee => do
          newSrc <- case callee.loopInit of
            Nothing => pure tn.src
            Just iCv => do
              ic <- appendFreshPureST arena (constTy iCv) rid [] (InstConst iCv)
              pure (ic :: tn.src)
          putNodeST arena (mkTermNode tn.nodeId rid newSrc (InstTailCall callee.framed)).node
        Nothing => unlessST (fn == selfMem.framed) $ do
          putNodeST arena (mkStmtNode tn.nodeId (resultType selfMem.result) rid tn.src (InstCall fn)).node
          tcId <- emitFrameTailCallST arena rid [rn.term] selfMem.dispatcher
          putRegionST arena ({ stmts := rn.stmts ++ [rn.term], term := tcId } rn)
      _ => pure ())
  pure (arena, fnRetBS)

-- A declaration may be shared by several suffixes. Finish the body before
-- any predecessor can copy it. Calls in one spine run last-to-first in the
-- planner: a split preserves the IDs of all preceding statements.
inCycle : SM.SortedMap FnId SccMember -> UOpNode -> Bool
inCycle members n = case directCall n of
  Just ct => isJust (SM.lookup ct.callee members)
  Nothing => False

-- Children come before their parents. A region that is still waiting at the
-- end waits for itself.
splitOrderST : SM.SortedMap FnId SccMember -> STFnArena s -> STSet RegionId s -> List RegionNode ->
               ST s (Either VerifyError (List UOpId))
splitOrderST members arena fnRet regions = do
  cap <- readSTRef arena.nextRgn
  loops <- computeInLoopRgnsST arena.rgnMap regions cap
  let regionAt = orMissing ErrMissingRegion (lookupRegionST arena)
  pending <- newSTIdTable cap (the Nat 0)
  users <- newSTNatMap cap
  calls <- newSTNatMap cap
  ready <- newVisitWorklist cap
  Right _ <- visitST (\r => do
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
    let add : List UOpId -> UOpNode -> List UOpId
        add us n = if inCycle members n then n.nodeId :: us else us
    insertNatMap calls r.rgnId (if stage && not loop then foldl add [] (drop 1 nodes) else [])
    whenST (null needs) (ignore (pushWorklist ready r.rgnId))
    pure (Right ())) regions | Left err => pure (Left err)
  order <- newSTRef []
  drainVisitOnce ready (\rid => do
    modifySTRef order (rid ::)
    parents <- lookupNatMapOr users rid []
    forEachST parents (\p => do
      modifyIdTable pending p pred
      Just Z <- readIdTable pending p | _ => pure ()
      ignore (pushWorklist ready p)))
  Right _ <- visitST (\r => map (\seen => if seen then Right () else Left (ErrCyclicRegionTree r.rgnId))
                                (isVisited ready r.rgnId)) regions | Left err => pure (Left err)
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

-- Split the owner's ordered sites in one arena. Every cut leaves its
-- freshly allocated tail in place; the next value ID is still the first
-- unused one. The caller never allocates a new region during splitting.
splitAllST : Nat -> Nat -> STRef s (Bound Functions) -> (members : SM.SortedMap FnId SccMember) -> (layouts : LayoutTable) ->
             (source : FnGraph) -> CallCredits layouts source -> SplitReads layouts source -> STFnArena s -> Fragment ->
             (sites : List UOpId) -> ST s (Either FrameError (Pieces members sites))
splitAllST _ _ _ members _ _ _ _ _ row [] = pure (map Worker (finish members row))
splitAllST scc tag next members layouts source credit reads arena (Built fg grants via) (u :: us) = do
  let broken : VerifyError -> ST s (Either FrameError (Pieces members (u :: us)))
      broken = pure . Left . BrokenFrame fg.fnName
      stale = broken (ErrMissingNode u)
  Just call <- lookupNodeST arena u | Nothing => stale
  let InstCall fn = call.instr | _ => stale
  let Just callee = SM.lookup fn members | Nothing => stale
  Just rn <- lookupRegionST arena call.home | Nothing => stale
  let Just i = findStmtIdx u rn.stmts | Nothing => stale
  let (before, after) = splitAtStatement i rn
  cap <- readSTRef arena.nextRgn
  size <- readSTRef arena.nextNode

  -- Number the reachable suffix by discovery, including outer joins
  -- reached by jumps. Hold the actual immutable regions in that order.
  reachable <- newVisitWorklist cap
  found <- newSTRef (the (List RegionNode) [])
  let enqueue : RegionId -> ST s ()
      enqueue rid = whenST (rid /= rn.rgnId) $ do
        Just r <- lookupRegionST arena rid | Nothing => pure ()
        whenST !(pushWorklist reachable rid) (modifySTRef found (r ::))
      explore : RegionNode -> ST s ()
      explore r = do
        forEachST r.decls (enqueue . snd)
        forEachST (r.term :: r.stmts) (\v => do
          Just nd <- lookupNodeST arena v | Nothing => pure ()
          forEachST (nodeRefRegions nd) enqueue)
  explore after
  drainVisitOnce reachable (\rid => whenJustST !(lookupRegionST arena rid) explore)
  regions <- map reverse (readSTRef found)
  let inside = visitedSet reachable

  -- The enclosing lexical scopes become the continuation root.
  prior <- newSTBitSet size
  scopes <- newSTNatMap cap
  parents <- newSTRef (the (List RegionNode) [])
  let enter : RegionNode -> ST s ()
      enter r = do
        forEachST r.params (setBitST prior)
        forEachST r.stmts (setBitST prior)
        insertST scopes r.rgnId rootId
        modifySTRef parents (r ::)
  enter before
  outer <- newSTRef rn.parent
  whileFuelST (S (length fg.regions)) $ do
    Just p <- readSTRef outer | Nothing => pure False
    Just r <- lookupRegionST arena p | Nothing => pure False
    enter r
    writeSTRef outer r.parent
    pure True
  Nothing <- readSTRef outer | Just lost => broken (ErrMissingRegion lost)
  spines <- readSTRef parents

  -- Close the suffix under pure uses. The reverse edges and the initial
  -- frontier are independent until the worklist starts draining.
  users <- newSTNatMap size
  defs <- newVisitWorklist size
  pushAllWorklist defs (u :: after.term :: after.stmts)
  forEachST regions (pushAllWorklist defs . (.params))
  forEachST fg.nodes (\n => do
    whenST !(testBitST inside n.home) (ignore (pushWorklist defs n.nodeId))
    whenST (floatingRecipe n && n.op /= OpConst) $
      unlessST !(testBitST prior n.nodeId) (indexReaders users n))
  drainVisitOnce defs (\v => lookupNatMapOr users v [] >>= pushAllWorklist defs)
  let localDefs = visitedSet defs
  Right inputs <- bindCapturesST scc tag next layouts source credit reads arena call prior localDefs spines fg.nodes
    | Left err => pure (Left err)
  let BoundCaptures recordAt dest names params aliases prelude body = inputs

  -- Reserve the entire destination namespace before resolving forward
  -- edges. No partially relocated node or region enters the new graph.
  forEachST regions (numberValueST dest.nextRgn scopes . (.rgnId))
  forEachST regions (\r => forEachST r.args (numberValueST dest.nextNode names . argId))
  imports <- filterListST (testBitST inside . snd) (concatMap (.decls) spines)
  Right imported <- mapCheckedST (orMissing ErrMissingRegion (lookupST scopes) . snd) imports
    | Left err => broken err
  forEachST body (numberValueST dest.nextNode names . (.nodeId))
  Right code <- mapCheckedST (relocateNodeST names scopes) body | Left err => broken err
  Right children <- mapCheckedST (relocateRegionST names scopes) regions | Left err => broken err
  Right stmts <- mapCheckedST (orMissing ErrMissingNode (lookupST names) . (.nodeId)) prelude
    | Left err => broken err
  Right suffix <- relocateRegionST names scopes ({ args := [], parent := Nothing } after)
    | Left err => broken err
  moved <- filterListST (containsNatMap names . fst . terminalGrant) grants
  Right copied <- mapCheckedST (copyGrantST names) moved | Left err => pure (Left (UnpaidFrame source.fnName err))
  forEachST code (putNodeST dest)
  let offset = length stmts
      start = MkRegionNode rootId Nothing RgnFnBody params (map (offset,) imported) stmts suffix.term
  putRegionST dest (appendRegion start suffix)
  forEachST children (putRegionST dest)
  resumed <- freezeFnArenaST dest

  -- Remove only owned regions. An outer join reached by a jump remains
  -- in the caller, even though it also appears in the continuation.
  removed <- newVisitWorklist cap
  let removeOwned : UOpId -> ST s ()
      removeOwned v = do
        Just nd <- lookupNodeST arena v | Nothing => pure ()
        pushAllWorklist removed (childRegionsOfNode nd)
  forEachST (after.term :: after.stmts) removeOwned
  forEachST rn.decls (ignore . pushWorklist removed . snd)
  drainVisitOnce removed (\rid => do
    whenJustST !(lookupRegionST arena rid) (\r => do
      forEachST r.decls (ignore . pushWorklist removed . snd)
      forEachST (r.term :: r.stmts) removeOwned)
    deleteRegionST arena rid)
  (stores, saved) <- saveCapturesST arena rn.rgnId recordAt callee call.src
  putRegionST arena ({ decls := [], stmts := before.stmts ++ stores, term := fst (terminalGrant saved) } rn)
  forEachST fg.nodes (\n => do
    False <- testBitST (visitedSet removed) n.home | True => deleteNodeST arena n.nodeId
    True <- testBitST localDefs n.nodeId | False => pure ()
    unlessST !(testBitST inside n.home) (deleteNodeST arena n.nodeId))
  updated <- freezeFnArenaST arena
  kept <- filterListST (containsNatMap arena.nodeMap . fst . terminalGrant) grants
  let Right cont = finish members (Built resumed copied aliases) | Left e => pure (Left e)
  Right tail <- splitAllST scc (S tag) next members layouts source credit reads arena (Built updated (saved :: kept) via) us
    | Left e => pure (Left e)
  pure (Right (Resume recordAt cont tail))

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

-- The members that can run on the native stack, by the cycles among them.
-- Each gets a countdown-bounded worker. Its calls out of the group reach
-- a trampoline with a budget of its own or a framed-only sentinel wrapper,
-- which never re-enters a trampoline or a worker.
nativeEntriesST : STRef s (Bound Functions) -> List (g : FnGraph ** CallCredits table g) ->
                  ST s (SM.SortedMap FnId NativeEntry)
nativeEntriesST next cycle = do
  let eligible = indexFrom 0 (mapMaybe (\(g ** _) => if canRunNativeFast g then Just g else Nothing) cycle)
      count = length eligible
      place = SM.fromList (map (\(i, g) => (g.fnId, i)) eligible)
  adj <- newSTIdTable count (the (List Nat) [])
  groups <- newSTIdTable count (the (Maybe Nat) Nothing)
  forEachST eligible (\(i, g) =>
    writeIdTable adj i (mapMaybe (\n => directCall n >>= \ct => SM.lookup ct.callee place) g.nodes))
  forEachST (indexFrom 0 !(strongComponentsST adj)) (\(k, comp) => case comp of
    [i] => do
      peers <- readIdTableOr adj i []
      whenST (elem i peers) (writeIdTable groups i (Just k))
    _ => forEachST comp (\i => writeIdTable groups i (Just k)))
  foldListST (\entries, (i, g) => do
    Just (Just k) <- readIdTable groups i | _ => pure entries
    worker <- allotST next
    pure (SM.insert g.fnId (InGroup worker k) entries)) SM.empty eligible

-- Every member arrives with its original body and the credits of its calls.
lowerCyclicSccST : Nat -> (layouts : LayoutTable) -> List (g : FnGraph ** CallCredits layouts g) ->
                   STRef s (Bound Functions) -> STMap FnId s (FrameSlot layouts) -> STRef s (List (FnId, FrameRole)) -> STVec s Activation ->
                   ST s (Either FrameError Nat)
lowerCyclicSccST sccId layouts cycle next fns roles evidence = do
  results   <- newSTVec 4
  registry  <- newSTRef SM.empty
  native <- nativeEntriesST next cycle
  Right members <- mapCheckedST (\paid@(fg ** _) => do
    framed <- allotST next
    (frPeeled, mInit) <- peelAccumLoopInPlaceST ({ fnId := framed, fnName $= (++ "__fr"), retTy := TUnit } fg)
    Just group <- ensureResultST sccId next layouts results registry fg.retTy
      | Nothing => pure (Left (FrameTooWide fg.fnName))
    let fast = SM.lookup fg.fnId native
    overflow <- maybe (pure fg.fnId) (const (allotST next)) fast
    let entry : Entry group.dispatcher group.reply
        entry = Element (MkSccMember fg.fnId fg.fnName framed overflow fast fg.params group.reply group.dispatcher mInit)
                        (Refl, Refl)
    let Element mem _ = entry
    modifySTRef group.callers (entry ::)
    whenJustST fast (\_ => modifySTRef roles ((framed, Shadowed) ::) >> modifySTRef roles ((overflow, Overflow) ::))
    pure (Right (mem, frPeeled, paid))) cycle | Left err => pure (Left err)
  let memMap = SM.fromList (map (\(mem, _, _) => (mem.self, mem)) members)
      common = if allList (\(mem, _, _) => isJust mem.fast) members then Shadowed else Shared
  index <- readSTRef registry
  made <- newSTVec 4
  counter <- newSTRef 0
  Right _ <- visitST (\(mem, fr, (source ** credit)) => do
    (arena, returns) <- rewriteFrReturnsST mem memMap fr
    worker <- freezeFnArenaST arena
    Right order <- splitOrderST memMap arena returns worker.regions
      | Left err => pure (Left (BrokenFrame worker.fnName err))
    tag <- readSTRef counter
    let start : (sites : List UOpId) -> ST s (Either FrameError (Pieces memMap sites))
        start [] = pure (map Worker (finish memMap (plain worker)))
        start sites = splitAllST sccId tag next memMap layouts source credit (prepareSplit layouts source) arena (plain worker) sites
    Right code <- start order | Left err => pure (Left err)
    let add : Fragment -> ST s ()
        add row = do
          install fns row
          unlessST (null row.loans) (ignore (pushSTVec made row))
          unlessST (row.graph.fnId == mem.framed) (modifySTRef roles ((row.graph.fnId, common) ::))
    Right issued <- installST add index tag code | Left err => pure (Left err)
    map Right (writeSTRef counter issued)) members
    | Left err => pure (Left err)
  count <- readSTRef counter
  arms <- newSTNatMap (S count)
  rows <- toListSTVec results
  Right _ <- visitST (\group => do
    Right disp <- buildRetDispatcherST group fns arms evidence | Left err => pure (Left err)
    modifySTRef roles ((group.dispatcher, common) ::)
    map Right (install fns disp)) rows | Left err => pure (Left err)
  -- Emit bounded-depth native-stack fast workers after the sentinel wrappers.
  Right _ <- visitST (\(mem, _, (source ** _)) => do
    let Just own = mem.fast | Nothing => pure (Right ())
    let Just fw = buildFastWorker layouts source mem own memMap
      | Nothing => pure (Left (BrokenFrame mem.name (ErrMissingRegion source.root)))
    map Right (install fns (plain fw))) members | Left err => pure (Left err)
  -- A shared join can duplicate a physical save, but all copies resolve
  -- to the same typed dispatcher arm. Key the receipts by actual terminal.
  Right _ <- visitST (\row =>
    visitST (\grant => do
      Right act <- activationST arms row.graph.fnId grant
        | Left err => pure (Left (UnpaidFrame row.graph.fnName err))
      map Right (ignore (pushSTVec evidence act))) row.loans) !(toListSTVec made) | Left err => pure (Left err)
  pure (Right count)

-- 6. Top-level frame-cycle planning

||| Plan and lower every non-tail recursive call cycle onto the contiguous LIFO
||| frame stack with explicit frame operations and mandatory tail transfers.
public export
runFrameCyclePlanningWithStats : (0 src : SourceGraph hw imports) -> (source : UIRModule) ->
  (layouts : LayoutTable) -> (counted : Counted layouts source) ->
  Either FrameError (Change src (Just layouts) PhPostTRMC PhPostFrames source
    (\(r : (m : UIRModule ** (FrameStats, FrameLoans layouts source counted m))) => fst r))
runFrameCyclePlanningWithStats src mod0 layouts counted = runST (\s => do
  let end = mod0.nextFn
  fns <- newSTNatMap {s, a = FrameSlot layouts} end
  forEachST (countedRows counted) (\paid@(g ** _) => insertST fns g.fnId (Original paid))
  next <- newSTRef end
  roles <- newSTRef []
  evidence <- newSTVec 4
  let resolve : FnId -> ST s (Either FrameError (g : FnGraph ** CallCredits layouts g))
      resolve fn = do
        Just (Original row) <- lookupST fns fn | _ => pure (Left (MissingMember fn))
        pure (Right row)
      lower : Nat -> Nat -> List (List FnId) -> ST s (Either FrameError FrameStats)
      lower k ops [] = pure (Right (MkFrameStats k ops))
      lower k ops (group :: rest) = do
        Right cycle <- mapCheckedST resolve group | Left err => pure (Left err)
        Right added <- lowerCyclicSccST k layouts cycle next fns roles evidence | Left err => pure (Left err)
        lower (S k) (ops + added) rest
  Right stats <- lower 0 0 (frameGroups counted) | Left err => pure (Left err)
  rows <- map reverse (foldIdMap (\acc, _, slot => case slot of
    Original (g ** _) => plain g :: acc
    Generated row => row :: acc) [] fns)
  acts <- toListSTVec evidence
  last <- readSTRef next
  parts <- readSTRef roles
  pure (Right (Revised (MkUIRModule mod0.entry last mod0.sums mod0.closures (map graph rows) **
               (stats, Delivered acts (factsFrom Direct last parts) rows Refl)))))
