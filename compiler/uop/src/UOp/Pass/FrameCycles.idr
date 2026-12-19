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

public export
zeroFrameStats : FrameStats
zeroFrameStats = MkFrameStats 0 0

-- Keep restoration rights attached to the generated dispatcher, even
-- while removing inlined continuations and renumbering functions.
plain : FnGraph -> Fragment
plain f = Built f [] []

export
data FrameLoans : (0 table : LayoutTable) -> (0 originalGraph : UIRModule) ->
                  (0 credits : Counted table originalGraph) -> (0 m : UIRModule) -> Type where
  Delivered : List Activation -> (rows : List Fragment) ->
              (0 exact : map Fragment.graph rows = m.fns) -> FrameLoans table originalGraph credits m

export
activations : FrameLoans table originalGraph credits m -> List Activation
activations (Delivered xs _ _) = xs

export
fragments : FrameLoans table originalGraph credits m -> List Fragment
fragments (Delivered _ rows _) = rows

-- Helpers

retDispName : Nat -> Nat -> String
retDispName sccId rtIdx = "__idr_ret_s" ++ show sccId ++ "_r" ++ show rtIdx

-- A result owns one dispatcher. Its callers share the exact sentinel
-- layout, and a continuation can accept only that dispatcher's value.
Entry : Nat -> ResultFrame -> Type
Entry ordinal reply = Subset SccMember (\m => (m.index = ordinal, m.result = reply))

record ReturnGroup (0 s : Type) where
  constructor Returns
  ordinal : Nat
  reply : ResultFrame
  callers : STRef s (List (Entry ordinal reply))
  resumes : STRef s (List (Subset ContRec (\c => c.retTy = resultType reply)))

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

ensureResultST : LayoutTable -> STVec s (ReturnGroup s) -> STRef s (Results s) ->
                 Ty -> ST s (Maybe (ReturnGroup s))
ensureResultST layouts vec index ty = do
  known <- readSTRef index
  let key = resultKey ty
      rows = fromMaybe [] (SM.lookup key known)
  case matching ty rows of
    Just (Element r _) => pure (Just r)
    Nothing => do
      let Just result = sentinel layouts ty | Nothing => pure Nothing
      n <- lenSTVec vec
      let row = Returns n result !(newSTRef []) !(newSTRef [])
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
  arena <- newEmptyFnArenaST m.slowName (resultType m.result) (length m.origParams + 12) 2
  initArg <- case m.loopInit of
    Nothing => pure (the (List UOpId) [])
    Just iCv => do
      ic <- appendFreshPureST arena (constTy iCv) 0 [] (InstConst iCv)
      pure [ic]
  (call, loads) <- callWorkerST arena m initArg
  pure (!(freezeFnArenaST arena), call, loads)

buildFastTrampolineST : SccMember -> String -> ST s FnGraph
buildFastTrampolineST m fastNm = do
  arena <- newEmptyFnArenaST m.origName (resultType m.result) (length m.origParams + 6) 1
  params <- frameArgsST arena m.origParams
  cId <- appendFreshPureST arena (TInt W32 Unsigned) 0 []
           (InstConst (CBits W32 Unsigned (maskBits W32 (cast nativeFastBudget))))
  tcId <- appendFreshTermST arena 0 (map argId params ++ [cId]) (InstTailCall fastNm)
  putRegionST arena (MkRegionNode 0 Nothing RgnFnBody params [] [] tcId)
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

buildFastWorker : LayoutTable -> FnGraph -> SccMember -> String -> StrMap String -> Maybe FnGraph
buildFastWorker layouts source m fastNm fastMap = do
  oldRoot <- fastRootRegion source
  let capN = definitionCapacity source
      capR = regionCapacity source
      bId = capN
      swId = S capN
      -- LLVM's TailCallElim accumulator rewrite can insert arithmetic before
      -- `ret` even after `musttail`, breaking the verifier when an SCC member
      -- returning an LLVM scalar/vector has a non-tail call into the SCC
      -- (either directly or exposed by LLVM inlining a mutual SCC callee)
      -- alongside a `musttail` exit. Keep `musttail` (and zero budget burn on
      -- tail transfers) for pointer/struct returns and TRMC workers.
      isTrmcWorker = any (\nd => nd.op == OpHole) source.nodes
      avoidMustTail = not isTrmcWorker && canAccumulateInLlvm layouts source.retTy
      slowCallId = capN + 2
      slowRetId = capN + 3
      oneId = capN + 4
      decId = capN + 5
      rEntry = capR
      rSlow = S capR
      rBody = source.root
      origArgs = oldRoot.args
      budgetArg = MkBlockArg bId (TInt W32 Unsigned) Owned
      entryRgn = MkRegionNode rEntry Nothing RgnFnBody (origArgs ++ [budgetArg]) [] [] swId
      swNode = (mkTermNode swId rEntry [bId] (InstSwitch [(0, rSlow)] rBody)).node
      (slowRgn, slowNodes) =
        if avoidMustTail then
          let cNd = (mkStmtNode slowCallId source.retTy rSlow (map argId origArgs) (InstCall m.slowName) {result = Refl}).node
              rNd = (mkTermNode slowRetId rSlow [slowCallId] InstReturn).node
          in (MkRegionNode rSlow (Just rEntry) RgnSwitchArm [] [] [slowCallId] slowRetId, [cNd, rNd])
        else
          let tNd = (mkTermNode slowCallId rSlow (map argId origArgs) (InstTailCall m.slowName)).node
          in (MkRegionNode rSlow (Just rEntry) RgnSwitchArm [] [] [] slowCallId, [tNd])
      oneNode = (mkPureNode oneId (TInt W32 Unsigned) rBody [] (InstConst (CBits W32 Unsigned 1))).node
      decNode = (mkPureNode decId (TInt W32 Unsigned) rBody [bId, oneId] (InstAlu AluSub)).node
      usesDec = any (\nd => case directCall nd of
        Just (MkCallTarget TailCall nm)   => avoidMustTail && isJust (smLookup nm fastMap)
        Just (MkCallTarget DirectCall nm) => isJust (smLookup nm fastMap)
        Nothing => False) source.nodes
      goNodes : Nat -> List UOpNode -> List UOpNode -> SM.SortedMap UOpId UOpId ->
                (List UOpNode, SM.SortedMap UOpId UOpId)
      goNodes _ [] acc terms = (reverse acc, terms)
      goNodes nxt (nd :: rest) acc terms = case nd.instr of
        InstCall nm => case smLookup nm fastMap of
          Just fn => goNodes nxt rest (retargetCall nd fn (nd.src ++ [decId]) :: acc) terms
          Nothing => goNodes nxt rest (nd :: acc) terms
        InstTailCall nm =>
          if avoidMustTail then
            let (callee, args) = case smLookup nm fastMap of
                  Just fn => (fn, nd.src ++ [decId])
                  Nothing => (nm, nd.src)
                cNd = (mkStmtNode nxt source.retTy nd.home args (InstCall callee) {result = Refl}).node
                rNd = (mkTermNode nd.nodeId nd.home [nxt] InstReturn).node
            in goNodes (S nxt) rest (rNd :: cNd :: acc) (SM.insert nd.nodeId nxt terms)
          else case smLookup nm fastMap of
            Just fn => goNodes nxt rest (retargetCall nd fn (nd.src ++ [bId]) :: acc) terms
            Nothing => goNodes nxt rest (nd :: acc) terms
        _ => goNodes nxt rest (nd :: acc) terms
      built = goNodes (capN + 6) source.nodes [] SM.empty
      bodyNodes = fst built
      termCalls = snd built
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
  Just (MkFnGraph fastNm source.retTy rEntry (extra ++ bodyNodes)
                  (entryRgn :: slowRgn :: map rewriteRgn source.regions))

-- 2. Pure single-region continuation inlining directly into return dispatcher switch arm

tryInlinePureContST : RegionId -> List UOpId -> FnGraph -> STFnArena s -> ST s (Maybe UOpId)
tryInlinePureContST rArm contArgs cfg dfgArena = do
  let [root] = cfg.regions | _ => pure Nothing
  let True = null root.stmts && null root.decls && length root.args == length contArgs | False => pure Nothing
  let Just exit = lookupNode root.term cfg.nodes | Nothing => pure Nothing
  let body = cfg.nodes
  let True = exit.op == OpTailCall && all (\n => n.nodeId == root.term || opRole n.op == RolePure) body
    | False => pure Nothing

  -- Assign the whole body before resolving uses. Until every source is
  -- mapped, the dispatcher must remain untouched for the ordinary call.
  base <- readSTRef dfgArena.nextNode
  let numbered = zip body [base .. base + length body]
  names <- fromListNatMap (definitionCapacity cfg) (zip root.params contArgs ++ map (\(n, i) => (n.nodeId, i)) numbered)
  Just target <- lookupNatMap names root.term | Nothing => pure Nothing
  scopes <- fromListNatMap (S root.rgnId) [(root.rgnId, rArm)]
  Just code <- mapStrictST (relocateNodeST names scopes) body | Nothing => pure Nothing
  forEachST code (putNodeST dfgArena)
  pure (Just target)

-- 3. Return dispatcher `__idr_ret_s<sccId>_r<rtIdx>(vVal : Owned retTy) -> Unit`

buildRetDispatcherST : Nat -> ReturnGroup s -> STVec s Fragment -> STNatMap s () ->
                       STNatMap s ReturnPoint -> STVec s Activation -> ST s Fragment
buildRetDispatcherST sccId group fnsVec removedConts arms evidence = do
  let result = group.reply
      retTy = resultType result
  conts <- map reverse (readSTRef group.resumes)
  let size = length conts
  dfgArena <- newEmptyFnArenaST (retDispName sccId group.ordinal) TUnit 32 (size + 4)
  arg <- freshArgST dfgArena retTy Owned
  let vVal = arg.argId
  top <- beginDispatchST dfgArena

  -- Arm 0: external caller sentinel frame
  rSent <- readSTRef dfgArena.nextRgn
  stores <- storeResultST dfgArena rSent top result vVal
  entries <- map reverse (readSTRef group.callers)
  forEachST entries (\(Element m _) => do
    (wrapper, call, loads) <- buildEntryWrapperST m
    case m.fastName of
      Nothing => do
        _ <- replaceSTVec fnsVec m.fnIdx (plain wrapper)
        pure ()
      Just fastNm => do
        trampoline <- buildFastTrampolineST m fastNm
        _ <- replaceSTVec fnsVec m.fnIdx (plain trampoline)
        _ <- pushSTVec fnsVec (plain wrapper)
        pure ()
    _ <- pushSTVec evidence (initialActivation dfgArena.fnName rSent result vVal stores m.slowName m.origName call loads)
    pure ())
  uConst  <- emitConstUnitST dfgArena rSent
  sentRet <- appendFreshTermST dfgArena rSent [uConst] InstReturn
  putRegionST dfgArena (MkRegionNode rSent (Just 0) RgnSwitchArm [] [] stores sentRet)

  -- Continuation arms
  contArmsVec <- newSTVec (max 4 size)
  restored <- newSTRef []
  forEachST conts (\(Element cr _) => do
    rArm   <- readSTRef dfgArena.nextRgn
    (loaded, pop, pins) <- restoreCapturesST dfgArena rArm top cr
    let contArgs = loaded ++ [vVal]
    mCfg <- readSTVec fnsVec cr.contFnIdx
    target <- case mCfg of
      Just cfg => ifST (canInline cr) (tryInlinePureContST rArm contArgs cfg.graph dfgArena) (pure Nothing)
      Nothing => pure Nothing
    (exit, action) <- case target of
      Just t => do
        insertNatMap removedConts cr.contFnIdx ()
        pure (t, Inlined)
      Nothing => do
        t <- emitFrameTailCallST dfgArena rArm contArgs cr.contName
        pure (t, Continue cr.contName)
    putRegionST dfgArena (MkRegionNode rArm (Just 0) RgnSwitchArm [] [] (loaded ++ [pop]) exit)
    modifySTRef restored (resumeAt exit pins)
    insertNatMap arms cr.tag (Arm dfgArena.fnName rArm action loaded)
    _ <- pushSTVec contArmsVec (cast cr.tag, rArm)
    pure ())
  contArms <- toListSTVec contArmsVec

  rDef  <- readSTRef dfgArena.nextRgn
  failure <- appendFreshTermST dfgArena rDef []
               (InstCrash CrashNoClauseMatched (MkLoc dfgArena.fnName 0 0))
  putRegionST dfgArena (MkRegionNode rDef (Just 0) RgnSwitchArm [] [] [] failure)
  finishDispatchST dfgArena top arg ((0, rSent) :: contArms) rDef
  pure (Built !(freezeFnArenaST dfgArena) !(readSTRef restored) [])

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
        nCap0 <- readSTRef arena.nextNode
        rCap0 <- readSTRef arena.nextRgn
        let nCap = max 1 nCap0
        let rCap = max 1 rCap0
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
                  nd.home nd.src (InstTailCall frFg.fnName)).node)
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

rewriteFrReturnsST : Nat -> SccMember -> StrMap SccMember -> FnGraph -> ST s FnGraph
rewriteFrReturnsST sccId selfMem memMap frFg0 = do
  let retDisp = retDispName sccId selfMem.index
  arena   <- loadFnArenaST frFg0
  rCap    <- readSTRef arena.nextRgn
  fnRetBS <- computeFnRetRgnsST arena.rgnMap frFg0.regions (max 1 rCap)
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
              putNodeST arena (mkTermNode rn.term rid [retArg] (InstTailCall retDisp)).node
            InstTailCall nm =>
              case smLookup nm memMap of
                Just callee => do
                  newSrc <- case callee.loopInit of
                    Nothing => pure tn.src
                    Just iCv => do
                      ic <- appendFreshPureST arena (constTy iCv) rid [] (InstConst iCv)
                      pure (ic :: tn.src)
                  putNodeST arena (mkTermNode tn.nodeId
                    rid newSrc (InstTailCall callee.frName)).node
                Nothing =>
                  unlessST (nm == selfMem.frName) $ do
                    putNodeST arena (mkStmtNode tn.nodeId
                      (resultType selfMem.result) rid tn.src (InstCall nm)).node
                    tcId <- emitFrameTailCallST arena rid [rn.term] retDisp
                    putRegionST arena ({ stmts := rn.stmts ++ [rn.term], term := tcId } rn)
            _ => pure ())))
  freezeFnArenaST arena

-- A declaration may be shared by several suffixes. Finish the body before
-- any predecessor can copy it. Calls in one spine run last-to-first in the
-- planner: a split preserves the IDs of all preceding statements.
inCycle : StrMap SccMember -> UOpNode -> Bool
inCycle members n = case directCall n of
  Just ct => isJust (smLookup ct.callee members)
  Nothing => False

splitOrderST : StrMap SccMember -> FnGraph -> ST s (List UOpId)
splitOrderST members fg = do
  arena <- loadFnArenaST fg
  cap <- readSTRef arena.nextRgn
  fnRet <- computeFnRetRgnsST arena.rgnMap fg.regions cap
  loops <- computeInLoopRgnsST arena.rgnMap fg.regions cap
  pending <- newSTIdTable cap (the Nat 0)
  users <- newSTNatMap cap
  ready <- newVisitWorklist cap
  forEachST fg.regions (\r => do
    let depend : RegionId -> ST s ()
        depend dest = do
          modifyIdTable pending r.rgnId S
          consNatMap users dest r.rgnId
    forEachST r.decls (depend . snd)
    forEachST (r.term :: r.stmts) (\u => do
      Just n <- lookupNodeST arena u | Nothing => pure ()
      case n.instr of
        -- The loop's declaration supplies the ownership edge. A backedge
        -- to an active loop does not introduce another region to split.
        InstJump to => do
          Just child <- lookupRegionST arena to | Nothing => pure ()
          unlessST (child.kind == RgnLoop) (depend to)
        _ => forEachST (nodeRefRegions n) depend)
    Z <- readIdTableOr pending r.rgnId 0 | S _ => pure ()
    _ <- pushWorklist ready r.rgnId
    pure ())
  sites <- newSTRef []
  drainVisitOnce ready (\rid => do
    Just r <- lookupRegionST arena rid | Nothing => pure ()
    stage <- testBitST fnRet rid
    loop <- testBitST loops rid
    whenST (stage && not loop) $ forEachST (reverse r.stmts) (\u => do
      Just n <- lookupNodeST arena u | Nothing => pure ()
      whenST (inCycle members n) (modifySTRef sites (u ::)))
    parents <- lookupNatMapOr users rid []
    forEachST parents (\p => do
      S n <- readIdTableOr pending p 0 | Z => pure ()
      writeIdTable pending p n
      whenST (n == 0) $ do
        _ <- pushWorklist ready p
        pure ()))
  pure (reverse !(readSTRef sites))

-- A tail in a value body still returns to this activation. Function
-- tails already target internal workers, so neither form of direct call
-- may re-enter this component through an original entry wrapper.
record Finished (0 members : StrMap SccMember) where
  constructor Closed
  body : Fragment
  0 clear : any (inCycle members) body.graph.nodes = False

finish : (members : StrMap SccMember) -> Fragment -> Either String (Finished members)
finish members row with (any (inCycle members) row.graph.nodes) proof present
  _ | True = Left (row.graph.fnName ++ ": unsplit recursive call in continuation")
  _ | False = Right (Closed row present)

data Pieces : (0 members : StrMap SccMember) -> (0 sites : List UOpId) -> Type where
  Worker : Finished members -> Pieces members []
  Resume : ContRec -> Finished members -> Pieces members more -> Pieces members (u :: more)

splitAllST : Nat -> Nat -> Nat -> (members : StrMap SccMember) -> (layouts : LayoutTable) ->
             (source : FnGraph) -> CallCredits layouts source -> SplitReads layouts source -> Fragment ->
             (sites : List UOpId) -> ST s (Either String (Pieces members sites))
splitAllST _ _ _ members _ _ _ _ row [] = pure (map Worker (finish members row))
splitAllST scc tag idx members layouts source credit reads row (u :: us) = do
  Right split <- splitOneCyclicCallSiteST scc tag idx members layouts row source credit reads u
    | Left e => pure (Left e)
  let Right cont = finish members split.newContFn | Left e => pure (Left e)
  Right tail <- splitAllST scc (S tag) (S idx) members layouts source credit reads split.updatedCaller us
    | Left e => pure (Left e)
  pure (Right (Resume split.newContRec cont tail))

-- Keep global continuation numbering in split order. The per-result
-- lists are reversed once on consumption, preserving the arm order.
installST : STVec s Fragment -> Results s -> Nat -> Pieces members todo -> ST s (Either String Nat)
installST fs _ next (Worker worker) = do
  _ <- pushSTVec fs worker.body
  pure (Right next)
installST fs index next (Resume row cont rest) = do
  let Just (Element target same) = matching row.retTy (fromMaybe [] (SM.lookup (resultKey row.retTy) index))
    | Nothing => pure (Left (row.contName ++ ": missing frame result"))
  modifySTRef target.resumes (Element row same ::)
  _ <- pushSTVec fs cont.body
  installST fs index (S next) rest

lowerCyclicSccST : Nat -> List Nat -> (layouts : LayoutTable) -> STVec s Fragment -> STNatMap s () ->
                   STVec s (g : FnGraph ** CallCredits layouts g) -> STVec s Activation -> ST s (Either String Nat)
lowerCyclicSccST sccId memberIdxs layouts fnsVec removedConts sources evidence = do
  start <- lenSTVec fnsVec
  members   <- newSTVec (max 4 (length memberIdxs))
  results   <- newSTVec 4
  registry  <- newSTRef SM.empty
  memMapRef <- newSTRef (the (StrMap SccMember) smEmpty)
  problem <- newSTRef (the (Maybe String) Nothing)
  -- Compute per-member bounded native-stack fast workers. When every member of
  -- the SCC qualifies, one shared fast subgraph covers all of them. When an SCC
  -- mixes fast-eligible and framed-only members, partition the fast-eligible
  -- subset into its own Tarjan SCCs: each cyclic subcomponent gets a closed
  -- countdown-bounded fast graph whose outgoing calls target either downstream
  -- trampolines (constant budget) or framed-only sentinel wrappers (which never
  -- re-enter any trampoline or fast worker).
  fastPlan <- newSTNatMap (max 4 (length memberIdxs))
  eligVec  <- newSTVec (max 4 (length memberIdxs))
  forEachST memberIdxs (\fi => do
    Just (source ** _) <- readSTVec sources fi | Nothing => pure ()
    whenST (canRunNativeFast source) (ignore (pushSTVec eligVec (fi, source))))
  nElig <- lenSTVec eligVec
  ifST (nElig == length memberIdxs)
    (do allFastMapRef <- newSTRef (the (StrMap String) smEmpty)
        forRangeST 0 nElig (\k => do
          Just (_, src) <- readSTVec eligVec k | Nothing => pure ()
          modifySTRef allFastMapRef (smInsert src.fnName (src.fnName ++ "__fast")))
        allFastMap <- readSTRef allFastMapRef
        forRangeST 0 nElig (\k => do
          Just (fi, src) <- readSTVec eligVec k | Nothing => pure ()
          insertNatMap fastPlan fi (src.fnName ++ "__fast", allFastMap)))
    (whenST (nElig > 0) $ do
        eligByNameRef <- newSTRef (the (StrMap Nat) smEmpty)
        forRangeST 0 nElig (\k => do
          Just (_, src) <- readSTVec eligVec k | Nothing => pure ()
          modifySTRef eligByNameRef (smInsert src.fnName k))
        eligByName <- readSTRef eligByNameRef
        adj <- newSTIdTable nElig (the (List Nat) [])
        forRangeST 0 nElig (\k => do
          Just (_, src) <- readSTVec eligVec k | Nothing => pure ()
          esRef <- newSTRef (the (List Nat) [])
          forEachST src.nodes (\nd => case directCall nd of
            Just ct => whenJustST (smLookup ct.callee eligByName) (\v => modifySTRef esRef (v ::))
            Nothing => pure ())
          writeIdTable adj k !(readSTRef esRef))
        comps <- strongComponentsST adj
        forEachST comps (\comp => do
          isCyc <- case comp of
            []       => pure False
            [u]      => map (elem u) (readIdTableOr adj u [])
            (_ :: _) => pure True
          whenST isCyc $ do
            cMapRef <- newSTRef (the (StrMap String) smEmpty)
            forEachST comp (\u => do
              Just (_, src) <- readSTVec eligVec u | Nothing => pure ()
              modifySTRef cMapRef (smInsert src.fnName (src.fnName ++ "__fast")))
            cMap <- readSTRef cMapRef
            forEachST comp (\u => do
              Just (fi, src) <- readSTVec eligVec u | Nothing => pure ()
              insertNatMap fastPlan fi (src.fnName ++ "__fast", cMap))))
  forEachST memberIdxs (\fi => do
    mFg <- readSTVec fnsVec fi
    whenJustST mFg (\row => do
      let fg = row.graph
      let frName = fg.fnName ++ "__fr"
      let frBase = { fnName := frName, retTy := TUnit } fg
      (frPeeled, mInit) <- peelAccumLoopInPlaceST frBase
      Just group <- ensureResultST layouts results registry fg.retTy
        | Nothing => writeSTRef problem (Just (fg.fnName ++ ": result frame exceeds signed i64"))
      mFast <- lookupNatMap fastPlan fi
      let slowNm = case mFast of Just _ => fg.fnName ++ "__slow"; Nothing => fg.fnName
          fastNm = map fst mFast
      let entry : Entry group.ordinal group.reply
          entry = Element (MkSccMember fi fg.fnName frName slowNm fastNm fg.params group.reply group.ordinal mInit)
                          (Refl, Refl)
      let Element mem _ = entry
      modifySTRef group.callers (entry ::)
      _ <- pushSTVec members (mem, frPeeled)
      modifySTRef memMapRef (smInsert fg.fnName mem)))
  Nothing <- readSTRef problem | Just err => pure (Left err)
  index <- readSTRef registry
  memMap  <- readSTRef memMapRef
  counter <- newSTRef 0
  mLen <- lenSTVec members
  forRangeST 0 mLen (\i => do
    Nothing <- readSTRef problem | Just _ => pure ()
    Just (mem, fr) <- readSTVec members i | Nothing => writeSTRef problem (Just "missing SCC member")
    Just (source ** credit) <- readSTVec sources mem.fnIdx
      | Nothing => writeSTRef problem (Just "missing original call credits")
    worker <- rewriteFrReturnsST sccId mem memMap fr
    order <- splitOrderST memMap worker
    next <- readSTRef counter
    idx <- lenSTVec fnsVec
    let reads = prepareSplit layouts source
    Right code <- splitAllST sccId next idx memMap layouts source credit reads (plain worker) order
      | Left err => writeSTRef problem (Just err)
    Right issued <- installST fnsVec index next code | Left err => writeSTRef problem (Just err)
    writeSTRef counter issued)
  Nothing <- readSTRef problem | Just err => pure (Left err)
  end <- lenSTVec fnsVec
  count <- readSTRef counter
  arms <- newSTNatMap (S count)
  rows <- toListSTVec results
  forEachST rows (\group => do
    disp <- buildRetDispatcherST sccId group fnsVec removedConts arms evidence
    _ <- pushSTVec fnsVec disp
    pure ())
  -- Emit bounded-depth native-stack fast workers after the sentinel wrappers.
  forRangeST 0 mLen (\i => do
    Nothing <- readSTRef problem | Just _ => pure ()
    Just (mem, _) <- readSTVec members i | Nothing => pure ()
    whenJustST !(lookupNatMap fastPlan mem.fnIdx) (\(fastNm, compFastMap) => do
      Just (source ** _) <- readSTVec sources mem.fnIdx
        | Nothing => writeSTRef problem (Just "missing fast worker source")
      case buildFastWorker layouts source mem fastNm compFastMap of
        Just fw => do _ <- pushSTVec fnsVec (plain fw); pure ()
        Nothing => writeSTRef problem (Just (mem.origName ++ ": cannot build bounded fast worker"))))
  Nothing <- readSTRef problem | Just err => pure (Left err)
  -- A shared join can duplicate a physical save, but all copies resolve
  -- to the same typed dispatcher arm. Key the receipts by actual terminal.
  forRangeST start end (\i => do
    Just row <- readSTVec fnsVec i | Nothing => writeSTRef problem (Just "missing split worker")
    forEachST row.loans (\grant => do
      Just act <- activationST arms row.graph.fnName grant
        | Nothing => writeSTRef problem (Just "missing frame return arm")
      _ <- pushSTVec evidence act
      pure ()))
  Nothing <- readSTRef problem | Just err => pure (Left err)
  pure (Right count)

-- 6. Top-level frame-cycle planning

||| Plan and lower every non-tail recursive call cycle onto the contiguous LIFO
||| frame stack with explicit frame operations and mandatory tail transfers.
public export
runFrameCyclePlanningWithStats : (source : UIRModule) -> (layouts : LayoutTable) ->
  (counted : Counted layouts source) ->
  Either String (m : UIRModule ** (FrameStats, FrameLoans layouts source counted m))
runFrameCyclePlanningWithStats mod0 layouts counted = runST (\s => do
  fnsVec       <- fromListSTVec {s} (map plain mod0.fns)
  sources      <- fromListSTVec (countedRows counted)
  evidence     <- newSTVec 4
  removedConts <- newSTNatMap (max 16 !(lenSTVec fnsVec))
  cyclesRef    <- newSTRef (the Nat 0)
  opsRef       <- newSTRef (the Nat 0)
  failure <- newSTRef (the (Maybe String) Nothing)
  forEachST (frameGroups counted) (\scc => do
    Nothing <- readSTRef failure | Just _ => pure ()
    sccId <- readSTRef cyclesRef
    Right added <- lowerCyclicSccST sccId scc layouts fnsVec removedConts sources evidence
      | Left err => writeSTRef failure (Just err)
    writeSTRef cyclesRef (S sccId)
    modifySTRef opsRef (+ added))
  Nothing <- readSTRef failure | Just err => pure (Left err)
  totalFns <- lenSTVec fnsVec
  outVec   <- newSTVec totalFns
  forRangeST 0 totalFns (\i => do
    isRem <- containsNatMap removedConts i
    unlessST isRem $ do
      mFg <- readSTVec fnsVec i
      whenJustST mFg (\fg => do _ <- pushSTVec outVec fg; pure ()))
  rows <- toListSTVec outVec
  cycles   <- readSTRef cyclesRef
  ops      <- readSTRef opsRef
  acts     <- toListSTVec evidence
  pure (Right (MkUIRModule mod0.entryName mod0.sums mod0.closures (map graph rows) **
               (MkFrameStats cycles ops, Delivered acts rows Refl))))
