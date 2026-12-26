-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Call-boundary and recursive-loop scalar field splitting (worker/wrapper
||| aggregate promotion) at `PhPostArrays` (before Borrow & Perceus).
|||
||| Splits small single-constructor structs/tuples (`2..4` fields) passed to
||| private functions (including self-tail-recursive loop accumulators) when:
||| - the callee only observes the parameter via `OpField` / `OpTag` (or passes
|||   it unchanged at the same slot in self-recursion),
||| - at least one call site constructs a fresh `OpCon` into that slot (so
|||   splitting eliminates heap allocation and downstream RC/drop traffic), and
||| - splitting stays within a tight arity budget (`<= 12` params).
module UOp.Pass.ScalarSplit

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Dce
import UOp.Pass.Demand
import UOp.Pass.InlineFold
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record ScalarSplitStats where
  constructor MkScalarSplitStats
  paramsSplit : Nat
  callsRewritten : Nat

public export
zeroScalarSplitStats : ScalarSplitStats
zeroScalarSplitStats = MkScalarSplitStats 0 0

public export
Eq ScalarSplitStats where
  a == b = a.paramsSplit == b.paramsSplit && a.callsRewritten == b.callsRewritten

public export
Show ScalarSplitStats where
  show s = "ScalarSplit{params=" ++ show s.paramsSplit ++ ", calls=" ++ show s.callsRewritten ++ "}"

maxSplitFields : Nat
maxSplitFields = 4

maxSplitArity : Nat
maxSplitArity = 12

data ParamSplit
  = KeepParam
  | SplitParam Nat (List Ty)

isSplitParam : ParamSplit -> Bool
isSplitParam (SplitParam _ _) = True
isSplitParam KeepParam        = False

record FnSplitPlan where
  constructor MkFnSplitPlan
  origArity : Nat
  splits    : List ParamSplit

singleCtorTable : List (Nat, List (List Ty)) -> SM.SortedMap Nat (List Ty)
singleCtorTable sums = foldl add SM.empty sums
  where
    fieldOk : Ty -> Bool
    fieldOk t = t /= TUnit && not (isStrictlyLinearTy t) && slotElementOk RetainSlot t

    add : SM.SortedMap Nat (List Ty) -> (Nat, List (List Ty)) -> SM.SortedMap Nat (List Ty)
    add acc (sid, [fs]) =
      let n = length fs
      in if n >= 2 && n <= maxSplitFields && all fieldOk fs
           then SM.insert sid fs acc
           else acc
    add acc _ = acc

-- Sums used in external/runtime boundaries, CAF globals, Unique parameters,
-- or cell-level ops keep their intact representation.
collectBlockedSums : UIRModule -> Demands -> SM.SortedMap Nat ()
collectBlockedSums mod demands = runST (\s => do
  blk <- newSTRef {s} (the (SM.SortedMap Nat ()) SM.empty)
  let block : Nat -> ST s ()
      block sid = modifySTRef blk (SM.insert sid ())
      blockTy : Ty -> ST s ()
      blockTy (TSum sid) = block sid
      blockTy _          = pure ()
  forEachST mod.fns (\fg => do
    defs <- definitionTableST fg
    let blockSrcs : List UOpId -> ST s ()
        blockSrcs us = forEachST us (\u => whenJustST !(lookupST defs u) (\d => blockTy (defTy d)))
    unlessST (isUniqueIdentityFn fg) $
      forEachST fg.regions (\r => forEachST r.args (\a =>
        whenST (a.argMode == Unique) (blockTy a.argTy)))
    forEachST fg.nodes (\nd => case nd.instr of
      InstExtCall _          => blockTy nd.ty >> blockSrcs nd.src
      InstAlloc AllocCaf     => blockTy nd.ty >> blockSrcs nd.src
      InstReset _            => blockSrcs nd.src
      InstReuse sid _ _      => block sid
      InstIsUnique           => blockSrcs nd.src
      InstHole _             => blockTy nd.ty >> blockSrcs nd.src
      InstCon sid _ (OpenFields _ _) => block sid
      _                      => pure ()))
  readSTRef blk)

-- Record which `(calleeName, paramIdx)` pairs receive at least one fresh `OpCon`.
collectConInitSites : UIRModule -> SM.SortedMap Nat (List Ty) -> StrMap (SM.SortedMap Nat ())
collectConInitSites mod singleMap = runST (\s => do
  hits <- newSTRef {s} (the (StrMap (SM.SortedMap Nat ())) smEmpty)
  forEachST mod.fns (\fg => do
    nm <- loadNodeTblST fg.nodes
    forEachST fg.nodes (\nd => case directCall nd of
      Nothing => pure ()
      Just ct => scanArgs hits nm ct.callee 0 nd.src))
  readSTRef hits)
  where
    markHit : STRef s (StrMap (SM.SortedMap Nat ())) -> String -> Nat -> ST s ()
    markHit ref fnNm idx = modifySTRef ref (\m =>
      let prev = fromMaybe SM.empty (smLookup fnNm m)
      in smInsert fnNm (SM.insert idx () prev) m)

    scanArgs : STRef s (StrMap (SM.SortedMap Nat ())) -> STMap UOpId s UOpNode -> String -> Nat -> List UOpId -> ST s ()
    scanArgs _ _ _ _ [] = pure ()
    scanArgs ref nm callee idx (u :: us) = do
      mnd <- lookupST nm u
      case mnd of
        Just nd => case nd.instr of
          InstCon sid 0 FreshCell =>
            whenST (not (isStaticCell nd) && isJust (SM.lookup sid singleMap)) (markHit ref callee idx)
          _ => pure ()
        Nothing => pure ()
      scanArgs ref nm callee (S idx) us

-- Verify that every use of parameter `arg` inside `fg` is strictly a field
-- projection, tag read, or self-call forwarding at the exact same slot.
paramOnlyProjected : FnGraph -> Nat -> BlockArg -> Nat -> Nat -> Bool
paramOnlyProjected fg slotIdx arg sid nFields = all checkNode fg.nodes
  where
    selfUsesOnlyAtSlot : Nat -> List UOpId -> Bool
    selfUsesOnlyAtSlot _ [] = True
    selfUsesOnlyAtSlot i (u :: us) =
      if u == arg.argId then i == slotIdx && selfUsesOnlyAtSlot (S i) us
      else selfUsesOnlyAtSlot (S i) us

    checkNode : UOpNode -> Bool
    checkNode nd =
      if not (elem arg.argId nd.src) then True
      else case (nd.instr, nd.src) of
        (InstField fsid 0 fi, [x]) => x == arg.argId && fsid == sid && fi < nFields
        (InstTag, [x])             => x == arg.argId
        _ => case directCall nd of
               Just ct => ct.callee == fg.fnName && selfUsesOnlyAtSlot 0 nd.src
               Nothing => False

planFnSplitsST : OptNoteLog s -> Demands -> SM.SortedMap Nat (List Ty) ->
                 SM.SortedMap Nat () -> StrMap (SM.SortedMap Nat ()) ->
                 FnGraph -> ST s (Maybe FnSplitPlan)
planFnSplitsST noteLog demands singleMap blocked conInits fg =
  if not (privateBoundary demands fg.fnName) || isGpuKernelFn fg || hasUniqueSumParam fg
    then pure Nothing
    else case fastRootRegion fg of
      Nothing => pure Nothing
      Just root =>
        if not (any (\a => case a.argTy of TSum sid => isJust (SM.lookup sid singleMap); _ => False) root.args)
          then pure Nothing
          else do
            let fnInits = fromMaybe SM.empty (smLookup fg.fnName conInits)
            (plan, _, anySplit) <- go fnInits 0 (length root.args) False root.args
            pure (if anySplit then Just (MkFnSplitPlan (length root.args) plan) else Nothing)
  where
    go : SM.SortedMap Nat () -> Nat -> Nat -> Bool -> List BlockArg -> ST s (List ParamSplit, Nat, Bool)
    go _ _ curAr anyS [] = pure ([], curAr, anyS)
    go fnInits idx curAr anyS (a :: rest) = case a.argTy of
      TSum sid =>
        if a.argMode == Unique then do
          (ps, ar, s) <- go fnInits (S idx) curAr anyS rest
          pure (KeepParam :: ps, ar, s)
        else case SM.lookup sid singleMap of
          Nothing => do
            (ps, ar, s) <- go fnInits (S idx) curAr anyS rest
            pure (KeepParam :: ps, ar, s)
          Just fs =>
            if isJust (SM.lookup sid blocked) then do
              (ps, ar, s) <- go fnInits (S idx) curAr anyS rest
              pure (KeepParam :: ps, ar, s)
            else
              let hasInit = isJust (SM.lookup idx fnInits)
                  nF = length fs
                  newAr = minus (curAr + nF) 1
              in if not hasInit then do
                   emitOptNoteST noteLog PassScalarSplit fg.fnName (SubjParam idx) (OptDeclined DeclScalarSplitNoConInit)
                   (ps, ar, s) <- go fnInits (S idx) curAr anyS rest
                   pure (KeepParam :: ps, ar, s)
                 else if newAr > maxSplitArity then do
                   emitOptNoteST noteLog PassScalarSplit fg.fnName (SubjParam idx) (OptDeclined (DeclScalarSplitArityBudget newAr))
                   (ps, ar, s) <- go fnInits (S idx) curAr anyS rest
                   pure (KeepParam :: ps, ar, s)
                 else if not (paramOnlyProjected fg idx a sid nF) then do
                   emitOptNoteST noteLog PassScalarSplit fg.fnName (SubjParam idx) (OptDeclined DeclScalarSplitEscapesWhole)
                   (ps, ar, s) <- go fnInits (S idx) curAr anyS rest
                   pure (KeepParam :: ps, ar, s)
                 else do
                   emitOptNoteST noteLog PassScalarSplit fg.fnName (SubjParam idx) (OptApplied (AppScalarSplitLoop nF))
                   (ps, ar, _) <- go fnInits (S idx) newAr True rest
                   pure (SplitParam sid fs :: ps, ar, True)
      _ => do
        (ps, ar, s) <- go fnInits (S idx) curAr anyS rest
        pure (KeepParam :: ps, ar, s)

-- Rewrite a function's own root parameters and projections according to its plan,
-- plus all outgoing direct calls whose targets are in `plans`.
rewriteFnWithSplitsST : StrMap FnSplitPlan -> STRef s Nat -> FnGraph -> ST s FnGraph
rewriteFnWithSplitsST plans callsRef fg = do
  let myPlan = smLookup fg.fnName plans
      callsAny = any (\nd => case directCall nd of
                               Just ct => isJust (smLookup ct.callee plans)
                               Nothing => False) fg.nodes
  if isNothing myPlan && not callsAny
    then pure fg
    else do
    let cap0 = definitionCapacity fg
        rLim = S (length fg.regions)
    nextRef <- newSTRef cap0
    nm <- loadNodeTblST fg.nodes
    rm <- loadRgnTblST fg.regions
    -- Step 1: expand own root parameters if this function itself is being split.
    paramFieldMap <- newSTTable cap0 -- oldParamId -> List UOpId (fresh field arg IDs)
    splitParamSet <- newSTBitSet cap0
    rootArgs' <- case (myPlan, fastRootRegion fg) of
      (Just pl, Just root) =>
        if length root.args == pl.origArity
          then expandArgs nextRef paramFieldMap splitParamSet root.args pl.splits
          else pure root.args
      (_, Just root) => pure root.args
      (_, Nothing)   => pure []
    -- Substitute `InstField sid 0 fi (p)` -> `p_fi` and `InstTag (p)` -> `const u32#0`.
    subst <- newSTTable cap0
    erased <- newSTBitSet cap0
    tagReplaced <- newSTTable cap0
    whenST (isJust myPlan) $
      forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
        (InstField _ 0 fi, [p]) => whenST !(testBitST splitParamSet p) $ do
          Just fids <- lookupST paramFieldMap p | Nothing => pure ()
          whenJustST (nthList fi fids) (\fid => do
            insertST subst nd.nodeId fid
            setBitST erased nd.nodeId)
        (InstTag, [p]) => whenST !(testBitST splitParamSet p) $ do
          insertST tagReplaced nd.nodeId (knownTag nd 0)
          setBitST erased nd.nodeId
        _ => pure ())
    -- Step 2: rewrite outgoing calls targeting any split function.
    preStmts <- newSTTable cap0   -- callNodeId -> List UOpId (fresh field loads before call)
    addedNodes <- newSTVec 16
    retargeted <- newSTTable cap0 -- callNodeId -> UOpNode
    let emitFieldProj : RegionId -> Nat -> Nat -> Ty -> UOpId -> ST s UOpId
        emitFieldProj home sid fi fty u = do
          nid <- allotST nextRef
          let nd = (mkStmtNode nid fty home [u] (InstField sid 0 fi) {result = Refl}).node
          _ <- pushSTVec addedNodes nd
          pure nid
        projLoop : RegionId -> Nat -> Nat -> List Ty -> UOpId -> ST s (List UOpId)
        projLoop _ _ _ [] _ = pure []
        projLoop home sid fi (t :: ts) u = do
          fid <- emitFieldProj home sid fi t u
          rest <- projLoop home sid (S fi) ts u
          pure (fid :: rest)
        expandCallArgs : RegionId -> List ParamSplit -> List UOpId ->
                         ST s (List UOpId, List UOpId) -- (newSrcs, prependedStmts)
        expandCallArgs _ [] [] = pure ([], [])
        expandCallArgs home (KeepParam :: ps) (u :: us) = do
          (rs, pre) <- expandCallArgs home ps us
          pure (u :: rs, pre)
        expandCallArgs home (SplitParam sid fTys :: ps) (u :: us) = do
          -- If `u` is one of this function's own split parameters, pass its split args directly!
          mOwn <- lookupST paramFieldMap u
          case mOwn of
            Just ownFids => do
              (rs, pre) <- expandCallArgs home ps us
              pure (ownFids ++ rs, pre)
            Nothing => do
              -- Check if `u` is a known `InstCon sid 0` dominating `home`.
              kc <- findKnownConST rLim nm rm home u
              case kc of
                Just (ksid, 0, flds) =>
                  if ksid == sid && length flds == length fTys
                    then do
                      (rs, pre) <- expandCallArgs home ps us
                      pure (flds ++ rs, pre)
                    else do
                      fids <- projLoop home sid 0 fTys u
                      (rs, pre) <- expandCallArgs home ps us
                      pure (fids ++ rs, fids ++ pre)
                _ => do
                  fids <- projLoop home sid 0 fTys u
                  (rs, pre) <- expandCallArgs home ps us
                  pure (fids ++ rs, fids ++ pre)
        expandCallArgs _ _ us = pure (us, [])
    forEachST fg.nodes (\nd => case directCall nd of
      Nothing => pure ()
      Just ct => case smLookup ct.callee plans of
        Nothing => pure ()
        Just pl => whenST (length nd.src == pl.origArity) $ do
          (newSrc, pre) <- expandCallArgs nd.home pl.splits nd.src
          unlessST (null pre) (insertST preStmts nd.nodeId pre)
          insertST retargeted nd.nodeId (retargetCall nd ct.callee newSrc)
          modifySTRef callsRef S)
    -- Apply substitutions, tombstones, added nodes, and updated regions.
    let resolve : UOpId -> ST s UOpId
        resolve u = lookupOrST subst u u
    extra <- toListSTVec addedNodes
    extraMapped <- mapListST (\nd => do ss <- remapSrcM resolve nd.src; pure (withNodeSrc nd ss)) extra
    baseNodes <- mapListST (\nd => do
      mTag <- lookupST tagReplaced nd.nodeId
      case mTag of
        Just tn => pure tn
        Nothing => do
          er <- testBitST erased nd.nodeId
          ifST er (pure (mkUnitTombstoneNode nd.nodeId nd.home)) $ do
            cur <- lookupOrST retargeted nd.nodeId nd
            ss <- remapSrcM resolve cur.src
            pure (withNodeSrc cur ss)) fg.nodes
    rgns' <- mapListST (\rn => do
      rn1 <- expandStmtsST (\u => do
        er <- testBitST erased u
        ifST er (pure []) $ do
          pre <- lookupOrST preStmts u []
          pure (pre ++ [u])) rn
      -- Handle tail calls at `rn.term` that needed field projections appended before the terminator.
      termPre <- lookupOrST preStmts rn.term []
      let rn2 = if null termPre then rn1 else { stmts $= (++ termPre) } rn1
      pure (if rn2.rgnId == fg.root then { args := rootArgs' } rn2 else rn2)) fg.regions
    pure (Builtin.fst (dceAndCompactFn noCallPermissions ({ nodes := baseNodes ++ extraMapped, regions := rgns' } fg)))
  where
    expandArgs : STRef s (Bound Definitions) -> STMap UOpId s (List UOpId) -> STSet UOpId s ->
                 List BlockArg -> List ParamSplit -> ST s (List BlockArg)
    expandArgs _ _ _ [] _ = pure []
    expandArgs nRef pMap pSet (a :: as) (KeepParam :: ps) = do
      rest <- expandArgs nRef pMap pSet as ps
      pure (a :: rest)
    expandArgs nRef pMap pSet (a :: as) (SplitParam _ fTys :: ps) = do
      base <- readSTRef nRef
      let newAs = freshArgs base (map (\t => (t, a.argMode)) fTys)
      writeSTRef nRef (spanning (.argId) base newAs)
      insertST pMap a.argId (map argId newAs)
      setBitST pSet a.argId
      rest <- expandArgs nRef pMap pSet as ps
      pure (newAs ++ rest)
    expandArgs _ _ _ as [] = pure as

runScalarSplitRound : OptNotesConfig -> UIRModule -> (UIRModule, ScalarSplitStats, List OptNote)
runScalarSplitRound noteCfg mod =
  let singleMap = singleCtorTable mod.sums
  in if null singleMap then (mod, zeroScalarSplitStats, [])
     else
       let demands = observeCalls mod
           blocked = collectBlockedSums mod demands
           conInits = collectConInitSites mod singleMap
       in runST (\s => do
            noteLog <- newOptNoteLog {s} noteCfg
            plansRef <- newSTRef (the (StrMap FnSplitPlan) smEmpty)
            paramsRef <- newSTRef (the Nat 0)
            forEachST mod.fns (\fg => do
              mPl <- planFnSplitsST noteLog demands singleMap blocked conInits fg
              whenJustST mPl (\pl => do
                modifySTRef plansRef (smInsert fg.fnName pl)
                modifySTRef paramsRef (+ length (filter isSplitParam pl.splits))))
            plans <- readSTRef plansRef
            pCnt <- readSTRef paramsRef
            notes <- readOptNotesST noteLog
            if pCnt == 0
              then pure (mod, zeroScalarSplitStats, notes)
              else do
                callsRef <- newSTRef (the Nat 0)
                fns' <- mapListST (rewriteFnWithSplitsST plans callsRef) mod.fns
                cCnt <- readSTRef callsRef
                pure ({ fns := fns' } mod, MkScalarSplitStats pCnt cCnt, notes))

public export
runScalarSplitWithNotes : OptNotesConfig -> UIRModule -> (UIRModule, ScalarSplitStats, List OptNote)
runScalarSplitWithNotes noteCfg mod =
  let (m1, s1, n1) = runScalarSplitRound noteCfg mod
  in if s1.paramsSplit == 0 then (m1, s1, n1)
     else
       let (m2, s2, n2) = runScalarSplitRound noteCfg m1
       in (m2, MkScalarSplitStats (s1.paramsSplit + s2.paramsSplit) (s1.callsRewritten + s2.callsRewritten), n1 ++ n2)

public export
runScalarSplit : UIRModule -> (UIRModule, ScalarSplitStats)
runScalarSplit mod =
  let (m, st, _) = runScalarSplitWithNotes OptNotesOff mod
  in (m, st)
