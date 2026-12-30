-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Close applications against admitted signatures, collect environments with
||| linear-capture protection, and partition dispatchers via monovariant 0-CFA.
module UOp.Pass.Defunc.Collect

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.Defunc.Graph
import public UOp.Pass.Defunc.Types
import UOp.Pass.Inline.Util
import UOp.Pass.Layout
import UOp.Pass.Borrow
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

target : UOpNode -> Maybe RegionId
target nd = case nd.instr of
  InstLambda _ r => Just r
  InstMemoDelay _ r => Just r
  _ => Nothing

needsCollection : FnGraph -> Bool
needsCollection fg = anyList (\r => r.kind == RgnLambda || (r.kind == RgnMemo && not (null r.args))) fg.regions

liveCaptures : FnGraph -> STMap RegionId s RegionNode -> ST s (Maybe (VisitedView UOpId s))
liveCaptures fg regions =
  if not (anyList (\n => not (null n.src) && isJust (target n)) fg.nodes) then pure Nothing else do
    let cap = definitionCapacity fg
    seeds <- newSTVec 8
    edges <- newSTTable cap
    forEachST fg.nodes (\n => case target n of
      Nothing => forEachST n.src (\u => whenST (within cap u) (ignore (pushSTVec seeds u)))
      Just r => whenJustST !(lookupST regions r) (\br =>
        forEachST (zip (drop (minus (length br.args) (length n.src)) br.args) n.src) (\(a, u) => do
          insertST edges a.argId u
          -- A retained linear slot also keeps its source in every enclosing environment.
          whenST (classifyCapture (argSpec a) == LinearCap) (ignore (pushSTVec seeds a.argId)))))
    res <- visitOnceCheckedST cap !(toListSTVec seeds) (\u =>
      map (maybe [] (\v => if within cap v then [v] else [])) (lookupST edges u))
    pure (either (const Nothing) Just res)

-- The same projection supplies the captured operands and the lifted parameters.
project : STMap RegionId s RegionNode -> Maybe (VisitedView UOpId s) ->
          UOpNode -> RegionId -> Nat -> ST s (Either VerifyError (UOpNode, List BlockArg))
project regions live n r arity = do
  Just body <- lookupST regions r | Nothing => pure (Left (ErrMissingRegion r))
  let (params, caps) = splitAt arity body.args
  if length params /= arity || length caps /= length n.src
    then pure (Left (ErrTypeMismatch n.nodeId (TCRRegionArgMismatch r)))
    else case live of
      Nothing => pure (Right (n, caps))
      Just demand => do
        kept <- filterListST (memberVisited demand . argId . snd) (zip n.src caps)
        if length kept == length caps then pure (Right (n, caps))
          else let (xs, ps) = unzip kept
               in insertST regions r ({args := params ++ ps} body) >> pure (Right (pruneCaptureNode xs n, ps))

record FamilyRow where
  constructor Row
  family : ResolvedFamily
  nextTag : Nat
  calls : Nat

liftedNameFor : Nat -> UOpId -> String
liftedNameFor i u = "__idris_lam_" ++ show i ++ "_" ++ show u

collectFn : STRef s (Bound Functions) -> STNatMap s FamilyRow -> STMap FnId s (List LambdaSite) ->
            Nat -> FnGraph -> ST s (Either VerifyError FnGraph)
collectFn supply families bySource i fg =
  if not (needsCollection fg) then pure (Right fg) else map (mapFst (ErrInFunction fg.fnName)) $ do
    regions <- loadRgnTblST fg.regions
    live <- liveCaptures fg regions
    Right nodes <- mapCheckedST (collect regions (length fg.regions) live) fg.nodes | Left err => pure (Left err)
    case live of
      Nothing => pure (Right (withGraphNodes nodes fg))
      Just _ => map (map (\rows => withGraphBody nodes rows fg))
                    (mapCheckedST (orMissing ErrMissingRegion (lookupST regions) . (.rgnId)) fg.regions)
  where
    collect : STMap RegionId s RegionNode -> Nat -> Maybe (VisitedView UOpId s) ->
              UOpNode -> ST s (Either VerifyError UOpNode)
    collect regions limit live nd = case nd.instr of
      InstLambda cid r => do
        Just row <- lookupST families cid | Nothing => pure (Left (ErrClosureSigMismatch nd.nodeId cid ClosUndeclaredLambda))
        Right (lam, ps) <- project regions live nd r (length row.family.sig.argParams) | Left err => pure (Left err)
        Right depth <- regionDepthST limit regions fg.root r | Left err => pure (Left err)
        fn <- allotST supply
        let site = MkLambdaSite fg.fnId cid depth row.nextTag lam.nodeId r fn (liftedNameFor i lam.nodeId) (map argSpec ps)
        consNatMap bySource fg.fnId site
        insertST families cid ({ nextTag $= S, family->sites $= (site ::) } row)
        pure (Right lam)
      InstMemoDelay _ r => map (map fst) (project regions live nd r 0)
      _ => pure (Right nd)

-- A singleton flow set does not expose an environment. Only a concrete
-- constructor in this block can supply repeatable operands to its worker.
data Exposed : Type where
  LocalSite : RegionId -> (site : LambdaSite) -> List UOpId ->
              (0 reusable : allList (\p => classifyCapture p /= LinearCap) site.capParams = True) -> Exposed

expose : RegionId -> LambdaSite -> List UOpId -> Maybe Exposed
expose home site xs with (allList (\p => classifyCapture p /= LinearCap) site.capParams) proof ok
  _ | True = Just (LocalSite home site xs ok)
  _ | False = Nothing

resolveFn : STNatMap s FamilyRow -> STMap FnId s (List LambdaSite) -> FnGraph -> ST s (Either VerifyError FnGraph)
resolveFn families bySource fg =
  if not (anyList (\n => n.op == OpApply) fg.nodes) then pure (Right fg)
  else map (mapFst (ErrInFunction fg.fnName)) $ do
    defs <- definitionTableST fg
    regions <- loadRgnTblST fg.regions
    known <- newSTTable {a = Exposed} (definitionCapacity fg)
    forEachST !(lookupNatMapOr bySource fg.fnId []) (\site => do
      Just (Result n) <- lookupST defs site.lamNodeId | _ => pure ()
      whenJustST (expose n.home site n.src) (insertST known n.nodeId))
    -- Carry a returned constructor through its exact parameter substitution.
    -- The first call still executes, even if none of its results stay live.
    let carry : UOpNode -> LambdaSite -> List UOpId -> ST s ()
        carry n site inputs = do
          let TClosure _ = n.ty | _ => pure ()
          Just body <- lookupST regions site.bodyRgn | _ => pure ()
          True <- pure (allList (\a => a.argMode == Owned && not (isStrictlyLinearTy a.argTy)) body.args)
            | False => pure ()
          Just (Result ret) <- lookupST defs body.term | _ => pure ()
          let (InstReturn, [v]) = (ret.instr, ret.src) | _ => pure ()
          Just (LocalSite h inner caps reusable) <- lookupST known v | _ => pure ()
          True <- pure (h == body.rgnId && inner.lamNodeId == v) | False => pure ()
          let subst = SM.fromList (zip body.params inputs)
          Just xs <- pure (traverse (\u => SM.lookup u subst) caps) | _ => pure ()
          insertST known n.nodeId (LocalSite n.home inner xs reusable)
        visit : UOpId -> ST s (Either VerifyError ())
        visit uid = do
          Just (Result n) <- lookupST defs uid | _ => pure (Left (ErrMissingNode uid))
          let InstApply = n.instr | _ => pure (Right ())
          let u :: args = n.src | [] => pure (Left (ErrTypeMismatch uid (TCRInvalidApplyTarget [])))
          Just val <- lookupST defs u | Nothing => pure (Left (ErrMissingNode u))
          let TClosure cid = defTy val | ty => pure (Left (ErrTypeMismatch uid (TCRInvalidApplyTarget [ty])))
          Just row <- lookupST families cid | Nothing => pure (Left (ErrClosureSigMismatch uid cid ClosUndeclaredApply))
          case !(lookupST known u) of
            Just (LocalSite h site caps _) => ifST (h == n.home && site.closId == cid) (do
              let inputs = args ++ caps
              insertST defs uid (Result (rewriteApplyToCall site.lifted inputs n))
              carry n site inputs) (insertST families cid ({ calls $= S } row))
            Nothing => insertST families cid ({ calls $= S } row)
          pure (Right ())
    Right _ <- mapCheckedST (mapCheckedST visit . (.stmts)) fg.regions | Left err => pure (Left err)
    nodes <- mapListST (\n => do
      Just (Result v) <- lookupST defs n.nodeId | _ => pure n
      pure v) fg.nodes
    pure (Right (withGraphNodes nodes fg))

trackedClos : Ty -> Maybe Nat
trackedClos (TClosure c) = Just c
trackedClos _ = Nothing

mutual
  compoundClosures : Bool -> Ty -> List Nat
  compoundClosures True (TClosure c) = [c]
  compoundClosures False (TClosure _) = []
  compoundClosures _ (TMemo a) = compoundClosures True a
  compoundClosures _ (TProd ts) = compoundClosuresList ts
  compoundClosures _ (TArray _ a) = compoundClosures True a
  compoundClosures _ (TLArray _ a) = compoundClosures True a
  compoundClosures _ (TIORef a) = compoundClosures True a
  compoundClosures _ (TIOArray a) = compoundClosures True a
  compoundClosures _ (THolePtr a) = compoundClosures True a
  compoundClosures _ (TVec _ a) = compoundClosures True a
  compoundClosures _ _ = []

  compoundClosuresList : List Ty -> List Nat
  compoundClosuresList [] = []
  compoundClosuresList (t :: ts) = compoundClosures True t ++ compoundClosuresList ts

-- Partitioning knows which workers still see the entire sum. A suspension
-- can never issue that evidence because two tags belong to the force path.
public export
data DispatchKind : CloseStage -> Type where
  WholeClosure : DispatchKind Functions
  NarrowClosure : DispatchKind Functions
  ResumeDelay : DispatchKind Suspensions

-- An unknown value elsewhere in a family cannot enter a private formal
-- with one actual, or a capture with one source. Preserve just those
-- edges. Any join, public entry or cycle loses the direct-call fact.
data Origin = Unseen | Unknown | Forwarded Nat | Exact LambdaSite

data Application = WithEnvironment FnId | WithoutEnvironment FnId

applyTo : UOpNode -> Application -> UOpNode
applyTo n (WithEnvironment fn) = rewriteApplyToCall fn n.src n
applyTo n (WithoutEnvironment fn) = rewriteApplyToCall fn (drop 1 n.src) n

-- Single monovariant 0-CFA engine. Exhausting the finite-domain worklist marks
-- unresolved closure families opaque (Bug #10b).
partitionDispatches : UIRModule -> List ResolvedFamily -> STMap FnId s (List LambdaSite) ->
                      ST s (UIRModule, List (DispatchKind Functions, ResolvedFamily))
partitionDispatches m families bySource = do
  let nClos = length families
      famArr = slotsOf (map (\f => (f, slotsOf f.sites, length f.sig.argParams)) families)
  adj <- newSTVec {a = List Nat} 128
  origins <- newSTVec {a = Origin} 128
  opaque <- newSTBitSet (max 1 nClos)
  sumFields <- newSTRef (the (SM.SortedMap (Nat, Nat, Nat) Nat) SM.empty)
  let allocF : ST s Nat
      allocF = do
        fid <- lenSTVec adj
        ignore (pushSTVec adj [])
        ignore (pushSTVec origins Unseen)
        pure fid
      edge : Nat -> Nat -> ST s ()
      edge u v = whenJustST !(readSTVec adj u) (\cur => ignore (replaceSTVec adj u (v :: cur)))
      forward : Nat -> Nat -> ST s ()
      forward u v = do
        edge u v
        old <- readSTVec origins v
        ignore (replaceSTVec origins v (case old of Just Unseen => Forwarded u; _ => Unknown))
      origin : Nat -> Nat -> ST s Origin
      origin Z _ = pure Unknown
      origin (S k) i = case !(readSTVec origins i) of
        Just (Forwarded u) => do
          ignore (replaceSTVec origins i Unknown)
          known <- origin k u
          ignore (replaceSTVec origins i known)
          pure known
        Just exact => pure exact
        _ => pure Unknown
      markComp : Ty -> ST s ()
      markComp t = forEachST (compoundClosures False t) (setBitST opaque)
      sfId : (Nat, Nat, Nat) -> ST s Nat
      sfId k = case SM.lookup k !(readSTRef sumFields) of
        Just i => pure i
        Nothing => do
          i <- allocF
          modifySTRef sumFields (SM.insert k i)
          pure i
  forEachST m.sums (\(_, cs) => forEachST cs (\fs => forEachST fs markComp))
  forEachST families (\f => do
    forEachST f.sig.argParams (\(at, _) => do
      markComp at
      whenJustST (trackedClos at) (\ac => setBitST opaque f.closId >> setBitST opaque ac))
    markComp f.sig.resTy
    whenJustST (trackedClos f.sig.resTy) (\rc => setBitST opaque f.closId >> setBitST opaque rc))
  -- Keep a hole for every non-closure formal so actuals line up in one pass.
  fnParams <- newSTTable {a = List (Maybe (UOpId, Nat))} m.nextFn
  fnRet <- newSTTable {a = Nat} m.nextFn
  forEachST m.fns (\fg => do
    markComp fg.retTy
    whenJustST (fastRootRegion fg) (\root => do
      ps <- mapListST (\a => do
        markComp a.argTy
        case trackedClos a.argTy of
          Nothing => pure Nothing
          Just pc => do
            fid <- allocF
            whenST (exposedRoot m.roots fg) (setBitST opaque pc >> ignore (replaceSTVec origins fid Unknown))
            pure (Just (a.argId, fid))) root.args
      whenST (any isJust ps) (insertST fnParams fg.fnId ps))
    whenJustST (trackedClos fg.retTy) (\_ => allocF >>= insertST fnRet fg.fnId))
  lamStart <- newSTTable {a = Nat} m.nextFn
  apps <- newSTVec {a = (FnId, UOpId, Nat, Nat)} 32
  forEachST m.fns (\fg => unlessST (allClosed Functions fg) $ do
    let cap = definitionCapacity fg
    closTbl <- newSTTable {a = Nat} cap
    flowTbl <- newSTTable {a = Nat} cap
    rgnTbl <- loadRgnTblST fg.regions
    forEachST !(lookupNatMapOr fnParams fg.fnId []) (\p => whenJustST p (uncurry (insertST flowTbl)))
    let getF : UOpId -> ST s Nat
        getF u = lookupST flowTbl u >>= maybe (do
          i <- allocF
          insertST flowTbl u i
          pure i) pure
        addEdge : UOpId -> UOpId -> ST s ()
        addEdge s d = do
          gs <- getF s
          gd <- getF d
          edge gs gd
        transfer : FnId -> List UOpId -> ST s ()
        transfer fn us = whenJustST !(lookupST fnParams fn) (\ps =>
          forEachST (zip ps us) (\(p, u) => whenJustST p (\(_, dst) => getF u >>= flip forward dst)))
        bindArgs : RegionId -> Nat -> List UOpId -> ST s ()
        bindArgs rid skip us = whenJustST !(lookupST rgnTbl rid) (\br =>
          forEachST (zip us (drop skip br.args)) (\(su, a) =>
            whenJustST !(lookupST closTbl a.argId) (\_ =>
              if br.kind == RgnLambda || br.kind == RgnMemo
                then forward !(getF su) !(getF a.argId)
                else addEdge su a.argId)))
        markOp : UOpId -> ST s ()
        markOp u = whenJustST !(lookupST closTbl u) (setBitST opaque)
    forEachST fg.regions (\r => forEachST r.args (\a =>
      markComp a.argTy >> whenJustST (trackedClos a.argTy) (insertST closTbl a.argId)))
    forEachST fg.nodes (\nd =>
      markComp nd.ty >> whenJustST (trackedClos nd.ty) (insertST closTbl nd.nodeId))
    forEachST fg.nodes (\nd => case nd.instr of
      InstLambda cid lr => do
        ignore (getF nd.nodeId)
        whenJustST (slotAt cid famArr) (\(_, _, arity) => bindArgs lr arity nd.src)
      InstApply => do
        whenJustST (trackedClos nd.ty) (setBitST opaque)
        case nd.src of
          fnU :: _ => whenJustST !(lookupST closTbl fnU) (\cid =>
            getF fnU >>= (\fgId => ignore (pushSTVec apps (fg.fnId, nd.nodeId, cid, fgId))))
          [] => pure ()
      InstMemoDelay _ mr => bindArgs mr 0 nd.src
      InstMemoForce _ => whenJustST !(lookupST closTbl nd.nodeId) (setBitST opaque)
      InstWhere => case nd.src of
        [_, t1, t2] => whenJustST !(lookupST closTbl nd.nodeId) (\_ => addEdge t1 nd.nodeId >> addEdge t2 nd.nodeId)
        _ => pure ()
      InstJump toR => bindArgs toR 0 nd.src
      InstCon sid ci _ => forEachST (indexFrom 0 nd.src) (\(fi, su) =>
        whenJustST !(lookupST closTbl su) (\_ => sfId (sid, ci, fi) >>= edge !(getF su)))
      InstField sid ci fi => whenJustST !(lookupST closTbl nd.nodeId) (\_ =>
        sfId (sid, ci, fi) >>= (\sf => getF nd.nodeId >>= edge sf))
      InstCall fn => do
        transfer fn nd.src
        whenJustST !(lookupST fnRet fn) (\r => getF nd.nodeId >>= edge r)
      InstTailCall fn => do
        transfer fn nd.src
        whenJustST !(lookupST fnRet fn) (\rCallee =>
          whenJustST !(lookupST fnRet fg.fnId) (\rCaller => edge rCallee rCaller))
      InstReturn => case nd.src of
        [v] => whenJustST !(lookupST closTbl v) (\_ => whenJustST !(lookupST fnRet fg.fnId) (\r => getF v >>= flip edge r))
        _ => pure ()
      _ => markOp nd.nodeId >> forEachST nd.src markOp)
    forEachST !(lookupNatMapOr bySource fg.fnId []) (\site =>
      whenJustST !(lookupST flowTbl site.lamNodeId) (\u => do
        insertST lamStart site.lifted u
        ignore (replaceSTVec origins u (Exact site)))))
  nNodes <- lenSTVec adj
  nApps <- lenSTVec apps
  appAt <- newSTIdTable nNodes (the (List Nat) [])
  forRangeST 0 nApps (\ai => whenJustST !(readSTVec apps ai) (\(_, _, cid, fnG) =>
    unlessST !(testBitST opaque cid) (modifyIdTable appAt fnG (ai ::))))
  appReach <- newSTIdTable nApps (the (List Nat) [])
  seen <- newSTIdTable nNodes (the Nat 0)
  stamp <- newSTRef (the Nat 0)
  stk <- newSTVec 64
  forEachST families (\f => unlessST !(testBitST opaque f.closId) $
    forEachST f.sites (\site => whenJustST !(lookupST lamStart site.lifted) (\gS => do
      st <- map S (readSTRef stamp)
      writeSTRef stamp st
      clearSTVec stk
      writeIdTable seen gS st
      ignore (pushSTVec stk gS)
      let dfs : Nat -> ST s ()
          dfs Z = whenST (!(lenSTVec stk) > 0) (setBitST opaque f.closId)
          dfs (S k) = whenJustST !(popSTVec stk) (\u => do
            forEachST !(readIdTableOr appAt u []) (\ai => modifyIdTable appReach ai (site.ctorId ::))
            forEachST (fromMaybe [] !(readSTVec adj u)) (\v =>
              whenST (!(readIdTableOr seen v 0) /= st) (writeIdTable seen v st >> ignore (pushSTVec stk v)))
            dfs k)
      dfs (S nNodes))))
  supply <- newSTRef m.nextFn
  usedFull <- newSTBitSet (max 1 nClos)
  narrowed <- newSTIdTable nClos (the (SM.SortedMap (List Nat) ResolvedFamily) SM.empty)
  nextSub <- newSTIdTable nClos (the Nat 0)
  narrowedVec <- newSTVec 16
  edits <- newSTIdTable m.nextFn (the (List (UOpId, Application)) [])
  let dispatch : FnId -> UOpId -> Nat -> ResolvedFamily -> Slots LambdaSite -> Nat -> ST s ()
      dispatch srcFn nid cid fam byCtor ai = do
      tgt <- ifST !(testBitST opaque cid) (setBitST usedFull cid >> pure fam.dispatcher) $ do
        ctors <- map reverse (readIdTableOr appReach ai [])
        ifST (length ctors == slotCount byCtor) (setBitST usedFull cid >> pure fam.dispatcher) $ do
          cache <- readIdTableOr narrowed cid SM.empty
          case SM.lookup ctors cache of
            Just nf => pure nf.dispatcher
            Nothing => do
              sub <- readIdTableOr nextSub cid 0
              writeIdTable nextSub cid (S sub)
              fn <- allotST supply
              let nf = MkResolvedFamily cid fam.sumId fn (narrowDispatchNameFor cid sub) fam.sig (mapMaybe (`slotAt` byCtor) ctors)
              writeIdTable narrowed cid (SM.insert ctors nf cache)
              ignore (pushSTVec narrowedVec (NarrowClosure, nf))
              pure fn
      modifyIdTable edits srcFn ((nid, WithEnvironment tgt) ::)
  forRangeST 0 nApps (\ai => whenJustST !(readSTVec apps ai) (\(srcFn, nid, cid, u) =>
    whenJustST (slotAt cid famArr) (\(fam, byCtor, _) => do
      Exact site <- origin (S nNodes) u
        | _ => dispatch srcFn nid cid fam byCtor ai
      if site.closId == cid && null site.capParams
         then modifyIdTable edits srcFn ((nid, WithoutEnvironment site.lifted) ::)
         else dispatch srcFn nid cid fam byCtor ai)))
  rewritten <- mapListST (\fg => do
    es <- map (fromMaybe []) (readIdTable edits fg.fnId)
    ifST (null es) (pure fg) $ do
      tbl <- newSTTable (definitionCapacity fg)
      forEachST es (uncurry (insertST tbl))
      ns <- mapListST (\nd => map (maybe nd (applyTo nd)) (lookupST tbl nd.nodeId)) fg.nodes
      pure (withGraphNodes ns fg)) m.fns
  full <- filterListST (testBitST usedFull . (.closId)) families
  pure ({ fns := rewritten, nextFn := !(readSTRef supply) } m, map (WholeClosure,) full ++ !(toListSTVec narrowedVec))

export
collectPlan : VerifiedModule PhPreDefunc imports ->
              ST s (Either VerifyError (UIRModule, List ResolvedFamily, List (DispatchKind Functions, ResolvedFamily), Nat))
collectPlan input = do
  Right m <- prepareDefuncCallsST input | Left err => pure (Left err)
  let declared = not (isNil m.closures)
  True <- pure (declared || anyList needsCollection m.fns) | False => pure (Right (m, [], [], 0))
  let start = foldl (\n, (sid, _) => max n (S sid)) 0 m.sums
      applied = declared && anyList (anyList (\n => n.op == OpApply) . (.nodes)) m.fns
  supply <- newSTRef m.nextFn
  families <- newSTNatMap (length m.closures)
  bySource <- newSTTable {a = List LambdaSite} m.nextFn
  forEachST (indexFrom 0 m.closures) (\(cid, sig) => do
    fn <- allotST supply
    insertST families cid (Row (MkResolvedFamily cid (start + cid) fn (dispatchNameFor cid) sig []) 0 0))
  let collect : Nat -> List FnGraph -> List FnGraph -> ST s (Either VerifyError (List FnGraph))
      collect _ rev [] = pure (Right (reverse rev))
      collect i rev (f :: fs) = do
        Right g <- collectFn supply families bySource i f | Left err => pure (Left err)
        collect (S i) (g :: rev) fs
  Right prepared <- collect 0 [] m.fns | Left e => pure (Left e)
  Right originals <- ifST applied (mapCheckedST (resolveFn families bySource) prepared) (pure (Right prepared)) | Left e => pure (Left e)
  rows <- valuesNatMap families
  end <- readSTRef supply
  let fams = map (\row => {sites $= reverse} row.family) rows
      totalCalls = foldl (\n, row => n + row.calls) 0 rows
      issued = { fns := originals, nextFn := end } m
  ifST (totalCalls == 0) (pure (Right (issued, fams, [], 0))) $ do
    (dispatched, workers) <- partitionDispatches issued fams bySource
    pure (Right (dispatched, fams, workers, totalCalls))
