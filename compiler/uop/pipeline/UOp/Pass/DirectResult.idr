-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Transfer a result to its sole consumer, retaining the producer's ownership obligations.
module UOp.Pass.DirectResult

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Body
import UOp.Pass.Carrier
import public UOp.Pass.DirectResult.Transfer
import UOp.Pass.Fold.Plan
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.Tail
import UOp.Pass.Tail.Loop
import UOp.Pass.ExpandReuse
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

eachOkST : (a -> ST s (Either e ())) -> List a -> ST s (Either e ())
eachOkST _ [] = pure (Right ())
eachOkST f (x :: xs) = case !(f x) of
  Left err => pure (Left err)
  Right () => eachOkST f xs

||| Evidence of whether the pre-transfer module already has linked uniqueness.
public export
data BeforeSubject : (0 imports : RustRegistry) -> (0 before : UIRModule) -> Type where
  BeforeLinked    : {0 imports : RustRegistry} -> {0 before : UIRModule} ->
                    (0 ok : LinkedProof PhPostArrays imports before) -> BeforeSubject imports before
  BeforeUntrusted : {0 imports : RustRegistry} -> {0 before : UIRModule} ->
                    BeforeSubject imports before

beforeEvidence : {0 imports : RustRegistry} ->
                 (0 calls : PromotedCalls imports) ->
                 (fs : Maybe (FoldSynthesis (demandProgram (originalCalls calls)))) ->
                 BeforeSubject imports (maybe (demandProgram (originalCalls calls)) (.afterMod) fs)
beforeEvidence calls Nothing  = BeforeLinked (promotedCallsOk calls)
beforeEvidence _     (Just _) = BeforeUntrusted

record WorkerObs (0 ds : Declarations) where
  constructor MkWorkerObs
  beforeWorker : Maybe FnGraph
  beforeCaller : Maybe FnGraph
  afterCaller  : Maybe (CheckedBody PhPostArrays ds)

||| Verify every direct-result transfer against a linked `after` module in a
||| single fused pass per side, consuming established uniqueness from
||| `BeforeLinked` and `afterOk` without rebuilding duplicate function maps.
export
checkDirectTransfers : {0 imports : RustRegistry} ->
                       (before : UIRModule) -> (beforeSubj : BeforeSubject imports before) ->
                       (after : UIRModule) -> (afterOk : LinkedProof PhPostArrays imports after) ->
                       List DirectTransferStep -> Either DirectError ()
checkDirectTransfers before beforeSubj after afterOk [] = case beforeSubj of
  BeforeLinked _  => Right ()
  BeforeUntrusted => runST (\s => do
    seen <- newSTTable {s} before.nextFn
    eachOkST (\fg => do
      dup <- containsST seen fg.fnId
      if dup then pure (Left (LostWorker fg.fnName)) else do
        insertST seen fg.fnId ()
        pure (Right ())) before.fns)
checkDirectTransfers before beforeSubj after afterOk steps = runST (\s => do
  workers <- newSTTable {s} {a = (DirectTransferStep, STRef s (WorkerObs (linkedDeclarations afterOk)))} after.nextFn
  Right () <- eachOkST (addWorker workers) steps | Left err => pure (Left err)
  Right () <- eachOkST (checkRoot workers) (forget before.roots) | Left err => pure (Left err)
  Right () <- (if after.roots == before.roots
                 then pure (Right ())
                 else eachOkST (checkRoot workers) (forget after.roots))
    | Left err => pure (Left err)
  mSeen <- case beforeSubj of
    BeforeLinked _  => pure Nothing
    BeforeUntrusted => map Just (newSTTable {s} {a = ()} before.nextFn)
  Right () <- eachOkST (scanBefore mSeen workers) before.fns | Left err => pure (Left err)
  Right () <- eachOkST (scanAfter workers) (linkedBodies afterOk) | Left err => pure (Left err)
  eachOkST (checkStep workers) steps)
  where
    WorkerTbl : Type -> Type
    WorkerTbl s = STMap FnId s (DirectTransferStep, STRef s (WorkerObs (linkedDeclarations afterOk)))

    addWorker : WorkerTbl s -> DirectTransferStep -> ST s (Either DirectError ())
    addWorker workers st =
      if st.callerId == st.workerId
        then pure (Left (LostIncoming (st.callerName ++ " == " ++ st.workerName)))
        else if !(containsST workers st.workerId)
          then pure (Left (LostIncoming st.workerName))
          else do
            obsRef <- newSTRef (MkWorkerObs Nothing Nothing Nothing)
            insertST workers st.workerId (st, obsRef)
            pure (Right ())

    checkRoot : WorkerTbl s -> FnId -> ST s (Either DirectError ())
    checkRoot workers r = do
      hit <- containsST workers r
      pure (if hit then Left (LostWorker ("root#" ++ show r)) else Right ())

    scanBeforeNode : WorkerTbl s -> FnGraph -> UOpNode -> ST s (Either DirectError ())
    scanBeforeNode workers fg nd = case directCall nd of
      Nothing => pure (Right ())
      Just ct => case !(lookupST workers ct.callee) of
        Nothing => pure (Right ())
        Just (st, obsRef) =>
          if fg.fnId == st.workerId && ct.kind == TailCall
            then pure (Right ())
            else if fg.fnId == st.callerId && nd.nodeId == st.beforeSite && ct.kind == DirectCall
              then do
                cur <- readSTRef obsRef
                case cur.beforeCaller of
                  Nothing => do
                    writeSTRef obsRef ({ beforeCaller := Just fg } cur)
                    pure (Right ())
                  Just _  => pure (Left (LostIncoming fg.fnName))
              else pure (Left (LostIncoming fg.fnName))

    scanBefore : Maybe (STMap FnId s ()) -> WorkerTbl s -> FnGraph -> ST s (Either DirectError ())
    scanBefore mSeen workers fg = do
      Right () <- case mSeen of
        Nothing => pure (Right ())
        Just seen =>
          if !(containsST seen fg.fnId) then pure (Left (LostWorker fg.fnName))
          else do
            insertST seen fg.fnId ()
            pure (Right ())
        | Left err => pure (Left err)
      case !(lookupST workers fg.fnId) of
        Nothing => pure ()
        Just (_, selfRef) => do
          cur <- readSTRef selfRef
          if isNothing cur.beforeWorker then writeSTRef selfRef ({ beforeWorker := Just fg } cur) else pure ()
      eachOkST (scanBeforeNode workers fg) fg.nodes

    scanAfterNode : WorkerTbl s -> CheckedBody PhPostArrays (linkedDeclarations afterOk) -> FnGraph ->
                    Maybe (DirectTransferStep, STRef s (WorkerObs (linkedDeclarations afterOk))) ->
                    UOpNode -> ST s (Either DirectError ())
    scanAfterNode workers cb fg mSelf nd = do
      Right () <- case mSelf of
        Just (stSelf, _) =>
          if allocatesResultCell stSelf.sid nd
            then pure (Left (RebuiltSum fg.fnName stSelf.sid))
            else pure (Right ())
        Nothing => pure (Right ())
        | Left err => pure (Left err)
      case directCall nd of
        Nothing => pure (Right ())
        Just ct => case !(lookupST workers ct.callee) of
          Nothing => pure (Right ())
          Just (st, obsRef) =>
            if ct.kind /= TailCall
              then pure (Left (LostTail fg.fnName (show ct.callee)))
              else if fg.fnId == st.workerId
                then pure (Right ())
                else if fg.fnId == st.callerId && nd.nodeId == st.afterSite
                  then do
                    cur <- readSTRef obsRef
                    if isNothing cur.afterCaller then writeSTRef obsRef ({ afterCaller := Just cb } cur) else pure ()
                    pure (Right ())
                  else pure (Left (LostIncoming fg.fnName))

    scanAfter : WorkerTbl s -> CheckedBody PhPostArrays (linkedDeclarations afterOk) -> ST s (Either DirectError ())
    scanAfter workers cb = do
      let fg = checkedGraph cb
      mSelf <- lookupST workers fg.fnId
      eachOkST (scanAfterNode workers cb fg mSelf) fg.nodes

    checkStep : WorkerTbl s -> DirectTransferStep -> ST s (Either DirectError ())
    checkStep workers st = do
      Just (_, obsRef) <- lookupST workers st.workerId | Nothing => pure (Left (LostWorker st.workerName))
      MkWorkerObs mWb mCb mCa <- readSTRef obsRef
      Just wb <- pure mWb | Nothing => pure (Left (LostWorker st.workerName))
      Just waBody <- pure (linkedBody afterOk st.workerId) | Nothing => pure (Left (LostWorker st.workerName))
      let wa = checkedGraph waBody
      Just cb <- pure mCb | Nothing => pure (Left (LostIncoming st.callerName))
      Just caBody <- pure mCa | Nothing => pure (Left (LostTail st.callerName st.workerName))
      let ca = checkedGraph caBody
      pure $ do
        case (map (.args) (bodyRegion caBody ca.root), cb.rootArgs) of
          (Just xs, Just ys) => unless (map argSpec xs == map argSpec ys) (Left (LostResult ca.fnName cb.retTy ca.retTy))
          (Nothing, _) => Left (BrokenTransfer (ErrInFunction ca.fnName (ErrMissingRegion ca.root)))
          (_, Nothing) => Left (BrokenTransfer (ErrInFunction cb.fnName (ErrMissingRegion cb.root)))
        unless (ca.retTy == cb.retTy) (Left (LostResult st.callerName cb.retTy ca.retTy))
        unless (wb.retTy == TSum st.sid) (Left (LostResult st.workerName (TSum st.sid) wb.retTy))
        unless (wa.retTy == cb.retTy) (Left (LostResult st.workerName cb.retTy wa.retTy))
        when (wa.retTy == TSum st.sid) (Left (RebuiltSum st.workerName st.sid))

record RoutePlan (0 before : UIRModule) where
  constructor MkRoutePlan
  selected    : Demands
  obligations : Footprint
  foldSynth   : Maybe (FoldSynthesis before)
  transfers   : List VerifiedTransfer
  delta       : DeltaRow before.fns (demandProgram selected).fns
  0 sameRoots : (demandProgram selected).roots = before.roots

routes : (calls : PromotedCalls imports) ->
         Either DirectError (Maybe (RoutePlan (demandProgram (originalCalls calls))))
routes calls = do
  Just fs <- pure (synthesizeFolds calls)
    | Nothing => routeDirect (originalCalls calls)
                   (\ds, laws, steps, delta, same => MkRoutePlan ds laws Nothing steps delta same)
  afterFold fs (observeCalls fs.afterMod)
    (replace {p = \xs => DeltaRow (demandProgram (originalCalls calls)).fns xs}
             (sym (cong (.fns) (callsGraph fs.afterMod))) fs.delta)
    (trans (cong (.roots) (callsGraph fs.afterMod)) fs.sameRoots)
  where
    afterFold : {0 m : UIRModule} -> FoldSynthesis m -> (ds : Demands) ->
                DeltaRow m.fns (demandProgram ds).fns ->
                (0 same : (demandProgram ds).roots = m.roots) -> Either DirectError (Maybe (RoutePlan m))
    afterFold fs ds foldDelta same = do
      let laws : Footprint -> Footprint
          laws initial = foldl (\acc, (f, ty, form) => SM.insert f.fnId (f.fnName, ObserveAs ty form) acc) initial fs.observed
      Just routed <- routeDirect ds (\out, obs, steps, d2, eq =>
                        MkRoutePlan out (laws obs) (Just fs) steps (composeDelta foldDelta d2) (trans eq same))
        | Nothing => pure (Just (MkRoutePlan ds (laws SM.empty) (Just fs) [] foldDelta same))
      pure (Just routed)

export
data DirectReturns : (0 src : PassInput hw imports) -> (0 calls : PromotedCalls imports) -> (0 selected : Demands) -> Type where
  Idle : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 src : PassInput hw imports} -> {0 calls : PromotedCalls imports} ->
         (0 idle : routes calls = Right Nothing) -> DirectReturns src calls (originalCalls calls)
  Routed : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> {0 calls : PromotedCalls imports} -> {0 src : PassInput hw imports} ->
    (0 plan : RoutePlan (demandProgram (originalCalls calls))) ->
    (laws : Footprint) -> (0 same : laws = plan.obligations) ->
    (0 exact : routes calls = Right (Just plan)) ->
    (ok : LinkedProof PhPostArrays imports (demandProgram plan.selected)) ->
    (0 certified : checkDirectTransfers
                     (maybe (demandProgram (originalCalls calls)) (.afterMod) plan.foldSynth)
                     (beforeEvidence calls plan.foldSynth)
                     (demandProgram plan.selected)
                     ok
                     (map {f=List} (\(MkVerifiedTransfer s) => s) plan.transfers) = Right ()) ->
    DirectReturns src calls plan.selected

export
directReturnsOk : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                    {0 src : PassInput hw imports} -> (calls : PromotedCalls imports) -> {0 selected : Demands} ->
                    DirectReturns src calls selected -> LinkedProof PhPostArrays imports (demandProgram selected)
directReturnsOk calls (Idle _) = promotedCallsOk calls
directReturnsOk _ (Routed _ _ _ _ ok _) = ok

export
0 directRoots : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                {0 src : PassInput hw imports} -> {0 calls : PromotedCalls imports} -> {0 selected : Demands} ->
                DirectReturns src calls selected ->
                (demandProgram selected).roots = (demandProgram (originalCalls calls)).roots
directRoots (Idle _) = Refl
directRoots (Routed plan _ _ _ _ _) = plan.sameRoots

footprint : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
            {0 src : PassInput hw imports} -> {0 calls : PromotedCalls imports} -> {0 selected : Demands} ->
            DirectReturns src calls selected -> Footprint
footprint (Idle _) = SM.empty
footprint (Routed _ laws _ _ _ _) = laws

export
isDirectTransfer : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
                   {0 src : PassInput hw imports} -> {0 calls : PromotedCalls imports} -> {0 selected : Demands} ->
                   DirectReturns src calls selected -> FnId -> Bool
isDirectTransfer returns fn = case SM.lookup fn (footprint returns) of
  Just (_, TransferFields _) => True
  _ => False

certifyRoute : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
               {0 src : PassInput hw imports} -> (calls : PromotedCalls imports) ->
               (plan : RoutePlan (demandProgram (originalCalls calls))) ->
               (0 exact : routes calls = Right (Just plan)) ->
               (ok : LinkedProof PhPostArrays imports (demandProgram plan.selected)) ->
               Either DirectError (d : Demands ** DirectReturns src calls d)
certifyRoute calls plan exact ok
  with (checkDirectTransfers
          (maybe (demandProgram (originalCalls calls)) (.afterMod) plan.foldSynth)
          (beforeEvidence calls plan.foldSynth)
          (demandProgram plan.selected)
          ok
          (map {f=List} (\(MkVerifiedTransfer s) => s) plan.transfers)) proof cert
  _ | Left err = Left err
  _ | Right () = Right (plan.selected ** Routed plan plan.obligations Refl exact ok cert)

export
routeResults : (imports : RustRegistry) -> (0 src : PassInput hw imports) -> (calls : PromotedCalls imports) ->
               Either DirectError (d : Demands ** DirectReturns src calls d)
routeResults imports src calls with (routes calls) proof exact
  _ | Left err = Left err
  _ | Right Nothing = Right (originalCalls calls ** Idle exact)
  _ | Right (Just plan) = do
    okRaw <- mapFst BrokenTransfer
               (checkDeclarationsExtension (UpgradeRefl PhPostArrays) imports
                  (demandProgram (originalCalls calls)) (promotedCallsOk calls)
                  (demandProgram plan.selected).roots (demandProgram plan.selected).nextFn
                  (demandProgram plan.selected).sums (demandProgram plan.selected).closures
                  (demandProgram plan.selected).fns plan.delta)
    certifyRoute calls plan exact
      (replace {p = \m => LinkedProof PhPostArrays imports m} (moduleEta (demandProgram plan.selected)) okRaw)

data LeafCache : (0 s : Type) -> Type where
  Uncached   : LeafCache s
  AllLeaves  : LeafCache s
  OnlyLeaves : STSet RegionId s -> LeafCache s

export
auditReturns : {0 table : LayoutTable} -> {0 sigs : Callees} ->
  {0 original : UIRModule} -> {0 credits : Counted table sigs original} ->
  {0 src : PassInput hw imports} -> {0 calls : PromotedCalls imports} -> {0 selected : Demands} ->
  DirectReturns src calls selected -> (m : UIRModule) -> FrameLoans table sigs original credits m -> Either DirectError ()
auditReturns returns m loans =
  if null promised then Right () else runST (\s => do
    callerWrappers <- newSTTable {s} {a = List (Activation table)} m.nextFn
    forEachST (mapMaybe sentinel (activations loans)) (\a => consNatMap callerWrappers a.caller a)
    seen <- newSTTable {s} {a = FnGraph} m.nextFn
    entries <- newSTTable {s} {a = FnId} m.nextFn
    reached <- newSTTable {s} {a = ()} m.nextFn
    forEachST m.fns (\g => do
      if isJust (SM.lookup g.fnId promised) then insertST seen g.fnId g else pure ()
      ws <- lookupNatMapOr callerWrappers g.fnId []
      forEachST ws (\a => case find (\n => n.nodeId == a.site) g.nodes of
        Just nd => case nd.instr of
          InstCall target => insertST entries target a.original
          _ => pure ()
        Nothing => pure ()))
    Right () <- eachOkST (scanFn entries reached) m.fns | Left err => pure (Left err)
    eachOkST (check seen reached) (SM.toList promised))
  where
    promised : Footprint
    promised = footprint returns

    -- Only the sentinel's actual call identifies the worker behind a scalar wrapper.
    sentinel : Activation table -> Maybe (Activation table)
    sentinel a = do
      Sentinel _ <- pure a.continuation | _ => Nothing
      (_, ObserveAs _ ScalarWorker) <- SM.lookup a.original promised | _ => Nothing
      pure a

    visit : STMap FnId s FnId -> STMap FnId s () -> FnGraph -> FnId -> Bool -> ST s (Either DirectError ())
    visit entries reached f callee tail =
      let owner = f.fnId in
      case SM.lookup callee promised of
        Nothing => case !(lookupST entries callee) of
          Just outer =>
            if tail && owner /= outer && owner /= callee
              then do
                insertST reached outer ()
                pure (Right ())
              else pure (Right ())
          Nothing => pure (Right ())
        Just (name, law) => case law of
          TransferFields _ =>
            if tail
              then do
                if owner /= callee then insertST reached callee () else pure ()
                pure (Right ())
              else pure (Left (LostTail f.fnName name))
          ObserveAs _ _ => do
            if owner /= callee then insertST reached callee () else pure ()
            pure (Right ())

    scanFn : STMap FnId s FnId -> STMap FnId s () -> FnGraph -> ST s (Either DirectError ())
    scanFn entries reached f = do
      leavesRef <- newSTRef (the (LeafCache s) Uncached)
      let isLeafRgn : RegionId -> ST s Bool
          isLeafRgn r = do
            cached <- readSTRef leavesRef
            case cached of
              AllLeaves => pure True
              OnlyLeaves bs => testBitST bs r
              Uncached => ifST (not (anyList (isValueSubRgnKind . (.kind)) f.regions))
                (do writeSTRef leavesRef AllLeaves
                    pure True)
                (do regions <- loadRgnTblST f.regions
                    bs <- computeFnRetRgnsST regions f.regions (regionCapacity f)
                    writeSTRef leavesRef (OnlyLeaves bs)
                    testBitST bs r)
      eachOkST (\nd => case nd.instr of
        InstCall callee => visit entries reached f callee False
        InstTailCall callee => do
          hit <- ifST (isJust (SM.lookup callee promised)) (pure True) (containsST entries callee)
          ifST hit
            (do isLeaf <- isLeafRgn nd.home
                visit entries reached f callee isLeaf)
            (pure (Right ()))
        _ => pure (Right ())) f.nodes

    isClosedOrStrengthReduced : FnGraph -> Bool
    isClosedOrStrengthReduced g =
      isClosedLoop g ||
      (not (any (\n => elem n.op [OpFrameOp, OpCall, OpTailCall, OpExtCall, OpCon, OpReuse, OpAlloc, OpHole, OpDup, OpDrop,
                                  OpLoad, OpStore, OpExchange, OpArrayUpdate, OpArrayBuild, OpMemoForce, OpMemoDelay, OpSync]) g.nodes) &&
       any (\n => n.op == OpAlu) g.nodes &&
       any (\r => r.kind == RgnJoin) g.regions)

    check : STMap FnId s FnGraph -> STMap FnId s () -> (FnId, String, ReturnLaw) -> ST s (Either DirectError ())
    check seen reached (fn, name, law) = do
      Just g <- lookupST seen fn | Nothing => pure (Left (LostWorker name))
      hit <- containsST reached fn
      if not hit then pure (Left (LostIncoming name)) else pure $ case law of
        ObserveAs ty form => do
          when (g.retTy /= ty) (Left (LostResult name ty g.retTy))
          case form of
            ScalarWorker => Right ()
            ClosedLoop => unless (isClosedOrStrengthReduced g) (Left (LostLoop name))
        TransferFields sid =>
          when (g.retTy == TSum sid || any (allocatesResultCell sid) g.nodes) (Left (RebuiltSum name sid))
