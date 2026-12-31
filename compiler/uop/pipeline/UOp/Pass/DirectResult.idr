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
import UOp.Pass.FrameCycles
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.Tail.Loop
import UOp.Pass.ExpandReuse
import UOp.TargetProofs
import UOp.Types

%default total

eachOkST : (a -> ST s (Either e ())) -> List a -> ST s (Either e ())
eachOkST _ [] = pure (Right ())
eachOkST f (x :: xs) = case !(f x) of
  Left err => pure (Left err)
  Right () => eachOkST f xs

record WorkerObs (0 ds : Declarations) where
  constructor MkWorkerObs
  beforeWorker : Maybe FnGraph
  beforeCaller : Maybe FnGraph
  afterCaller  : Maybe (CheckedBody PhPostArrays ds)

||| Verify every direct-result transfer against a linked `after` module in a
||| single fused pass per side, relying on established uniqueness from linked inputs.
export
checkDirectTransfers : {0 imports : RustRegistry} ->
                       (before : UIRModule) -> (0 beforeOk : LinkedProof PhPostArrays imports before) ->
                       (after : UIRModule) -> (afterOk : LinkedProof PhPostArrays imports after) ->
                       List DirectTransferStep -> Either DirectError ()
checkDirectTransfers _ _ _ _ [] = Right ()
checkDirectTransfers before _ after afterOk steps = runST (\s => do
  workers <- newSTTable {s} {a = (DirectTransferStep, STRef s (WorkerObs (linkedDeclarations afterOk)))} after.nextFn
  Right () <- eachOkST (addWorker workers) steps | Left err => pure (Left err)
  Right () <- eachOkST (checkRoot workers) (forget before.roots) | Left err => pure (Left err)
  Right () <- (if after.roots == before.roots
                 then pure (Right ())
                 else eachOkST (checkRoot workers) (forget after.roots))
    | Left err => pure (Left err)
  Right () <- eachOkST (scanBefore workers) before.fns | Left err => pure (Left err)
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

    scanBefore : WorkerTbl s -> FnGraph -> ST s (Either DirectError ())
    scanBefore workers fg = do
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
  transfers   : List VerifiedTransfer
  delta       : DeltaRow before.fns (demandProgram selected).fns
  0 sameRoots : (demandProgram selected).roots = before.roots

routes : (calls : PromotedCalls imports) ->
         Either DirectError (Maybe (RoutePlan (demandProgram (originalCalls calls))))
routes calls = routeDirect (originalCalls calls) MkRoutePlan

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
                     (demandProgram (originalCalls calls))
                     (promotedCallsOk calls)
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
isDirectTransfer returns fn = isJust (SM.lookup fn (footprint returns))

certifyRoute : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
               {0 src : PassInput hw imports} -> (calls : PromotedCalls imports) ->
               (plan : RoutePlan (demandProgram (originalCalls calls))) ->
               (0 exact : routes calls = Right (Just plan)) ->
               (ok : LinkedProof PhPostArrays imports (demandProgram plan.selected)) ->
               Either DirectError (d : Demands ** DirectReturns src calls d)
certifyRoute calls plan exact ok
  with (checkDirectTransfers
          (demandProgram (originalCalls calls))
          (promotedCallsOk calls)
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
auditReturns returns m _ =
  if null promised then Right () else runST (\s => do
    seen <- newSTTable {s} {a = FnGraph} m.nextFn
    reached <- newSTTable {s} {a = ()} m.nextFn
    forEachST m.fns (\g => whenST (isJust (SM.lookup g.fnId promised)) (insertST seen g.fnId g))
    Right () <- eachOkST (scanFn reached) m.fns | Left err => pure (Left err)
    eachOkST (check seen reached) (SM.toList promised))
  where
    promised : Footprint
    promised = footprint returns

    visit : STMap FnId s () -> FnGraph -> FnId -> Bool -> ST s (Either DirectError ())
    visit reached f callee tail = case SM.lookup callee promised of
      Nothing => pure (Right ())
      Just (name, _) =>
        if tail
          then do whenST (f.fnId /= callee) (insertST reached callee ()); pure (Right ())
          else pure (Left (LostTail f.fnName name))

    scanFn : STMap FnId s () -> FnGraph -> ST s (Either DirectError ())
    scanFn reached f = do
      leavesRef <- newSTRef (the (LeafCache s) Uncached)
      let isLeafRgn : RegionId -> ST s Bool
          isLeafRgn r = do
            cached <- readSTRef leavesRef
            case cached of
              AllLeaves => pure True
              OnlyLeaves bs => testBitST bs r
              Uncached => ifST (not (anyList (isValueSubRgnKind . (.kind)) f.regions))
                (writeSTRef leavesRef AllLeaves >> pure True)
                (do regions <- loadRgnTblST f.regions
                    bs <- computeFnRetRgnsST regions f.regions (regionCapacity f)
                    writeSTRef leavesRef (OnlyLeaves bs)
                    testBitST bs r)
      eachOkST (\nd => case nd.instr of
        InstCall callee _ => visit reached f callee False
        InstTailCall callee _ =>
          ifST (isJust (SM.lookup callee promised))
            (isLeafRgn nd.home >>= visit reached f callee)
            (pure (Right ()))
        _ => pure (Right ())) f.nodes

    check : STMap FnId s FnGraph -> STMap FnId s () -> (FnId, String, Nat) -> ST s (Either DirectError ())
    check seen reached (fn, name, sid) = do
      Just g <- lookupST seen fn | Nothing => pure (Left (LostWorker name))
      hit <- containsST reached fn
      if not hit then pure (Left (LostIncoming name))
        else pure (when (g.retTy == TSum sid || any (allocatesResultCell sid) g.nodes) (Left (RebuiltSum name sid)))
