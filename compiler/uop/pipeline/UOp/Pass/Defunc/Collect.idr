-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Close applications against admitted signatures, collect environments with
||| linear-capture protection, and give every application the lambdas that reach it.
module UOp.Pass.Defunc.Collect

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import public UOp.Pass.Defunc.Graph
import UOp.Pass.Graph
import UOp.Pass.Layout
import UOp.Pass.Borrow
import UOp.Pass.Carrier
import UOp.Pass.Rewrite.Rules
import UOp.Pass.STTables
import UOp.Types

%hide Prelude.(>>)
%default total

needsCollection : FnGraph -> Bool
needsCollection fg = anyList (\r => r.kind == RgnLambda || (r.kind == RgnMemo && not (null r.args))) fg.regions

-- The same projection supplies the captured operands and the lifted parameters.
project : STMap RegionId s RegionNode -> Maybe (UOpId -> ST s Bool) ->
          UOpNode -> RegionId -> Nat -> ST s (Either VerifyError (UOpNode, List BlockArg))
project regions live n r arity = do
  Just body <- lookupST regions r | Nothing => pure (Left (ErrMissingRegion r))
  let (params, caps) = splitAt arity body.args
  if length params /= arity || length caps /= length n.src
    then pure (Left (ErrTypeMismatch n.nodeId (TCRRegionArgMismatch r)))
    else case live of
      Nothing => pure (Right (n, caps))
      Just demand => do
        kept <- filterListST (demand . argId . snd) (zip n.src caps)
        if length kept == length caps then pure (Right (n, caps))
          else let (xs, ps) = unzip kept
               in insertST regions r ({args := params ++ ps} body) >> pure (Right (pruneCaptureNode xs n, ps))

record FamilyRow where
  constructor Row
  family : ResolvedFamily
  nextTag : Nat

liftedNameFor : Nat -> UOpId -> String
liftedNameFor i u = "__idris_lam_" ++ show i ++ "_" ++ show u

collectFn : STRef s (Bound Functions) -> STNatMap s FamilyRow -> STMap FnId s (List LambdaSite) ->
            Nat -> FnGraph -> Maybe (UOpId -> ST s Bool) -> ST s (Either VerifyError FnGraph)
collectFn supply families bySource i fg live =
  if not (needsCollection fg) then pure (Right fg) else map (mapFst (ErrInFunction fg.fnName)) $ do
    regions <- loadRgnTblST fg.regions
    Right nodes <- mapCheckedST (collect regions (length fg.regions) live) fg.nodes | Left err => pure (Left err)
    case live of
      Nothing => pure (Right (withGraphNodes nodes fg))
      Just _ => map (map (\rows => withGraphBody nodes rows fg))
                    (mapCheckedST (orMissing ErrMissingRegion (lookupST regions) . (.rgnId)) fg.regions)
  where
    collect : STMap RegionId s RegionNode -> Nat -> Maybe (UOpId -> ST s Bool) ->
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

-- The family of the closure a value is, or yields once it is forced.
heldClosure : Ty -> Maybe Nat
heldClosure (TClosure c) = Just c
heldClosure (TMemo a) = heldClosure a
heldClosure _ = Nothing

-- Partitioning knows which workers still see the entire sum. A suspension
-- can never issue that evidence because two tags belong to the force path.
public export
data DispatchKind : CloseStage -> Type where
  WholeClosure : DispatchKind Functions
  NarrowClosure : DispatchKind Functions
  ResumeDelay : DispatchKind Suspensions

data Application = WithEnvironment FnId | Direct FnId (List UOpId)

applyTo : UOpNode -> Application -> UOpNode
applyTo n (WithEnvironment fn) = rewriteApplyToCall fn n.src n
applyTo n (Direct fn fields) = rewriteApplyToCall fn (drop 1 n.src ++ fields) n

record Place where
  constructor At
  closId, number : Nat

-- The places a body takes its closures from and leaves its result in. The
-- other values keep a hole, so actuals line up with formals in one pass.
record Landing where
  constructor MkLanding
  formals : List (Maybe Place)
  result  : Maybe Place

record Applied where
  constructor MkApplied
  caller  : FnGraph
  node    : UOpNode
  fn      : Place
  landing : Landing

-- Places that reach each other hold the same lambdas, so they are one class.
record Class where
  constructor MkClass
  next    : List Nat
  applied : List Applied
  lambdas : SM.SortedMap Nat ()

-- Monovariant 0-CFA: the lambdas that reach an application decide its worker.
-- A lambda arriving there takes the actuals and answers the result, so a
-- function that takes or returns functions needs no rule of its own. Place `c`
-- of family `c` is where an instruction without a rule here puts the closures
-- it takes, and where it finds the ones it gives.
arrivals : UIRModule -> List ResolvedFamily -> Slots (ResolvedFamily, Slots LambdaSite) -> STMap FnId s (List LambdaSite) ->
           ST s (List (Applied, SM.SortedMap Nat ()))
arrivals m families famArr bySource = do
  next <- newSTVec {a = List Nat} 128
  seeds <- newSTVec {a = (Nat, Nat)} 64
  landings <- newSTTable {a = Landing} m.nextFn
  fields <- newSTRef (the (SM.SortedMap (Nat, Nat, Nat) Nat) SM.empty)
  apps <- newSTVec {a = Applied} 32
  let fresh : ST s Nat
      fresh = pushSTVec next []
      placeOf : Ty -> ST s (Maybe Place)
      placeOf ty = maybe (pure Nothing) (\c => map (Just . At c) fresh) (heldClosure ty)
      common : Nat -> Place
      common c = At c c
      arrive : Place -> Nat -> ST s ()
      arrive v k = ignore (pushSTVec seeds (v.number, k))
      link : Place -> Place -> ST s ()
      link u v = whenJustST !(readSTVec next u.number) (ignore . replaceSTVec next u.number . (v.number ::))
      links : Maybe Place -> Maybe Place -> ST s ()
      links u v = whenJustST u (\a => whenJustST v (link a))
      enter : Landing -> Landing -> ST s ()
      enter call body = do
        forEachST (zip call.formals body.formals) (uncurry links)
        links body.result call.result
      fieldOf : Nat -> (Nat, Nat, Nat) -> ST s Place
      fieldOf c k = case SM.lookup k !(readSTRef fields) of
        Just i => pure (At c i)
        Nothing => do
          i <- fresh
          modifySTRef fields (SM.insert k i)
          pure (At c i)
  forEachST families (const (ignore fresh))
  forEachST m.fns (\fg => whenJustST (fastRootRegion fg) (\root => do
    formals <- mapListST (placeOf . argTy) root.args
    result <- placeOf fg.retTy
    -- From outside an exported body receives any closure of the type.
    whenST (exposedRoot m.roots fg) (forEachST (mapMaybe id formals) (\v =>
      whenJustST (slotAt v.closId famArr) (\(fam, _) => forEachST fam.sites (arrive v . ctorId))))
    insertST landings fg.fnId (MkLanding formals result)))
  forEachST m.fns (\fg => unlessST (allClosed Functions fg) $ do
    held <- newSTTable {a = Place} (definitionCapacity fg)
    exits <- newSTTable {a = Place} (regionCapacity fg)
    regions <- loadRgnTblST fg.regions
    owners <- inheritST (\outer, r => pure (if isValueSubRgnKind r.kind then r.rgnId else fromMaybe r.rgnId outer))
                        regions fg.regions (regionCapacity fg)
    let at : UOpId -> ST s (Maybe Place)
        at = lookupST held
        hold : UOpId -> Maybe Place -> ST s ()
        hold u v = whenJustST v (insertST held u)
        bind : List UOpId -> List BlockArg -> ST s ()
        bind us as = forEachST (zip us as) (\(u, a) => links !(at u) !(at a.argId))
        -- An element body leaves its closure where every instruction can find it.
        exit : UOpNode -> Nat -> ST s Place
        exit nd c = do
          Just r <- lookupST owners nd.home | Nothing => pure (common c)
          map (fromMaybe (common c)) (lookupST exits r)
        call : UOpNode -> FnId -> (Nat -> ST s (Maybe Place)) -> ST s ()
        call nd fn result = whenJustST !(lookupST landings fn) (\body => do
          formals <- mapListST at nd.src
          enter (MkLanding formals !(maybe (pure Nothing) (result . closId) body.result)) body)
    whenJustST !(lookupST landings fg.fnId) (\body => do
      whenJustST body.result (insertST exits fg.root)
      whenJustST (fastRootRegion fg) (\root => forEachST (zip root.args body.formals) (\(a, v) => hold a.argId v)))
    forEachST fg.regions (\r => unlessST (r.rgnId == fg.root) (forEachST r.args (\a => do
      v <- placeOf a.argTy
      hold a.argId v
      unlessST (elem r.kind [RgnJoin, RgnLoop, RgnLambda, RgnMemo]) (whenJustST v (\p => link (common p.closId) p)))))
    forEachST fg.nodes (\nd => placeOf nd.ty >>= hold nd.nodeId)
    forEachST !(lookupNatMapOr bySource fg.fnId []) (\site => do
      whenJustST !(at site.lamNodeId) (`arrive` site.ctorId)
      whenJustST !(lookupST regions site.bodyRgn) (\body => do
        formals <- mapListST (at . argId) body.args
        result <- maybe (pure Nothing) (placeOf . resTy . sig . fst) (slotAt site.closId famArr)
        whenJustST result (insertST exits site.bodyRgn)
        insertST landings site.lifted (MkLanding formals result)))
    forEachST fg.nodes (\nd => case nd.instr of
      InstMemoDelay _ r => whenJustST !(at nd.nodeId) (insertST exits r)
      _ => pure ())
    forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
      (InstLambda cid r, us) => whenJustST (slotAt cid famArr) (\(fam, _) =>
        whenJustST !(lookupST regions r) (bind us . drop (length fam.sig.argParams) . args))
      (InstApply, u :: us) => whenJustST !(at u) (\v => do
        formals <- mapListST at us
        result <- at nd.nodeId
        ignore (pushSTVec apps (MkApplied fg nd v (MkLanding formals result))))
      (InstMemoDelay _ r, us) => whenJustST !(lookupST regions r) (bind us . args)
      (InstMemoForce _, [u]) => links !(at u) !(at nd.nodeId)
      (InstWhere, [_, t, f]) => links !(at t) !(at nd.nodeId) >> links !(at f) !(at nd.nodeId)
      (InstJump r, us) => whenJustST !(lookupST regions r) (bind us . args)
      (InstCon sid k _, us) => forEachST (indexFrom 0 us) (\(i, u) =>
        whenJustST !(at u) (\v => fieldOf v.closId (sid, k, i) >>= link v))
      (InstField sid k i, _) => whenJustST !(at nd.nodeId) (\v => fieldOf v.closId (sid, k, i) >>= (`link` v))
      (InstCall fn _, _) => call nd fn (const (at nd.nodeId))
      (InstTailCall fn _, _) => call nd fn (map Just . exit nd)
      (InstReturn, us) => forEachST us (\u => whenJustST !(at u) (\v => exit nd v.closId >>= link v))
      (_, us) => do
        forEachST us (\u => whenJustST !(at u) (\v => link v (common v.closId)))
        whenJustST !(at nd.nodeId) (\v => link (common v.closId) v)))
  nPlaces <- lenSTVec next
  static <- newSTIdTable nPlaces (the (List Nat) [])
  forRangeST 0 nPlaces (\u => whenJustST !(readSTVec next u) (writeIdTable static u))
  parts <- strongComponentsST static
  classOf <- newSTIdTable nPlaces (the Nat 0)
  forEachST (indexFrom 0 parts) (\(c, us) => forEachST us (\u => writeIdTable classOf u c))
  classes <- newSTIdTable (length parts) (MkClass [] [] SM.empty)
  pending <- newSTVec {a = (Nat, Nat)} 64
  let class : Nat -> ST s Nat
      class u = readIdTableOr classOf u 0
      come : Nat -> Nat -> ST s ()
      come c k = whenJustST !(readIdTable classes c) (\row => unlessST (isJust (SM.lookup k row.lambdas)) $ do
        writeIdTable classes c ({ lambdas $= SM.insert k () } row)
        ignore (pushSTVec pending (c, k)))
      join : Maybe Place -> Maybe Place -> ST s ()
      join (Just u) (Just v) = do
        a <- class u.number
        b <- class v.number
        unlessST (a == b) $ whenJustST !(readIdTable classes a) (\row => do
          writeIdTable classes a ({ next $= (b ::) } row)
          forEachST (SM.keys row.lambdas) (come b))
      join _ _ = pure ()
      land : LambdaSite -> Applied -> ST s ()
      land site app = whenJustST !(lookupST landings site.lifted) (\body => do
        forEachST (zip app.landing.formals body.formals) (uncurry join)
        join body.result app.landing.result)
  forRangeST 0 nPlaces (\u => do
    c <- class u
    vs <- readIdTableOr static u [] >>= mapListST class
    modifyIdTable classes c ({ next $= (filter (/= c) vs ++) }))
  applied <- toListSTVec apps
  forEachST applied (\a => do
    c <- class a.fn.number
    modifyIdTable classes c ({ applied $= (a ::) }))
  forEachST !(toListSTVec seeds) (\(u, k) => class u >>= (`come` k))
  whileFuelST (S (length parts * foldl (\n, f => max n (length f.sites)) 0 families)) $ do
    Just (c, k) <- popSTVec pending | Nothing => pure False
    whenJustST !(readIdTable classes c) (\row => do
      forEachST row.next (`come` k)
      forEachST row.applied (\a => whenJustST (slotAt a.fn.closId famArr >>= slotAt k . snd) (`land` a)))
    pure True
  mapListST (\a => map ((a,) . maybe SM.empty lambdas) (class a.fn.number >>= readIdTable classes)) applied

-- One lambda is called directly, some of a family through a worker of their
-- own, and a family that arrives whole through its shared dispatcher.
partitionDispatches : UIRModule -> List ResolvedFamily -> STMap FnId s (List LambdaSite) ->
                      ST s (UIRModule, List (DispatchKind Functions, ResolvedFamily))
partitionDispatches m families bySource = do
  let famArr = slotsOf (map (\f => (f, slotsOf f.sites)) families)
  supply <- newSTRef m.nextFn
  full <- newSTBitSet (max 1 (length families))
  let none = (Z, the (SM.SortedMap (List Nat) FnId) SM.empty)
  narrowed <- newSTIdTable (length families) none
  workers <- newSTVec 16
  edits <- newSTIdTable m.nextFn (the (List (UOpId, Application)) [])
  -- Reaching one lambda identifies the code, but only the creating
  -- expression supplies its captured values. Pass them directly when
  -- that expression is consumed here once and no linear credit moves.
  scopes <- newSTTable m.nextFn
  let arguments : Applied -> List LambdaSite -> ST s (Maybe Application)
      arguments _ [MkLambdaSite _ _ _ _ _ _ lifted _ []] = pure (Just (Direct lifted []))
      arguments a [site] = do
        u :: _ <- pure a.node.src | [] => pure Nothing
        True <- pure (site.source == a.caller.fnId && site.lamNodeId == u &&
                      allList ((/= LinearCap) . classifyCapture) site.capParams) | False => pure Nothing
        scope <- case !(lookupST scopes site.source) of
          Just view => pure view
          Nothing => do
            view <- indexScope a.caller
            insertST scopes site.source view
            pure view
        Just 1 <- readIdTable scope.uses u | _ => pure Nothing
        Just lam <- lookupST scope.nodes u | _ => pure Nothing
        pure (toMaybe (lam.home == a.node.home) (Direct site.lifted lam.src))
      arguments _ _ = pure Nothing
      dispatch : Applied -> ResolvedFamily -> Slots LambdaSite -> List Nat -> ST s Application
      dispatch a fam byCtor ks = do
        let sites = mapMaybe (`slotAt` byCtor) ks
        Nothing <- arguments a sites | Just direct => pure direct
        map WithEnvironment $
          ifST (length ks == slotCount byCtor) (setBitST full fam.closId >> pure fam.dispatcher) $ do
            (ordinal, known) <- readIdTableOr narrowed fam.closId none
            Nothing <- pure (SM.lookup ks known) | Just fn => pure fn
            fn <- allotST supply
            writeIdTable narrowed fam.closId (S ordinal, SM.insert ks fn known)
            ignore (pushSTVec workers (NarrowClosure, MkResolvedFamily fam.closId fam.sumId fn
              (narrowDispatchNameFor fam.closId ordinal) fam.sig sites))
            pure fn
  forEachST !(arrivals m families famArr bySource) (\(a, ks) => whenJustST (slotAt a.fn.closId famArr) (\(fam, byCtor) => do
    to <- dispatch a fam byCtor (SM.keys ks)
    modifyIdTable edits a.caller.fnId ((a.node.nodeId, to) ::)))
  rewritten <- mapListST (\fg => do
    es <- map (fromMaybe []) (readIdTable edits fg.fnId)
    ifST (null es) (pure fg) $ do
      tbl <- newSTTable (definitionCapacity fg)
      forEachST es (uncurry (insertST tbl))
      ns <- mapListST (\nd => map (maybe nd (applyTo nd)) (lookupST tbl nd.nodeId)) fg.nodes
      pure (withGraphNodes ns fg)) m.fns
  whole <- filterListST (testBitST full . (.closId)) families
  pure ({ fns := rewritten, nextFn := !(readSTRef supply) } m, map (WholeClosure,) whole ++ !(toListSTVec workers))

export
collectPlan : VerifiedModule PhPreDefunc imports ->
              ST s (Either VerifyError (UIRModule, List ResolvedFamily, List (DispatchKind Functions, ResolvedFamily), Nat))
collectPlan input = do
  Right (m, neededCapture) <- prepareDefuncCallsST input | Left err => pure (Left err)
  let declared = not (isNil m.closures)
  True <- pure (declared || anyList needsCollection m.fns) | False => pure (Right (m, [], [], 0))
  let start = foldl (\n, (sid, _) => max n (S sid)) 0 m.sums
  supply <- newSTRef m.nextFn
  families <- newSTNatMap (length m.closures)
  bySource <- newSTTable {a = List LambdaSite} m.nextFn
  forEachST (indexFrom 0 m.closures) (\(cid, sig) => do
    fn <- allotST supply
    insertST families cid (Row (MkResolvedFamily cid (start + cid) fn (dispatchNameFor cid) sig []) 0))
  let collect : Nat -> List FnGraph -> List FnGraph -> ST s (Either VerifyError (List FnGraph))
      collect _ rev [] = pure (Right (reverse rev))
      collect i rev (f :: fs) = do
        Right g <- collectFn supply families bySource i f (neededCapture f.fnId) | Left err => pure (Left err)
        collect (S i) (g :: rev) fs
  Right prepared <- collect 0 [] m.fns | Left e => pure (Left e)
  rows <- valuesNatMap families
  end <- readSTRef supply
  let fams = map (\row => {sites $= reverse} row.family) rows
      calls = foldl (\n, f => n + length (filter (\nd => nd.op == OpApply) f.nodes)) 0 prepared
      issued = { fns := prepared, nextFn := end } m
  ifST (calls == 0) (pure (Right (issued, fams, [], 0))) $ do
    (dispatched, workers) <- partitionDispatches issued fams bySource
    pure (Right (dispatched, fams, workers, calls))
