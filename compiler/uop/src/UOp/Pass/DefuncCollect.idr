-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Close applications against the admitted signatures and collect
||| environments in declaration and source order.
module UOp.Pass.DefuncCollect

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Contract
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.DefuncTypes
import public UOp.Pass.DefuncGraph
import UOp.Pass.Layout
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

-- A capture is used precisely when its isolated parameter is read.
-- Forwarding through another environment adds a backwards edge. Other
-- operands seed demand, including every eager computation in the parent.
-- Single ownership of each body gives at most one edge per parameter.
liveCaptures : FnGraph -> STTable s RegionNode -> ST s (Maybe (STWorklist s VisitOnce))
liveCaptures fg regions =
  if not (any (\n => not (null n.src) && isJust (target n)) fg.nodes)
    then pure Nothing
    else do
      let cap = definitionCapacity fg
      live <- newVisitWorklist cap
      edges <- newSTTable cap
      forEachST fg.nodes (\n => case target n of
        Nothing => pushAllWorklist live n.src
        Just r => do
          Just br <- lookupST regions r | _ => pure ()
          let caps = drop (minus (length br.args) (length n.src)) br.args
          forEachST (zip caps n.src) (\(a, u) => insertST edges a.argId u))
      drainVisitOnce live (\u => do
        Just source <- lookupST edges u | _ => pure ()
        _ <- pushWorklist live source
        pure ())
      pure (Just live)

-- Project the same slots from the instruction and the body. Do not
-- move the computations producing the captured operands, even if a
-- slot dies. The checked declaration fixes the formal prefix.
project : STTable s RegionNode -> Maybe (STWorklist s VisitOnce) ->
          UOpNode -> RegionId -> Nat -> ST s (Maybe (UOpNode, List BlockArg))
project regions live n r arity = do
  Just body <- lookupST regions r | _ => pure Nothing
  let (params, caps) = splitAtN arity body.args
  if length params /= arity || length caps /= length n.src then pure Nothing
    else case live of
      Nothing => pure (Just (n, caps))
      Just demand => do
        kept <- filterListST (\(_, a) => isVisited demand a.argId) (zip n.src caps)
        if length kept == length caps then pure (Just (n, caps))
          else do
            let (xs, ps) = unzip kept
            insertST regions r ({args := params ++ ps} body)
            pure (Just (pruneCaptureNode xs n, ps))

record FamilyRow where
  constructor Row
  family : ResolvedFamily
  nextTag : Nat
  calls : Nat

-- A selector removes only projections of a concrete value. Every
-- argument following its receiver must reach the application unchanged,
-- with the original ownership mode and in its original position.
record Projection where
  constructor Select
  sid, cid, slot : Nat

record Application where
  constructor ForceAt
  family : Nat
  path : List Projection

selector : Slots ClosSig -> FnGraph -> Maybe (String, Application)
selector signatures g = do
  [root] <- pure g.regions | _ => Nothing
  receiver :: params <- pure root.args | [] => Nothing
  _ <- guard (receiver.argMode == Owned && null root.decls)
  applied :: fields <- pure (reverse root.stmts) | [] => Nothing
  done <- lookupNode root.term g.nodes
  _ <- guard (done.instr == InstReturn && done.src == [applied])
  call <- lookupNode applied g.nodes
  _ <- guard (call.instr == InstApply)
  fn :: args <- pure call.src | [] => Nothing
  _ <- guard (args == map argId params)
  (ty, path) <- follow receiver.argId receiver.argTy fn fields []
  TClosure family <- pure ty | _ => Nothing
  sig <- slotAt family signatures
  _ <- guard (sig.argParams == map argSpec params && sig.resTy == g.retTy)
  pure (g.fnName, ForceAt family path)
  where
    follow : UOpId -> Ty -> UOpId -> List UOpId -> List Projection -> Maybe (Ty, List Projection)
    follow origin ty u [] path = do
      _ <- guard (u == origin)
      pure (ty, path)
    follow origin ty u (v :: rest) path = do
      _ <- guard (u == v)
      field <- lookupNode v g.nodes
      (InstField sid cid i, [parent]) <- pure (field.instr, field.src) | _ => Nothing
      follow origin (if null path then field.ty else ty) parent rest (Select sid cid i :: path)

-- Use the surviving fields of the lifted body, in dispatcher order.
-- Sharing a token or a promised exclusive formal would first require
-- retiring the closure and every other path to it.
repeatable : List (Ty, OwnershipMode) -> List UOpId -> Bool
repeatable [] [] = True
repeatable ((t,m) :: ps) (_ :: xs) =
  m /= Unique && not (isStrictlyLinearTy t) && repeatable ps xs
repeatable _ _ = False

data Environment : Type where
  Ready : (site : LambdaSite) -> (xs : List UOpId) ->
          (0 share : repeatable site.capParams xs = True) -> Environment

environment : (site : LambdaSite) -> (xs : List UOpId) -> Maybe Environment
environment site xs with (repeatable site.capParams xs) proof ok
  _ | True = Just (Ready site xs ok)
  _ | False = Nothing

-- A returned closure exposes only captures supplied by the caller.
-- Keep the producing call at its original point. In particular, nothing
-- inside that call is cloned or moved ahead of argument formation.
record Returned where
  constructor Returning
  params : List UOpId
  value : UOpId
  cells : SM.SortedMap UOpId (Nat, Nat, Slots UOpId)
  lambdas : SM.SortedMap UOpId Environment

summaryOfRegion : RegionNode -> List UOpNode -> SM.SortedMap UOpId Environment -> Maybe Returned
summaryOfRegion root nodes ready = do
  _ <- guard (not (null ready))
  end <- lookupNode root.term nodes
  _ <- guard (end.instr == InstReturn &&
         all (\a => a.argMode == Owned && not (isStrictlyLinearTy a.argTy)) root.args)
  [v] <- pure end.src | _ => Nothing
  let collect : SM.SortedMap UOpId (Nat, Nat, Slots UOpId) -> UOpNode ->
                SM.SortedMap UOpId (Nat, Nat, Slots UOpId)
      collect = \m, n => case n.instr of
        InstCon s c FreshCell => if n.home == root.rgnId
          then SM.insert n.nodeId (s, c, slotsOf n.src) m else m
        _ => m
      cells = foldl collect SM.empty nodes
  _ <- guard (isJust (SM.lookup v ready) || isJust (SM.lookup v cells))
  pure (Returning root.params v cells ready)

summary : FnGraph -> SM.SortedMap UOpId Environment -> Maybe Returned
summary g ready = fastRootRegion g >>= (\root => summaryOfRegion root g.nodes ready)

returned : Returned -> List UOpId -> List Projection -> Maybe Environment
returned row args path = do
  v <- foldlM select row.value path
  Ready site captures _ <- SM.lookup v row.lambdas
  let inputs = SM.fromList (zip row.params args)
  xs <- traverse (\u => SM.lookup u inputs) captures
  environment site xs
  where
    select : UOpId -> Projection -> Maybe UOpId
    select u p = do
      (s, c, xs) <- SM.lookup u row.cells
      _ <- guard (p.sid == s && p.cid == c)
      slotAt p.slot xs

-- Resolve projections before a dispatcher conflates all values of one
-- signature. No path may cross an unknown call, a read or a join.
formed : SM.SortedMap String Returned -> SM.SortedMap UOpId Environment -> STTable s Definition ->
         Nat -> UOpId -> List Projection -> ST s (Maybe Environment)
formed makers ready defs 0 _ _ = pure Nothing
formed makers ready defs (S fuel) u path = do
  Just (Result n) <- lookupST defs u | _ => pure Nothing
  case (n.instr, n.src, path) of
    (InstLambda {}, _, []) => pure (SM.lookup u ready)
    (InstCall name, xs, _) => pure (SM.lookup name makers >>= \row => returned row xs path)
    (InstField s c i, [v], _) => formed makers ready defs fuel v (Select s c i :: path)
    (InstCon s c FreshCell, xs, Select sid cid slot :: rest) => do
      let True = s == sid && c == cid | False => pure Nothing
      let (_, Just v) = selectInput slot xs | (_, Nothing) => pure Nothing
      formed makers ready defs fuel v rest
    _ => pure Nothing

liftedNameFor : Nat -> UOpId -> String
liftedNameFor i u = "__idris_lam_" ++ show i ++ "_" ++ show u

collectFn : STTable s FamilyRow -> STTable s (SM.SortedMap UOpId Environment) ->
            STRef s (SM.SortedMap String Returned) ->
            (Nat, FnGraph) -> ST s (Either DefuncError FnGraph)
collectFn families environments makers (i, fg) =
  if not (any (isJust . target) fg.nodes)
    then pure (Right fg)
    else do
      regions <- loadRgnTblST fg.regions
      live <- liveCaptures fg regions
      entries <- newSTRef SM.empty
      lifted <- newSTRef (the (List (String, RegionId)) [])
      Right nodes <- mapCheckedST (collect regions (length fg.regions) live entries lifted) fg.nodes
        | Left err => pure (Left err)
      ready <- readSTRef entries
      unlessST (null ready) (insertST environments i ready)
      whenJustST (summary fg ready) (\row => modifySTRef makers (SM.insert fg.fnName row))
      -- Also summarize lifted lambda bodies so multi-argument curried calls
      -- `apply (apply (f, x), y)` resolve directly without intermediate closures.
      forEachST !(readSTRef lifted) (\(lName, bodyR) =>
        whenJustST !(lookupST regions bodyR) (\rn =>
          whenJustST (summaryOfRegion rn nodes ready) (\row =>
            modifySTRef makers (SM.insert lName row))))
      case live of
        Nothing => pure (Right (withGraphNodes nodes fg))
        Just _ => do
          Just rs <- mapStrictST (lookupST regions . (.rgnId)) fg.regions
            | _ => pure (Left (InvalidBody fg.fnName "missing captured region"))
          pure (Right (withGraphBody nodes rs fg))
  where
    collect : STTable s RegionNode -> Nat -> Maybe (STWorklist s VisitOnce) ->
              STRef s (SM.SortedMap UOpId Environment) ->
              STRef s (List (String, RegionId)) ->
              UOpNode -> ST s (Either DefuncError UOpNode)
    collect regions limit live entries lifted nd =
      let bad : String -> ST s (Either DefuncError UOpNode)
          bad msg = pure (Left (InvalidBody fg.fnName ("v" ++ show nd.nodeId ++ " " ++ msg))) in
      case nd.instr of
        InstLambda cid r => do
          Just row <- lookupST families cid | _ => pure (Left (InvalidFamily cid "undeclared lambda"))
          Just (out, ps) <- project regions live nd r (length row.family.sig.argParams)
            | _ => bad "lost lambda capture slots"
          Just depth <- regionDepthST limit regions fg.root r
            | _ => bad "lambda body has no path to the root"
          let name = liftedNameFor i nd.nodeId
              site = MkLambdaSite i cid depth row.nextTag nd.nodeId r name (map argSpec ps)
          whenJustST (environment site out.src) (\env => modifySTRef entries (SM.insert nd.nodeId env))
          modifySTRef lifted ((name, r) ::)
          insertST families cid ({ nextTag $= S, family->sites $= (site ::) } row)
          pure (Right out)
        InstMemoDelay _ r => do
          Just (out, _) <- project regions live nd r 0 | _ => bad "lost delay capture slots"
          pure (Right out)
        _ => pure (Right nd)

-- Visit regions parent-before-child and statements in execution order so a
-- resolved `apply -> call` updates `defs` before downstream curried `apply`s.
resolveFn : SM.SortedMap String Application -> SM.SortedMap String Returned ->
            STTable s FamilyRow -> STTable s (SM.SortedMap UOpId Environment) ->
            (Nat, FnGraph) -> ST s (Either DefuncError FnGraph)
resolveFn consumers makers families environments (i, fg) =
  if not (any relevant fg.nodes) then pure (Right fg) else do
    ready <- lookupST environments i
    defs <- definitionTableST fg
    let rCap = regionCapacity fg
    rgnTbl <- loadRgnTblST fg.regions
    kids <- newSTTable rCap
    forEachST (reverse fg.regions) (\rn =>
      whenJustST rn.parent (\p => modifyST kids p (\cur => Just (rn.rgnId :: fromMaybe [] cur))))
    wl <- newVisitWorklist rCap
    _ <- pushWorklist wl fg.root
    updated <- newSTTable (definitionCapacity fg)
    errRef <- newSTRef (the (Maybe DefuncError) Nothing)
    let envMap = fromMaybe SM.empty ready
        depth = length fg.nodes
        visitUid : UOpId -> ST s ()
        visitUid u = do
          Nothing <- readSTRef errRef | Just _ => pure ()
          Just (Result nd) <- lookupST defs u | _ => pure ()
          whenST (relevant nd) $ case !(call envMap defs depth nd) of
            Left err => writeSTRef errRef (Just err)
            Right nd' => do
              insertST defs u (Result nd')
              insertST updated u nd'
        visitRgn : RegionId -> ST s ()
        visitRgn rid = do
          Just rn <- lookupST rgnTbl rid | Nothing => pure ()
          forEachST rn.stmts visitUid
          visitUid rn.term
          cs <- lookupST kids rid
          pushAllWorklist wl (fromMaybe [] cs)
    drainVisitOnce wl visitRgn
    -- Cover any remaining regions not connected to root by parent links.
    forEachST fg.regions (\rn => do
      seen <- isVisited wl rn.rgnId
      unlessST seen $ do
        forEachST rn.stmts visitUid
        visitUid rn.term)
    Nothing <- readSTRef errRef | Just err => pure (Left err)
    nodes <- mapListST (\nd => lookupOrST updated nd.nodeId nd) fg.nodes
    pure (Right (withGraphNodes nodes fg))
  where
    relevant : UOpNode -> Bool
    relevant n = n.op == OpApply || isJust (directCall n >>= \ct => SM.lookup ct.callee consumers)

    enter : SM.SortedMap UOpId Environment -> STTable s Definition -> Nat -> UOpNode ->
            UOpId -> List UOpId -> Application -> ST s (Maybe UOpNode)
    enter ready defs depth nd u args app = do
      Just (Ready site captures _) <- formed makers ready defs depth u app.path | Nothing => pure Nothing
      let True = site.closId == app.family | False => pure Nothing
      let name = site.liftedName
          inputs = args ++ captures
      pure (Just (case nd.instr of
        InstApply => (mkStmtNode nd.nodeId nd.ty nd.home inputs (InstCall name) {result = Refl}).node
        _ => retargetCall nd name inputs))

    call : SM.SortedMap UOpId Environment -> STTable s Definition -> Nat -> UOpNode ->
           ST s (Either DefuncError UOpNode)
    call ready defs depth nd =
      let bad : String -> ST s (Either DefuncError UOpNode)
          bad msg = pure (Left (InvalidBody fg.fnName ("v" ++ show nd.nodeId ++ " " ++ msg))) in
      case nd.instr of
        InstApply => do
          let u :: args = nd.src | [] => bad "has no closure operand"
          Just value <- lookupST defs u | _ => bad ("lost operand v" ++ show u)
          let TClosure cid = defTy value | _ => bad "lost closure type"
          Just row <- lookupST families cid | _ => pure (Left (InvalidFamily cid "undeclared application"))
          Nothing <- enter ready defs depth nd u args (ForceAt cid []) | Just hit => pure (Right hit)
          insertST families cid ({ calls $= S } row)
          pure (Right nd)
        _ => case (directCall nd, nd.src) of
          (Just ct, u :: args) => case SM.lookup ct.callee consumers of
            Just entry => map (Right . fromMaybe nd) (enter ready defs depth nd u args entry)
            Nothing => pure (Right nd)
          _ => pure (Right nd)

-- Flow-based closure-family partitioning (Parametric Directed 0-CFA)
-- Tracks closure values through TClosure and TMemo wrappers, intra/interprocedural
-- edges, sum fields, and context-sensitive return-parameter forwarding (e.g. `when`).
-- Any closure in a non-TMemo compound type, exposed root parameter, placement
-- candidate (`Ordered`), or unhandled op falls back conservatively to its full family.

trackedClos : Ty -> Maybe Nat
trackedClos (TClosure c) = Just c
trackedClos (TMemo a)    = trackedClos a
trackedClos _            = Nothing

mutual
  compoundClosures : Bool -> Ty -> List Nat
  compoundClosures True  (TClosure c)  = [c]
  compoundClosures False (TClosure _)  = []
  compoundClosures inC   (TMemo a)     = compoundClosures inC a
  compoundClosures _     (TProd ts)    = compoundClosuresList ts
  compoundClosures _     (TArray _ a)  = compoundClosures True a
  compoundClosures _     (TLArray _ a) = compoundClosures True a
  compoundClosures _     (TIORef a)    = compoundClosures True a
  compoundClosures _     (TIOArray a)  = compoundClosures True a
  compoundClosures _     (THolePtr a)  = compoundClosures True a
  compoundClosures _     (TVec _ a)    = compoundClosures True a
  compoundClosures _     _             = []

  compoundClosuresList : List Ty -> List Nat
  compoundClosuresList []        = []
  compoundClosuresList (t :: ts) = compoundClosures True t ++ compoundClosuresList ts

isPlacementFn : FnGraph -> Bool
isPlacementFn fg = isAtRoot fg.fnName || isBatchRoot fg.fnName

isExposedFn : String -> FnGraph -> Bool
isExposedFn entry fg =
  fg.fnName == entry || fg.fnName == "idris_main" || isLibraryRoot fg.fnName || isGpuKernelFn fg

data RetOwner = RetFn | RetLam Nat | RetMemo UOpId | RetOther

record FlowAlloc (0 s : Type) where
  constructor MkFlowAlloc
  adj        : STVec s (List Nat)
  sumFields  : STRef s (SM.SortedMap (Nat, Nat, Nat) Nat)
  opaqueCids : STBitSet s

allocFlowST : FlowAlloc s -> ST s Nat
allocFlowST fl = do
  fid <- lenSTVec fl.adj
  _ <- pushSTVec fl.adj []
  pure fid

addFlowEdgeST : STVec s (List Nat) -> Nat -> Nat -> ST s ()
addFlowEdgeST adj u v = do
  Just cur <- readSTVec adj u | Nothing => pure ()
  _ <- replaceSTVec adj u (v :: cur)
  pure ()

getSumFieldFlowST : FlowAlloc s -> (Nat, Nat, Nat) -> ST s Nat
getSumFieldFlowST fl key = do
  m <- readSTRef fl.sumFields
  case SM.lookup key m of
    Just fid => pure fid
    Nothing => do
      fid <- allocFlowST fl
      writeSTRef fl.sumFields (SM.insert key fid m)
      pure fid

markCompoundST : STBitSet s -> Ty -> ST s ()
markCompoundST bits ty = forEachST (compoundClosures False ty) (setBitST bits)

walkAtPosST : Nat -> List (Nat, a) -> List UOpId -> (a -> UOpId -> ST s ()) -> ST s ()
walkAtPosST _ [] _ _ = pure ()
walkAtPosST _ _ [] _ = pure ()
walkAtPosST i ps@((p, x) :: rest) (u :: us) act =
  if i == p
    then do act x u; walkAtPosST (S i) rest us act
    else walkAtPosST (S i) ps us act

walkPosListST : Nat -> List Nat -> List UOpId -> (UOpId -> ST s ()) -> ST s ()
walkPosListST _ [] _ _ = pure ()
walkPosListST _ _ [] _ = pure ()
walkPosListST i ps@(p :: rest) (u :: us) act =
  if i == p
    then do act u; walkPosListST (S i) rest us act
    else walkPosListST (S i) ps us act

wireHOArgsST : STVec s (List Nat) -> STBitSet s -> STBitSet s -> STRef s (List Nat) ->
               List (Nat, Nat) -> List (Nat, Nat, Nat) -> ST s ()
wireHOArgsST _ _ _ _ [] _ = pure ()
wireHOArgsST _ _ _ _ _ [] = pure ()
wireHOArgsST adj opaque dirtyBits dirtyRef ((p1, srcFlow) :: rs1) ((p2, c2, dstFlow) :: rs2) =
  if p1 == p2 then do
    addFlowEdgeST adj srcFlow dstFlow
    op <- testBitST opaque c2
    unlessST op $ do
      seen <- testBitST dirtyBits c2
      unlessST seen $ do
        setBitST dirtyBits c2
        modifySTRef dirtyRef (c2 ::)
    wireHOArgsST adj opaque dirtyBits dirtyRef rs1 rs2
  else if p1 < p2
    then wireHOArgsST adj opaque dirtyBits dirtyRef rs1 ((p2, c2, dstFlow) :: rs2)
    else wireHOArgsST adj opaque dirtyBits dirtyRef ((p1, srcFlow) :: rs1) rs2

record LamFlowInfo where
  constructor MkLamFlowInfo
  site       : LambdaSite
  hoFormals  : List (Nat, Nat, Nat) -- (paramPos, cid, glbFlowId)
  allArgsGlb : List (Nat, Nat)      -- (argPos, glbFlowId)
  argSeeds   : List (UOpId, Nat)    -- (argId, glbFlowId)
  retGlb     : Maybe (Nat, Nat)     -- (retCid, glbFlowId)

record ApplyRec where
  constructor MkApplyRec
  fnIdx     : Nat
  ownerVert : Nat
  nodeId    : UOpId
  closId    : Nat
  fnGlb     : Nat
  hoArgs    : List (Nat, Nat)           -- (argPos, glbFlowId)
  hoRes     : Maybe (Nat, Maybe Nat)    -- (glbFlowId, Maybe locFlowId)

record CandCall where
  constructor MkCandCall
  calleeIdx : Nat
  dstSlot   : Nat
  srcIds    : List UOpId

record CandSummary where
  constructor MkCandSummary
  defCap     : Nat
  paramPairs : List (Nat, UOpId)
  revBase    : List (Nat, Nat)
  retCalls   : List CandCall

findRetOwnerST : Nat -> STTable s RegionNode -> STTable s RetOwner -> RegionId -> ST s RetOwner
findRetOwnerST Z _ _ _ = pure RetFn
findRetOwnerST (S fuel) rgnTbl owners rid = do
  Just ow <- lookupST owners rid | Nothing => do
    Just rn <- lookupST rgnTbl rid | Nothing => pure RetFn
    case rn.parent of
      Nothing => pure RetFn
      Just p  => findRetOwnerST fuel rgnTbl owners p
  pure ow

buildRgnRetTblST : FnGraph -> STTable s RegionNode -> STTable s Nat -> ST s (STTable s RetOwner)
buildRgnRetTblST fg rgnTbl lamNodeToIdx = do
  let rCap = regionCapacity fg
  direct <- newSTTable rCap
  forEachST fg.regions (\rn => case rn.kind of
    RgnArrayBody  => insertST direct rn.rgnId RetOther
    RgnUpdateBody => insertST direct rn.rgnId RetOther
    RgnReduceBody => insertST direct rn.rgnId RetOther
    RgnRangeBody  => insertST direct rn.rgnId RetOther
    _ => pure ())
  forEachST fg.nodes (\nd => case nd.instr of
    InstLambda _ lr => whenJustST !(lookupST lamNodeToIdx nd.nodeId) (\lidx =>
      insertST direct lr (RetLam lidx))
    InstMemoDelay _ mr => insertST direct mr (RetMemo nd.nodeId)
    _ => pure ())
  resolved <- newSTTable rCap
  let lim = length fg.regions
  forEachST fg.regions (\rn => do
    ow <- findRetOwnerST lim rgnTbl direct rn.rgnId
    insertST resolved rn.rgnId ow)
  pure resolved

findOwnerVertST : Nat -> STTable s RegionNode -> STTable s Nat -> Nat -> RegionId -> ST s Nat
findOwnerVertST Z _ _ defV _ = pure defV
findOwnerVertST (S fuel) rgnTbl lamRgns defV rid = do
  Just v <- lookupST lamRgns rid | Nothing => do
    Just rn <- lookupST rgnTbl rid | Nothing => pure defV
    case rn.parent of
      Nothing => pure defV
      Just p  => findOwnerVertST fuel rgnTbl lamRgns defV p
  pure v

buildRgnOwnerVertST : Nat -> Nat -> FnGraph -> STTable s RegionNode -> STTable s Nat -> ST s (STTable s Nat)
buildRgnOwnerVertST nFns fi fg rgnTbl lamNodeToIdx = do
  let rCap = regionCapacity fg
  lamRgns <- newSTTable rCap
  forEachST fg.nodes (\nd => case nd.instr of
    InstLambda _ lr => whenJustST !(lookupST lamNodeToIdx nd.nodeId) (\lidx =>
      insertST lamRgns lr (nFns + lidx))
    _ => pure ())
  resolved <- newSTTable rCap
  let lim = length fg.regions
  forEachST fg.regions (\rn => do
    v <- findOwnerVertST lim rgnTbl lamRgns fi rn.rgnId
    insertST resolved rn.rgnId v)
  pure resolved

lookupOrAllocFlowST : FlowAlloc s -> STTable s Nat -> UOpId -> ST s Nat
lookupOrAllocFlowST fl tbl u = do
  Just fid <- lookupST tbl u | Nothing => do
    fid <- allocFlowST fl
    insertST tbl u fid
    pure fid
  pure fid

collectSitesByCtorST : STIdTable s (Maybe LambdaSite) -> List Nat -> ST s (List LambdaSite)
collectSitesByCtorST siteArr = go []
  where
    go : List LambdaSite -> List Nat -> ST s (List LambdaSite)
    go acc [] = pure (reverse acc)
    go acc (k :: ks) = do
      Just s <- readIdTableOr siteArr k Nothing | Nothing => go acc ks
      go (s :: acc) ks

record FlowCtx (0 s : Type) where
  constructor MkFlowCtx
  nFns           : Nat
  nClos          : Nat
  nSites         : Nat
  alloc          : FlowAlloc s
  famArr         : STIdTable s (Maybe ResolvedFamily)
  hoCidBits      : STBitSet s
  hoCidDeps      : STIdTable s (List Nat)
  allSitesVec    : STVec s LambdaSite
  fnIdxByName    : StrMap Nat
  lamByName      : StrMap Nat
  fnParamsTbl    : STIdTable s (List (Nat, Nat, UOpId, Nat))
  fnRetTbl       : STIdTable s (Maybe (Nat, Nat))
  lamInfoTbl     : STIdTable s (Maybe LamFlowInfo)
  lamArgSeedsTbl : STIdTable s (List (UOpId, Nat))
  lamNodeIdxTbl  : STIdTable s (List (UOpId, Nat))
  candFns        : List Nat
  isCandBits     : STBitSet s
  retParamsTbl   : STIdTable s (List Nat)
  appVec         : STVec s ApplyRec
  lamStartsTbl   : STIdTable s (Maybe (Nat, Maybe Nat))

initFlowCtxST : UIRModule -> List (Nat, FnGraph) -> List ResolvedFamily -> ST s (FlowCtx s)
initFlowCtxST m indexed families = do
  let nFns = length indexed
      nClos = length families
  adjVec <- newSTVec 256
  sfRef <- newSTRef (the (SM.SortedMap (Nat, Nat, Nat) Nat) SM.empty)
  opaqueCids <- newSTBitSet (max 1 nClos)
  let fl = MkFlowAlloc adjVec sfRef opaqueCids

  forEachST m.sums (\(_, ctors) => forEachST ctors (\fs => forEachST fs (markCompoundST opaqueCids)))
  famArr <- newSTIdTable nClos (the (Maybe ResolvedFamily) Nothing)
  hoCidBits <- newSTBitSet (max 1 nClos)
  hoCidDeps <- newSTIdTable nClos (the (List Nat) [])
  forEachST families (\fam => do
    writeIdTable famArr fam.closId (Just fam)
    forEachST fam.sig.argParams (\(t, _) => markCompoundST opaqueCids t)
    markCompoundST opaqueCids fam.sig.resTy
    let deps = mapMaybe (trackedClos . fst) fam.sig.argParams
            ++ maybe [] (\c => [c]) (trackedClos fam.sig.resTy)
    unlessST (null deps) $ do
      setBitST hoCidBits fam.closId
      writeIdTable hoCidDeps fam.closId deps)

  allSitesVec <- newSTVec 64
  sitesInFn <- newSTIdTable nFns (the (List (Nat, LambdaSite)) [])
  lamByNameRef <- newSTRef (the (StrMap Nat) smEmpty)
  forEachST families (\fam =>
    forEachST fam.sites (\site => do
      lidx <- pushSTVec allSitesVec site
      modifyIdTable sitesInFn site.fnIdx ((lidx, site) ::)
      modifySTRef lamByNameRef (smInsert site.liftedName lidx)))
  nSites <- lenSTVec allSitesVec
  lamByName <- readSTRef lamByNameRef

  fnIdxRef <- newSTRef (the (StrMap Nat) smEmpty)
  fnParamsTbl <- newSTIdTable nFns (the (List (Nat, Nat, UOpId, Nat)) [])
  fnRetTbl <- newSTIdTable nFns (the (Maybe (Nat, Nat)) Nothing)
  lamInfoTbl <- newSTIdTable nSites (the (Maybe LamFlowInfo) Nothing)
  lamArgSeedsTbl <- newSTIdTable nFns (the (List (UOpId, Nat)) [])
  lamNodeIdxTbl <- newSTIdTable nFns (the (List (UOpId, Nat)) [])
  candFnsRef <- newSTRef (the (List Nat) [])
  isCandBits <- newSTBitSet (max 1 nFns)

  forEachST indexed (\(fi, fg) => do
    modifySTRef fnIdxRef (smInsert fg.fnName fi)
    markCompoundST opaqueCids fg.retTy
    let mustPin = isExposedFn m.entryName fg || isPlacementFn fg
    whenJustST (fastRootRegion fg) (\root => do
      psRef <- newSTRef (the (List (Nat, Nat, UOpId, Nat)) [])
      forEachST (indexFrom 0 root.args) (\(pos, a) => do
        markCompoundST opaqueCids a.argTy
        whenJustST (trackedClos a.argTy) (\pc => do
          fid <- allocFlowST fl
          modifySTRef psRef ((pos, pc, a.argId, fid) ::)
          whenST mustPin (setBitST opaqueCids pc)))
      ps <- map reverse (readSTRef psRef)
      writeIdTable fnParamsTbl fi ps
      whenJustST (trackedClos fg.retTy) (\rc => do
        rFid <- allocFlowST fl
        writeIdTable fnRetTbl fi (Just (rc, rFid))
        whenST (any (\(_, pc, _, _) => pc == rc) ps) $ do
          setBitST isCandBits fi
          modifySTRef candFnsRef (fi ::)))
    mySites <- readIdTableOr sitesInFn fi []
    unlessST (null mySites) $ do
      rgnTbl <- loadRgnTblST fg.regions
      seedsRef <- newSTRef (the (List (UOpId, Nat)) [])
      nodeMapRef <- newSTRef (the (List (UOpId, Nat)) [])
      forEachST mySites (\(lidx, site) => do
        modifySTRef nodeMapRef ((site.lamNodeId, lidx) ::)
        Just fam <- readIdTableOr famArr site.closId Nothing | Nothing => pure ()
        let arity = length fam.sig.argParams
        hoFRef <- newSTRef (the (List (Nat, Nat, Nat)) [])
        allARef <- newSTRef (the (List (Nat, Nat)) [])
        lSeedsRef <- newSTRef (the (List (UOpId, Nat)) [])
        whenJustST !(lookupST rgnTbl site.bodyRgn) (\br =>
          forEachST (indexFrom 0 br.args) (\(pos, a) =>
            whenJustST (trackedClos a.argTy) (\ac => do
              fid <- allocFlowST fl
              modifySTRef allARef ((pos, fid) ::)
              modifySTRef lSeedsRef ((a.argId, fid) ::)
              modifySTRef seedsRef ((a.argId, fid) ::)
              whenST (pos < arity) (modifySTRef hoFRef ((pos, ac, fid) ::)))))
        rGlb <- case trackedClos fam.sig.resTy of
          Nothing => pure Nothing
          Just rc => do fid <- allocFlowST fl; pure (Just (rc, fid))
        writeIdTable lamInfoTbl lidx (Just (MkLamFlowInfo site (reverse !(readSTRef hoFRef))
          (reverse !(readSTRef allARef)) !(readSTRef lSeedsRef) rGlb)))
      writeIdTable lamArgSeedsTbl fi !(readSTRef seedsRef)
      writeIdTable lamNodeIdxTbl fi !(readSTRef nodeMapRef))

  fnIdxByName <- readSTRef fnIdxRef
  candFns <- map reverse (readSTRef candFnsRef)
  retParamsTbl <- newSTIdTable nFns (the (List Nat) [])
  appVec <- newSTVec 64
  lamStartsTbl <- newSTIdTable nSites (the (Maybe (Nat, Maybe Nat)) Nothing)
  pure (MkFlowCtx nFns nClos nSites fl famArr hoCidBits hoCidDeps allSitesVec fnIdxByName
          lamByName fnParamsTbl fnRetTbl lamInfoTbl lamArgSeedsTbl lamNodeIdxTbl candFns
          isCandBits retParamsTbl appVec lamStartsTbl)

computeRetParamsST : FlowCtx s -> List (Nat, FnGraph) -> ST s ()
computeRetParamsST ctx indexed = unlessST (null ctx.candFns) $ do
  fnArr <- newSTIdTable ctx.nFns (the (Maybe FnGraph) Nothing)
  forEachST indexed (\(fi, fg) => writeIdTable fnArr fi (Just fg))
  candSumTbl <- newSTIdTable ctx.nFns (the (Maybe CandSummary) Nothing)
  callersOfCand <- newSTIdTable ctx.nFns (the (List Nat) [])
  totalParamSlotsRef <- newSTRef (the Nat 0)
  forEachST ctx.candFns (\fi => do
    Just fg <- readIdTableOr fnArr fi Nothing | Nothing => pure ()
    Just (rc, _) <- readIdTableOr ctx.fnRetTbl fi Nothing | Nothing => pure ()
    ps <- readIdTableOr ctx.fnParamsTbl fi []
    let matchingPs = mapMaybe (\(pos, pc, aid, _) => if pc == rc then Just (pos, aid) else Nothing) ps
    modifySTRef totalParamSlotsRef (+ length matchingPs)
    let cap = definitionCapacity fg
    closTbl <- newSTTable cap
    forEachST fg.regions (\r => forEachST r.args (\a =>
      whenJustST (trackedClos a.argTy) (\c => insertST closTbl a.argId c)))
    forEachST fg.nodes (\nd =>
      whenJustST (trackedClos nd.ty) (\c => insertST closTbl nd.nodeId c))
    rgnTbl <- loadRgnTblST fg.regions
    lamNodes <- newSTTable cap
    forEachST !(readIdTableOr ctx.lamNodeIdxTbl fi []) (\(u, lidx) => insertST lamNodes u lidx)
    rgnRetTbl <- buildRgnRetTblST fg rgnTbl lamNodes
    revRef <- newSTRef (the (List (Nat, Nat)) [])
    callsRef <- newSTRef (the (List CandCall) [])
    let isRc : UOpId -> ST s Bool
        isRc u = map (== Just rc) (lookupST closTbl u)
    forEachST fg.nodes (\nd => case nd.instr of
      InstMemoDelay _ mr => whenJustST !(lookupST rgnTbl mr) (\r =>
        forEachST (zip nd.src r.args) (\(su, ca) =>
          whenST !(isRc ca.argId) (modifySTRef revRef ((ca.argId, su) ::))))
      InstMemoForce _ => case nd.src of
        [m] => whenST !(isRc nd.nodeId) (modifySTRef revRef ((nd.nodeId, m) ::))
        _ => pure ()
      InstWhere => case nd.src of
        [_, t1, t2] => whenST !(isRc nd.nodeId) $ do
          modifySTRef revRef ((nd.nodeId, t1) ::)
          modifySTRef revRef ((nd.nodeId, t2) ::)
        _ => pure ()
      InstJump toR => whenJustST !(lookupST rgnTbl toR) (\r =>
        forEachST (zip nd.src r.args) (\(su, ta) =>
          whenST !(isRc ta.argId) (modifySTRef revRef ((ta.argId, su) ::))))
      InstReturn => case nd.src of
        [v] => whenST !(isRc v) $ do
          ow <- lookupOrST rgnRetTbl nd.home RetFn
          case ow of
            RetFn => modifySTRef revRef ((cap, v) ::)
            RetMemo mId => whenST !(isRc mId) (modifySTRef revRef ((mId, v) ::))
            _ => pure ()
        _ => pure ()
      InstCall nm => whenJustST (smLookup nm ctx.fnIdxByName) (\cfi =>
        whenST !(testBitST ctx.isCandBits cfi) $ whenST !(isRc nd.nodeId) $ do
          modifySTRef callsRef (MkCandCall cfi nd.nodeId nd.src ::)
          modifyIdTable callersOfCand cfi (fi ::))
      InstTailCall nm => whenJustST (smLookup nm ctx.fnIdxByName) (\cfi =>
        whenST !(testBitST ctx.isCandBits cfi) $ do
          ow <- lookupOrST rgnRetTbl nd.home RetFn
          case ow of
            RetFn => do
              modifySTRef callsRef (MkCandCall cfi cap nd.src ::)
              modifyIdTable callersOfCand cfi (fi ::)
            RetMemo mId => whenST !(isRc mId) $ do
              modifySTRef callsRef (MkCandCall cfi mId nd.src ::)
              modifyIdTable callersOfCand cfi (fi ::)
            _ => pure ())
      _ => pure ())
    writeIdTable candSumTbl fi (Just (MkCandSummary cap matchingPs !(readSTRef revRef) !(readSTRef callsRef))))
  totSlots <- readSTRef totalParamSlotsRef
  dirtyCandRef <- newSTRef ctx.candFns
  candDirtyBits <- newSTBitSet (max 1 ctx.nFns)
  whileFuelST (S totSlots) $ do
    curDirty <- readSTRef dirtyCandRef
    ifST (null curDirty) (pure False) $ do
      clearAllST candDirtyBits
      nextDirtyRef <- newSTRef (the (List Nat) [])
      forEachST curDirty (\fi => do
        Just cs <- readIdTableOr candSumTbl fi Nothing | Nothing => pure ()
        let nSlots = S cs.defCap
        revAdj <- newSTIdTable nSlots (the (List Nat) [])
        forEachST cs.revBase (\(d, s) => modifyIdTable revAdj d (s ::))
        forEachST cs.retCalls (\cc => do
          rp <- readIdTableOr ctx.retParamsTbl cc.calleeIdx []
          walkPosListST 0 rp cc.srcIds (\su => modifyIdTable revAdj cc.dstSlot (su ::)))
        wl <- newVisitWorklist nSlots
        _ <- pushWorklist wl cs.defCap
        drainVisitOnce wl (\u => pushAllWorklist wl !(readIdTableOr revAdj u []))
        newRPRef <- newSTRef (the (List Nat) [])
        forEachST cs.paramPairs (\(pos, aid) =>
          whenST !(isVisited wl aid) (modifySTRef newRPRef (pos ::)))
        newRP <- map reverse (readSTRef newRPRef)
        oldRP <- readIdTableOr ctx.retParamsTbl fi []
        whenST (length newRP /= length oldRP) $ do
          writeIdTable ctx.retParamsTbl fi newRP
          forEachST !(readIdTableOr callersOfCand fi []) (\cf => do
            unlessST !(testBitST candDirtyBits cf) $ do
              setBitST candDirtyBits cf
              modifySTRef nextDirtyRef (cf ::)))
      writeSTRef dirtyCandRef (reverse !(readSTRef nextDirtyRef))
      pure True

buildFlowFnST : FlowCtx s -> (Nat, FnGraph) -> ST s ()
buildFlowFnST ctx (fi, fg) = do
  let fl = ctx.alloc
      cap = definitionCapacity fg
  closTbl <- newSTTable cap
  anyClosRef <- newSTRef False
  forEachST fg.regions (\r => forEachST r.args (\a => do
    markCompoundST fl.opaqueCids a.argTy
    whenJustST (trackedClos a.argTy) (\c => do
      insertST closTbl a.argId c
      writeSTRef anyClosRef True)))
  forEachST fg.nodes (\nd => do
    markCompoundST fl.opaqueCids nd.ty
    whenJustST (trackedClos nd.ty) (\c => do
      insertST closTbl nd.nodeId c
      writeSTRef anyClosRef True))
  hasAny <- readSTRef anyClosRef
  mFnRet <- readIdTableOr ctx.fnRetTbl fi Nothing
  whenST (hasAny || isJust mFnRet) $ do
    let hasLoc = isJust mFnRet
        placed = isPlacementFn fg
    glbTbl <- newSTTable cap
    locTbl <- newSTTable (if hasLoc then cap else 1)
    forEachST !(readIdTableOr ctx.fnParamsTbl fi []) (\(_, _, aid, fid) => insertST glbTbl aid fid)
    forEachST !(readIdTableOr ctx.lamArgSeedsTbl fi []) (\(aid, fid) => insertST glbTbl aid fid)
    rgnTbl <- loadRgnTblST fg.regions
    lamNodes <- newSTTable cap
    lamPairs <- readIdTableOr ctx.lamNodeIdxTbl fi []
    forEachST lamPairs (\(u, lidx) => insertST lamNodes u lidx)
    rgnRetTbl <- buildRgnRetTblST fg rgnTbl lamNodes
    rgnOwnerTbl <- ifST (null lamPairs) (newSTTable 1) (buildRgnOwnerVertST ctx.nFns fi fg rgnTbl lamNodes)
    let getGlb : UOpId -> ST s Nat
        getGlb = lookupOrAllocFlowST fl glbTbl
        getLoc : UOpId -> ST s Nat
        getLoc = lookupOrAllocFlowST fl locTbl
        addG : UOpId -> UOpId -> ST s ()
        addG s d = do gs <- getGlb s; gd <- getGlb d; addFlowEdgeST fl.adj gs gd
        addGL : UOpId -> UOpId -> ST s ()
        addGL s d = do
          addG s d
          whenST hasLoc $ do ls <- getLoc s; ld <- getLoc d; addFlowEdgeST fl.adj ls ld
        writeRetFromFlow : RetOwner -> Nat -> ST s ()
        writeRetFromFlow ow srcFlow = case ow of
          RetFn => whenJustST mFnRet (\(_, rLoc) => addFlowEdgeST fl.adj srcFlow rLoc)
          RetLam lidx => whenJustST !(readIdTableOr ctx.lamInfoTbl lidx Nothing) (\li =>
            whenJustST li.retGlb (\(_, rGlb) => addFlowEdgeST fl.adj srcFlow rGlb))
          RetMemo mId => do
            addFlowEdgeST fl.adj srcFlow !(getGlb mId)
            whenST hasLoc (addFlowEdgeST fl.adj srcFlow !(getLoc mId))
          RetOther => pure ()
        forwardTailParam : RetOwner -> UOpId -> ST s ()
        forwardTailParam ow su = case ow of
          RetFn => whenJustST mFnRet (\(_, rLoc) => addFlowEdgeST fl.adj !(getLoc su) rLoc)
          RetLam lidx => whenJustST !(readIdTableOr ctx.lamInfoTbl lidx Nothing) (\li =>
            whenJustST li.retGlb (\(_, rGlb) => addFlowEdgeST fl.adj !(getGlb su) rGlb))
          RetMemo mId => addGL su mId
          RetOther => pure ()
    forEachST fg.nodes (\nd => case nd.instr of
      InstLambda cid lr => do
        gStart <- getGlb nd.nodeId
        mLStart <- ifST hasLoc (map Just (getLoc nd.nodeId)) (pure Nothing)
        whenJustST !(lookupST lamNodes nd.nodeId) (\lidx =>
          writeIdTable ctx.lamStartsTbl lidx (Just (gStart, mLStart)))
        Just fam <- readIdTableOr ctx.famArr cid Nothing | Nothing => pure ()
        let arity = length fam.sig.argParams
        whenJustST !(lookupST rgnTbl lr) (\br =>
          forEachST (zip nd.src (drop arity br.args)) (\(su, ca) =>
            whenJustST !(lookupST closTbl ca.argId) (\_ => addG su ca.argId)))
      InstApply => case nd.src of
        (fnUid :: argUids) => whenJustST !(lookupST closTbl fnUid) (\cid => do
          whenST placed (setBitST fl.opaqueCids cid)
          fnG <- getGlb fnUid
          hoARef <- newSTRef (the (List (Nat, Nat)) [])
          forEachST (indexFrom 0 argUids) (\(pos, su) =>
            whenJustST !(lookupST closTbl su) (\_ => do
              sg <- getGlb su; modifySTRef hoARef ((pos, sg) ::)))
          mHoR <- case !(lookupST closTbl nd.nodeId) of
            Nothing => pure Nothing
            Just _ => do
              rg <- getGlb nd.nodeId
              mrl <- ifST hasLoc (map Just (getLoc nd.nodeId)) (pure Nothing)
              pure (Just (rg, mrl))
          ov <- ifST (null lamPairs) (pure fi) (lookupOrST rgnOwnerTbl nd.home fi)
          _ <- pushSTVec ctx.appVec (MkApplyRec fi ov nd.nodeId cid fnG (reverse !(readSTRef hoARef)) mHoR)
          pure ())
        [] => pure ()
      InstMemoDelay _ mr => whenJustST !(lookupST rgnTbl mr) (\br =>
        forEachST (zip nd.src br.args) (\(su, ca) =>
          whenJustST !(lookupST closTbl ca.argId) (\_ => addGL su ca.argId)))
      InstMemoForce _ => case nd.src of
        [m] => whenJustST !(lookupST closTbl nd.nodeId) (\_ => addGL m nd.nodeId)
        _ => pure ()
      InstWhere => case nd.src of
        [_, t1, t2] => whenJustST !(lookupST closTbl nd.nodeId) (\_ => do
          addGL t1 nd.nodeId; addGL t2 nd.nodeId)
        _ => pure ()
      InstJump toR => whenJustST !(lookupST rgnTbl toR) (\br =>
        forEachST (zip nd.src br.args) (\(su, ta) =>
          whenJustST !(lookupST closTbl ta.argId) (\_ => addGL su ta.argId)))
      InstCon sid ci _ =>
        forEachST (indexFrom 0 nd.src) (\(fidx, su) =>
          whenJustST !(lookupST closTbl su) (\_ => do
            sfId <- getSumFieldFlowST fl (sid, ci, fidx)
            addFlowEdgeST fl.adj !(getGlb su) sfId))
      InstField sid ci fidx =>
        whenJustST !(lookupST closTbl nd.nodeId) (\_ => do
          sfId <- getSumFieldFlowST fl (sid, ci, fidx)
          addFlowEdgeST fl.adj sfId !(getGlb nd.nodeId)
          whenST hasLoc (addFlowEdgeST fl.adj sfId !(getLoc nd.nodeId)))
      InstCall nm => case smLookup nm ctx.fnIdxByName of
        Just cfi => do
          cps <- readIdTableOr ctx.fnParamsTbl cfi []
          walkAtPosST 0 (map (\(pos, _, _, pGlb) => (pos, pGlb)) cps) nd.src (\pGlb, su =>
            addFlowEdgeST fl.adj !(getGlb su) pGlb)
          whenJustST !(readIdTableOr ctx.fnRetTbl cfi Nothing) (\(_, cRetLoc) => do
            addFlowEdgeST fl.adj cRetLoc !(getGlb nd.nodeId)
            whenST hasLoc (addFlowEdgeST fl.adj cRetLoc !(getLoc nd.nodeId))
            rp <- readIdTableOr ctx.retParamsTbl cfi []
            walkPosListST 0 rp nd.src (\su => addGL su nd.nodeId))
        Nothing => case smLookup nm ctx.lamByName of
          Just lidx => whenJustST !(readIdTableOr ctx.lamInfoTbl lidx Nothing) (\li => do
            walkAtPosST 0 li.allArgsGlb nd.src (\pGlb, su => addFlowEdgeST fl.adj !(getGlb su) pGlb)
            whenJustST li.retGlb (\(_, lRetGlb) => do
              addFlowEdgeST fl.adj lRetGlb !(getGlb nd.nodeId)
              whenST hasLoc (addFlowEdgeST fl.adj lRetGlb !(getLoc nd.nodeId))))
          Nothing => do
            whenJustST !(lookupST closTbl nd.nodeId) (setBitST fl.opaqueCids)
            forEachST nd.src (\su => whenJustST !(lookupST closTbl su) (setBitST fl.opaqueCids))
      InstTailCall nm => do
        ow <- lookupOrST rgnRetTbl nd.home RetFn
        case smLookup nm ctx.fnIdxByName of
          Just cfi => do
            cps <- readIdTableOr ctx.fnParamsTbl cfi []
            walkAtPosST 0 (map (\(pos, _, _, pGlb) => (pos, pGlb)) cps) nd.src (\pGlb, su =>
              addFlowEdgeST fl.adj !(getGlb su) pGlb)
            whenJustST !(readIdTableOr ctx.fnRetTbl cfi Nothing) (\(_, cRetLoc) => do
              writeRetFromFlow ow cRetLoc
              rp <- readIdTableOr ctx.retParamsTbl cfi []
              walkPosListST 0 rp nd.src (forwardTailParam ow))
          Nothing => case smLookup nm ctx.lamByName of
            Just lidx => whenJustST !(readIdTableOr ctx.lamInfoTbl lidx Nothing) (\li => do
              walkAtPosST 0 li.allArgsGlb nd.src (\pGlb, su => addFlowEdgeST fl.adj !(getGlb su) pGlb)
              whenJustST li.retGlb (\(_, lRetGlb) => writeRetFromFlow ow lRetGlb))
            Nothing =>
              forEachST nd.src (\su => whenJustST !(lookupST closTbl su) (setBitST fl.opaqueCids))
      InstReturn => case nd.src of
        [v] => whenJustST !(lookupST closTbl v) (\_ => do
          ow <- lookupOrST rgnRetTbl nd.home RetFn
          case ow of
            RetFn => whenJustST mFnRet (\(_, rLoc) => addFlowEdgeST fl.adj !(getLoc v) rLoc)
            RetLam lidx => whenJustST !(readIdTableOr ctx.lamInfoTbl lidx Nothing) (\li =>
              whenJustST li.retGlb (\(_, rGlb) => addFlowEdgeST fl.adj !(getGlb v) rGlb))
            RetMemo mId => addGL v mId
            RetOther => pure ())
        _ => pure ()
      _ => do
        whenJustST !(lookupST closTbl nd.nodeId) (setBitST fl.opaqueCids)
        forEachST nd.src (\su => whenJustST !(lookupST closTbl su) (setBitST fl.opaqueCids)))

runClosureDfsST : FlowCtx s -> ST s (STIdTable s (List Nat))
runClosureDfsST ctx = do
  let fl = ctx.alloc
  -- Close opaqueCids transitively under higher-order closure signatures.
  opWl <- newVisitWorklist ctx.nClos
  forRangeST 0 ctx.nClos (\cid => whenST !(testBitST fl.opaqueCids cid) (do _ <- pushWorklist opWl cid; pure ()))
  drainVisitOnce opWl (\cid =>
    forEachST !(readIdTableOr ctx.hoCidDeps cid []) (\c2 => do
      setBitST fl.opaqueCids c2
      _ <- pushWorklist opWl c2
      pure ()))

  nNodes <- lenSTVec fl.adj
  nApplies <- lenSTVec ctx.appVec
  appAtNode <- newSTIdTable nNodes (the (List Nat) [])
  appliesByCid <- newSTIdTable ctx.nClos (the (List Nat) [])
  forRangeST 0 nApplies (\aidx => do
    Just app <- readSTVec ctx.appVec aidx | Nothing => pure ()
    unlessST !(testBitST fl.opaqueCids app.closId) $ do
      modifyIdTable appAtNode app.fnGlb (aidx ::)
      modifyIdTable appliesByCid app.closId (aidx ::))

  sitesByCidRev <- newSTIdTable ctx.nClos (the (List (Nat, Nat, Nat, Maybe Nat)) [])
  forRangeST 0 ctx.nSites (\lidx => do
    Just site <- readSTVec ctx.allSitesVec lidx | Nothing => pure ()
    whenJustST !(readIdTableOr ctx.lamStartsTbl lidx Nothing) (\(gS, mLS) =>
      modifyIdTable sitesByCidRev site.closId ((lidx, site.ctorId, gS, mLS) ::)))
  sitesByCid <- newSTIdTable ctx.nClos (the (List (Nat, Nat, Nat, Maybe Nat)) [])
  initDirtyRef <- newSTRef (the (List Nat) [])
  hoPairsRef <- newSTRef (the Nat 0)
  forRangeST 0 ctx.nClos (\cid => do
    ss <- map reverse (readIdTableOr sitesByCidRev cid [])
    writeIdTable sitesByCid cid ss
    unlessST !(testBitST fl.opaqueCids cid) $ do
      as <- readIdTableOr appliesByCid cid []
      unlessST (null as) $ do
        modifySTRef initDirtyRef (cid ::)
        whenST !(testBitST ctx.hoCidBits cid) $
          modifySTRef hoPairsRef (+ (length ss * length as)))

  seen <- newSTIdTable nNodes (the Nat 0)
  stampRef <- newSTRef (the Nat 0)
  stk <- newSTVec 64
  appReach <- newSTIdTable nApplies (the (List Nat) [])
  wired <- newSTIdTable nApplies (the (SM.SortedMap Nat ()) SM.empty)
  dirtyRef <- newSTRef (reverse !(readSTRef initDirtyRef))
  nextDirtyBits <- newSTBitSet (max 1 ctx.nClos)
  maxRounds <- map S (readSTRef hoPairsRef)

  whileFuelST maxRounds $ do
    curDirty <- readSTRef dirtyRef
    ifST (null curDirty) (pure False) $ do
      clearAllST nextDirtyBits
      nextDirtyRef <- newSTRef (the (List Nat) [])
      forEachST curDirty (\cid =>
        forEachST !(readIdTableOr appliesByCid cid []) (\aidx => writeIdTable appReach aidx []))
      forEachST curDirty (\cid => do
        isHO <- testBitST ctx.hoCidBits cid
        forEachST !(readIdTableOr sitesByCid cid []) (\(lidx, ctorId, gS, mLS) => do
          st <- map S (readSTRef stampRef)
          writeSTRef stampRef st
          clearSTVec stk
          writeIdTable seen gS st
          _ <- pushSTVec stk gS
          whenJustST mLS (\lS => whenST (!(readIdTableOr seen lS 0) /= st) $ do
            writeIdTable seen lS st; _ <- pushSTVec stk lS; pure ())
          whileFuelST (S nNodes) $ do
            Just u <- popSTVec stk | Nothing => pure False
            hits <- readIdTableOr appAtNode u []
            unlessST (null hits) $ forEachST hits (\aidx => do
              modifyIdTable appReach aidx (ctorId ::)
              whenST isHO $ do
                wm <- readIdTableOr wired aidx SM.empty
                unlessST (isJust (SM.lookup lidx wm)) $ do
                  writeIdTable wired aidx (SM.insert lidx () wm)
                  Just app <- readSTVec ctx.appVec aidx | Nothing => pure ()
                  Just li <- readIdTableOr ctx.lamInfoTbl lidx Nothing | Nothing => pure ()
                  unlessST (null li.hoFormals) $
                    wireHOArgsST fl.adj fl.opaqueCids nextDirtyBits nextDirtyRef app.hoArgs li.hoFormals
                  whenJustST li.retGlb (\(c2, rGlb) =>
                    whenJustST app.hoRes (\(dg, mDl) => do
                      addFlowEdgeST fl.adj rGlb dg
                      whenJustST mDl (\dl => addFlowEdgeST fl.adj rGlb dl)
                      unlessST !(testBitST fl.opaqueCids c2) $
                        unlessST !(testBitST nextDirtyBits c2) $ do
                          setBitST nextDirtyBits c2
                          modifySTRef nextDirtyRef (c2 ::))))
            Just nbrs <- readSTVec fl.adj u | Nothing => pure True
            forEachST nbrs (\v => whenST (!(readIdTableOr seen v 0) /= st) $ do
              writeIdTable seen v st; _ <- pushSTVec stk v; pure ())
            pure True))
      writeSTRef dirtyRef (reverse !(readSTRef nextDirtyRef))
      pure True
  pure appReach

emitNarrowedDispatchesST : FlowCtx s -> List (Nat, FnGraph) -> List ResolvedFamily ->
                           STIdTable s (List Nat) -> ST s (List FnGraph, List ResolvedFamily)
emitNarrowedDispatchesST ctx indexed families appReach = do
  nApplies <- lenSTVec ctx.appVec
  siteArrByCid <- newSTIdTable ctx.nClos (the (Maybe (STIdTable s (Maybe LambdaSite))) Nothing)
  usedFull <- newSTBitSet (max 1 ctx.nClos)
  narrowedByCid <- newSTIdTable ctx.nClos (the (SM.SortedMap (List Nat) ResolvedFamily) SM.empty)
  nextSubIdx <- newSTIdTable ctx.nClos (the Nat 0)
  narrowedVec <- newSTVec 64
  applyEdits <- newSTIdTable ctx.nFns (the (List (UOpId, String)) [])

  forRangeST 0 nApplies (\aidx => do
    Just app <- readSTVec ctx.appVec aidx | Nothing => pure ()
    Just fam <- readIdTableOr ctx.famArr app.closId Nothing | Nothing => pure ()
    op <- testBitST ctx.alloc.opaqueCids app.closId
    dispName <- ifST op
      (do setBitST usedFull app.closId; pure fam.dispatchName)
      (do ctors <- map reverse (readIdTableOr appReach aidx [])
          ifST (length ctors == length fam.sites)
            (do setBitST usedFull app.closId; pure fam.dispatchName)
            (do cache <- readIdTableOr narrowedByCid app.closId SM.empty
                case SM.lookup ctors cache of
                  Just nf => pure nf.dispatchName
                  Nothing => do
                    sub <- readIdTableOr nextSubIdx app.closId 0
                    writeIdTable nextSubIdx app.closId (S sub)
                    siteArr <- case !(readIdTableOr siteArrByCid app.closId Nothing) of
                      Just arr => pure arr
                      Nothing => do
                        arr <- newSTIdTable (length fam.sites) (the (Maybe LambdaSite) Nothing)
                        forEachST fam.sites (\s => writeIdTable arr s.ctorId (Just s))
                        writeIdTable siteArrByCid app.closId (Just arr)
                        pure arr
                    nsites <- collectSitesByCtorST siteArr ctors
                    let nm = narrowDispatchNameFor app.closId sub
                        nf = MkResolvedFamily app.closId fam.sumId nm fam.sig nsites
                    writeIdTable narrowedByCid app.closId (SM.insert ctors nf cache)
                    _ <- pushSTVec narrowedVec nf
                    pure nm))
    modifyIdTable applyEdits app.fnIdx ((app.nodeId, dispName) ::))

  rewritten <- mapListST (\(fi, fg) => do
    edits <- readIdTableOr applyEdits fi []
    ifST (null edits) (pure fg) $ do
      tbl <- newSTTable (definitionCapacity fg)
      forEachST edits (\(u, nm) => insertST tbl u nm)
      nodes <- mapListST (\nd => do
        Just nm <- lookupST tbl nd.nodeId | Nothing => pure nd
        pure (rewriteApplyToCall nm nd)) fg.nodes
      pure (withGraphNodes nodes fg)) indexed

  fullNeededRef <- newSTRef (the (List ResolvedFamily) [])
  forEachST families (\fam =>
    whenST !(testBitST usedFull fam.closId) (modifySTRef fullNeededRef (fam ::)))
  fullNeeded <- map reverse (readSTRef fullNeededRef)
  narrowed <- toListSTVec narrowedVec
  pure (rewritten, fullNeeded ++ narrowed)

-- Coalesce multi-arm (>= 2) narrowed dispatchers within each call-graph SCC per
-- closure family. Merging `S_A` across callers in the same SCC `K` preserves exact
-- call-graph reachability (so SCCs are unchanged) while eliminating overlapping
-- switch clones inside cyclic components.
coalesceBySccST : FlowCtx s -> List (Nat, FnGraph) -> STIdTable s (List Nat) -> ST s ()
coalesceBySccST ctx indexed appReach = do
  let nVerts = ctx.nFns + ctx.nSites
  cgAdj <- newSTIdTable nVerts (the (List Nat) [])
  let resolveTarget : String -> Maybe Nat
      resolveTarget nm = case smLookup nm ctx.fnIdxByName of
        Just cfi => Just cfi
        Nothing  => map (ctx.nFns +) (smLookup nm ctx.lamByName)
  forEachST indexed (\(fi, fg) => do
    lamPairs <- readIdTableOr ctx.lamNodeIdxTbl fi []
    ifST (null lamPairs)
      (forEachST fg.nodes (\nd => case directCall nd of
        Just ct => whenJustST (resolveTarget ct.callee) (\dst => modifyIdTable cgAdj fi (dst ::))
        Nothing => pure ()))
      (do rgnTbl <- loadRgnTblST fg.regions
          lamNodes <- newSTTable (definitionCapacity fg)
          forEachST lamPairs (\(u, lidx) => insertST lamNodes u lidx)
          ownerTbl <- buildRgnOwnerVertST ctx.nFns fi fg rgnTbl lamNodes
          forEachST fg.nodes (\nd => case directCall nd of
            Just ct => whenJustST (resolveTarget ct.callee) (\dst => do
              srcV <- lookupOrST ownerTbl nd.home fi
              modifyIdTable cgAdj srcV (dst ::))
            Nothing => pure ())))
  -- Map (cid, ctorId) -> lidx so apply edges target lifted lambda vertices.
  ctorLidxByCid <- newSTIdTable ctx.nClos (the (Maybe (STIdTable s (Maybe Nat))) Nothing)
  forRangeST 0 ctx.nSites (\lidx => do
    Just site <- readSTVec ctx.allSitesVec lidx | Nothing => pure ()
    arr <- case !(readIdTableOr ctorLidxByCid site.closId Nothing) of
      Just a => pure a
      Nothing => do
        Just fam <- readIdTableOr ctx.famArr site.closId Nothing | Nothing => newSTIdTable 1 Nothing
        a <- newSTIdTable (length fam.sites) (the (Maybe Nat) Nothing)
        writeIdTable ctorLidxByCid site.closId (Just a)
        pure a
    writeIdTable arr site.ctorId (Just lidx))
  nApplies <- lenSTVec ctx.appVec
  forRangeST 0 nApplies (\aidx => do
    Just app <- readSTVec ctx.appVec aidx | Nothing => pure ()
    Just arr <- readIdTableOr ctorLidxByCid app.closId Nothing | Nothing => pure ()
    op <- testBitST ctx.alloc.opaqueCids app.closId
    ifST op
      (do Just fam <- readIdTableOr ctx.famArr app.closId Nothing | Nothing => pure ()
          forEachST fam.sites (\s =>
            whenJustST !(readIdTableOr arr s.ctorId Nothing) (\lidx =>
              modifyIdTable cgAdj app.ownerVert ((ctx.nFns + lidx) ::))))
      (do rs <- readIdTableOr appReach aidx []
          forEachST rs (\k =>
            whenJustST !(readIdTableOr arr k Nothing) (\lidx =>
              modifyIdTable cgAdj app.ownerVert ((ctx.nFns + lidx) ::)))))
  sccs <- strongComponentsST cgAdj
  sccOf <- newSTIdTable nVerts (the Nat 0)
  forEachST (indexFrom 0 sccs) (\(sid, comp) =>
    forEachST comp (\v => writeIdTable sccOf v sid))
  mergedByCid <- newSTIdTable ctx.nClos (the (SM.SortedMap Nat (SM.SortedMap Nat ())) SM.empty)
  forRangeST 0 nApplies (\aidx => do
    Just app <- readSTVec ctx.appVec aidx | Nothing => pure ()
    unlessST !(testBitST ctx.alloc.opaqueCids app.closId) $ do
      rs@(_ :: _ :: _) <- readIdTableOr appReach aidx [] | _ => pure ()
      sid <- readIdTableOr sccOf app.ownerVert 0
      byScc <- readIdTableOr mergedByCid app.closId SM.empty
      let cur = fromMaybe SM.empty (SM.lookup sid byScc)
          nxt = foldl (\acc, k => SM.insert k () acc) cur rs
      writeIdTable mergedByCid app.closId (SM.insert sid nxt byScc))
  forRangeST 0 nApplies (\aidx => do
    Just app <- readSTVec ctx.appVec aidx | Nothing => pure ()
    unlessST !(testBitST ctx.alloc.opaqueCids app.closId) $ do
      (_ :: _ :: _) <- readIdTableOr appReach aidx [] | _ => pure ()
      sid <- readIdTableOr sccOf app.ownerVert 0
      byScc <- readIdTableOr mergedByCid app.closId SM.empty
      whenJustST (SM.lookup sid byScc) (\merged =>
        writeIdTable appReach aidx (reverse (SM.keys merged))))

partitionDispatches : UIRModule -> List FnGraph -> List ResolvedFamily ->
                      ST s (List FnGraph, List ResolvedFamily)
partitionDispatches m originals families = do
  let indexed = indexFrom 0 originals
  ctx <- initFlowCtxST m indexed families
  computeRetParamsST ctx indexed
  forEachST indexed (buildFlowFnST ctx)
  appReach <- runClosureDfsST ctx
  coalesceBySccST ctx indexed appReach
  emitNarrowedDispatchesST ctx indexed families appReach

export
collectPlan : UIRModule -> ST s (Either DefuncError (List FnGraph, List ResolvedFamily, List ResolvedFamily, Nat))
collectPlan m = do
  let start = foldl (\n, (sid, _) => max n (S sid)) 0 m.sums
  families <- newSTTable (length m.closures)
  forEachST (indexFrom 0 m.closures) (\(cid, sig) => do
    let fam = MkResolvedFamily cid (start + cid) (dispatchNameFor cid) sig []
    insertST families cid (Row fam 0 0))
  let sigs = slotsOf m.closures
      consumers = SM.fromList (mapMaybe (selector sigs) m.fns)
  environments <- newSTTable (length m.fns)
  makers <- newSTRef SM.empty
  Right prepared <- mapCheckedST (collectFn families environments makers) (indexFrom 0 m.fns)
    | Left e => pure (Left e)
  shapes <- readSTRef makers
  Right originals <- mapCheckedST (resolveFn consumers shapes families environments) (indexFrom 0 prepared)
    | Left e => pure (Left e)
  rows <- valuesNatMap families
  let fams = map (\row => {sites $= reverse} row.family) rows
      totalCalls = foldl (\n, row => n + row.calls) 0 rows
  ifST (totalCalls == 0)
    (pure (Right (originals, fams, [], 0)))
    (do (dispatched, workers) <- partitionDispatches m originals fams
        pure (Right (dispatched, fams, workers, totalCalls)))
