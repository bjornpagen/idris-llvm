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
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.DefuncTypes
import public UOp.Pass.DefuncGraph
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
        InstApply => (mkStmtNode nd.nodeId nd.ty nd.home inputs (InstCall name)).node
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
          pure (Right (rewriteApplyToCall row.family.dispatchName nd))
        _ => case (directCall nd, nd.src) of
          (Just ct, u :: args) => case SM.lookup ct.callee consumers of
            Just entry => map (Right . fromMaybe nd) (enter ready defs depth nd u args entry)
            Nothing => pure (Right nd)
          _ => pure (Right nd)

export
collectPlan : UIRModule -> ST s (Either DefuncError (List FnGraph, List (ResolvedFamily, Nat)))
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
  pure (Right (originals, map (\row => ({sites $= reverse} row.family, row.calls)) rows))
