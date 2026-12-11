-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Defunctionalization analysis & graph utilities: closure type rewriting with
||| machine-checked elimination proof, dead capture pruning, graph compaction,
||| and deterministic closed-sum allocation.
module UOp.Pass.DefuncCollect

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- Public pass statistics & module-level verification helpers

public export
record DefuncStats where
  constructor MkDefuncStats
  lambdasLowered     : Nat
  appliesDispatched  : Nat
  sumsCreated        : Nat
  dispatchFnsCreated : Nat

public export
emptyDefuncStats : DefuncStats
emptyDefuncStats = MkDefuncStats 0 0 0 0

public export
Eq DefuncStats where
  a == b = a.lambdasLowered     == b.lambdasLowered
        && a.appliesDispatched  == b.appliesDispatched
        && a.sumsCreated        == b.sumsCreated
        && a.dispatchFnsCreated == b.dispatchFnsCreated

public export
Show DefuncStats where
  show s = "DefuncStats(lambdas=" ++ show s.lambdasLowered
        ++ ", applies=" ++ show s.appliesDispatched
        ++ ", sums=" ++ show s.sumsCreated
        ++ ", dispatchFns=" ++ show s.dispatchFnsCreated ++ ")"

public export
moduleTypeEnv : UIRModule -> TypeEnv
moduleTypeEnv m = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums) []

public export
moduleFnSigs : UIRModule -> List FnSig
moduleFnSigs m = map (\fg => MkFnSig fg.fnName fg.params fg.retTy) m.fns

||| Independently verify every function in a `UIRModule` at pipeline phase `ph`.
public export
verifyModule : Phase -> UIRModule -> Either (String, VerifyError) ()
verifyModule ph m = go m.fns
  where
    tenv : TypeEnv
    tenv = moduleTypeEnv m

    sigs : List FnSig
    sigs = moduleFnSigs m

    go : List FnGraph -> Either (String, VerifyError) ()
    go [] = Right ()
    go (fg :: rest) =
      case verifyFn ph tenv sigs fg of
        Left err => Left (fg.fnName, err)
        Right _  => go rest

-- Closure type predicates, total rewriting, and machine-checked elimination proof

mutual
  public export
  tyHasClosure : Ty -> Bool
  tyHasClosure (TClosure _)  = True
  tyHasClosure (TProd xs)    = tyListHasClosure xs
  tyHasClosure (TArray _ a)  = tyHasClosure a
  tyHasClosure (TLArray _ a) = tyHasClosure a
  tyHasClosure (TIORef a)    = tyHasClosure a
  tyHasClosure (TIOArray a)  = tyHasClosure a
  tyHasClosure (TMemo a)     = tyHasClosure a
  tyHasClosure (THolePtr a)  = tyHasClosure a
  tyHasClosure _             = False

  public export
  tyListHasClosure : List Ty -> Bool
  tyListHasClosure []        = False
  tyListHasClosure (t :: ts) = tyHasClosure t || tyListHasClosure ts

mutual
  public export
  allClosuresMapped : List (Nat, Nat) -> Ty -> Bool
  allClosuresMapped m (TClosure cid) = isJust (lookup cid m)
  allClosuresMapped m (TProd xs)     = allClosuresMappedList m xs
  allClosuresMapped m (TArray _ a)   = allClosuresMapped m a
  allClosuresMapped m (TLArray _ a)  = allClosuresMapped m a
  allClosuresMapped m (TIORef a)     = allClosuresMapped m a
  allClosuresMapped m (TIOArray a)   = allClosuresMapped m a
  allClosuresMapped m (TMemo a)      = allClosuresMapped m a
  allClosuresMapped m (THolePtr a)   = allClosuresMapped m a
  allClosuresMapped _ _              = True

  public export
  allClosuresMappedList : List (Nat, Nat) -> List Ty -> Bool
  allClosuresMappedList _ []        = True
  allClosuresMappedList m (t :: ts) = allClosuresMapped m t && allClosuresMappedList m ts

mutual
  public export
  rewriteClosureTy : List (Nat, Nat) -> Ty -> Ty
  rewriteClosureTy m (TClosure cid) =
    case lookup cid m of
      Just sid => TSum sid
      Nothing  => TClosure cid
  rewriteClosureTy m (TProd xs)     = TProd (rewriteClosureTyList m xs)
  rewriteClosureTy m (TArray r a)   = TArray r (rewriteClosureTy m a)
  rewriteClosureTy m (TLArray r a)  = TLArray r (rewriteClosureTy m a)
  rewriteClosureTy m (TIORef a)     = TIORef (rewriteClosureTy m a)
  rewriteClosureTy m (TIOArray a)   = TIOArray (rewriteClosureTy m a)
  rewriteClosureTy m (TMemo a)      = TMemo (rewriteClosureTy m a)
  rewriteClosureTy m (THolePtr a)   = THolePtr (rewriteClosureTy m a)
  rewriteClosureTy _ t              = t

  public export
  rewriteClosureTyList : List (Nat, Nat) -> List Ty -> List Ty
  rewriteClosureTyList _ []        = []
  rewriteClosureTyList m (t :: ts) = rewriteClosureTy m t :: rewriteClosureTyList m ts

boolAndTrueL : (a, b : Bool) -> (a && b) = True -> (a = True, b = True)
boolAndTrueL True  True  _ = (Refl, Refl)
boolAndTrueL False _     p = absurd p
boolAndTrueL True  False p = absurd p

mutual
  ||| Universal theorem: whenever `closToSum` maps every `TClosure` inside `t`,
  ||| `rewriteClosureTy closToSum t` is guaranteed 100% closure-free.
  public export
  rewriteEliminatesClosures : (m : List (Nat, Nat)) -> (t : Ty) ->
                              allClosuresMapped m t = True ->
                              tyHasClosure (rewriteClosureTy m t) = False
  rewriteEliminatesClosures m (TClosure cid) ok with (lookup cid m)
    _ | Just _  = Refl
    _ | Nothing = absurd ok
  rewriteEliminatesClosures m (TProd xs)    ok = rewriteEliminatesClosuresList m xs ok
  rewriteEliminatesClosures m (TArray _ a)  ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures m (TLArray _ a) ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures m (TIORef a)    ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures m (TIOArray a)  ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures m (TMemo a)     ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures m (THolePtr a)  ok = rewriteEliminatesClosures m a ok
  rewriteEliminatesClosures _ TUnit         _  = Refl
  rewriteEliminatesClosures _ TBool         _  = Refl
  rewriteEliminatesClosures _ (TInt _ _)    _  = Refl
  rewriteEliminatesClosures _ TF64          _  = Refl
  rewriteEliminatesClosures _ TChar         _  = Refl
  rewriteEliminatesClosures _ TBig          _  = Refl
  rewriteEliminatesClosures _ TStr          _  = Refl
  rewriteEliminatesClosures _ TBuilder      _  = Refl
  rewriteEliminatesClosures _ THandle       _  = Refl
  rewriteEliminatesClosures _ (TSum _)      _  = Refl
  rewriteEliminatesClosures _ TBuffer       _  = Refl
  rewriteEliminatesClosures _ TReuseTok     _  = Refl
  rewriteEliminatesClosures _ (TForeign _)  _  = Refl
  rewriteEliminatesClosures _ TF32          _  = Refl
  rewriteEliminatesClosures _ TF16          _  = Refl
  rewriteEliminatesClosures _ TBF16         _  = Refl

  public export
  rewriteEliminatesClosuresList : (m : List (Nat, Nat)) -> (ts : List Ty) ->
                                  allClosuresMappedList m ts = True ->
                                  tyListHasClosure (rewriteClosureTyList m ts) = False
  rewriteEliminatesClosuresList _ []        _  = Refl
  rewriteEliminatesClosuresList m (t :: ts) ok =
    let (okT, okTs) = boolAndTrueL (allClosuresMapped m t) (allClosuresMappedList m ts) ok
    in rewrite rewriteEliminatesClosures m t okT in
       rewriteEliminatesClosuresList m ts okTs

||| True iff a `UIRModule` contains zero `OpLambda`, zero `OpApply`, zero
||| `RgnLambda`, and zero `TClosure` anywhere in sums, signatures, or nodes.
public export
isClosureFree : UIRModule -> Bool
isClosureFree m =
     all (\(_, cs) => all (\fs => not (tyListHasClosure fs)) cs) m.sums
  && all fnClean m.fns
  where
    fnClean : FnGraph -> Bool
    fnClean fg =
         not (tyHasClosure fg.retTy)
      && all (\p => not (tyHasClosure (Builtin.fst p))) fg.params
      && all (\rn => rn.kind /= RgnLambda) fg.regions
      && all (\nd => nd.op /= OpLambda && nd.op /= OpApply && not (tyHasClosure nd.ty)) fg.nodes

-- Shared graph helpers

mutual
  collectClosIdsTy : Ty -> List Nat
  collectClosIdsTy (TClosure cid) = [cid]
  collectClosIdsTy (TProd xs)     = collectClosIdsTyList xs
  collectClosIdsTy (TArray _ a)   = collectClosIdsTy a
  collectClosIdsTy (TLArray _ a)  = collectClosIdsTy a
  collectClosIdsTy (TIORef a)     = collectClosIdsTy a
  collectClosIdsTy (TIOArray a)   = collectClosIdsTy a
  collectClosIdsTy (TMemo a)      = collectClosIdsTy a
  collectClosIdsTy (THolePtr a)   = collectClosIdsTy a
  collectClosIdsTy _              = []

  collectClosIdsTyList : List Ty -> List Nat
  collectClosIdsTyList []        = []
  collectClosIdsTyList (t :: ts) = collectClosIdsTy t ++ collectClosIdsTyList ts

public export
isValueSubRegion : RegionKind -> Bool
isValueSubRegion RgnLambda     = True
isValueSubRegion RgnMemo       = True
isValueSubRegion RgnArrayBody  = True
isValueSubRegion RgnRangeBody  = True
isValueSubRegion RgnReduceBody = True
isValueSubRegion RgnUpdateBody = True
isValueSubRegion _             = False

public export
lookupIdMap : Nat -> List (Nat, Nat) -> Nat
lookupIdMap x [] = x
lookupIdMap x ((k, v) :: rest) = if x == k then v else lookupIdMap x rest

public export
remapArgRegions : List (RegionId, RegionId) -> ArgPayload -> ArgPayload
remapArgRegions rm (ArgRegion r)        = ArgRegion (lookupIdMap r rm)
remapArgRegions rm (ArgJump r)          = ArgJump (lookupIdMap r rm)
remapArgRegions rm (ArgSwitch arms d)   = ArgSwitch (map (\(k, r) => (k, lookupIdMap r rm)) arms) (lookupIdMap d rm)
remapArgRegions rm (ArgWait r1 r2)      = ArgWait (lookupIdMap r1 rm) (lookupIdMap r2 rm)
remapArgRegions rm (ArgLambda c r)      = ArgLambda c (lookupIdMap r rm)
remapArgRegions rm (ArgMemoDelay b r)   = ArgMemoDelay b (lookupIdMap r rm)
remapArgRegions rm (ArgArrayBuild rk r) = ArgArrayBuild rk (lookupIdMap r rm)
remapArgRegions rm (ArgRange ax r)      = ArgRange ax (lookupIdMap r rm)
remapArgRegions rm (ArgReduce ac r)     = ArgReduce ac (lookupIdMap r rm)
remapArgRegions rm (ArgArrayUpdate r)   = ArgArrayUpdate (lookupIdMap r rm)
remapArgRegions _  a                    = a

public export
isInSubtree : FnGraph -> RegionId -> RegionId -> Bool
isInSubtree fg start anc = go fg.regions start
  where
    go : List RegionNode -> RegionId -> Bool
    go [] r = r == anc
    go (_ :: rest) r =
      if r == anc then True
      else case lookupRegion r fg.regions of
        Nothing => False
        Just rn => case rn.parent of
          Nothing => False
          Just p  => go rest p

public export
regionDepth : FnGraph -> RegionId -> Nat
regionDepth fg start =
  case lookupRegion start fg.regions of
    Nothing => 0
    Just rn => go fg.regions rn.parent 0
  where
    go : List RegionNode -> Maybe RegionId -> Nat -> Nat
    go _           Nothing  acc = acc
    go []          (Just _) acc = acc
    go (_ :: rest) (Just p) acc =
      case lookupRegion p fg.regions of
        Nothing => S acc
        Just pn => go rest pn.parent (S acc)

public export
isFnReturningRegion : FnGraph -> RegionId -> Bool
isFnReturningRegion fg start = go fg.regions start
  where
    go : List RegionNode -> RegionId -> Bool
    go [] _ = False
    go (_ :: rest) r =
      case lookupRegion r fg.regions of
        Nothing => False
        Just rn =>
          if isValueSubRegion rn.kind then False
          else if r == fg.root then True
          else case rn.parent of
            Nothing => False
            Just p  => go rest p

inSameValueBody : FnGraph -> RegionId -> RegionId -> Bool
inSameValueBody fg bodyRgn start = go (S (length fg.regions)) start
  where
    go : Nat -> RegionId -> Bool
    go Z _ = False
    go (S k) cur =
      if cur == bodyRgn then True
      else case lookupRegion cur fg.regions of
        Nothing => False
        Just cr =>
          if isValueSubRegion cr.kind then False
          else case cr.parent of
            Nothing => False
            Just p  => go k p

lookupFnByName : String -> List FnGraph -> Maybe FnGraph
lookupFnByName _ [] = Nothing
lookupFnByName nm (f :: fs) = if f.fnName == nm then Just f else lookupFnByName nm fs

inferLambdaRetTy : UIRModule -> FnGraph -> RegionId -> Maybe Ty
inferLambdaRetTy mod fg bodyRgn = go fg.regions Nothing
  where
    go : List RegionNode -> Maybe Ty -> Maybe Ty
    go [] fallback = fallback
    go (rn :: rest) fallback =
      if not (inSameValueBody fg bodyRgn rn.rgnId)
        then go rest fallback
        else case lookupNode rn.term fg.nodes of
          Nothing => go rest fallback
          Just term =>
            case term.op of
              OpReturn =>
                case term.src of
                  [rv] =>
                    case lookupNode rv fg.nodes of
                      Just rvNd => Just rvNd.ty
                      Nothing   => Just TUnit
                  _ => Just TUnit
              OpTailCall =>
                let fb' = case (fallback, term.arg) of
                            (Nothing, ArgCall _ nm) => map (.retTy) (lookupFnByName nm mod.fns)
                            _ => fallback
                in go rest fb'
              _ => go rest fallback

public export
compactFnGraph : FnGraph -> List UOpId -> List RegionId -> FnGraph
compactFnGraph fg rmNodes rmRgns =
  let (rgnMap, newRgns0) = buildRgnMap 0 fg.regions
      (nodeMap, newNodes0) = buildNodeMap 0 fg.nodes
      newNodes = map (remapNode rgnMap nodeMap) newNodes0
      newRgns  = map (remapRgn rgnMap nodeMap) newRgns0
      newRoot  = lookupIdMap fg.root rgnMap
  in MkFnGraph fg.fnName fg.params fg.retTy newRoot newNodes newRgns
  where
    buildRgnMap : Nat -> List RegionNode -> (List (RegionId, RegionId), List RegionNode)
    buildRgnMap _ [] = ([], [])
    buildRgnMap nextId (rn :: rest) =
      if elem rn.rgnId rmRgns then buildRgnMap nextId rest
      else
        let (mp, rs) = buildRgnMap (S nextId) rest
        in ((rn.rgnId, nextId) :: mp, ({ rgnId := nextId } rn) :: rs)

    buildNodeMap : Nat -> List UOpNode -> (List (UOpId, UOpId), List UOpNode)
    buildNodeMap _ [] = ([], [])
    buildNodeMap nextId (nd :: rest) =
      if elem nd.nodeId rmNodes then buildNodeMap nextId rest
      else
        let (mp, ns) = buildNodeMap (S nextId) rest
        in ((nd.nodeId, nextId) :: mp, ({ nodeId := nextId } nd) :: ns)

    remapNode : List (RegionId, RegionId) -> List (UOpId, UOpId) -> UOpNode -> UOpNode
    remapNode rm nm nd =
      { home := lookupIdMap nd.home rm
      , src  := map (\s => lookupIdMap s nm) nd.src
      , arg  := remapArgRegions rm nd.arg
      } nd

    remapRgn : List (RegionId, RegionId) -> List (UOpId, UOpId) -> RegionNode -> RegionNode
    remapRgn rm nm rn =
      { parent := map (\p => lookupIdMap p rm) rn.parent
      , params := map (\p => lookupIdMap p nm) (filter (\p => not (elem p rmNodes)) rn.params)
      , stmts  := map (\s => lookupIdMap s nm) (filter (\s => not (elem s rmNodes)) rn.stmts)
      , term   := lookupIdMap rn.term nm
      } rn

-- Step 1: Dead capture pruning (fixpoint bounded by finite total capture count)

zipPairs : List a -> List b -> List (a, b)
zipPairs [] _ = []
zipPairs _ [] = []
zipPairs (x :: xs) (y :: ys) = (x, y) :: zipPairs xs ys

takeNat : Nat -> List a -> List a
takeNat Z     _         = []
takeNat _     []        = []
takeNat (S k) (x :: xs) = x :: takeNat k xs

dropNat : Nat -> List a -> List a
dropNat Z     xs        = xs
dropNat _     []        = []
dropNat (S k) (_ :: xs) = dropNat k xs

public export
indexFrom : Nat -> List a -> List (Nat, a)
indexFrom _ []        = []
indexFrom i (x :: xs) = (i, x) :: indexFrom (S i) xs

totalCaptureEdges : FnGraph -> Nat
totalCaptureEdges fg = go fg.nodes 0
  where
    go : List UOpNode -> Nat -> Nat
    go [] acc = acc
    go (nd :: rest) acc =
      if nd.op == OpLambda || nd.op == OpMemoDelay
        then go rest (acc + length nd.src)
        else go rest acc

pruneDeadCapturesStep : FnGraph -> (Bool, FnGraph)
pruneDeadCapturesStep fg =
  let used  = concatMap (.src) fg.nodes
      terms = map (.term) fg.regions
      (changed, newNodes, newRgns, deadParams, slotRenums) = walkNodes used terms fg.nodes fg.regions False [] [] []
  in if not changed then (False, fg)
     else
       let cleanedNodes = map (renumParam slotRenums) (filter (\n => not (elem n.nodeId deadParams)) newNodes)
       in (True, { nodes := cleanedNodes, regions := newRgns } fg)
  where
    updateRegion : RegionId -> List UOpId -> List RegionNode -> List RegionNode
    updateRegion _ _ [] = []
    updateRegion rid ps (rn :: rest) =
      if rn.rgnId == rid then ({ params := ps } rn) :: rest
      else rn :: updateRegion rid ps rest

    renumParam : List (UOpId, Nat) -> UOpNode -> UOpNode
    renumParam rmap nd =
      case lookup nd.nodeId rmap of
        Nothing => nd
        Just idx =>
          case nd.arg of
            ArgParamSlot _ m => { arg := ArgParamSlot idx m } nd
            _ => nd

    filterLiveCaps : List UOpId -> List UOpId -> List (UOpId, UOpId) ->
                     (List UOpId, List UOpId, List UOpId)
    filterLiveCaps _ _ [] = ([], [], [])
    filterLiveCaps used terms ((s, p) :: rest) =
      let (liveS, liveP, deadP) = filterLiveCaps used terms rest
      in if elem p used || elem p terms
           then (s :: liveS, p :: liveP, deadP)
           else (liveS, liveP, p :: deadP)

    targetCapRegion : UOpNode -> Maybe (Bool, RegionId)
    targetCapRegion nd =
      case (nd.op, nd.arg) of
        (OpLambda, ArgLambda _ brId)       => Just (False, brId)
        (OpMemoDelay, ArgMemoDelay _ brId) => Just (True, brId)
        _                                  => Nothing

    walkNodes : List UOpId -> List UOpId -> List UOpNode -> List RegionNode ->
                Bool -> List UOpNode -> List UOpId -> List (UOpId, Nat) ->
                (Bool, List UOpNode, List RegionNode, List UOpId, List (UOpId, Nat))
    walkNodes _ _ [] rgns ch nodesRev deadP renums = (ch, reverse nodesRev, rgns, deadP, renums)
    walkNodes used terms (nd :: rest) rgns ch nodesRev deadP renums =
      case (nd.src, targetCapRegion nd) of
        (_ :: _, Just (isMemo, brId)) =>
          case lookupRegion brId rgns of
            Nothing => walkNodes used terms rest rgns ch (nd :: nodesRev) deadP renums
            Just br =>
              let nSrc = length nd.src
                  nPar = length br.params
              in if nPar < nSrc then walkNodes used terms rest rgns ch (nd :: nodesRev) deadP renums
                 else
                   let capOff = minus nPar nSrc
                   in if isMemo && capOff /= 0
                        then walkNodes used terms rest rgns ch (nd :: nodesRev) deadP renums
                        else
                          let argPs  = takeNat capOff br.params
                              capPs  = dropNat capOff br.params
                              (liveSrc, liveCapP, deadCapP) = filterLiveCaps used terms (zipPairs nd.src capPs)
                          in case deadCapP of
                               [] => walkNodes used terms rest rgns ch (nd :: nodesRev) deadP renums
                               _  =>
                                 let newP = argPs ++ liveCapP
                                     newArg = if isMemo && isNil liveSrc then ArgMemoDelay True brId else nd.arg
                                     nd' = { src := liveSrc, arg := newArg } nd
                                     rgns' = updateRegion brId newP rgns
                                     newRenums = map (\(idx, pid) => (pid, idx)) (indexFrom 0 newP)
                                 in walkNodes used terms rest rgns' True (nd' :: nodesRev) (deadCapP ++ deadP) (newRenums ++ renums)
        _ => walkNodes used terms rest rgns ch (nd :: nodesRev) deadP renums

public export
pruneDeadCapturesFn : FnGraph -> FnGraph
pruneDeadCapturesFn fg = go (totalCaptureEdges fg) fg
  where
    go : Nat -> FnGraph -> FnGraph
    go Z     g = g
    go (S k) g =
      let (changed, g1) = pruneDeadCapturesStep g
      in if changed then go k g1 else g1

-- Step 2: Lambda/Apply/TClosure collection & deterministic closure sum allocation

public export
record LambdaSite where
  constructor MkLambdaSite
  fnIdx       : Nat
  closId      : Nat
  depth       : Nat
  ctorId      : Nat
  liftedFnIdx : Nat
  lamNodeId   : UOpId
  bodyRgn     : RegionId
  liftedName  : String
  argTys      : List Ty
  capTys      : List Ty
  retTy       : Maybe Ty

public export
record ClosFamily where
  constructor MkClosFamily
  closId        : Nat
  sumId         : Nat
  dispatchFnIdx : Nat
  dispatchName  : String
  argTys        : Maybe (List Ty)
  retTy         : Maybe Ty
  lambdaIndices : List Nat

public export
record DefuncPlan where
  constructor MkDefuncPlan
  origFnCount   : Nat
  hasAnyApply   : Bool
  allLambdas    : List LambdaSite
  families      : List ClosFamily
  sortedClosIds : List Nat
  closToSum     : List (Nat, Nat)

public export
lookupFamily : Nat -> List ClosFamily -> Maybe ClosFamily
lookupFamily _ [] = Nothing
lookupFamily cid (f :: fs) = if f.closId == cid then Just f else lookupFamily cid fs

public export
upsertFamily : Nat -> (ClosFamily -> ClosFamily) -> List ClosFamily -> List ClosFamily
upsertFamily cid upd [] =
  [upd (MkClosFamily cid 0 0 ("__idris_apply_clos_" ++ show cid) Nothing Nothing [])]
upsertFamily cid upd (f :: fs) =
  if f.closId == cid then upd f :: fs
  else f :: upsertFamily cid upd fs

insertSortedNat : Nat -> List Nat -> List Nat
insertSortedNat x [] = [x]
insertSortedNat x (y :: ys) =
  if x == y then y :: ys
  else if x < y then x :: y :: ys
  else y :: insertSortedNat x ys

sortDedupNats : List Nat -> List Nat
sortDedupNats []        = []
sortDedupNats (x :: xs) = insertSortedNat x (sortDedupNats xs)

nodeTyOrUnit : FnGraph -> UOpId -> Ty
nodeTyOrUnit fg u =
  case lookupNode u fg.nodes of
    Just nd => nd.ty
    Nothing => TUnit

public export
collectPlan : UIRModule -> (DefuncPlan, List (Nat, List (List Ty)), Nat)
collectPlan mod =
  let origCnt = length mod.fns
      (lamsRev, fams0, hasApp) = scanFns 0 mod.fns [] [] False
      allLams = reverse lamsRev
      sumClosIds = concatMap (\(_, cs) => concatMap collectClosIdsTyList cs) mod.sums
      fnClosIds  = concatMap (\fg => collectClosIdsTy fg.retTy
                                  ++ concatMap (collectClosIdsTy . Builtin.fst) fg.params
                                  ++ concatMap (collectClosIdsTy . (.ty)) fg.nodes) mod.fns
      fams1 = foldl (\fs, cid => upsertFamily cid id fs) fams0 (sumClosIds ++ fnClosIds)
  in if isNil allLams && not hasApp && isNil fams1
       then (MkDefuncPlan origCnt False [] [] [] [], [], 0)
       else
         let sortedIds = sortDedupNats (map (.closId) fams1)
             nextSumId = foldl (\acc, (sid, _) => if acc <= sid then S sid else acc) 0 mod.sums
             (closToSum, fams2) = assignSums nextSumId sortedIds fams1
             newSums = buildClosureSums sortedIds fams2 allLams closToSum
             plan = MkDefuncPlan origCnt hasApp allLams fams2 sortedIds closToSum
         in (plan, newSums, length newSums)
  where
    scanNodes : Nat -> FnGraph -> List UOpNode ->
                List LambdaSite -> List ClosFamily -> Bool ->
                (List LambdaSite, List ClosFamily, Bool)
    scanNodes _ _ [] lamsRev fams hasApp = (lamsRev, fams, hasApp)
    scanNodes fnIdx fg (nd :: rest) lamsRev fams hasApp =
      case (nd.op, nd.arg) of
        (OpLambda, ArgLambda cid bodyRgn) =>
          case lookupRegion bodyRgn fg.regions of
            Nothing => scanNodes fnIdx fg rest lamsRev fams hasApp
            Just br =>
              let dep    = regionDepth fg bodyRgn
                  nArgs  = if length br.params >= length nd.src then minus (length br.params) (length nd.src) else 0
                  argTys = map (nodeTyOrUnit fg) (takeNat nArgs br.params)
                  capTys = map (nodeTyOrUnit fg) nd.src
                  retInf = inferLambdaRetTy mod fg bodyRgn
                  lamIdx = length lamsRev
                  curCtorId = case lookupFamily cid fams of
                                Nothing  => 0
                                Just fam => length fam.lambdaIndices
                  site   = MkLambdaSite fnIdx cid dep curCtorId 0 nd.nodeId bodyRgn
                             ("__idris_lam_" ++ show fnIdx ++ "_" ++ show nd.nodeId)
                             argTys capTys retInf
                  fams'  = upsertFamily cid (\fam =>
                             { argTys        := case fam.argTys of Just ts => Just ts; Nothing => Just argTys
                             , retTy         := case fam.retTy of Just rt => Just rt; Nothing => retInf
                             , lambdaIndices := fam.lambdaIndices ++ [lamIdx]
                             } fam) fams
              in scanNodes fnIdx fg rest (site :: lamsRev) fams' hasApp
        (OpApply, _) =>
          case nd.src of
            [] => scanNodes fnIdx fg rest lamsRev fams True
            (closU :: argUs) =>
              case lookupNode closU fg.nodes of
                Just cn =>
                  case cn.ty of
                    TClosure cid =>
                      let aTys = map (nodeTyOrUnit fg) argUs
                          fams' = upsertFamily cid (\fam =>
                                    { argTys := case fam.argTys of Just ts => Just ts; Nothing => Just aTys
                                    , retTy  := case fam.retTy of Just rt => Just rt; Nothing => Just nd.ty
                                    } fam) fams
                      in scanNodes fnIdx fg rest lamsRev fams' True
                    _ => scanNodes fnIdx fg rest lamsRev fams True
                Nothing => scanNodes fnIdx fg rest lamsRev fams True
        _ => scanNodes fnIdx fg rest lamsRev fams hasApp

    scanFns : Nat -> List FnGraph -> List LambdaSite -> List ClosFamily -> Bool ->
              (List LambdaSite, List ClosFamily, Bool)
    scanFns _ [] lamsRev fams hasApp = (lamsRev, fams, hasApp)
    scanFns idx (fg :: rest) lamsRev fams hasApp =
      let (l1, f1, a1) = scanNodes idx fg fg.nodes lamsRev fams hasApp
      in scanFns (S idx) rest l1 f1 a1

    assignSums : Nat -> List Nat -> List ClosFamily -> (List (Nat, Nat), List ClosFamily)
    assignSums _ [] fams = ([], fams)
    assignSums nextSid (cid :: rest) fams =
      let fams1 = upsertFamily cid (\f => { sumId := nextSid } f) fams
          (mp, fams2) = assignSums (S nextSid) rest fams1
      in ((cid, nextSid) :: mp, fams2)

    buildClosureSums : List Nat -> List ClosFamily -> List LambdaSite -> List (Nat, Nat) ->
                       List (Nat, List (List Ty))
    buildClosureSums [] _ _ _ = []
    buildClosureSums (cid :: rest) fams lams c2s =
      case lookupFamily cid fams of
        Nothing => buildClosureSums rest fams lams c2s
        Just fam =>
          let ctors = map (\idx => case listNth idx lams of
                                     Just s  => rewriteClosureTyList c2s s.capTys
                                     Nothing => []) fam.lambdaIndices
          in (fam.sumId, ctors) :: buildClosureSums rest fams lams c2s
