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
import UOp.Pass.Layout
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

public export
nodeMapOf : FnGraph -> NatMap UOpNode
nodeMapOf fg = go fg.nodes nmEmpty
  where
    go : List UOpNode -> NatMap UOpNode -> NatMap UOpNode
    go [] acc = acc
    go (nd :: rest) acc = go rest (nmInsert nd.nodeId nd acc)

public export
rgnMapOf : FnGraph -> NatMap RegionNode
rgnMapOf fg = go fg.regions nmEmpty
  where
    go : List RegionNode -> NatMap RegionNode -> NatMap RegionNode
    go [] acc = acc
    go (rn :: rest) acc = go rest (nmInsert rn.rgnId rn acc)

mutual
  public export
  rewriteClosureTyMap : NatMap Nat -> Ty -> Ty
  rewriteClosureTyMap m (TClosure cid) =
    case nmLookup cid m of
      Just sid => TSum sid
      Nothing  => TClosure cid
  rewriteClosureTyMap m (TProd xs)     = TProd (rewriteClosureTyListMap m xs)
  rewriteClosureTyMap m (TArray r a)   = TArray r (rewriteClosureTyMap m a)
  rewriteClosureTyMap m (TLArray r a)  = TLArray r (rewriteClosureTyMap m a)
  rewriteClosureTyMap m (TIORef a)     = TIORef (rewriteClosureTyMap m a)
  rewriteClosureTyMap m (TIOArray a)   = TIOArray (rewriteClosureTyMap m a)
  rewriteClosureTyMap m (TMemo a)      = TMemo (rewriteClosureTyMap m a)
  rewriteClosureTyMap m (THolePtr a)   = THolePtr (rewriteClosureTyMap m a)
  rewriteClosureTyMap _ t              = t

  public export
  rewriteClosureTyListMap : NatMap Nat -> List Ty -> List Ty
  rewriteClosureTyListMap _ []        = []
  rewriteClosureTyListMap m (t :: ts) = rewriteClosureTyMap m t :: rewriteClosureTyListMap m ts

mutual
  collectClosIdsTyAcc : Ty -> NatSet -> NatSet
  collectClosIdsTyAcc (TClosure cid) acc = nsInsert cid acc
  collectClosIdsTyAcc (TProd xs)     acc = collectClosIdsTyListAcc xs acc
  collectClosIdsTyAcc (TArray _ a)   acc = collectClosIdsTyAcc a acc
  collectClosIdsTyAcc (TLArray _ a)  acc = collectClosIdsTyAcc a acc
  collectClosIdsTyAcc (TIORef a)     acc = collectClosIdsTyAcc a acc
  collectClosIdsTyAcc (TIOArray a)   acc = collectClosIdsTyAcc a acc
  collectClosIdsTyAcc (TMemo a)      acc = collectClosIdsTyAcc a acc
  collectClosIdsTyAcc (THolePtr a)   acc = collectClosIdsTyAcc a acc
  collectClosIdsTyAcc _              acc = acc

  collectClosIdsTyListAcc : List Ty -> NatSet -> NatSet
  collectClosIdsTyListAcc []        acc = acc
  collectClosIdsTyListAcc (t :: ts) acc = collectClosIdsTyListAcc ts (collectClosIdsTyAcc t acc)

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
lookupIdMapM : Nat -> NatMap Nat -> Nat
lookupIdMapM x mp = fromMaybe x (nmLookup x mp)

public export
remapArgRegionsM : NatMap RegionId -> ArgPayload -> ArgPayload
remapArgRegionsM rm (ArgRegion r)        = ArgRegion (lookupIdMapM r rm)
remapArgRegionsM rm (ArgJump r)          = ArgJump (lookupIdMapM r rm)
remapArgRegionsM rm (ArgSwitch arms d)   = ArgSwitch (map (\(k, r) => (k, lookupIdMapM r rm)) arms) (lookupIdMapM d rm)
remapArgRegionsM rm (ArgWait r1 r2)      = ArgWait (lookupIdMapM r1 rm) (lookupIdMapM r2 rm)
remapArgRegionsM rm (ArgLambda c r)      = ArgLambda c (lookupIdMapM r rm)
remapArgRegionsM rm (ArgMemoDelay b r)   = ArgMemoDelay b (lookupIdMapM r rm)
remapArgRegionsM rm (ArgArrayBuild rk r) = ArgArrayBuild rk (lookupIdMapM r rm)
remapArgRegionsM rm (ArgRange ax r)      = ArgRange ax (lookupIdMapM r rm)
remapArgRegionsM rm (ArgReduce ac r)     = ArgReduce ac (lookupIdMapM r rm)
remapArgRegionsM rm (ArgArrayUpdate r)   = ArgArrayUpdate (lookupIdMapM r rm)
remapArgRegionsM _  a                    = a

public export
remapArgRegions : List (RegionId, RegionId) -> ArgPayload -> ArgPayload
remapArgRegions rm = remapArgRegionsM (nmFromList rm)

public export
isInSubtree : FnGraph -> RegionId -> RegionId -> Bool
isInSubtree fg start anc = go (S (length fg.regions)) start (rgnMapOf fg)
  where
    go : Nat -> RegionId -> NatMap RegionNode -> Bool
    go Z r _ = r == anc
    go (S k) r rm =
      if r == anc then True
      else case nmLookup r rm of
        Nothing => False
        Just rn => case rn.parent of
          Nothing => False
          Just p  => go k p rm

public export
regionDepthM : Nat -> NatMap RegionNode -> RegionId -> Nat
regionDepthM limit rm start =
  case nmLookup start rm of
    Nothing => 0
    Just rn => go limit rn.parent 0
  where
    go : Nat -> Maybe RegionId -> Nat -> Nat
    go _     Nothing  acc = acc
    go Z     (Just _) acc = acc
    go (S k) (Just p) acc =
      case nmLookup p rm of
        Nothing => S acc
        Just pn => go k pn.parent (S acc)

public export
regionDepth : FnGraph -> RegionId -> Nat
regionDepth fg start = regionDepthM (length fg.regions) (rgnMapOf fg) start

public export
isFnReturningRegionM : Nat -> RegionId -> NatMap RegionNode -> RegionId -> Bool
isFnReturningRegionM limit rootR rm start = go limit start
  where
    go : Nat -> RegionId -> Bool
    go Z _ = False
    go (S k) r =
      case nmLookup r rm of
        Nothing => False
        Just rn =>
          if isValueSubRegion rn.kind then False
          else if r == rootR then True
          else case rn.parent of
            Nothing => False
            Just p  => go k p

public export
isFnReturningRegion : FnGraph -> RegionId -> Bool
isFnReturningRegion fg start = isFnReturningRegionM (S (length fg.regions)) fg.root (rgnMapOf fg) start

inSameValueBodyM : Nat -> NatMap RegionNode -> RegionId -> RegionId -> Bool
inSameValueBodyM limit rm bodyRgn start = go limit start
  where
    go : Nat -> RegionId -> Bool
    go Z _ = False
    go (S k) cur =
      if cur == bodyRgn then True
      else case nmLookup cur rm of
        Nothing => False
        Just cr =>
          if isValueSubRegion cr.kind then False
          else case cr.parent of
            Nothing => False
            Just p  => go k p

inferLambdaRetTyM : StrMap Ty -> Nat -> NatMap UOpNode -> NatMap RegionNode ->
                    List RegionNode -> RegionId -> Maybe Ty
inferLambdaRetTyM fnRets limit nm rm rgns bodyRgn = go rgns Nothing
  where
    go : List RegionNode -> Maybe Ty -> Maybe Ty
    go [] fallback = fallback
    go (rn :: rest) fallback =
      if not (inSameValueBodyM limit rm bodyRgn rn.rgnId)
        then go rest fallback
        else case nmLookup rn.term nm of
          Nothing => go rest fallback
          Just term =>
            case term.op of
              OpReturn =>
                case term.src of
                  [rv] =>
                    case nmLookup rv nm of
                      Just rvNd => Just rvNd.ty
                      Nothing   => Just TUnit
                  _ => Just TUnit
              OpTailCall =>
                let fb' = case (fallback, term.arg) of
                            (Nothing, ArgCall _ nmS) => smLookup nmS fnRets
                            _ => fallback
                in go rest fb'
              _ => go rest fallback

public export
compactFnGraphSets : FnGraph -> NatSet -> NatSet -> FnGraph
compactFnGraphSets fg rmNodeSet rmRgnSet =
  let (rgnMap, newRgnsRev) = buildRgnMap 0 fg.regions nmEmpty []
      (nodeMap, newNodesRev) = buildNodeMap 0 fg.nodes nmEmpty []
      newNodes = map (remapNode rgnMap nodeMap) (reverse newNodesRev)
      newRgns  = map (remapRgn rgnMap nodeMap) (reverse newRgnsRev)
      newRoot  = lookupIdMapM fg.root rgnMap
  in MkFnGraph fg.fnName fg.params fg.retTy newRoot newNodes newRgns
  where
    buildRgnMap : Nat -> List RegionNode -> NatMap RegionId -> List RegionNode ->
                  (NatMap RegionId, List RegionNode)
    buildRgnMap _ [] mp acc = (mp, acc)
    buildRgnMap nextId (rn :: rest) mp acc =
      if nsMember rn.rgnId rmRgnSet then buildRgnMap nextId rest mp acc
      else buildRgnMap (S nextId) rest (nmInsert rn.rgnId nextId mp) (({ rgnId := nextId } rn) :: acc)

    buildNodeMap : Nat -> List UOpNode -> NatMap UOpId -> List UOpNode ->
                   (NatMap UOpId, List UOpNode)
    buildNodeMap _ [] mp acc = (mp, acc)
    buildNodeMap nextId (nd :: rest) mp acc =
      if nsMember nd.nodeId rmNodeSet then buildNodeMap nextId rest mp acc
      else buildNodeMap (S nextId) rest (nmInsert nd.nodeId nextId mp) (({ nodeId := nextId } nd) :: acc)

    remapNode : NatMap RegionId -> NatMap UOpId -> UOpNode -> UOpNode
    remapNode rm nm nd =
      { home := lookupIdMapM nd.home rm
      , src  := map (\s => lookupIdMapM s nm) nd.src
      , arg  := remapArgRegionsM rm nd.arg
      } nd

    remapRgn : NatMap RegionId -> NatMap UOpId -> RegionNode -> RegionNode
    remapRgn rm nm rn =
      { parent := map (\p => lookupIdMapM p rm) rn.parent
      , params := map (\p => lookupIdMapM p nm) (filter (\p => not (nsMember p rmNodeSet)) rn.params)
      , stmts  := map (\s => lookupIdMapM s nm) (filter (\s => not (nsMember s rmNodeSet)) rn.stmts)
      , term   := lookupIdMapM rn.term nm
      } rn

public export
compactFnGraph : FnGraph -> List UOpId -> List RegionId -> FnGraph
compactFnGraph fg rmNodes rmRgns =
  compactFnGraphSets fg (nsFromList rmNodes) (nsFromList rmRgns)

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

insertAllSet : List Nat -> NatSet -> NatSet
insertAllSet [] s = s
insertAllSet (x :: xs) s = insertAllSet xs (nsInsert x s)

buildUsedSet : FnGraph -> NatSet
buildUsedSet fg =
  let s1 = goNodes fg.nodes nsEmpty
  in goRgns fg.regions s1
  where
    goNodes : List UOpNode -> NatSet -> NatSet
    goNodes [] acc = acc
    goNodes (nd :: rest) acc = goNodes rest (insertAllSet nd.src acc)

    goRgns : List RegionNode -> NatSet -> NatSet
    goRgns [] acc = acc
    goRgns (rn :: rest) acc = goRgns rest (nsInsert rn.term acc)

insertRenums : Nat -> List UOpId -> NatMap Nat -> NatMap Nat
insertRenums _ [] mp = mp
insertRenums idx (pid :: rest) mp = insertRenums (S idx) rest (nmInsert pid idx mp)

pruneDeadCapturesStep : FnGraph -> (Bool, FnGraph)
pruneDeadCapturesStep fg =
  let usedSet = buildUsedSet fg
      rMap0   = rgnMapOf fg
      (changed, newNodes, rMap1, deadSet, renumMap) =
        walkNodes usedSet fg.nodes rMap0 False [] nsEmpty nmEmpty
  in if not changed then (False, fg)
     else
       let cleanedNodes = applyClean deadSet renumMap newNodes []
           newRgns = map (\rn => fromMaybe rn (nmLookup rn.rgnId rMap1)) fg.regions
       in (True, { nodes := cleanedNodes, regions := newRgns } fg)
  where
    renumParam : NatMap Nat -> UOpNode -> UOpNode
    renumParam rmap nd =
      case nmLookup nd.nodeId rmap of
        Nothing => nd
        Just idx =>
          case nd.arg of
            ArgParamSlot _ m => { arg := ArgParamSlot idx m } nd
            _ => nd

    applyClean : NatSet -> NatMap Nat -> List UOpNode -> List UOpNode -> List UOpNode
    applyClean _ _ [] acc = reverse acc
    applyClean dSet rMap (nd :: rest) acc =
      if nsMember nd.nodeId dSet then applyClean dSet rMap rest acc
      else applyClean dSet rMap rest (renumParam rMap nd :: acc)

    filterLiveCaps : NatSet -> List (UOpId, UOpId) ->
                     (List UOpId, List UOpId, List UOpId)
    filterLiveCaps _ [] = ([], [], [])
    filterLiveCaps used ((s, p) :: rest) =
      let (liveS, liveP, deadP) = filterLiveCaps used rest
      in if nsMember p used
           then (s :: liveS, p :: liveP, deadP)
           else (liveS, liveP, p :: deadP)

    targetCapRegion : UOpNode -> Maybe (Bool, RegionId)
    targetCapRegion nd =
      case (nd.op, nd.arg) of
        (OpLambda, ArgLambda _ brId)       => Just (False, brId)
        (OpMemoDelay, ArgMemoDelay _ brId) => Just (True, brId)
        _                                  => Nothing

    walkNodes : NatSet -> List UOpNode -> NatMap RegionNode ->
                Bool -> List UOpNode -> NatSet -> NatMap Nat ->
                (Bool, List UOpNode, NatMap RegionNode, NatSet, NatMap Nat)
    walkNodes _ [] rMap ch nodesRev deadS renums = (ch, reverse nodesRev, rMap, deadS, renums)
    walkNodes used (nd :: rest) rMap ch nodesRev deadS renums =
      case (nd.src, targetCapRegion nd) of
        (_ :: _, Just (isMemo, brId)) =>
          case nmLookup brId rMap of
            Nothing => walkNodes used rest rMap ch (nd :: nodesRev) deadS renums
            Just br =>
              let nSrc = length nd.src
                  nPar = length br.params
              in if nPar < nSrc then walkNodes used rest rMap ch (nd :: nodesRev) deadS renums
                 else
                   let capOff = minus nPar nSrc
                   in if isMemo && capOff /= 0
                        then walkNodes used rest rMap ch (nd :: nodesRev) deadS renums
                        else
                          let argPs  = takeNat capOff br.params
                              capPs  = dropNat capOff br.params
                              (liveSrc, liveCapP, deadCapP) = filterLiveCaps used (zipPairs nd.src capPs)
                          in case deadCapP of
                               [] => walkNodes used rest rMap ch (nd :: nodesRev) deadS renums
                               _  =>
                                 let newP = argPs ++ liveCapP
                                     newArg = if isMemo && isNil liveSrc then ArgMemoDelay True brId else nd.arg
                                     nd' = { src := liveSrc, arg := newArg } nd
                                     rMap' = nmInsert brId ({ params := newP } br) rMap
                                     deadS' = insertAllSet deadCapP deadS
                                     renums' = insertRenums 0 newP renums
                                 in walkNodes used rest rMap' True (nd' :: nodesRev) deadS' renums'
        _ => walkNodes used rest rMap ch (nd :: nodesRev) deadS renums

public export
pruneDeadCapturesFn : FnGraph -> FnGraph
pruneDeadCapturesFn fg =
  let edges = totalCaptureEdges fg
  in if edges == 0 then fg else go edges fg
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

defaultFamily : Nat -> ClosFamily
defaultFamily cid = MkClosFamily cid 0 0 ("__idris_apply_clos_" ++ show cid) Nothing Nothing []

nodeTyOrUnitM : NatMap UOpNode -> UOpId -> Ty
nodeTyOrUnitM nm u =
  case nmLookup u nm of
    Just nd => nd.ty
    Nothing => TUnit

fnHasLamOrApply : FnGraph -> Bool
fnHasLamOrApply fg = go fg.nodes
  where
    go : List UOpNode -> Bool
    go [] = False
    go (nd :: rest) = nd.op == OpLambda || nd.op == OpApply || go rest

buildFnRetMap : List FnGraph -> StrMap Ty
buildFnRetMap fns = go fns smEmpty
  where
    go : List FnGraph -> StrMap Ty -> StrMap Ty
    go [] acc = acc
    go (fg :: rest) acc = go rest (smInsert fg.fnName fg.retTy acc)

collectAllClosIdSet : UIRModule -> NatSet
collectAllClosIdSet mod =
  let s1 = goSums mod.sums nsEmpty
  in goFns mod.fns s1
  where
    goCtors : List (List Ty) -> NatSet -> NatSet
    goCtors [] acc = acc
    goCtors (fs :: rest) acc = goCtors rest (collectClosIdsTyListAcc fs acc)

    goSums : List (Nat, List (List Ty)) -> NatSet -> NatSet
    goSums [] acc = acc
    goSums ((_, cs) :: rest) acc = goSums rest (goCtors cs acc)

    goParams : List (Ty, OwnershipMode) -> NatSet -> NatSet
    goParams [] acc = acc
    goParams ((t, _) :: rest) acc = goParams rest (collectClosIdsTyAcc t acc)

    goNodes : List UOpNode -> NatSet -> NatSet
    goNodes [] acc = acc
    goNodes (nd :: rest) acc = goNodes rest (collectClosIdsTyAcc nd.ty acc)

    goFns : List FnGraph -> NatSet -> NatSet
    goFns [] acc = acc
    goFns (fg :: rest) acc =
      let a1 = collectClosIdsTyAcc fg.retTy acc
          a2 = goParams fg.params a1
          a3 = goNodes fg.nodes a2
      in goFns rest a3

public export
collectPlan : UIRModule -> (DefuncPlan, List (Nat, List (List Ty)), Nat)
collectPlan mod =
  let origCnt = length mod.fns
      fnRets  = buildFnRetMap mod.fns
      (lamsRev, lamCnt, famMap0, famCntMap0, hasApp) = scanFns 0 mod.fns fnRets [] 0 nmEmpty nmEmpty False
      allLams = reverse lamsRev
      closIdSet0 = collectAllClosIdSet mod
      closIdSet  = foldl (\s, (cid, _) => nsInsert cid s) closIdSet0 (nmToList famMap0)
      sortedIds  = map Builtin.fst (nmToList closIdSet)
  in if isNil allLams && not hasApp && isNil sortedIds
       then (MkDefuncPlan origCnt False [] [] [] [], [], 0)
       else
         let nextSumId = foldl (\acc, (sid, _) => if acc <= sid then S sid else acc) 0 mod.sums
             (c2sRev, c2sMap, famMap1) = assignSums nextSumId sortedIds famMap0 [] nmEmpty
             closToSum = reverse c2sRev
             lamsMap   = nmFromIndexed 0 allLams
             famsList  = finalizeFams sortedIds famMap1
             newSums   = buildClosureSums famsList lamsMap c2sMap
             plan = MkDefuncPlan origCnt hasApp allLams famsList sortedIds closToSum
         in (plan, newSums, length newSums)
  where
    scanNodes : Nat -> FnGraph -> StrMap Ty -> Nat -> NatMap UOpNode -> NatMap RegionNode ->
                List UOpNode -> List LambdaSite -> Nat ->
                NatMap ClosFamily -> NatMap Nat -> Bool ->
                (List LambdaSite, Nat, NatMap ClosFamily, NatMap Nat, Bool)
    scanNodes _ _ _ _ _ _ [] lamsRev lamCnt fams fCnts hasApp = (lamsRev, lamCnt, fams, fCnts, hasApp)
    scanNodes fnIdx fg fnRets rgnLim nm rm (nd :: rest) lamsRev lamCnt fams fCnts hasApp =
      case (nd.op, nd.arg) of
        (OpLambda, ArgLambda cid bodyRgn) =>
          case nmLookup bodyRgn rm of
            Nothing => scanNodes fnIdx fg fnRets rgnLim nm rm rest lamsRev lamCnt fams fCnts hasApp
            Just br =>
              let dep    = regionDepthM rgnLim rm bodyRgn
                  nSrc   = length nd.src
                  nPar   = length br.params
                  nArgs  = if nPar >= nSrc then minus nPar nSrc else 0
                  argTys = map (nodeTyOrUnitM nm) (takeNat nArgs br.params)
                  capTys = map (nodeTyOrUnitM nm) nd.src
                  retInf = inferLambdaRetTyM fnRets (S rgnLim) nm rm fg.regions bodyRgn
                  curCtorId = fromMaybe 0 (nmLookup cid fCnts)
                  site   = MkLambdaSite fnIdx cid dep curCtorId 0 nd.nodeId bodyRgn
                             ("__idris_lam_" ++ show fnIdx ++ "_" ++ show nd.nodeId)
                             argTys capTys retInf
                  fam0   = fromMaybe (defaultFamily cid) (nmLookup cid fams)
                  fam'   = { argTys        := case fam0.argTys of Just ts => Just ts; Nothing => Just argTys
                           , retTy         := case fam0.retTy of Just rt => Just rt; Nothing => retInf
                           , lambdaIndices := lamCnt :: fam0.lambdaIndices
                           } fam0
                  fams'  = nmInsert cid fam' fams
                  fCnts' = nmInsert cid (S curCtorId) fCnts
              in scanNodes fnIdx fg fnRets rgnLim nm rm rest (site :: lamsRev) (S lamCnt) fams' fCnts' hasApp
        (OpApply, _) =>
          case nd.src of
            [] => scanNodes fnIdx fg fnRets rgnLim nm rm rest lamsRev lamCnt fams fCnts True
            (closU :: argUs) =>
              case nmLookup closU nm of
                Just cn =>
                  case cn.ty of
                    TClosure cid =>
                      let aTys = map (nodeTyOrUnitM nm) argUs
                          fam0 = fromMaybe (defaultFamily cid) (nmLookup cid fams)
                          fam' = { argTys := case fam0.argTys of Just ts => Just ts; Nothing => Just aTys
                                 , retTy  := case fam0.retTy of Just rt => Just rt; Nothing => Just nd.ty
                                 } fam0
                          fams' = nmInsert cid fam' fams
                      in scanNodes fnIdx fg fnRets rgnLim nm rm rest lamsRev lamCnt fams' fCnts True
                    _ => scanNodes fnIdx fg fnRets rgnLim nm rm rest lamsRev lamCnt fams fCnts True
                Nothing => scanNodes fnIdx fg fnRets rgnLim nm rm rest lamsRev lamCnt fams fCnts True
        _ => scanNodes fnIdx fg fnRets rgnLim nm rm rest lamsRev lamCnt fams fCnts hasApp

    scanFns : Nat -> List FnGraph -> StrMap Ty -> List LambdaSite -> Nat ->
              NatMap ClosFamily -> NatMap Nat -> Bool ->
              (List LambdaSite, Nat, NatMap ClosFamily, NatMap Nat, Bool)
    scanFns _ [] _ lamsRev lamCnt fams fCnts hasApp = (lamsRev, lamCnt, fams, fCnts, hasApp)
    scanFns idx (fg :: rest) fnRets lamsRev lamCnt fams fCnts hasApp =
      if not (fnHasLamOrApply fg)
        then scanFns (S idx) rest fnRets lamsRev lamCnt fams fCnts hasApp
        else
          let nm = nodeMapOf fg
              rm = rgnMapOf fg
              rLim = length fg.regions
              (l1, c1, f1, fc1, a1) = scanNodes idx fg fnRets rLim nm rm fg.nodes lamsRev lamCnt fams fCnts hasApp
          in scanFns (S idx) rest fnRets l1 c1 f1 fc1 a1

    assignSums : Nat -> List Nat -> NatMap ClosFamily -> List (Nat, Nat) -> NatMap Nat ->
                 (List (Nat, Nat), NatMap Nat, NatMap ClosFamily)
    assignSums _ [] fams c2sRev c2sM = (c2sRev, c2sM, fams)
    assignSums nextSid (cid :: rest) fams c2sRev c2sM =
      let fam0  = fromMaybe (defaultFamily cid) (nmLookup cid fams)
          fams1 = nmInsert cid ({ sumId := nextSid } fam0) fams
      in assignSums (S nextSid) rest fams1 ((cid, nextSid) :: c2sRev) (nmInsert cid nextSid c2sM)

    finalizeFams : List Nat -> NatMap ClosFamily -> List ClosFamily
    finalizeFams [] _ = []
    finalizeFams (cid :: rest) fams =
      case nmLookup cid fams of
        Nothing  => finalizeFams rest fams
        Just fam => ({ lambdaIndices := reverse fam.lambdaIndices } fam) :: finalizeFams rest fams

    buildClosureSums : List ClosFamily -> NatMap LambdaSite -> NatMap Nat ->
                       List (Nat, List (List Ty))
    buildClosureSums [] _ _ = []
    buildClosureSums (fam :: rest) lamsM c2sM =
      let ctors = map (\idx => case nmLookup idx lamsM of
                                 Just s  => rewriteClosureTyListMap c2sM s.capTys
                                 Nothing => []) fam.lambdaIndices
      in (fam.sumId, ctors) :: buildClosureSums rest lamsM c2sM
