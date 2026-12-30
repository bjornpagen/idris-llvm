-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep.Pull

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.DPair
import Data.Maybe
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Op
import UOp.Pass.Inline.Graph
import UOp.Pass.Inline.Util
import UOp.Pass.Layout.Representation
import UOp.Pass.Sweep.Definitions
import public UOp.Pass.Sweep.Index
import UOp.Props
import UOp.Typed
import UOp.Types

%hide UOp.Arena.before
%hide Prelude.(>>)
%default total

public export
arrayMutationOp : Op -> Bool
arrayMutationOp OpExchange = True
arrayMutationOp OpArrayUpdate = True
arrayMutationOp _ = False

public export
isArrayMutation : UOpNode -> Bool
isArrayMutation nd = arrayMutationOp nd.op

public export
data PullLookupError
  = ErrMissingBuildBody UOpId RegionId
  | ErrMissingBuildTerm UOpId RegionId UOpId
  | ErrPullSubstUnresolved UOpId
  | ErrPullNoDecrease Nat Nat
  | ErrPullSignatureChanged FnId
  | ErrPullTableInvalid String

public export
Eq PullLookupError where
  ErrMissingBuildBody a r1 == ErrMissingBuildBody b r2 = a == b && r1 == r2
  ErrMissingBuildTerm a r1 t1 == ErrMissingBuildTerm b r2 t2 = a == b && r1 == r2 && t1 == t2
  ErrPullSubstUnresolved a == ErrPullSubstUnresolved b = a == b
  ErrPullNoDecrease a1 b1 == ErrPullNoDecrease a2 b2 = a1 == a2 && b1 == b2
  ErrPullSignatureChanged a == ErrPullSignatureChanged b = a == b
  ErrPullTableInvalid a == ErrPullTableInvalid b = a == b
  _ == _ = False

public export
Show PullLookupError where
  show (ErrMissingBuildBody p r) = "missing build body region " ++ show r ++ " for producer " ++ show p
  show (ErrMissingBuildTerm p r t) = "missing terminator " ++ show t ++ " in body region " ++ show r ++ " for producer " ++ show p
  show (ErrPullSubstUnresolved u) = "unresolved substitution for " ++ show u
  show (ErrPullNoDecrease after before) = "pull fusion did not reduce live builds: " ++ show after ++ " >= " ++ show before
  show (ErrPullSignatureChanged fn) = "pull fusion altered signature of function " ++ show fn
  show (ErrPullTableInvalid msg) = "invalid pull edit table: " ++ msg

public export
data ArrayResidualReason
  = ResidualMultiUse Nat
  | ResidualNoIndexConsumer
  | ResidualRepeatingOrUnrelatedHome
  | ResidualNonEmptyBody
  | ResidualNonReturnTerm
  | ResidualManagedNonImmortal
  | ResidualExtentUnproven
  | ResidualAxisUnbound

public export
Eq ArrayResidualReason where
  ResidualMultiUse a == ResidualMultiUse b = a == b
  ResidualNoIndexConsumer == ResidualNoIndexConsumer = True
  ResidualRepeatingOrUnrelatedHome == ResidualRepeatingOrUnrelatedHome = True
  ResidualNonEmptyBody == ResidualNonEmptyBody = True
  ResidualNonReturnTerm == ResidualNonReturnTerm = True
  ResidualManagedNonImmortal == ResidualManagedNonImmortal = True
  ResidualExtentUnproven == ResidualExtentUnproven = True
  ResidualAxisUnbound == ResidualAxisUnbound = True
  _ == _ = False

public export
record PullCandidate where
  constructor MkPullCandidate
  access   : UOpNode
  producer : UOpNode
  body     : RegionNode
  term     : UOpNode
  retVal   : UOpId
  bindings : List (UOpId, UOpId)

public export
data PullDecision : (0 prod : UOpNode) -> Type where
  CanFusePull   : (cand : PullCandidate) -> (0 sameProd : cand.producer = prod) -> PullDecision prod
  MustKeepPull  : ArrayResidualReason -> PullDecision prod
  PullMalformed : PullLookupError -> PullDecision prod

public export
record PurePullIndex where
  constructor MkPurePullIndex
  nodeMap   : SumTree UOpNode
  rgnMap    : SumTree RegionNode
  useMap    : SumTree Nat
  idxMap    : SumTree UOpNode
  boundMap  : SumTree UOpId
  rgnCount  : Nat
  nodeCount : Nat

public export
bindParamsPure : SumTree RegionNode -> RegionId -> List UOpId -> SumTree UOpId -> SumTree UOpId
bindParamsPure rgnMap rid exts bm = case stLookup rid.ordinal rgnMap of
  Nothing   => bm
  Just body => foldl (\acc, (iv, ext) => stInsert iv.ordinal ext acc) bm (zip body.params exts)

public export
recordDomainPure : SumTree RegionNode -> SumTree UOpId -> UOpNode -> SumTree UOpId
recordDomainPure rgnMap bm nd = case (nd.instr, nd.src) of
  (InstRange _ body, [ext])       => bindParamsPure rgnMap body [ext] bm
  (InstReduce _ _ body, [ext, _]) => bindParamsPure rgnMap body [ext] bm
  (InstArrayBuild _ body, exts)   => bindParamsPure rgnMap body exts bm
  (InstGuard g _ _, xs) => case guardCondition g xs of
    Just (Guarded _ (SignedIndexBelow ext) _) => stInsert nd.nodeId.ordinal ext bm
    _ => bm
  _ => bm

public export
addPullIndexNode : SumTree RegionNode ->
                   (SumTree UOpNode, SumTree Nat, SumTree UOpNode, SumTree UOpId) ->
                   UOpNode ->
                   (SumTree UOpNode, SumTree Nat, SumTree UOpNode, SumTree UOpId)
addPullIndexNode rm (nm, um, im, bm) nd =
  let nm' = stInsert nd.nodeId.ordinal nd nm
      um' = foldl (\tbl, u => stInsertWith plus u.ordinal 1 tbl) um nd.src
      im' = case (nd.op, nd.src) of
              (OpArrayIndex, prodId :: _) => stInsert prodId.ordinal nd im
              _ => im
      bm' = recordDomainPure rm bm nd
  in (nm', um', im', bm')

public export
buildPullIndex : FnGraph -> PurePullIndex
buildPullIndex fg =
  let rm = foldl (\tbl, r => stInsert r.rgnId.ordinal r tbl) STLeaf fg.regions
      (nm, um, im, bm) = foldl (addPullIndexNode rm) (STLeaf, STLeaf, STLeaf, STLeaf) fg.nodes
  in MkPurePullIndex nm rm um im bm (length fg.regions) (length fg.nodes)

public export
pullLiteral : PurePullIndex -> UOpId -> Maybe Integer
pullLiteral idx u = stLookup u.ordinal idx.nodeMap >>= extentLiteralVal

pullUpper : PurePullIndex -> UOpId -> Maybe Integer
pullUpper idx u = case stLookup u.ordinal idx.boundMap of
  Just len => map (subtract 1) (pullLiteral idx len)
  Nothing  => case stLookup u.ordinal idx.nodeMap of
    Nothing => Nothing
    Just nd => case nd.instr of
      InstGuard g _ _ => case guardCondition g nd.src of
        Just (Guarded _ (SignedSliceWithin _ len) _) => pullLiteral idx len
        _ => Nothing
      _ => extentLiteralVal nd

pullBinding : PurePullIndex -> UOpId -> UOpId -> UOpId -> Maybe (UOpId, UOpId)
pullBinding idx p i e =
  let bound = stLookup i.ordinal idx.boundMap
  in if bound == Just e then Just (p, i)
     else do
       k <- pullLiteral idx e
       let ok = case bound of
                  Just len => maybe False (<= k) (pullUpper idx len)
                  Nothing  => maybe False (\v => 0 <= v && v < k) (pullLiteral idx i)
       if ok then Just (p, i) else Nothing

pullBindAxes : PurePullIndex -> Nat -> List UOpId -> List UOpId -> List UOpId -> Maybe (List (UOpId, UOpId))
pullBindAxes _   Z      []        []        []        = Just []
pullBindAxes idx (S rk) (p :: ps) (i :: is) (e :: es) = do
  pair <- pullBinding idx p i e
  map (pair ::) (pullBindAxes idx rk ps is es)
pullBindAxes _   _      _         _         _         = Nothing

mutual
  droppableDeps : Nat -> SumTree UOpNode -> SumTree Bool -> List UOpId -> (Bool, SumTree Bool)
  droppableDeps _ _ memo [] = (True, memo)
  droppableDeps k nodeMap memo (u :: us) =
    let (ok, memo1) = droppableDep k nodeMap memo u
    in if ok then droppableDeps k nodeMap memo1 us else (False, memo1)

  droppableDep : Nat -> SumTree UOpNode -> SumTree Bool -> UOpId -> (Bool, SumTree Bool)
  droppableDep Z _ memo _ = (False, memo)
  droppableDep (S k) nodeMap memo u = case stLookup u.ordinal memo of
    Just ok => (ok, memo)
    Nothing => case stLookup u.ordinal nodeMap of
      Nothing => (True, stInsert u.ordinal True memo)
      Just nd =>
        if not (floatingRecipe nd) then (True, stInsert u.ordinal True memo)
        else if not (nodeDroppable nd) then (False, stInsert u.ordinal False memo)
        else let (ok, memo1) = droppableDeps k nodeMap memo nd.src
             in (ok, stInsert u.ordinal ok memo1)

droppableTree : Nat -> SumTree UOpNode -> Bool -> UOpId -> Bool
droppableTree budget nodeMap isManaged v = case stLookup v.ordinal nodeMap of
  Nothing => not isManaged
  Just vn =>
    let rootOk = if isManaged then isImmortalVal vn else nodeDroppable vn
    in rootOk && (not (floatingRecipe vn) || fst (droppableDeps budget nodeMap STLeaf vn.src))

noBarrierBetween : PurePullIndex -> RegionId -> UOpId -> UOpId -> Bool
noBarrierBetween idx home prodId accessId = case stLookup home.ordinal idx.rgnMap of
  Nothing => False
  Just rn => scan False rn.stmts
  where
    scan : Bool -> List UOpId -> Bool
    scan _ [] = False
    scan False (u :: us) =
      if u == prodId then scan True us
      else if u == accessId then False
      else scan False us
    scan True (u :: us) =
      if u == accessId then True
      else case stLookup u.ordinal idx.nodeMap of
        Just nd => nodeDroppable nd && not (instrInvalidatesHeapReads nd.instr) && scan True us
        Nothing => False

public export
classifyPullFrom : PurePullIndex -> (prod : UOpNode) -> PullDecision prod
classifyPullFrom idx prod =
  let InstArrayBuild rank rid = prod.instr | _ => MustKeepPull ResidualNoIndexConsumer
      uCnt = fromMaybe 0 (stLookup prod.nodeId.ordinal idx.useMap)
  in if uCnt /= 1 then MustKeepPull (ResidualMultiUse uCnt)
     else case stLookup prod.nodeId.ordinal idx.idxMap of
       Nothing => MustKeepPull ResidualNoIndexConsumer
       Just c  => case (c.op, c.src) of
         (OpArrayIndex, p :: args) =>
           if p /= prod.nodeId then MustKeepPull ResidualNoIndexConsumer
           else if c.home /= prod.home || idx.rgnCount == 0 || not (noBarrierBetween idx prod.home prod.nodeId c.nodeId)
             then MustKeepPull ResidualRepeatingOrUnrelatedHome
           else case stLookup rid.ordinal idx.rgnMap of
             Nothing   => PullMalformed (ErrMissingBuildBody prod.nodeId rid)
             Just body => case (body.stmts, body.decls) of
               ([], []) => case stLookup body.term.ordinal idx.nodeMap of
                 Nothing   => PullMalformed (ErrMissingBuildTerm prod.nodeId rid body.term)
                 Just term => case (term.instr, term.src) of
                   (InstReturn, [v]) =>
                     let immOk = droppableTree (S idx.nodeCount) idx.nodeMap (isManagedTy c.ty) v
                     in if not immOk then MustKeepPull ResidualManagedNonImmortal
                        else if not (fitsExtents (pullUpper idx) (denseArrayLimit rank (tySize c.ty)) prod.src)
                          then MustKeepPull ResidualExtentUnproven
                        else case pullBindAxes idx rank body.params args prod.src of
                          Nothing       => MustKeepPull ResidualAxisUnbound
                          Just bindings => CanFusePull (MkPullCandidate c prod body term v bindings) Refl
                   _ => MustKeepPull ResidualNonReturnTerm
               _ => MustKeepPull ResidualNonEmptyBody
         _ => MustKeepPull ResidualNoIndexConsumer

public export
classifyPull : FnGraph -> (prod : UOpNode) -> PullDecision prod
classifyPull fg = classifyPullFrom (buildPullIndex fg)

public export
countBuilds : FnGraph -> Nat
countBuilds fg = count (\nd => nd.op == OpArrayBuild) fg.nodes

public export
0 FnArrayComplete : FnGraph -> List UOpId -> Type
FnArrayComplete fg liveMuts =
  ( All (\nd => nd.op = OpArrayBuild -> (why : ArrayResidualReason ** classifyPull fg nd = MustKeepPull why)) fg.nodes
  , All (\nd => isArrayMutation nd = True -> Elem nd.nodeId liveMuts) fg.nodes )

public export
0 mutationIds : List UOpNode -> List UOpId
mutationIds xs = map (.nodeId) (filter isArrayMutation xs)

-- Mutation evidence is determined by the exact surviving graph. It needs no
-- second table keyed by function, or mutable-state scan in the worker.
export
0 mutationSites : (xs : List UOpNode) ->
                  All (\nd => isArrayMutation nd = True -> Elem nd.nodeId (mutationIds xs)) xs
mutationSites [] = []
mutationSites (nd :: ns) with (isArrayMutation nd) proof eq
  _ | True  = (\_ => Here) :: All.mapProperty (\p, m => There (p m)) (mutationSites ns)
  _ | False = (\m => absurd (trans (sym eq) m)) :: mutationSites ns

public export
0 CompleteArrayFn : FnGraph -> Type
CompleteArrayFn f = FnArrayComplete f (mutationIds f.nodes)

public export
0 ArrayPhaseComplete : UIRModule -> Type
ArrayPhaseComplete m = All CompleteArrayFn m.fns

public export
record PullEditTable where
  constructor MkPullEditTable
  substMap : SumTree UOpId
  -- Only a retired body has a new home. Its entry records both facts.
  moveMap  : SumTree RegionId
  remNodes : SumTree ()

public export
pullResolve : PullEditTable -> UOpId -> UOpId
pullResolve tbl u = fromMaybe u (stLookup u.ordinal tbl.substMap)

public export
pullMove : PullEditTable -> RegionId -> RegionId
pullMove tbl r = fromMaybe r (stLookup r.ordinal tbl.moveMap)

public export
isRemNode : PullEditTable -> UOpId -> Bool
isRemNode tbl u = isJust (stLookup u.ordinal tbl.remNodes)

public export
isRemRgn : PullEditTable -> RegionId -> Bool
isRemRgn tbl r = isJust (stLookup r.ordinal tbl.moveMap)

public export
candRetiredNodes : List PullCandidate -> List UOpId
candRetiredNodes [] = []
candRetiredNodes (c :: cs) = c.access.nodeId :: c.producer.nodeId :: c.body.term :: candRetiredNodes cs

public export
candRetiredRgns : List PullCandidate -> List RegionId
candRetiredRgns [] = []
candRetiredRgns (c :: cs) = c.body.rgnId :: candRetiredRgns cs

public export
0 BindPairOk : PullEditTable -> (UOpId, UOpId) -> Type
BindPairOk tbl (p, i) = (isRemNode tbl p = True, pullResolve tbl p = pullResolve tbl i)

public export
0 CandExact : PullEditTable -> PullCandidate -> Type
CandExact tbl c =
  ( isRemNode tbl c.access.nodeId = True
  , isRemNode tbl c.producer.nodeId = True
  , isRemNode tbl c.body.term = True
  , isRemRgn tbl c.body.rgnId = True
  , pullMove tbl c.body.rgnId = c.producer.home
  , All (BindPairOk tbl) c.bindings
  , pullResolve tbl c.access.nodeId = pullResolve tbl c.retVal )

public export
record ValidPullTable (0 before, after : FnGraph) (0 cands : List PullCandidate) (0 tbl : PullEditTable) where
  constructor MkValidPullTable
  0 noExtraNodeRem   : All (\nd => isRemNode tbl nd.nodeId = True -> Elem nd.nodeId (candRetiredNodes cands)) before.nodes
  0 noExtraRgnRem    : All (\rn => isRemRgn tbl rn.rgnId = True -> Elem rn.rgnId (candRetiredRgns cands)) before.regions
  0 keepSurvNodeId   : All (\nd => isRemNode tbl nd.nodeId = False -> stLookup nd.nodeId.ordinal tbl.substMap = Nothing) before.nodes
  0 keepSurvFormalId : All (\rn => isRemRgn tbl rn.rgnId = False ->
                         All (\a => (isRemNode tbl a.argId = False, stLookup a.argId.ordinal tbl.substMap = Nothing)) rn.args) before.regions
  0 candsExact       : All (CandExact tbl) cands
  0 substTargetsDef  : MapAll (\_, u => DefIn after u) tbl.substMap

lookupElemInMap : DecEq a => (0 xs : List a) -> (a -> Nat) -> SumTree (Subset a (\y => Elem y xs)) -> (x : a) -> Maybe (Subset () (\_ => Elem x xs))
lookupElemInMap _ keyOf tbl x = case stLookup (keyOf x) tbl of
  Nothing => Nothing
  Just (Element y el) => case decEq y x of
    Yes Refl => Just (Element () el)
    No _     => Nothing

foldMembers : (xs : List a) -> ((x : a) -> (0 el : Elem x xs) -> b -> b) -> b -> b
foldMembers xs step initial = go xs (allElemSelf xs) initial
  where
    go : (ys : List a) -> (0 sub : All (\y => Elem y xs) ys) -> b -> b
    go [] [] acc = acc
    go (x :: ys) (el :: rest) acc = go ys rest (step x el acc)

indexAfterDefs : (after : FnGraph) -> SumTree (DefSite after)
indexAfterDefs after =
  foldMembers after.regions (\r, pr, acc =>
    foldMembers r.args (\a, pa, m => stInsert a.argId.ordinal (MkDefSite a.argId (InFormal r pr a pa Refl)) m) acc)
    (foldMembers after.nodes (\n, pn, m => stInsert n.nodeId.ordinal (MkDefSite n.nodeId (InNode n pn Refl)) m) STLeaf)

checkNone : (m : Maybe a) -> Maybe (Subset () (\_ => m = Nothing))
checkNone Nothing = Just (Element () Refl)
checkNone (Just _) = Nothing

checkCandExact : (tbl : PullEditTable) -> (c : PullCandidate) -> Maybe (Subset () (\_ => CandExact tbl c))
checkCandExact tbl c = do
  Yes hAcc <- pure (decEq (isRemNode tbl c.access.nodeId) True) | No _ => Nothing
  Yes hPrd <- pure (decEq (isRemNode tbl c.producer.nodeId) True) | No _ => Nothing
  Yes hTrm <- pure (decEq (isRemNode tbl c.body.term) True) | No _ => Nothing
  Yes hRgn <- pure (decEq (isRemRgn tbl c.body.rgnId) True) | No _ => Nothing
  Yes hMov <- pure (decEq (pullMove tbl c.body.rgnId) c.producer.home) | No _ => Nothing
  Element () hBnd <- checkAll0 (\(p, i) => case (decEq (isRemNode tbl p) True, decEq (pullResolve tbl p) (pullResolve tbl i)) of
                                  (Yes hp, Yes heq) => Just (Element () (hp, heq))
                                  _ => Nothing) c.bindings
  Yes hRet <- pure (decEq (pullResolve tbl c.access.nodeId) (pullResolve tbl c.retVal)) | No _ => Nothing
  pure (Element () (hAcc, hPrd, hTrm, hRgn, hMov, hBnd, hRet))

export
checkValidPullTableAt : (before : FnGraph) -> (cands : List PullCandidate) -> (tbl : PullEditTable) ->
                        (after : FnGraph) ->
                        Either PullLookupError (Subset () (\_ => ValidPullTable before after cands tbl))
checkValidPullTableAt before cands tbl after = do
  let retNMap = indexElemMap (candRetiredNodes cands) (.ordinal)
      retRMap = indexElemMap (candRetiredRgns cands) (.ordinal)
      afterDefMap = indexAfterDefs after
  Element () nRem <- maybe (Left (ErrPullTableInvalid "extra removed node")) Right $
            checkAll0 (\nd => case decEq (isRemNode tbl nd.nodeId) True of
              No bad => Just (Element () (\eq => absurd (bad eq)))
              Yes _  => map (\(Element () el) => Element () (\_ => el)) (lookupElemInMap (candRetiredNodes cands) (.ordinal) retNMap nd.nodeId)) before.nodes
  Element () rRem <- maybe (Left (ErrPullTableInvalid "extra removed region")) Right $
            checkAll0 (\rn => case decEq (isRemRgn tbl rn.rgnId) True of
              No bad => Just (Element () (\eq => absurd (bad eq)))
              Yes _  => map (\(Element () el) => Element () (\_ => el)) (lookupElemInMap (candRetiredRgns cands) (.ordinal) retRMap rn.rgnId)) before.regions
  Element () keepN <- maybe (Left (ErrPullTableInvalid "surviving node remapped")) Right $
             checkAll0 (\nd => case decEq (isRemNode tbl nd.nodeId) False of
               No bad => Just (Element () (\eq => absurd (bad eq)))
               Yes _  => map (\(Element () prf) => Element () (\_ => prf)) (checkNone (stLookup nd.nodeId.ordinal tbl.substMap))) before.nodes
  Element () keepF <- maybe (Left (ErrPullTableInvalid "surviving formal remapped or removed")) Right $
             checkAll0 (\rn => case decEq (isRemRgn tbl rn.rgnId) False of
               No bad => Just (Element () (\eq => absurd (bad eq)))
               Yes _  => map (\(Element () ps) => Element () (\_ => ps)) (checkAll0 (\a =>
                 case (decEq (isRemNode tbl a.argId) False, checkNone (stLookup a.argId.ordinal tbl.substMap)) of
                   (Yes nr, Just (Element () ns)) => Just (Element () (nr, ns))
                   _ => Nothing) rn.args)) before.regions
  Element () cEx <- maybe (Left (ErrPullTableInvalid "candidate table mismatch")) Right $
           checkAll0 (checkCandExact tbl) cands
  Element () sDef <- maybe (Left (ErrPullTableInvalid "subst target missing in after")) Right $
            checkMap0 {p = \_, v => DefIn after v} (\_, v => case stLookup v.ordinal afterDefMap of
              Nothing => Nothing
              Just (MkDefSite u d) => case decEq u v of
                No _ => Nothing
                Yes Refl => Just (Element () d)) tbl.substMap
  Right (Element () (MkValidPullTable nRem rRem keepN keepF cEx sDef))

-- Keep evidence alongside the list so the selector, table builder and
-- signature check all consume the very same candidates.
public export
0 VerifiedPull : FnGraph -> PurePullIndex -> PullCandidate -> Type
VerifiedPull fg idx c =
  (Elem c.producer fg.nodes, classifyPullFrom idx c.producer = CanFusePull c Refl)

public export
data ScanOut : (0 fg : FnGraph) -> (0 idx : PurePullIndex) -> (0 xs : List UOpNode) -> Type where
  ScanErr  : PullLookupError -> ScanOut fg idx xs
  ScanKeep : (0 kept : All (\nd => nd.op = OpArrayBuild -> (why : ArrayResidualReason ** classifyPullFrom idx nd = MustKeepPull why)) xs) ->
             ScanOut fg idx xs
  ScanFuse : (cands : List PullCandidate) ->
             (0 verified : All (VerifiedPull fg idx) cands) ->
             (0 nonEmpty : NonEmpty cands) ->
             ScanOut fg idx xs

0 mkVerified : {0 fg0 : FnGraph} -> {0 idx : PurePullIndex} -> {0 nd : UOpNode} ->
             (c : PullCandidate) -> (0 same : c.producer = nd) ->
             (0 el : Elem nd fg0.nodes) ->
             (0 eq : classifyPullFrom idx nd = CanFusePull c same) ->
             VerifiedPull fg0 idx c
mkVerified c Refl el eq = (el, eq)

scanBuild : {0 rest : List UOpNode} -> (0 fg0 : FnGraph) -> (idx : PurePullIndex) ->
            (nd : UOpNode) -> (0 el : Elem nd fg0.nodes) ->
            (dec : PullDecision nd) -> (0 eq : classifyPullFrom idx nd = dec) ->
            ScanOut fg0 idx rest -> ScanOut fg0 idx (nd :: rest)
scanBuild _ _ _ _ _ _ (ScanErr err) = ScanErr err
scanBuild fg0 idx nd el dec eq (ScanFuse cs verified ne) = case dec of
  PullMalformed err => ScanErr err
  MustKeepPull _ => ScanFuse cs verified ne
  CanFusePull c same => ScanFuse (c :: cs) (mkVerified {fg0} {idx} c same el eq :: verified) IsNonEmpty
scanBuild fg0 idx nd el dec eq (ScanKeep ks) = case dec of
  PullMalformed err => ScanErr err
  MustKeepPull why => ScanKeep ((\_ => (why ** eq)) :: ks)
  CanFusePull c same => ScanFuse [c] [mkVerified {fg0} {idx} c same el eq] IsNonEmpty

export
scanNodes : (0 fg0 : FnGraph) -> (idx : PurePullIndex) ->
            (xs : List UOpNode) -> (0 sub : All (\nd => Elem nd fg0.nodes) xs) ->
            ScanOut fg0 idx xs
scanNodes _ _ [] [] = ScanKeep []
scanNodes fg0 idx (nd :: rest) (el :: subRest) =
  scanBuild fg0 idx nd el (classifyPullFrom idx nd) Refl (scanNodes fg0 idx rest subRest)

export
buildPullTable : (fg0 : FnGraph) -> List PullCandidate -> ST s (Either PullLookupError PullEditTable)
buildPullTable fg0 ps = do
  let nCap = definitionCapacity fg0
      mMap = foldl (\tbl, p => stInsert p.body.rgnId.ordinal p.producer.home tbl) STLeaf ps
  subst <- newSTNatMap nCap
  vis <- newSTBitSet nCap
  rnRef <- newSTRef (the (SumTree ()) STLeaf)
  forEachST ps (\p => do
    forEachST p.bindings (\(u, v) => do
      insertNatMap subst u v
      modifySTRef rnRef (stInsert u.ordinal ()))
    v <- lookupNatMapOr subst p.retVal p.retVal
    insertNatMap subst p.access.nodeId v
    forEachST [p.access.nodeId, p.producer.nodeId, p.body.term] (\x =>
      modifySTRef rnRef (stInsert x.ordinal ())))
  -- All edges are installed. Record each surviving root at the point of
  -- validation, checking every access before the first binding.
  remNodes <- readSTRef rnRef
  roots <- newSTRef (the (SumTree UOpId) STLeaf)
  let alive = \u => pure (isNothing (stLookup u.ordinal remNodes))
      resolve = \u => do
        Just t <- resolveSubstCapST nCap subst vis alive u | Nothing => pure False
        modifySTRef roots (stInsert u.ordinal t)
        pure True
  Nothing <- findFirstBadST (\p => map not (resolve p.access.nodeId)) ps
    | Just p => pure (Left (ErrPullSubstUnresolved p.access.nodeId))
  Nothing <- findFirstBadST (\p => map not (allListST (resolve . Builtin.fst) p.bindings)) ps
    | Just p => pure (Left (ErrPullSubstUnresolved p.producer.nodeId))
  pure (Right (MkPullEditTable !(readSTRef roots) mMap remNodes))
  where
    findFirstBadST : (a -> ST s Bool) -> List a -> ST s (Maybe a)
    findFirstBadST _ [] = pure Nothing
    findFirstBadST p (x :: xs) = ifST !(p x) (pure (Just x)) (findFirstBadST p xs)
