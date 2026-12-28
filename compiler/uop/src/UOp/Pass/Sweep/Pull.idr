-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Sweep.Pull

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.DPair
import Data.Maybe
import Decidable.Equality
import UOp.Arena
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Eval
import UOp.Proofs.Eval
import UOp.Proofs.Pass.Sweep
import UOp.Bits
import UOp.ExtSym
import Data.Vect
import UOp.Pass.Layout
import Linear.ST
import UOp.Pass.Inline.Graph
import UOp.Pass.Sweep.Definitions
import UOp.Pass.Inline.Util
import public UOp.Pass.Sweep.Index

%hide UOp.Arena.before
%hide UOp.Eval.place
%hide UOp.Eval.plain
%hide Data.Vect.length
%hide Prelude.(>>)
%default total

public export
isRepeatingRegion : RegionKind -> Bool
isRepeatingRegion RgnRangeBody  = True
isRepeatingRegion RgnReduceBody = True
isRepeatingRegion RgnArrayBody  = True
isRepeatingRegion _             = False

public export
isArrayMutation : UOpNode -> Bool
isArrayMutation nd = nd.op == OpExchange || nd.op == OpArrayUpdate

public export
0 notBuildOp : {0 o : Op} -> (o == OpArrayBuild) = False -> o = OpArrayBuild -> Void
notBuildOp eq Refl = absurd eq

public export
data PullLookupError
  = ErrMissingBuildBody UOpId RegionId
  | ErrMissingBuildTerm UOpId RegionId UOpId
  | ErrPullSubstUnresolved UOpId
  | ErrPullRemapFailed UOpId
  | ErrPullNoDecrease Nat Nat
  | ErrPullSignatureChanged FnId
  | ErrPullTableInvalid String

public export
Eq PullLookupError where
  ErrMissingBuildBody a r1 == ErrMissingBuildBody b r2 = a == b && r1 == r2
  ErrMissingBuildTerm a r1 t1 == ErrMissingBuildTerm b r2 t2 = a == b && r1 == r2 && t1 == t2
  ErrPullSubstUnresolved a == ErrPullSubstUnresolved b = a == b
  ErrPullRemapFailed a == ErrPullRemapFailed b = a == b
  ErrPullNoDecrease a1 b1 == ErrPullNoDecrease a2 b2 = a1 == a2 && b1 == b2
  ErrPullSignatureChanged a == ErrPullSignatureChanged b = a == b
  ErrPullTableInvalid a == ErrPullTableInvalid b = a == b
  _ == _ = False

public export
Show PullLookupError where
  show (ErrMissingBuildBody p r) = "missing build body region " ++ show r ++ " for producer " ++ show p
  show (ErrMissingBuildTerm p r t) = "missing terminator " ++ show t ++ " in body region " ++ show r ++ " for producer " ++ show p
  show (ErrPullSubstUnresolved u) = "unresolved substitution for " ++ show u
  show (ErrPullRemapFailed u) = "failed to remap operand for " ++ show u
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
  nodeMap  : NatMap UOpNode
  rgnMap   : NatMap RegionNode
  useMap   : NatMap Nat
  idxMap   : NatMap UOpNode
  boundMap : NatMap UOpId
  rgnCount : Nat

public export
bindParamsPure : NatMap RegionNode -> RegionId -> List UOpId -> NatMap UOpId -> NatMap UOpId
bindParamsPure rgnMap rid exts bm = case nmLookup rid.ordinal rgnMap of
  Nothing   => bm
  Just body => foldl (\acc, (iv, ext) => nmInsert iv.ordinal ext acc) bm (zip body.params exts)

public export
recordDomainPure : NatMap RegionNode -> NatMap UOpId -> UOpNode -> NatMap UOpId
recordDomainPure rgnMap bm nd = case (nd.instr, nd.src) of
  (InstRange _ body, [ext])       => bindParamsPure rgnMap body [ext] bm
  (InstReduce _ _ body, [ext, _]) => bindParamsPure rgnMap body [ext] bm
  (InstArrayBuild _ body, exts)   => bindParamsPure rgnMap body exts bm
  (InstGuard g _ _, xs) => case guardCondition g xs of
    Just (Guarded _ (SignedIndexBelow ext) _) => nmInsert nd.nodeId.ordinal ext bm
    _ => bm
  _ => bm

public export
addPullIndexNode : NatMap RegionNode ->
                   (NatMap UOpNode, NatMap Nat, NatMap UOpNode, NatMap UOpId) ->
                   UOpNode ->
                   (NatMap UOpNode, NatMap Nat, NatMap UOpNode, NatMap UOpId)
addPullIndexNode rm (nm, um, im, bm) nd =
  let nm' = nmInsert nd.nodeId.ordinal nd nm
      um' = foldl (\tbl, u => nmModify u.ordinal (maybe 1 S) tbl) um nd.src
      im' = case (nd.op, nd.src) of
              (OpArrayIndex, prodId :: _) => nmInsert prodId.ordinal nd im
              _ => im
      bm' = recordDomainPure rm bm nd
  in (nm', um', im', bm')

public export
buildPullIndex : FnGraph -> PurePullIndex
buildPullIndex fg =
  let rm = foldl (\tbl, r => nmInsert r.rgnId.ordinal r tbl) NLeaf fg.regions
      (nm, um, im, bm) = foldl (addPullIndexNode rm) (NLeaf, NLeaf, NLeaf, NLeaf) fg.nodes
  in MkPurePullIndex nm rm um im bm (length fg.regions)

public export
sameOrOuterNonRepeatingFrom : NatMap RegionNode -> Nat -> RegionId -> RegionId -> Bool
sameOrOuterNonRepeatingFrom _ Z _ _ = False
sameOrOuterNonRepeatingFrom rm (S k) cur anc =
  if cur == anc then True
  else case nmLookup cur.ordinal rm of
         Nothing => False
         Just rn =>
           if isRepeatingRegion rn.kind then False
           else case rn.parent of
                  Nothing => False
                  Just p  => sameOrOuterNonRepeatingFrom rm k p anc

pullLiteral : PurePullIndex -> UOpId -> Maybe Integer
pullLiteral idx u = nmLookup u.ordinal idx.nodeMap >>= extentLiteralVal

pullUpper : PurePullIndex -> UOpId -> Maybe Integer
pullUpper idx u = case nmLookup u.ordinal idx.boundMap of
  Just len => map (subtract 1) (pullLiteral idx len)
  Nothing  => case nmLookup u.ordinal idx.nodeMap of
    Nothing => Nothing
    Just nd => case nd.instr of
      InstGuard g _ _ => case guardCondition g nd.src of
        Just (Guarded _ (SignedSliceWithin _ len) _) => pullLiteral idx len
        _ => Nothing
      _ => extentLiteralVal nd

pullBinding : PurePullIndex -> UOpId -> UOpId -> UOpId -> Maybe (UOpId, UOpId)
pullBinding idx p i e =
  let bound = nmLookup i.ordinal idx.boundMap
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

public export
classifyPullFrom : PurePullIndex -> (prod : UOpNode) -> PullDecision prod
classifyPullFrom idx prod =
  let InstArrayBuild rank rid = prod.instr | _ => MustKeepPull ResidualNoIndexConsumer
      uCnt = fromMaybe 0 (nmLookup prod.nodeId.ordinal idx.useMap)
  in if uCnt /= 1 then MustKeepPull (ResidualMultiUse uCnt)
     else case nmLookup prod.nodeId.ordinal idx.idxMap of
       Nothing => MustKeepPull ResidualNoIndexConsumer
       Just c  => case (c.op, c.src) of
         (OpArrayIndex, p :: args) =>
           if p /= prod.nodeId then MustKeepPull ResidualNoIndexConsumer
           else if not (sameOrOuterNonRepeatingFrom idx.rgnMap idx.rgnCount c.home prod.home)
             then MustKeepPull ResidualRepeatingOrUnrelatedHome
           else case nmLookup rid.ordinal idx.rgnMap of
             Nothing   => PullMalformed (ErrMissingBuildBody prod.nodeId rid)
             Just body => case (body.stmts, body.decls) of
               ([], []) => case nmLookup body.term.ordinal idx.nodeMap of
                 Nothing   => PullMalformed (ErrMissingBuildTerm prod.nodeId rid body.term)
                 Just term => case (term.instr, term.src) of
                   (InstReturn, [v]) =>
                     let immOk = if isManagedTy c.ty
                                   then maybe False isImmortalVal (nmLookup v.ordinal idx.nodeMap)
                                   else True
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
record ArrayPhaseComplete (0 mod : UIRModule) where
  constructor MkArrayPhaseComplete
  liveMutations : List (FnId, List UOpId)
  0 accounted   : All (\fg => (muts : List UOpId ** (Elem (fg.fnId, muts) liveMutations, FnArrayComplete fg muts))) mod.fns

-- The law quantifies over every axis of the selected dense access.

public export
candRank : PullCandidate -> Nat
candRank c = case c.producer.instr of
  InstArrayBuild rk _ => rk
  _ => 0

public export
0 PullCandidateLaw : PullCandidate -> Type
PullCandidateLaw c =
  {0 e : Ty} ->
  (extents, coords : Vect (candRank c) Nat) -> (0 inB : AllLT coords extents) ->
  (body : Vect (candRank c) Nat -> Value e) -> (a : Addr (Arrays e)) -> (h1 : Heap) ->
  (0 stored : stateAt a h1 = Right (Live 0 (Slots (map SlotVal (buildRowMajor extents body))))) ->
  (idx : Integer) -> (0 nonNeg : (idx < 0) = False) -> (0 idxMatch : cast idx = flatOffset extents coords) ->
  (0 slotAgree : slotOf idx (map SlotVal (buildRowMajor extents body)) =
                 listGetAt (flatOffset extents coords) (map SlotVal (buildRowMajor extents body))) ->
  map Builtin.fst (heldSlot a idx h1) = Right (body coords)

public export
0 pullCandidateSound : (c : PullCandidate) -> PullCandidateLaw c
pullCandidateSound c = pullDenseSound {rank = candRank c}

public export
record PullEditTable where
  constructor MkPullEditTable
  substMap : NatMap UOpId
  -- Only a retired body has a new home. Its entry records both facts.
  moveMap  : NatMap RegionId
  remNodes : NatMap ()

public export
pullResolve : PullEditTable -> UOpId -> UOpId
pullResolve tbl u = fromMaybe u (nmLookup u.ordinal tbl.substMap)

public export
pullMove : PullEditTable -> RegionId -> RegionId
pullMove tbl r = fromMaybe r (nmLookup r.ordinal tbl.moveMap)

public export
isRemNode : PullEditTable -> UOpId -> Bool
isRemNode tbl u = isJust (nmLookup u.ordinal tbl.remNodes)

public export
isRemRgn : PullEditTable -> RegionId -> Bool
isRemRgn tbl r = isJust (nmLookup r.ordinal tbl.moveMap)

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
  0 keepSurvNodeId   : All (\nd => isRemNode tbl nd.nodeId = False -> nmLookup nd.nodeId.ordinal tbl.substMap = Nothing) before.nodes
  0 keepSurvFormalId : All (\rn => isRemRgn tbl rn.rgnId = False ->
                         All (\a => (isRemNode tbl a.argId = False, nmLookup a.argId.ordinal tbl.substMap = Nothing)) rn.args) before.regions
  0 candsExact       : All (CandExact tbl) cands
  0 substTargetsDef  : All (\kv => DefIn after (Builtin.snd kv)) (nmToList tbl.substMap)

lookupElemInMap : DecEq a => (0 xs : List a) -> (a -> Nat) -> NatMap (Subset a (\y => Elem y xs)) -> (x : a) -> Maybe (Subset () (\_ => Elem x xs))
lookupElemInMap _ keyOf tbl x = case nmLookup (keyOf x) tbl of
  Nothing => Nothing
  Just (Element y el) => case decEq y x of
    Yes Refl => Just (Element () el)
    No _     => Nothing

indexNodesDefMap : (0 fg : FnGraph) -> (ns : List UOpNode) -> (0 sub : All (\nd => Elem nd fg.nodes) ns) ->
                   NatMap (Subset UOpId (\u => DefIn fg u)) -> NatMap (Subset UOpId (\u => DefIn fg u))
indexNodesDefMap _ [] [] acc = acc
indexNodesDefMap fg (nd :: rest) (el :: subRest) acc =
  indexNodesDefMap fg rest subRest (nmInsert nd.nodeId.ordinal (Element nd.nodeId (InNode nd el Refl)) acc)

indexArgsDefMap : (0 fg : FnGraph) -> (0 r : RegionNode) -> (0 rIn : Elem r fg.regions) ->
                  (as : List BlockArg) -> (0 sub : All (\a => Elem a r.args) as) ->
                  NatMap (Subset UOpId (\u => DefIn fg u)) -> NatMap (Subset UOpId (\u => DefIn fg u))
indexArgsDefMap _ _ _ [] [] acc = acc
indexArgsDefMap fg r rIn (a :: rest) (el :: subRest) acc =
  indexArgsDefMap fg r rIn rest subRest (nmInsert a.argId.ordinal (Element a.argId (InFormal r rIn a el Refl)) acc)

indexRgnsDefMap : (0 fg : FnGraph) -> (rs : List RegionNode) -> (0 sub : All (\r => Elem r fg.regions) rs) ->
                  NatMap (Subset UOpId (\u => DefIn fg u)) -> NatMap (Subset UOpId (\u => DefIn fg u))
indexRgnsDefMap _ [] [] acc = acc
indexRgnsDefMap fg (r :: rest) (rEl :: subRest) acc =
  indexRgnsDefMap fg rest subRest (indexArgsDefMap fg r rEl r.args (allElemSelf r.args) acc)

indexAfterDefs : (after : FnGraph) -> NatMap (Subset UOpId (\u => DefIn after u))
indexAfterDefs after =
  indexRgnsDefMap after after.regions (allElemSelf after.regions)
    (indexNodesDefMap after after.nodes (allElemSelf after.nodes) NLeaf)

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
               Yes _  => map (\(Element () prf) => Element () (\_ => prf)) (checkNone (nmLookup nd.nodeId.ordinal tbl.substMap))) before.nodes
  Element () keepF <- maybe (Left (ErrPullTableInvalid "surviving formal remapped or removed")) Right $
             checkAll0 (\rn => case decEq (isRemRgn tbl rn.rgnId) False of
               No bad => Just (Element () (\eq => absurd (bad eq)))
               Yes _  => map (\(Element () ps) => Element () (\_ => ps)) (checkAll0 (\a =>
                 case (decEq (isRemNode tbl a.argId) False, checkNone (nmLookup a.argId.ordinal tbl.substMap)) of
                   (Yes nr, Just (Element () ns)) => Just (Element () (nr, ns))
                   _ => Nothing) rn.args)) before.regions
  Element () cEx <- maybe (Left (ErrPullTableInvalid "candidate table mismatch")) Right $
           checkAll0 (checkCandExact tbl) cands
  Element () sDef <- maybe (Left (ErrPullTableInvalid "subst target missing in after")) Right $
            checkAll0 (\kv => case nmLookup (Builtin.snd kv).ordinal afterDefMap of
              Nothing => Nothing
              Just (Element u d) => case decEq u (Builtin.snd kv) of
                No _ => Nothing
                Yes uEq => Just (Element () (replace {p = \w => DefIn after w} uEq d))) (nmToList tbl.substMap)
  Right (Element () (MkValidPullTable nRem rRem keepN keepF cEx sDef))

public export
record VerifiedPull (0 fg : FnGraph) (0 idx : PurePullIndex) where
  constructor MkVerifiedPull
  cand      : PullCandidate
  0 member  : Elem cand.producer fg.nodes
  0 decided : classifyPullFrom idx cand.producer = CanFusePull cand Refl

public export
data ScanOut : (0 fg : FnGraph) -> (0 idx : PurePullIndex) -> (0 xs : List UOpNode) -> Type where
  ScanErr  : PullLookupError -> ScanOut fg idx xs
  ScanKeep : (muts : List UOpId) ->
             (0 kept : All (\nd => nd.op = OpArrayBuild -> (why : ArrayResidualReason ** classifyPullFrom idx nd = MustKeepPull why)) xs) ->
             (0 mutOk : All (\nd => isArrayMutation nd = True -> Elem nd.nodeId muts) xs) ->
             ScanOut fg idx xs
  ScanFuse : (cands : List (VerifiedPull fg idx)) ->
             (0 nonEmpty : NonEmpty cands) ->
             ScanOut fg idx xs

0 liftMutAll : {0 extra : UOpId} -> {0 ms : List UOpId} ->
               All (\x => isArrayMutation x = True -> Elem x.nodeId ms) zs ->
               All (\x => isArrayMutation x = True -> Elem x.nodeId (extra :: ms)) zs
liftMutAll [] = []
liftMutAll (p :: ps) = (\eq => There (p eq)) :: liftMutAll ps

mkVerified : {0 fg0 : FnGraph} -> {0 idx : PurePullIndex} -> {0 nd : UOpNode} ->
             (c : PullCandidate) -> (0 same : c.producer = nd) ->
             (0 el : Elem nd fg0.nodes) ->
             (0 eq : classifyPullFrom idx nd = CanFusePull c same) ->
             VerifiedPull fg0 idx
mkVerified c Refl el eq = MkVerifiedPull c el eq

scanBuild : {0 rest : List UOpNode} -> (0 fg0 : FnGraph) -> (idx : PurePullIndex) ->
            (nd : UOpNode) -> (0 el : Elem nd fg0.nodes) ->
            (dec : PullDecision nd) -> (0 eq : classifyPullFrom idx nd = dec) ->
            ScanOut fg0 idx rest -> ScanOut fg0 idx (nd :: rest)
scanBuild _ _ _ _ _ _ (ScanErr err) = ScanErr err
scanBuild fg0 idx nd el dec eq (ScanFuse cs ne) = case dec of
  PullMalformed err => ScanErr err
  MustKeepPull _ => ScanFuse cs ne
  CanFusePull c same => ScanFuse (mkVerified c same el eq :: cs) IsNonEmpty
scanBuild fg0 idx nd el dec eq (ScanKeep ms ks mutPs) = case dec of
  PullMalformed err => ScanErr err
  MustKeepPull why => case decEq (isArrayMutation nd) True of
    Yes _ => ScanKeep (nd.nodeId :: ms) ((\_ => (why ** eq)) :: ks) ((\_ => Here) :: liftMutAll mutPs)
    No bad => ScanKeep ms ((\_ => (why ** eq)) :: ks) ((\meq => absurd (bad meq)) :: mutPs)
  CanFusePull c same => ScanFuse [mkVerified c same el eq] IsNonEmpty

export
scanNodes : (0 fg0 : FnGraph) -> (idx : PurePullIndex) ->
            (xs : List UOpNode) -> (0 sub : All (\nd => Elem nd fg0.nodes) xs) ->
            ScanOut fg0 idx xs
scanNodes _ _ [] [] = ScanKeep [] [] []
scanNodes fg0 idx (nd :: rest) (el :: subRest) =
  let tailRes = scanNodes fg0 idx rest subRest
  in case decideBool (nd.op == OpArrayBuild) of
    IsTrue _ => scanBuild fg0 idx nd el (classifyPullFrom idx nd) Refl tailRes
    IsFalse neq => case tailRes of
      ScanErr err => ScanErr err
      ScanFuse cs ne => ScanFuse cs ne
      ScanKeep ms ks mutPs => case decEq (isArrayMutation nd) True of
        Yes _ => ScanKeep (nd.nodeId :: ms) ((\eq => absurd (notBuildOp neq eq)) :: ks) ((\_ => Here) :: liftMutAll mutPs)
        No bad => ScanKeep ms ((\eq => absurd (notBuildOp neq eq)) :: ks) ((\meq => absurd (bad meq)) :: mutPs)

export
0 nonEmptyMap : {0 xs : List a} -> {0 f : a -> b} -> NonEmpty xs -> NonEmpty (map f xs)
nonEmptyMap IsNonEmpty = IsNonEmpty

export
0 toCandAll : {0 fg0 : FnGraph} -> (fs : List (VerifiedPull fg0 (buildPullIndex fg0))) ->
              All (\c => (Elem c.producer fg0.nodes, classifyPull fg0 c.producer = CanFusePull c Refl)) (map (.cand) fs)
toCandAll [] = []
toCandAll (MkVerifiedPull _ mem dec :: rest) = (mem, dec) :: toCandAll rest

export
0 allPullLaws : (ps : List PullCandidate) -> All PullCandidateLaw ps
allPullLaws [] = []
allPullLaws (c :: cs) = pullCandidateSound c :: allPullLaws cs

export
buildPullTable : (fg0 : FnGraph) -> List PullCandidate -> ST s (Either PullLookupError PullEditTable)
buildPullTable fg0 ps = do
  let nCap = definitionCapacity fg0
      mMap = foldl (\tbl, p => nmInsert p.body.rgnId.ordinal p.producer.home tbl) NLeaf ps
  subst <- newSTNatMap nCap
  vis <- newSTBitSet nCap
  removed <- newSTBitSet nCap
  rawSubst <- newSTRef (the (List UOpId) [])
  rnRef <- newSTRef (the (NatMap ()) NLeaf)
  forEachST ps (\p => do
    forEachST p.bindings (\(u, v) => do
      insertNatMap subst u v
      setBitST removed u
      modifySTRef rawSubst (u ::)
      modifySTRef rnRef (nmInsert u.ordinal ()))
    v <- lookupNatMapOr subst p.retVal p.retVal
    insertNatMap subst p.access.nodeId v
    modifySTRef rawSubst (p.access.nodeId ::)
    forEachST [p.access.nodeId, p.producer.nodeId, p.body.term] (\x => do
      setBitST removed x
      modifySTRef rnRef (nmInsert x.ordinal ())))
  let alive = \u => map not (testBitST removed u)
      resolve = resolveSubstCapST nCap subst vis alive
  badAccess <- findFirstBadST (\p => map isNothing (resolve p.access.nodeId)) ps
  case badAccess of
    Just p => pure (Left (ErrPullSubstUnresolved p.access.nodeId))
    Nothing => do
      badBind <- findFirstBadST (\p => map not (allListST (\(u, _) => map isJust (resolve u)) p.bindings)) ps
      case badBind of
        Just p => pure (Left (ErrPullSubstUnresolved p.producer.nodeId))
        Nothing => do
          sKeys <- readSTRef rawSubst
          rnMap <- readSTRef rnRef
          sMap <- foldListST (\tbl, u => do
            Just t <- resolve u | Nothing => pure tbl
            pure (nmInsert u.ordinal t tbl)) NLeaf sKeys
          pure (Right (MkPullEditTable sMap mMap rnMap))
  where
    findFirstBadST : (a -> ST s Bool) -> List a -> ST s (Maybe a)
    findFirstBadST _ [] = pure Nothing
    findFirstBadST p (x :: xs) = ifST !(p x) (pure (Just x)) (findFirstBadST p xs)
