-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Unified pass revision ledger, pull-fusion discovery/verification, static
||| `.rodata` promotion verification, CAF wrapping, and checked body sweeps.
module UOp.Pass.Sweep

import Concurrent.Parallel
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Decidable.Equality
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Literal
import UOp.Module
import UOp.Op
import public UOp.Pass.Body
import UOp.Pass.Carrier
import UOp.Pass.Counted
import UOp.Pass.Defunc
import UOp.Pass.Defunc.Graph
import UOp.Pass.DirectResult
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCredits
import UOp.Pass.FrameCycles
import UOp.Pass.Graph
import UOp.Pass.Inline
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Perceus
import UOp.Pass.Rewrite.Engine
import UOp.Pass.Rewrite.Rules
import UOp.Pass.SoAUnbox
import UOp.Pass.StrWriter
import UOp.Pass.Suspension
import UOp.Pass.Tail
import UOp.Pass.Transition
import UOp.Props
import UOp.Refusal
import UOp.Switch
import UOp.TargetProofs
import UOp.Types

%hide Prelude.(>>)
%hide UOp.TargetProofs.MmaGeom.m
%hide UOp.TargetProofs.Tcgen05DenseInstr.m
%default total

-- ---------------------------------------------------------------------------
-- 1. Tiny erased/tree helpers
-- ---------------------------------------------------------------------------

checkMapBool : (Nat -> a -> Bool) -> SM.SortedMap Nat a -> Bool
checkMapBool f = all (\(k, v) => f k v) . SM.toList

mapByKey : (a -> Nat) -> List a -> SM.SortedMap Nat a
mapByKey keyOf = foldl (\m, x => SM.insert (keyOf x) x m) SM.empty

public export
data Group : (0 before, after : FnGraph) -> Type where
  GStep : (0 sameId : after.fnId = before.fnId) -> (0 sameName : after.fnName = before.fnName) -> Group before after
  GChain : {0 mid : FnGraph} -> Group before mid -> Group mid after -> Group before after

-- ---------------------------------------------------------------------------
-- 2. Pull-fusion discovery, table builder, and runtime verifier
-- ---------------------------------------------------------------------------

public export arrayMutationOp : Op -> Bool
arrayMutationOp OpExchange = True; arrayMutationOp OpArrayUpdate = True; arrayMutationOp _ = False
public export isArrayMutation : UOpNode -> Bool
isArrayMutation nd = arrayMutationOp nd.op

public export
data PullLookupError
  = ErrMissingBuildBody UOpId RegionId | ErrMissingBuildTerm UOpId RegionId UOpId
  | ErrPullSubstUnresolved UOpId | ErrPullNoDecrease Nat Nat
  | ErrPullSignatureChanged FnId | ErrPullTableInvalid String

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
  = ResidualMultiUse Nat | ResidualNoIndexConsumer | ResidualRepeatingOrUnrelatedHome
  | ResidualNonEmptyBody | ResidualNonReturnTerm | ResidualManagedNonImmortal
  | ResidualExtentUnproven | ResidualAxisUnbound

public export
record PullCandidate where
  constructor MkPullCandidate
  access, producer : UOpNode
  body : RegionNode
  term : UOpNode
  retVal : UOpId
  bindings : List (UOpId, UOpId)

public export
data PullDecision : (0 prod : UOpNode) -> Type where
  CanFusePull : (cand : PullCandidate) -> (0 sameProd : cand.producer = prod) -> PullDecision prod
  MustKeepPull : ArrayResidualReason -> PullDecision prod
  PullMalformed : PullLookupError -> PullDecision prod

record PurePullIndex where
  constructor MkPurePullIndex
  nodeMap : SM.SortedMap Nat UOpNode
  rgnMap : SM.SortedMap Nat RegionNode
  useMap : SM.SortedMap Nat Nat
  idxMap : SM.SortedMap Nat UOpNode
  boundMap : SM.SortedMap Nat UOpId
  rgnCount, nodeCount : Nat

bindParamsPure : SM.SortedMap Nat RegionNode -> RegionId -> List UOpId -> SM.SortedMap Nat UOpId -> SM.SortedMap Nat UOpId
bindParamsPure rgnMap rid exts bm = case SM.lookup rid.ordinal rgnMap of
  Nothing => bm
  Just body => foldl (\acc, (iv, ext) => SM.insert iv.ordinal ext acc) bm (zip body.params exts)

buildPullIndex : FnGraph -> PurePullIndex
buildPullIndex fg =
  let rm = mapByKey (.rgnId.ordinal) fg.regions
      step : (SM.SortedMap Nat UOpNode, SM.SortedMap Nat Nat, SM.SortedMap Nat UOpNode, SM.SortedMap Nat UOpId) -> UOpNode ->
             (SM.SortedMap Nat UOpNode, SM.SortedMap Nat Nat, SM.SortedMap Nat UOpNode, SM.SortedMap Nat UOpId)
      step (nm, um, im, bm) nd =
        let im' = case (nd.op, nd.src) of { (OpArrayIndex, prodId :: _) => SM.insert prodId.ordinal nd im; _ => im }
            bm' = case (nd.instr, nd.src) of
                    (InstRange _ body, [ext]) => bindParamsPure rm body [ext] bm
                    (InstReduce _ _ body, [ext, _]) => bindParamsPure rm body [ext] bm
                    (InstArrayBuild _ body, exts) => bindParamsPure rm body exts bm
                    (InstGuard g _ _, xs) => case guardCondition g xs of Just (Guarded _ (SignedIndexBelow ext) _) => SM.insert nd.nodeId.ordinal ext bm; _ => bm
                    _ => bm
        in (SM.insert nd.nodeId.ordinal nd nm, foldl (\t, u => SM.insert u.ordinal (S (fromMaybe 0 (SM.lookup u.ordinal t))) t) um nd.src, im', bm')
  in case foldl step (SM.empty, SM.empty, SM.empty, SM.empty) fg.nodes of
       (nm, um, im, bm) => MkPurePullIndex nm rm um im bm (length fg.regions) (length fg.nodes)

pullLiteral : PurePullIndex -> UOpId -> Maybe Integer
pullLiteral idx u = SM.lookup u.ordinal idx.nodeMap >>= extentLiteralVal

pullUpper : PurePullIndex -> UOpId -> Maybe Integer
pullUpper idx u = case SM.lookup u.ordinal idx.boundMap of
  Just len => map (subtract 1) (pullLiteral idx len)
  Nothing => SM.lookup u.ordinal idx.nodeMap >>= \nd => case nd.instr of
    InstGuard g _ _ => case guardCondition g nd.src of Just (Guarded _ (SignedSliceWithin _ len) _) => pullLiteral idx len; _ => Nothing
    _ => extentLiteralVal nd

pullBindAxes : PurePullIndex -> Nat -> List UOpId -> List UOpId -> List UOpId -> Maybe (List (UOpId, UOpId))
pullBindAxes _ Z [] [] [] = Just []
pullBindAxes idx (S rk) (p :: ps) (i :: is) (e :: es) = do
  let bound = SM.lookup i.ordinal idx.boundMap
      ok = bound == Just e || case pullLiteral idx e of
             Nothing => False
             Just k => case bound of
               Just len => maybe False (<= k) (pullUpper idx len)
               Nothing => maybe False (\v => 0 <= v && v < k) (pullLiteral idx i)
  if ok then map ((p, i) ::) (pullBindAxes idx rk ps is es) else Nothing
pullBindAxes _ _ _ _ _ = Nothing

mutual
  droppableDeps : Nat -> SM.SortedMap Nat UOpNode -> SM.SortedMap Nat Bool -> List UOpId -> (Bool, SM.SortedMap Nat Bool)
  droppableDeps _ _ memo [] = (True, memo)
  droppableDeps k nm memo (u :: us) = let (ok, m1) = droppableDep k nm memo u in if ok then droppableDeps k nm m1 us else (False, m1)
  droppableDep : Nat -> SM.SortedMap Nat UOpNode -> SM.SortedMap Nat Bool -> UOpId -> (Bool, SM.SortedMap Nat Bool)
  droppableDep Z _ memo _ = (False, memo)
  droppableDep (S k) nm memo u = case SM.lookup u.ordinal memo of
    Just ok => (ok, memo)
    Nothing => case SM.lookup u.ordinal nm of
      Nothing => (True, SM.insert u.ordinal True memo)
      Just nd => if not (floatingRecipe nd) then (True, SM.insert u.ordinal True memo)
                 else if not (nodeDroppable nd) then (False, SM.insert u.ordinal False memo)
                 else let (ok, m1) = droppableDeps k nm memo nd.src in (ok, SM.insert u.ordinal ok m1)

noBarrierBetween : PurePullIndex -> RegionId -> UOpId -> UOpId -> Bool
noBarrierBetween idx home prodId accessId = maybe False (scan False . (.stmts)) (SM.lookup home.ordinal idx.rgnMap) where
  scan : Bool -> List UOpId -> Bool
  scan _ [] = False
  scan False (u :: us) = if u == prodId then scan True us else if u == accessId then False else scan False us
  scan True (u :: us) = if u == accessId then True else case SM.lookup u.ordinal idx.nodeMap of
    Just nd => nodeDroppable nd && not (instrInvalidatesHeapReads nd.instr) && scan True us; Nothing => False

classifyPullFrom : PurePullIndex -> (prod : UOpNode) -> PullDecision prod
classifyPullFrom idx prod =
  let InstArrayBuild rank rid = prod.instr | _ => MustKeepPull ResidualNoIndexConsumer
      uCnt = fromMaybe 0 (SM.lookup prod.nodeId.ordinal idx.useMap)
  in if uCnt /= 1 then MustKeepPull (ResidualMultiUse uCnt)
     else case SM.lookup prod.nodeId.ordinal idx.idxMap of
       Nothing => MustKeepPull ResidualNoIndexConsumer
       Just c => case (c.op, c.src) of
         (OpArrayIndex, p :: args) =>
           if p /= prod.nodeId then MustKeepPull ResidualNoIndexConsumer
           else if c.home /= prod.home || idx.rgnCount == 0 || not (noBarrierBetween idx prod.home prod.nodeId c.nodeId)
             then MustKeepPull ResidualRepeatingOrUnrelatedHome
           else case SM.lookup rid.ordinal idx.rgnMap of
             Nothing => PullMalformed (ErrMissingBuildBody prod.nodeId rid)
             Just body => case (body.stmts, body.decls) of
               ([], []) => case SM.lookup body.term.ordinal idx.nodeMap of
                 Nothing => PullMalformed (ErrMissingBuildTerm prod.nodeId rid body.term)
                 Just term => case (term.instr, term.src) of
                   (InstReturn, [v]) =>
                     let immOk = case SM.lookup v.ordinal idx.nodeMap of
                                   Nothing => not (isManagedTy c.ty)
                                   Just vn => (if isManagedTy c.ty then isImmortalVal vn else nodeDroppable vn) &&
                                              (not (floatingRecipe vn) || fst (droppableDeps (S idx.nodeCount) idx.nodeMap SM.empty vn.src))
                     in if not immOk then MustKeepPull ResidualManagedNonImmortal
                        else if not (fitsExtents (pullUpper idx) (denseArrayLimit rank (tySize c.ty)) prod.src)
                          then MustKeepPull ResidualExtentUnproven
                        else maybe (MustKeepPull ResidualAxisUnbound) (\bs => CanFusePull (MkPullCandidate c prod body term v bs) Refl)
                                   (pullBindAxes idx rank body.params args prod.src)
                   _ => MustKeepPull ResidualNonReturnTerm
               _ => MustKeepPull ResidualNonEmptyBody
         _ => MustKeepPull ResidualNoIndexConsumer

public export classifyPull : FnGraph -> (prod : UOpNode) -> PullDecision prod
classifyPull fg = classifyPullFrom (buildPullIndex fg)

public export countBuilds : FnGraph -> Nat
countBuilds fg = count (\nd => nd.op == OpArrayBuild) fg.nodes

public export 0 mutationIds : List UOpNode -> List UOpId
mutationIds = map (.nodeId) . filter isArrayMutation

export 0 mutationSites : (xs : List UOpNode) -> All (\nd => isArrayMutation nd = True -> Elem nd.nodeId (mutationIds xs)) xs
mutationSites [] = []
mutationSites (nd :: ns) with (isArrayMutation nd) proof eq
  _ | True = (\_ => Here) :: All.mapProperty (\p, m => There (p m)) (mutationSites ns)
  _ | False = (\m => absurd (trans (sym eq) m)) :: mutationSites ns

public export 0 FnArrayComplete : FnGraph -> List UOpId -> Type
FnArrayComplete fg liveMuts =
  ( All (\nd => nd.op = OpArrayBuild -> (why : ArrayResidualReason ** classifyPull fg nd = MustKeepPull why)) fg.nodes
  , All (\nd => isArrayMutation nd = True -> Elem nd.nodeId liveMuts) fg.nodes )
public export 0 CompleteArrayFn : FnGraph -> Type
CompleteArrayFn f = FnArrayComplete f (mutationIds f.nodes)
public export 0 ArrayPhaseComplete : UIRModule -> Type
ArrayPhaseComplete m = All CompleteArrayFn m.fns

record PullEditTable where
  constructor MkPullEditTable
  substMap : SM.SortedMap Nat UOpId
  moveMap : SM.SortedMap Nat RegionId
  remNodes : SM.SortedMap Nat ()

pullResolve : PullEditTable -> UOpId -> UOpId; pullResolve tbl u = fromMaybe u (SM.lookup u.ordinal tbl.substMap)
pullMove : PullEditTable -> RegionId -> RegionId; pullMove tbl r = fromMaybe r (SM.lookup r.ordinal tbl.moveMap)
isRemNode : PullEditTable -> UOpId -> Bool; isRemNode tbl u = isJust (SM.lookup u.ordinal tbl.remNodes)
isRemRgn : PullEditTable -> RegionId -> Bool; isRemRgn tbl r = isJust (SM.lookup r.ordinal tbl.moveMap)

pullApplyGraph : PullEditTable -> FnGraph -> FnGraph
pullApplyGraph tbl fg = MkFnGraph fg.fnId fg.fnName fg.retTy fg.root
  (mapMaybe (\nd => if isRemNode tbl nd.nodeId then Nothing else Just (relabelNode nd.nodeId (pullMove tbl nd.home) nd (remapSrc (pullResolve tbl) nd.src))) fg.nodes)
  (mapMaybe (\rn => if isRemRgn tbl rn.rgnId then Nothing else let ss = filter (not . isRemNode tbl) rn.stmts in Just (MkRegionNode rn.rgnId rn.parent rn.kind rn.args (retainBindings rn ss).decls ss rn.term)) fg.regions)

checkValidPullTableAt : FnGraph -> List PullCandidate -> PullEditTable -> FnGraph -> Either PullLookupError ()
checkValidPullTableAt before cands tbl after = do
  let retN = foldl (\m, c => SM.insert c.access.nodeId.ordinal () (SM.insert c.producer.nodeId.ordinal () (SM.insert c.body.term.ordinal () (foldl (\t, (p, _) => SM.insert p.ordinal () t) m c.bindings)))) SM.empty cands
      retR = foldl (\m, c => SM.insert c.body.rgnId.ordinal () m) SM.empty cands
      afterDefs = foldl (\m, r => foldl (\t, a => SM.insert a.argId.ordinal a.argId t) m r.args) (foldl (\m, n => SM.insert n.nodeId.ordinal n.nodeId m) SM.empty after.nodes) after.regions
      candOk = \c => isRemNode tbl c.access.nodeId && isRemNode tbl c.producer.nodeId && isRemNode tbl c.body.term
                  && isRemRgn tbl c.body.rgnId && pullMove tbl c.body.rgnId == c.producer.home
                  && all (\(p, i) => isRemNode tbl p && pullResolve tbl p == pullResolve tbl i) c.bindings
                  && pullResolve tbl c.access.nodeId == pullResolve tbl c.retVal
  if not (all (\nd => not (isRemNode tbl nd.nodeId) || isJust (SM.lookup nd.nodeId.ordinal retN)) before.nodes)
    then Left (ErrPullTableInvalid "extra removed node")
    else if not (all (\rn => not (isRemRgn tbl rn.rgnId) || isJust (SM.lookup rn.rgnId.ordinal retR)) before.regions)
      then Left (ErrPullTableInvalid "extra removed region")
      else if not (all (\nd => isRemNode tbl nd.nodeId || isNothing (SM.lookup nd.nodeId.ordinal tbl.substMap)) before.nodes)
        then Left (ErrPullTableInvalid "surviving node remapped")
        else if not (all (\rn => isRemRgn tbl rn.rgnId || all (\a => not (isRemNode tbl a.argId) && isNothing (SM.lookup a.argId.ordinal tbl.substMap)) rn.args) before.regions)
          then Left (ErrPullTableInvalid "surviving formal remapped or removed")
          else if not (all candOk cands)
            then Left (ErrPullTableInvalid "candidate table mismatch")
            else if not (checkMapBool (\_, v => SM.lookup v.ordinal afterDefs == Just v) tbl.substMap)
              then Left (ErrPullTableInvalid "subst target missing in after")
              else Right ()

buildPullTable : FnGraph -> List PullCandidate -> ST s (Either PullLookupError PullEditTable)
buildPullTable fg0 ps = do
  let nCap = definitionCapacity fg0
      mMap = foldl (\tbl, p => SM.insert p.body.rgnId.ordinal p.producer.home tbl) SM.empty ps
  subst <- newSTNatMap nCap; vis <- newSTBitSet nCap; rnRef <- newSTRef (the (SM.SortedMap Nat ()) SM.empty)
  forEachST ps (\p => do
    forEachST p.bindings (\(u, v) => insertNatMap subst u v >> modifySTRef rnRef (SM.insert u.ordinal ()))
    insertNatMap subst p.access.nodeId !(lookupNatMapOr subst p.retVal p.retVal)
    forEachST [p.access.nodeId, p.producer.nodeId, p.body.term] (\x => modifySTRef rnRef (SM.insert x.ordinal ())))
  remNodes <- readSTRef rnRef; roots <- newSTRef (the (SM.SortedMap Nat UOpId) SM.empty)
  let resolve = \u => do
        Right t <- resolveChainST nCap subst vis (\x => pure (isNothing (SM.lookup x.ordinal remNodes))) u | Left _ => pure False
        modifySTRef roots (SM.insert u.ordinal t); pure True
      badFirst : (a -> ST s Bool) -> List a -> ST s (Maybe a)
      badFirst _ [] = pure Nothing
      badFirst p (x :: xs) = ifST !(p x) (pure (Just x)) (badFirst p xs)
  Nothing <- badFirst (map not . resolve . (.access.nodeId)) ps | Just p => pure (Left (ErrPullSubstUnresolved p.access.nodeId))
  Nothing <- badFirst (map not . allListST (resolve . fst) . (.bindings)) ps | Just p => pure (Left (ErrPullSubstUnresolved p.producer.nodeId))
  pure (Right (MkPullEditTable !(readSTRef roots) mMap remNodes))

data ScanOut : (0 fg : FnGraph) -> (0 idx : PurePullIndex) -> (0 xs : List UOpNode) -> Type where
  ScanErr : PullLookupError -> ScanOut fg idx xs
  ScanKeep : (0 kept : All (\nd => nd.op = OpArrayBuild -> (why : ArrayResidualReason ** classifyPullFrom idx nd = MustKeepPull why)) xs) -> ScanOut fg idx xs
  ScanFuse : List PullCandidate -> ScanOut fg idx xs

-- Clean total scanner preserving exact erased completeness evidence
scanNodesOk : (0 fg0 : FnGraph) -> (idx : PurePullIndex) -> (xs : List UOpNode) -> ScanOut fg0 idx xs
scanNodesOk _ _ [] = ScanKeep []
scanNodesOk fg0 idx (nd :: rest) with (classifyPullFrom idx nd) proof eq
  _ | PullMalformed e = ScanErr e
  _ | CanFusePull c _ = case scanNodesOk fg0 idx rest of ScanErr e => ScanErr e; ScanFuse cs => ScanFuse (c :: cs); ScanKeep _ => ScanFuse [c]
  _ | MustKeepPull why = case scanNodesOk fg0 idx rest of
        ScanErr e => ScanErr e; ScanFuse cs => ScanFuse cs
        ScanKeep ks => ScanKeep ((\_ => (why ** eq)) :: ks)

-- ---------------------------------------------------------------------------
-- 3. Static `.rodata` promotion runtime checker
-- ---------------------------------------------------------------------------

public export isAllowedSum : SM.SortedMap Nat () -> Nat -> Bool
isAllowedSum tbl sid = isJust (SM.lookup sid tbl)

public export
record ClosedPromoSums (0 mod : UIRModule) (0 allowed : SM.SortedMap Nat ()) where
  constructor MkClosedPromoSums

public export
record FnPromoProof (0 allowed : SM.SortedMap Nat ()) (before, after : FnGraph) where
  constructor MkFnPromoProof
  0 sameId : after.fnId = before.fnId
  0 sameName : after.fnName = before.fnName
  0 sameRet : after.retTy = before.retTy
  0 sameRoot : after.root = before.root
  0 sameRgns : after.regions = before.regions

export 0 fnPromoRefl : {0 allowed : SM.SortedMap Nat ()} -> (0 fg : FnGraph) -> FnPromoProof allowed fg fg
fnPromoRefl _ = MkFnPromoProof Refl Refl Refl Refl Refl

export checkClosedPromoSums : (mod : UIRModule) -> (allowed : SM.SortedMap Nat ()) -> Maybe (Subset () (\_ => ClosedPromoSums mod allowed))
checkClosedPromoSums mod allowed =
  let sumMap = mapByKey fst mod.sums
      sumOk = checkMapBool (\sid, () => case SM.lookup sid sumMap of
                Nothing => False
                Just (s, cs) => s == sid && maybe False (all (isAllowedSum allowed)) (promotionDependencies (MkSumMeta sid cs False))) allowed
      noUniq = all (\fg =>
                all (\r => all (\a => a.argMode /= Unique || case a.argTy of TSum sid => not (isAllowedSum allowed sid); _ => True) r.args) fg.regions) mod.fns
  in if sumOk && noUniq then Just (Element () MkClosedPromoSums) else Nothing

public export
data PromotionError
  = NodeCollision UOpId | IneligibleSum Nat | NotFresh UOpId | ImmortalCollision UOpId
  | UnavailableOperand UOpId | DuplicatePromotion UOpId | MissingPromotion UOpId | PromotionMismatch UOpId

public export
Show PromotionError where
  show (NodeCollision u) = "promoted node id collision at " ++ show u
  show (IneligibleSum sid) = "promoted sum not eligible: " ++ show sid
  show (NotFresh u) = "promoted node is not FreshCell InstCon: " ++ show u
  show (ImmortalCollision u) = "immortal map collision for " ++ show u
  show (UnavailableOperand u) = "promoted node dependency not immortal or earlier: " ++ show u
  show (DuplicatePromotion u) = "duplicate id in promotion order: " ++ show u
  show (MissingPromotion u) = "promoted id missing from function graph: " ++ show u
  show (PromotionMismatch u) = "promoted map id mismatch at " ++ show u

promoteFnFromOrder : (allowed : SM.SortedMap Nat ()) -> (fg : FnGraph) -> (order : List UOpId) -> Either PromotionError (after : FnGraph ** FnPromoProof allowed fg after)
promoteFnFromOrder _ fg [] = Right (fg ** MkFnPromoProof Refl Refl Refl Refl Refl)
promoteFnFromOrder allowed fg order = do
  let slotOf = snd (foldl (\(n, m), u => (S n, SM.insert u.ordinal (n, u) m)) (Z, SM.empty) order)
  (ns, immMap, prMap) <- goNodes slotOf fg.nodes SM.empty SM.empty
  () <- verifyOrder slotOf immMap prMap 0 order
  Right (MkFnGraph fg.fnId fg.fnName fg.retTy fg.root ns fg.regions ** MkFnPromoProof Refl Refl Refl Refl Refl)
  where
    goNodes : SM.SortedMap Nat (Nat, UOpId) -> List UOpNode -> SM.SortedMap Nat UOpId -> SM.SortedMap Nat (UOpNode, Nat, Nat) ->
              Either PromotionError (List UOpNode, SM.SortedMap Nat UOpId, SM.SortedMap Nat (UOpNode, Nat, Nat))
    goNodes _ [] im pm = Right ([], im, pm)
    goNodes slots (nd :: rest) im pm = do
      let im' = if isImmortalVal nd then SM.insert nd.nodeId.ordinal nd.nodeId im else im
      (nd', pm') <- case SM.lookup nd.nodeId.ordinal slots of
        Nothing => Right (nd, pm)
        Just (_, u') => if u' /= nd.nodeId then Left (NodeCollision nd.nodeId) else case nd.instr of
          InstCon sid cid FreshCell => if not (isAllowedSum allowed sid) then Left (IneligibleSum sid)
            else Right ((mkStmtNode nd.nodeId (TSum sid) nd.home nd.src (InstCon sid cid StaticCell)).node, SM.insert nd.nodeId.ordinal (nd, sid, cid) pm)
          _ => Left (NotFresh nd.nodeId)
      (ns, iOut, pOut) <- goNodes slots rest im' pm'
      Right (nd' :: ns, iOut, pOut)
    checkDeps : SM.SortedMap Nat (Nat, UOpId) -> SM.SortedMap Nat UOpId -> Nat -> List UOpId -> Either PromotionError ()
    checkDeps _ _ _ [] = Right ()
    checkDeps slots im k (d :: ds) = do
      () <- case SM.lookup d.ordinal slots of
        Just (pos, sId) => if pos < k then (if sId == d then Right () else Left (PromotionMismatch d)) else checkImm d
        Nothing => checkImm d
      checkDeps slots im k ds
      where checkImm : UOpId -> Either PromotionError ()
            checkImm x = case SM.lookup x.ordinal im of
              Just iId => if iId == x then Right () else Left (ImmortalCollision x)
              Nothing => Left (UnavailableOperand x)
    verifyOrder : SM.SortedMap Nat (Nat, UOpId) -> SM.SortedMap Nat UOpId -> SM.SortedMap Nat (UOpNode, Nat, Nat) -> Nat -> List UOpId -> Either PromotionError ()
    verifyOrder _ _ _ _ [] = Right ()
    verifyOrder slots im pm k (u :: rest) = case SM.lookup u.ordinal slots of
      Nothing => Left (MissingPromotion u)
      Just (j, _) => if j /= k then Left (DuplicatePromotion u) else case SM.lookup u.ordinal pm of
        Nothing => Left (MissingPromotion u)
        Just (nd, _, _) => if nd.nodeId /= u then Left (PromotionMismatch u) else do () <- checkDeps slots im k nd.src; verifyOrder slots im pm (S k) rest

public export
record PromotedFunctions (0 allowed : SM.SortedMap Nat ()) (0 before : List FnGraph) where
  constructor PromotedInOrder
  bodies : List FnGraph
  delta : DeltaRow before bodies
  count : Nat
  0 laws : All2 (FnPromoProof allowed) before bodies

export promoteFnsST : (allowed : SM.SortedMap Nat ()) -> (fns : List FnGraph) -> (FnGraph -> ST s (Maybe (List UOpId))) ->
                      ST s (Either (String, PromotionError) (PromotedFunctions allowed fns))
promoteFnsST allowed fns discover = go fns where
  go : (rem : List FnGraph) -> ST s (Either (String, PromotionError) (PromotedFunctions allowed rem))
  go [] = pure (Right (PromotedInOrder [] DeltaNil 0 Nil2))
  go (fg :: rest) = case !(discover fg) of
    Nothing => map (map (\(PromotedInOrder ys d c ls) => PromotedInOrder (fg :: ys) (DeltaKeep d) c (Cons2 (fnPromoRefl fg) ls))) (go rest)
    Just ord => case promoteFnFromOrder allowed fg ord of
      Left err => pure (Left (fg.fnName, err))
      Right (after ** prf) => map (map (\(PromotedInOrder ys d c ls) => PromotedInOrder (after :: ys) (DeltaReplace d) (c + length ord) (Cons2 prf ls))) (go rest)

-- ---------------------------------------------------------------------------
-- 4. CAF purity checker, rewrite rule algebra, and body edit runners
-- ---------------------------------------------------------------------------

public export plainAt : Maybe LayoutTable -> HwTarget -> UIRModule -> List Nat
plainAt place hw m = mapMaybe (\s => if s.needsRC then Nothing else Just s.sumId) (fromMaybe (computeLayouts m hw) place).sums

public export cafNodePureWith : (FnId -> Bool) -> UOpNode -> Bool
cafNodePureWith calleeOk nd =
  not (isBlockOp nd.op && nd.op /= OpMemoDelay) &&
  not (elem nd.op [ OpLoad, OpStore, OpExchange, OpShuffle, OpCrash, OpGuard, OpMemoForce
                  , OpIsUnique, OpAlloc, OpReset, OpReuse, OpDup, OpDrop, OpHole, OpFrameOp
                  , OpArrayBuild, OpArrayIndex, OpArrayUpdate, OpSync, OpApply ]) &&
  case nd.instr of
    InstExtCall (BuiltinCall bs) => canEliminate (builtinExtSym bs).effects && not (elem bs
      [ SymStrFreeze, SymStrPutS, SymStrPutC, SymStrPutI, SymStrPutU, SymStrPutD, SymStrPutB ])
    InstExtCall (RustCall nm) => isPureSealedRuntime nm
    InstCall callee _ => calleeOk callee; InstTailCall callee _ => calleeOk callee
    InstReturn => True; InstJump _ => True; InstSwitch _ _ => True
    _ => nodeDroppable nd

public export cafNodeLocalPure : UOpNode -> Bool
cafNodeLocalPure = cafNodePureWith (const True)

public export record ClosedCafPureEnv (0 mod : UIRModule) (0 pureFns : SM.SortedMap Nat ()) where constructor MkClosedCafPureEnv
public export
record CafAdmissible (0 mod : UIRModule) (0 fg : FnGraph) where
  constructor MkCafAdmissible
  pureFns : SM.SortedMap Nat ()
  0 envClosed : ClosedCafPureEnv mod pureFns

export checkClosedCafPureEnv : (mod : UIRModule) -> (pureFns : SM.SortedMap Nat ()) -> Maybe (Subset () (\_ => ClosedCafPureEnv mod pureFns))
checkClosedCafPureEnv mod pureFns =
  let byOrd = foldl (\m, g => if isJust (SM.lookup g.fnId.ordinal pureFns)
                                then SM.insert g.fnId.ordinal g m else m) SM.empty mod.fns
  in if checkMapBool (\ord, () => maybe False (\g => g.fnId.ordinal == ord && all (cafNodePureWith (\c => isJust (SM.lookup c.ordinal pureFns))) g.nodes) (SM.lookup ord byOrd)) pureFns
     then Just (Element () MkClosedCafPureEnv) else Nothing

export checkCafAdmissible : (0 mod : UIRModule) -> (pureFns : SM.SortedMap Nat ()) -> (0 envClosed : ClosedCafPureEnv mod pureFns) ->
                          (fg : FnGraph) -> Maybe (CafAdmissible mod fg)
checkCafAdmissible _ pureFns envClosed fg =
  if fg.retTy /= TUnit && fg.rootArgs == Just [] && all (cafNodePureWith (\c => isJust (SM.lookup c.ordinal pureFns))) fg.nodes
     then Just (MkCafAdmissible pureFns envClosed) else Nothing

public export
record TailCallEdit where
  constructor MkTailCallEdit
  rgnId : RegionId
  termId : UOpId
  callee : FnId
  place : Maybe Loc
  callId : UOpId
  args : List UOpId

cafIds : FnGraph -> (UOpId, UOpId, UOpId)
cafIds fg = let (m, n1) = allot (definitionCapacity fg); (f, n2) = allot n1 in (m, f, fst (allot n2))

cafWrapGraph : FnGraph -> FnGraph
cafWrapGraph fg =
  let newRoot = fst (allot (regionCapacity fg))
      (mId, fId, rId) = cafIds fg
      rootRgn = MkRegionNode newRoot Nothing RgnFnBody [] [] [mId, fId] rId
      added = [ (mkStmtNode mId (TMemo fg.retTy) newRoot [] (InstMemoDelay True fg.root)).node
              , (mkStmtNode fId fg.retTy newRoot [mId] (InstMemoForce (MkLoc "" 0 0)) {result = Refl}).node
              , (mkTermNode rId newRoot [fId] InstReturn).node ]
  in MkFnGraph fg.fnId fg.fnName fg.retTy newRoot (fg.nodes ++ added)
       (map (\rn => if rn.rgnId == fg.root then { parent := Just newRoot, kind := RgnMemo } rn else rn) fg.regions ++ [rootRgn])

tailToCallGraph : SM.SortedMap Nat TailCallEdit -> SM.SortedMap Nat TailCallEdit -> List TailCallEdit -> FnGraph -> FnGraph
tailToCallGraph byTerm byRgn edits fg = MkFnGraph fg.fnId fg.fnName fg.retTy fg.root
  (map (\nd => maybe nd (\e => (mkTermNode nd.nodeId e.rgnId [e.callId] InstReturn).node) (SM.lookup nd.nodeId.ordinal byTerm)) fg.nodes
   ++ map (\e => (mkStmtNode e.callId fg.retTy e.rgnId e.args (InstCall e.callee e.place) {result = Refl}).node) edits)
  (map (\rn => maybe rn (\e => { stmts := rn.stmts ++ [e.callId] } rn) (SM.lookup rn.rgnId.ordinal byRgn)) fg.regions)

export
data Rule : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) -> (0 before, after : FnGraph) -> (0 sites : Group before after) -> Type where
  RSeq : Rule place p plain f mid g1 -> Rule place p plain mid h g2 -> Rule place p plain f h (GChain g1 g2)
  PullStep : {0 before, afterG : FnGraph} -> (0 sig : graphSignature afterG = graphSignature before) ->
             (0 sameName : afterG.fnName = before.fnName) ->
             (0 shrinks : LT (countBuilds afterG) (countBuilds before)) ->
             Rule Nothing PhPostDefunc plain before afterG (GStep (cong (.fnId) sig) sameName)
  CafWrapStep : {0 before, afterG : FnGraph} -> (0 sig : graphSignature afterG = graphSignature before) ->
                (0 sameName : afterG.fnName = before.fnName) ->
                Rule Nothing PhPostArrays plain before afterG (GStep (cong (.fnId) sig) sameName)
  TailToCallStep : {0 before, afterG : FnGraph} -> (0 sig : graphSignature afterG = graphSignature before) ->
                   (0 sameName : afterG.fnName = before.fnName) ->
                   Rule Nothing PhPostArrays plain before afterG (GStep (cong (.fnId) sig) sameName)

export
data Edit : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  Same : Edit place p plain f
  Used : (g : FnGraph) -> {0 group : Group f g} -> (0 paid : Rule place p plain f g group) -> Edit place p plain f

export keep : Edit place p plain f
keep = Same
public export 0 chainRule : Rule place p plain f mid g1 -> Rule place p plain mid h g2 -> Rule place p plain f h (GChain g1 g2)
chainRule = RSeq
export chainEdit : {0 f, g : FnGraph} -> {0 g1 : Group f g} -> (gLive : FnGraph) -> {0 eqG : gLive = g} ->
                   (0 first : Rule place p plain f g g1) -> Edit place p plain g -> Edit place p plain f
chainEdit gLive {eqG = Refl} first Same = Used gLive first
chainEdit _ first (Used h second) = Used h (RSeq first second)

export useEdit : Edit place p plain f -> Lazy r -> ((g : FnGraph) -> {0 grp : Group f g} -> (0 rule : Rule place p plain f g grp) -> r) -> r
useEdit Same k _ = k; useEdit (Used g rule) _ ch = ch g rule

public export
data PullRoundResult : (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  NoPullCandidates : (0 complete : CompleteArrayFn f) -> PullRoundResult plain f
  FusedPullStep : (after : FnGraph) -> {0 g : FnGraph} -> (0 same : after = g) -> {0 grp : Group f g} ->
                  (0 rule : Rule Nothing PhPostDefunc plain f g grp) -> (fusedCount, remaining : Nat) ->
                  (0 counted : countBuilds after = remaining) -> (0 shrinks : LT (countBuilds g) (countBuilds f)) -> PullRoundResult plain f
  FuseStepFailed : PullLookupError -> PullRoundResult plain f

export fusePullRoundST : {0 plain : List Nat} -> (fg0 : FnGraph) -> (live : Nat) -> (0 exact : countBuilds fg0 = live) -> ST s (PullRoundResult plain fg0)
fusePullRoundST fg0 live exact = case scanNodesOk fg0 (buildPullIndex fg0) fg0.nodes of
  ScanErr err => pure (FuseStepFailed err)
  ScanKeep kept => pure (NoPullCandidates (kept, mutationSites fg0.nodes))
  ScanFuse fusable => do
    Right tbl <- buildPullTable fg0 fusable | Left err => pure (FuseStepFailed err)
    let after = pullApplyGraph tbl fg0
    pure $ case checkValidPullTableAt fg0 fusable tbl after of
      Left err => FuseStepFailed err
      Right () => case sameSignatureDec after fg0 of
        No _ => FuseStepFailed (ErrPullSignatureChanged fg0.fnId)
        Yes sigEq => case decEq after.fnName fg0.fnName of
          No _ => FuseStepFailed (ErrPullSignatureChanged fg0.fnId)
          Yes nmEq => case decLTE (S (countBuilds after)) live of
            ENo _ => FuseStepFailed (ErrPullNoDecrease (countBuilds after) live)
            EYes lt =>
              let 0 smaller = replace {p = \n => LT (countBuilds after) n} (sym exact) lt
              in FusedPullStep after Refl (PullStep sigEq nmEq smaller) (length fusable) (countBuilds after) Refl smaller

wrapNoTails : {0 plain : List Nat} -> (fg : FnGraph) -> Edit Nothing PhPostArrays plain fg
wrapNoTails fg = let w = cafWrapGraph fg in case (sameSignatureDec w fg, decEq w.fnName fg.fnName) of
  (Yes sig, Yes nmEq) => Used w (CafWrapStep sig nmEq)
  _ => keep

export wrapPureCaf : {0 plain : List Nat} -> {0 mod : UIRModule} -> (fg : FnGraph) -> (wit : CafAdmissible mod fg) -> Edit Nothing PhPostArrays plain fg
wrapPureCaf {plain} fg wit = if not (anyList ((== OpTailCall) . (.op)) fg.nodes) then wrapNoTails fg else
  let edits : List TailCallEdit
      edits = runST (\s => do
        nm <- loadNodeTblST fg.nodes; rm <- loadRgnTblST fg.regions; kids <- buildChildRgnTblST True fg.regions
        sub <- collectSubtreeRegionsST (regionCapacity fg) kids fg.root
        nextN <- newSTRef (definitionCapacity fg); acc <- newSTVec 8
        ok <- allListST (\r => do
          Just rn <- lookupST rm r | Nothing => pure True
          Just tn <- lookupST nm rn.term | Nothing => pure True
          case tn.instr of
            InstTailCall fn place => if tn.home /= r then pure False else do
              cid <- allotST nextN; ignore (pushSTVec acc (MkTailCallEdit r tn.nodeId fn place cid tn.src)); pure True
            _ => pure True) sub
        if ok then toListSTVec acc else pure [])
  in case edits of
    [] => keep
    es@(_ :: _) =>
      let byTerm = mapByKey (.termId.ordinal) es
          byRgn = mapByKey (.rgnId.ordinal) es
          out = tailToCallGraph byTerm byRgn es fg
      in case (sameSignatureDec out fg, decEq out.fnName fg.fnName) of
           (Yes sig, Yes nmEq) => if anyList ((== OpTailCall) . (.op)) out.nodes || isNothing (checkCafAdmissible mod wit.pureFns wit.envClosed out)
                        then keep else chainEdit {eqG = Refl} out (TailToCallStep sig nmEq) (wrapNoTails out)
           _ => keep

-- ---------------------------------------------------------------------------
-- 5. Rewrite row certificates and phase-indexed Revision ledger
-- ---------------------------------------------------------------------------

export
data RewriteRow : (0 hw : HwTarget) -> (0 layoutSrc, source : UIRModule) -> (0 before, after : FnGraph) -> Type where
  RwKeep : RewriteRow hw layoutSrc source f f
  RwSpine : (0 edit : Maybe (SpineEdit (SpineOptimize (plainAt Nothing hw layoutSrc) (rewritePermissions source) (constructorRows source.sums)) f)) ->
            (0 exact : g = fst (dceAndCompact (rewritePermissions source) (installOps f edit).graph)) -> RewriteRow hw layoutSrc source f g

public export 0 rwKeep : RewriteRow hw layoutSrc source f f
rwKeep = RwKeep
export 0 rwSpine : {0 plain : List Nat} -> {0 facts : CallPermissions ShareAndDiscard} -> {0 rows : ConstructorRows} ->
                   (0 _ : plain = plainAt Nothing hw layoutSrc) -> (0 _ : facts = rewritePermissions source) -> (0 _ : rows = constructorRows source.sums) ->
                   (0 edit : Maybe (SpineEdit (SpineOptimize plain facts rows) f)) ->
                   (0 exact : g = fst (dceAndCompact facts (installOps f edit).graph)) -> RewriteRow hw layoutSrc source f g
rwSpine Refl Refl Refl = RwSpine

public export 0 RewriteRows : HwTarget -> UIRModule -> UIRModule -> List FnGraph -> List FnGraph -> Type
RewriteRows hw layoutSrc source = All2 (\f, g => RewriteRow hw layoutSrc source f g)

export defuncIdle : UIRModule -> Bool
defuncIdle m = null m.closures && allList (allList (closedTys Functions) . snd) m.sums && allList ready m.fns where
  settled : RegionNode -> Bool
  settled r = case r.kind of RgnLambda => False; RgnMemo => null r.args; RgnFnBody => not (anyList (\a => a.argMode == Owned) r.args); _ => True
  ready : FnGraph -> Bool
  ready f = allList settled f.regions && packedSource f && allClosed Functions f && allList (allowedInPhase PhPostDefunc . (.op)) f.nodes

export arraysIdle : UIRModule -> Bool
arraysIdle m = allList (\f => scan False False f.nodes) m.fns where
  scan : Bool -> Bool -> List UOpNode -> Bool
  scan _ _ [] = True
  scan b a (n :: ns) = case n.op of OpArrayBuild => not a && scan True a ns; OpArrayIndex => not b && scan b True ns; op => not (arrayMutationOp op) && scan b a ns

data Sweep : (0 place : Maybe LayoutTable) -> (0 at : Phase) -> (0 plain : List Nat) -> (0 stable, task : FnGraph -> Type) -> (0 input, rest, rev : List FnGraph) -> Type where
  Begin : Sweep place p plain a b xs xs []
  Kept : Sweep place p plain a b xs (f :: fs) acc -> Verdict (a f) (b f) -> Sweep place p plain a b xs fs (f :: acc)
  Changed : Sweep place p plain a b xs (f :: fs) acc -> b f -> {0 group : Group f g} -> Rule place p plain f g group -> Sweep place p plain a b xs fs (g :: acc)

export
data Revision : {0 hw : HwTarget} -> {0 imports : RustRegistry} -> (0 src : PassInput hw imports) ->
                (0 pl0, pl1 : Maybe LayoutTable) -> (0 p, q : Phase) -> (0 before, after : UIRModule) -> Type where
  Still : (0 _ : LinkedProof p imports m) -> Revision src pl pl p p m m
  Chain : (0 _ : Revision src pl0 pl1 p q x y) -> (0 _ : Revision src pl1 pl2 q r y z) -> Revision src pl0 pl2 p r x z
  Bodies : (0 _ : LinkedProof p imports m) -> (0 _ : Sweep pl p (plainAt pl hw m) a b m.fns [] rev) -> Revision src pl pl p p m (MkUIRModule m.roots m.nextFn m.sums m.closures (reverse rev))
  NoClosures : (0 src : PassInput hw imports) -> (0 _ : defuncIdle src.input.mod = True) -> Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod src.input.mod
  NoPulls : (0 _ : LinkedProof PhPostDefunc imports m) -> (0 _ : arraysIdle m = True) -> Revision src Nothing Nothing PhPostDefunc PhPostArrays m m
  CompleteArrays : (0 _ : Revision src Nothing Nothing PhPostDefunc PhPostDefunc before after) -> (0 _ : ArrayPhaseComplete after) -> Revision src Nothing Nothing PhPostDefunc PhPostArrays before after
  CrossLayout : (0 cfg : OptNotesConfig) -> (0 notes : List OptNote) -> (0 _ : LinkedProof PhPostArrays imports m) -> (0 _ : computeLayoutsWithNotesForImage src.product cfg m hw = Right (layouts, notes)) -> Revision src Nothing (Just layouts) PhPostArrays PhPostArrays m m
  PromoteStatic : (0 allowed : SM.SortedMap Nat ()) -> (0 _ : LinkedProof PhPostArrays imports before) -> (0 _ : LinkedProof PhPostArrays imports after) ->
                  (0 _ : after.roots = before.roots) -> (0 _ : after.nextFn = before.nextFn) -> (0 _ : after.sums = before.sums) -> (0 _ : after.closures = before.closures) ->
                  (0 _ : ClosedPromoSums before allowed) -> (0 _ : All2 (FnPromoProof allowed) before.fns after.fns) -> Revision src Nothing Nothing PhPostArrays PhPostArrays before after
  RewritePass : {0 layoutSrc : UIRModule} -> (0 _ : layoutSrc.sums = before.sums) ->
                (0 _ : LinkedProof PhPostArrays imports before) -> (0 _ : LinkedProof PhPostArrays imports (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)) ->
                (0 _ : RewriteRows hw layoutSrc before before.fns outFns) -> Revision src Nothing Nothing PhPostArrays PhPostArrays before (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)
  SplitPass : (0 _ : SplitExecution before after) -> (0 _ : LinkedProof PhPostArrays imports before) -> (0 _ : LinkedProof PhPostArrays imports after) -> Revision src Nothing Nothing PhPostArrays PhPostArrays before after
  RevCarrier : (0 _ : LinkedProof PhPostDefunc imports x) -> (0 _ : LinkedProof PhPostDefunc imports y) -> (0 _ : CarrierStep x y) -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc x y
  RevLiftedFunctions : {0 liftOut : ClosedImage} -> {0 report : ClosureReport} -> (0 _ : liftFunctions {keepOrigins} src.input = Right (liftOut, report)) -> (0 _ : programModule p = installClosed src.input.mod liftOut) -> Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod (programModule p)
  RevInlineImage : {0 p : Program PhPostDefunc imports} -> {0 done : Inlined imports p.roots} ->
                   {0 valid : LinkedProof PhPostDefunc imports (programModule p)} ->
                   (0 observed : demandProgram d = programModule p) ->
                   (0 _ : runInlining {keepOrigins} cfg p d observed valid = Right done) -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc (programModule p) done.inlinedModule
  RevPruned : (0 _ : LinkedProof PhPostDefunc imports m) -> (0 _ : pruneDispatch m input = Right (RevisedRows outFns delta)) -> (0 _ : LinkedProof PhPostDefunc imports (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)) -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)
  RevSplitColumns : (0 _ : LinkedProof PhPostDefunc imports m) -> (0 _ : unboxColumns hw m = Right (RevisedRows outFns delta, stats)) -> (0 _ : LinkedProof PhPostDefunc imports (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)) -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)
  RevSmallNat : (0 _ : LinkedProof PhPostArrays imports m) ->
                (0 _ : demoteSmallNats m = MkSmallNatOut outFns delta stats) ->
                (0 _ : LinkedProof PhPostArrays imports (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)) ->
                Revision src Nothing Nothing PhPostArrays PhPostArrays m (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)
  RevWriterWorkers : (0 _ : LinkedProof PhPostArrays imports m) -> (0 _ : lowerStringWriters m = WritersChanged m Refl nextFn outFns delta stats) -> (0 _ : LinkedProof PhPostArrays imports (MkUIRModule m.roots nextFn m.sums m.closures outFns)) -> Revision src Nothing Nothing PhPostArrays PhPostArrays m (MkUIRModule m.roots nextFn m.sums m.closures outFns)
  RevClosedDelays : (0 _ : LinkedProof PhPostArrays imports m) -> (0 _ : closeSuspensions hw m prior = Right (ClosedDelaysTo closed)) -> (0 _ : LinkedProof PhPostArrays imports (installClosed m closed.image)) -> Revision src Nothing Nothing PhPostArrays PhPostArrays m (installClosed m closed.image)
  RevReturnWorkers : (0 receipt : DirectReturns src calls d) -> Revision src Nothing Nothing PhPostArrays PhPostArrays (demandProgram (originalCalls calls)) (demandProgram d)
  RevAllocated : {0 alloc : MemoryAllocation d} -> {0 checked : LinkedProof PhPostMemory imports (ownedGraph d alloc.outFns)} ->
                 (0 _ : LinkedProof PhPostArrays imports (demandProgram d)) -> (0 _ : allocateRowsWithNotes imports cfg protect table d = Right alloc) ->
                 (0 _ : LinkedProof PhPostMemory imports (ownedGraph d alloc.outFns)) -> (0 _ : Promises table (ownedGraph d alloc.outFns) checked) ->
                 (0 _ : Charged table (ownedGraph d alloc.outFns).roots (linkedSignatures checked) (ownedGraph d alloc.outFns).fns) -> Revision src (Just table) (Just table) PhPostArrays PhPostMemory (demandProgram d) (ownedGraph d alloc.outFns)
  Renewed : {0 d : Demands} -> {0 alloc : MemoryAllocation d} ->
            {0 change : Repaid alloc.outFns} ->
            {0 checked : LinkedProof PhPostMemory imports (ownedGraph d change.bodies)} ->
            (0 _ : allocateRowsWithNotes imports cfg protect table d = Right alloc) ->
            (0 _ : renew cfg table d alloc protect = Just change) ->
            (0 _ : LinkedProof PhPostMemory imports (ownedGraph d change.bodies)) ->
            (0 _ : Promises table (ownedGraph d change.bodies) checked) ->
            (0 _ : Charged table (ownedGraph d change.bodies).roots (linkedSignatures checked) change.bodies) ->
            Revision src (Just table) (Just table) PhPostMemory PhPostMemory (ownedGraph d alloc.outFns) (ownedGraph d change.bodies)
  RevReusedCells : (0 _ : LinkedProof PhPostMemory imports m) -> (0 _ : Charged table m.roots (linkedSignatures input) m.fns) -> (0 _ : runDropSpecAndExpandReuse table m input paid = Right r) ->
                   (0 _ : LinkedProof PhPostMemory imports (MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies)) -> (0 _ : (checkSpecializations table m input paid r checked).fst = Right ()) -> Revision src (Just table) (Just table) PhPostMemory PhPostMemory m (MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies)
  RevLoopWorkers : {0 tailOut : TailOutput m} -> {0 checked : LinkedProof PhPostTRMC imports (tailModule m tailOut)} ->
                   {0 countedFns : List FnGraph} -> {0 countedDelta : DeltaRow (tailModule m tailOut).fns countedFns} ->
                   {0 cfg : OptNotesConfig} -> {0 tailStats : TailStats} -> {0 tailNotes : List OptNote} ->
                   (0 _ : LinkedProof PhPostMemory imports m) -> (0 _ : runTailPassWithNotes cfg table m = Right (tailOut, tailStats, tailNotes)) -> (0 _ : LinkedProof PhPostTRMC imports (tailModule m tailOut)) ->
                   (0 _ : lowerCountedLoops table (tailModule m tailOut) checked = Right (countedFns ** countedDelta)) -> (0 _ : LinkedProof PhPostTRMC imports (MkUIRModule m.roots tailOut.nextFn m.sums m.closures countedFns)) -> Revision src (Just table) (Just table) PhPostMemory PhPostTRMC m (MkUIRModule m.roots tailOut.nextFn m.sums m.closures countedFns)
  RevFramed : (0 prior : LinkedProof PhPostTRMC imports m) -> (0 credits : Counted table (linkedSignatures prior) m) ->
              (0 loans : FrameLoans table (linkedSignatures prior) m credits out) ->
              (0 checked : LinkedProof PhPostFrames imports out) -> (0 _ : FrameReceipt prior checked loans) ->
              Revision src (Just table) (Just table) PhPostTRMC PhPostFrames m out

export 0 revisionRoots : {0 x, y : UIRModule} -> Revision src pl0 pl1 p q x y -> y.roots = x.roots
revisionRoots (Still _) = Refl
revisionRoots (Chain l r) = trans (revisionRoots r) (revisionRoots l)
revisionRoots (Bodies _ _) = Refl
revisionRoots (NoClosures _ _) = Refl
revisionRoots (NoPulls _ _) = Refl
revisionRoots (CompleteArrays prev _) = revisionRoots prev
revisionRoots (CrossLayout _ _ _ _) = Refl
revisionRoots (PromoteStatic _ _ _ sameRoots _ _ _ _ _) = sameRoots
revisionRoots (RewritePass _ _ _ _) = Refl
revisionRoots (SplitPass exec _ _) = cong (.roots) (splitShape exec)
revisionRoots (RevCarrier _ _ step) = carrierRoots step
revisionRoots (RevLiftedFunctions _ opened) = cong (.roots) opened
revisionRoots (RevInlineImage {p} {done} _ _) = trans (inlineRoots done) (sym (programRoots p))
revisionRoots (RevPruned _ _ _) = Refl
revisionRoots (RevSplitColumns _ _ _) = Refl
revisionRoots (RevSmallNat _ _ _) = Refl
revisionRoots (RevWriterWorkers _ _ _) = Refl
revisionRoots (RevClosedDelays _ _ _) = Refl
revisionRoots (RevReturnWorkers receipt) = directRoots receipt
revisionRoots (RevAllocated _ _ _ _ _) = Refl
revisionRoots (Renewed _ _ _ _ _) = Refl
revisionRoots (RevReusedCells _ _ _ _ _) = Refl
revisionRoots (RevLoopWorkers _ _ _ _ _) = Refl
revisionRoots (RevFramed _ _ loans _ _) = frameRoots loans

export 0 unchanged : (0 _ : LinkedProof p imports m) -> Revision src pl pl p p m m
unchanged = Still
export 0 admitRewriteRound : {0 layoutSrc : UIRModule} -> (0 _ : layoutSrc.sums = before.sums) -> (0 _ : LinkedProof PhPostArrays imports before) -> (0 _ : LinkedProof PhPostArrays imports (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)) -> (0 _ : RewriteRows hw layoutSrc before before.fns outFns) -> Revision src Nothing Nothing PhPostArrays PhPostArrays before (MkUIRModule before.roots before.nextFn before.sums before.closures outFns)
admitRewriteRound = RewritePass
export 0 admitSplitPass : (0 _ : SplitExecution before after) -> (0 _ : LinkedProof PhPostArrays imports before) -> (0 _ : LinkedProof PhPostArrays imports after) -> Revision src Nothing Nothing PhPostArrays PhPostArrays before after
admitSplitPass = SplitPass
export 0 promoteStaticRevision : {0 allowed : SM.SortedMap Nat ()} -> (0 _ : LinkedProof PhPostArrays imports before) -> (0 _ : LinkedProof PhPostArrays imports after) -> (0 _ : after.roots = before.roots) -> (0 _ : after.nextFn = before.nextFn) -> (0 _ : after.sums = before.sums) -> (0 _ : after.closures = before.closures) -> (0 _ : ClosedPromoSums before allowed) -> (0 _ : All2 (FnPromoProof allowed) before.fns after.fns) -> Revision src Nothing Nothing PhPostArrays PhPostArrays before after
promoteStaticRevision {allowed} = PromoteStatic allowed
export 0 admitCarrierImage : (0 _ : LinkedProof PhPostDefunc imports x) -> (0 _ : LinkedProof PhPostDefunc imports y) -> (0 _ : CarrierStep x y) -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc x y
admitCarrierImage = RevCarrier
export 0 admitLiftedFunctions : {0 p : Program PhPostDefunc imports} -> {0 liftOut : ClosedImage} -> {0 report : ClosureReport} -> (0 _ : liftFunctions {keepOrigins} src.input = Right (liftOut, report)) -> (0 _ : programModule p = installClosed src.input.mod liftOut) -> Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod (programModule p)
admitLiftedFunctions = RevLiftedFunctions
export 0 admitInlineImage : {0 p : Program PhPostDefunc imports} -> {0 done : Inlined imports p.roots} -> {0 valid : LinkedProof PhPostDefunc imports (programModule p)} -> (0 obs : demandProgram d = programModule p) -> (0 _ : runInlining {keepOrigins} cfg p d obs valid = Right done) -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc (programModule p) done.inlinedModule
admitInlineImage = RevInlineImage
export 0 admitPruned : (0 _ : LinkedProof PhPostDefunc imports m) -> (0 _ : pruneDispatch m input = Right (RevisedRows outFns delta)) -> (0 _ : LinkedProof PhPostDefunc imports (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)) -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)
admitPruned = RevPruned
export 0 admitSplitColumns : (0 _ : LinkedProof PhPostDefunc imports m) -> (0 _ : unboxColumns hw m = Right (RevisedRows outFns delta, stats)) -> (0 _ : LinkedProof PhPostDefunc imports (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)) -> Revision src Nothing Nothing PhPostDefunc PhPostDefunc m (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)
admitSplitColumns = RevSplitColumns
export 0 admitSmallNat : (0 _ : LinkedProof PhPostArrays imports m) ->
                         (0 _ : demoteSmallNats m = MkSmallNatOut outFns delta stats) ->
                         (0 _ : LinkedProof PhPostArrays imports (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)) ->
                         Revision src Nothing Nothing PhPostArrays PhPostArrays m (MkUIRModule m.roots m.nextFn m.sums m.closures outFns)
admitSmallNat = RevSmallNat
export 0 admitWriterWorkers : (0 _ : LinkedProof PhPostArrays imports m) -> (0 _ : lowerStringWriters m = WritersChanged m Refl nextFn outFns delta stats) -> (0 _ : LinkedProof PhPostArrays imports (MkUIRModule m.roots nextFn m.sums m.closures outFns)) -> Revision src Nothing Nothing PhPostArrays PhPostArrays m (MkUIRModule m.roots nextFn m.sums m.closures outFns)
admitWriterWorkers = RevWriterWorkers
export 0 admitClosedDelays : (0 _ : LinkedProof PhPostArrays imports m) -> (0 _ : closeSuspensions hw m prior = Right (ClosedDelaysTo closed)) -> (0 _ : LinkedProof PhPostArrays imports (installClosed m closed.image)) -> Revision src Nothing Nothing PhPostArrays PhPostArrays m (installClosed m closed.image)
admitClosedDelays = RevClosedDelays
export 0 admitReturnWorkers : (0 _ : DirectReturns src calls d) -> Revision src Nothing Nothing PhPostArrays PhPostArrays (demandProgram (originalCalls calls)) (demandProgram d)
admitReturnWorkers = RevReturnWorkers
export 0 admitAllocated : {0 alloc : MemoryAllocation d} -> {0 checked : LinkedProof PhPostMemory imports (ownedGraph d alloc.outFns)} -> (0 _ : LinkedProof PhPostArrays imports (demandProgram d)) -> (0 _ : allocateRowsWithNotes imports cfg protect table d = Right alloc) -> (0 _ : LinkedProof PhPostMemory imports (ownedGraph d alloc.outFns)) -> (0 _ : Promises table (ownedGraph d alloc.outFns) checked) -> (0 _ : Charged table (ownedGraph d alloc.outFns).roots (linkedSignatures checked) (ownedGraph d alloc.outFns).fns) -> Revision src (Just table) (Just table) PhPostArrays PhPostMemory (demandProgram d) (ownedGraph d alloc.outFns)
admitAllocated = RevAllocated
export 0 admitReusedCells : (0 _ : LinkedProof PhPostMemory imports m) -> (0 _ : Charged table m.roots (linkedSignatures input) m.fns) -> (0 _ : runDropSpecAndExpandReuse table m input paid = Right r) -> (0 _ : LinkedProof PhPostMemory imports (MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies)) -> (0 _ : (checkSpecializations table m input paid r checked).fst = Right ()) -> Revision src (Just table) (Just table) PhPostMemory PhPostMemory m (MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies)
admitReusedCells = RevReusedCells
export 0 admitLoopWorkers : {0 tailOut : TailOutput m} -> {0 checked : LinkedProof PhPostTRMC imports (tailModule m tailOut)} -> {0 countedFns : List FnGraph} -> {0 countedDelta : DeltaRow (tailModule m tailOut).fns countedFns} -> {0 cfg : OptNotesConfig} -> {0 tailStats : TailStats} -> {0 tailNotes : List OptNote} -> (0 _ : LinkedProof PhPostMemory imports m) -> (0 _ : runTailPassWithNotes cfg table m = Right (tailOut, tailStats, tailNotes)) -> (0 _ : LinkedProof PhPostTRMC imports (tailModule m tailOut)) -> (0 _ : lowerCountedLoops table (tailModule m tailOut) checked = Right (countedFns ** countedDelta)) -> (0 _ : LinkedProof PhPostTRMC imports (MkUIRModule m.roots tailOut.nextFn m.sums m.closures countedFns)) -> Revision src (Just table) (Just table) PhPostMemory PhPostTRMC m (MkUIRModule m.roots tailOut.nextFn m.sums m.closures countedFns)
admitLoopWorkers a b c d e = RevLoopWorkers a b c d e
export 0 admitFramed : (0 prior : LinkedProof PhPostTRMC imports m) -> (0 credits : Counted table (linkedSignatures prior) m) -> (0 loans : FrameLoans table (linkedSignatures prior) m credits out) -> (0 checked : LinkedProof PhPostFrames imports out) -> (0 _ : FrameReceipt prior checked loans) -> Revision src (Just table) (Just table) PhPostTRMC PhPostFrames m out
admitFramed = RevFramed
export 0 alreadyClosed : (src : PassInput hw imports) -> defuncIdle src.input.mod = True -> out = src.input.mod -> Revision src Nothing Nothing PhPreDefunc PhPostDefunc src.input.mod out
alreadyClosed src idle Refl = NoClosures src idle
export 0 noArrayWork : (m : UIRModule) -> (0 _ : LinkedProof PhPostDefunc imports m) -> (0 _ : arraysIdle m = True) -> Revision src Nothing Nothing PhPostDefunc PhPostArrays m m
noArrayWork _ = NoPulls
export 0 compose : (0 _ : Revision src pl0 pl1 p q x y) -> (0 _ : Revision src pl1 pl2 q r y z) -> Revision src pl0 pl2 p r x z
compose = Chain
export 0 crossLayout : (0 cfg : OptNotesConfig) -> (0 _ : LayoutTable) -> (0 notes : List OptNote) -> (0 _ : LinkedProof PhPostArrays imports m) -> (0 _ : computeLayoutsWithNotesForImage src.product cfg m hw = Right (layouts, notes)) -> Revision src Nothing (Just layouts) PhPostArrays PhPostArrays m m
crossLayout cfg _ notes = CrossLayout cfg notes

export
data Swept : (0 src : PassInput hw imports) -> (0 place : Maybe LayoutTable) -> (0 p, q : Phase) -> (0 input : UIRModule) -> Type where
  SweptUnchanged : (0 evidence : Revision src place place p p input input) -> Swept src place p p input
  SweptChanged : (fs : List FnGraph) -> (delta : DeltaRow input.fns fs) -> (0 evidence : Revision src place place p q input (MkUIRModule input.roots input.nextFn input.sums input.closures fs)) -> Swept src place p q input

export checkSwept : {0 imports : RustRegistry} -> {q : Phase} -> PhaseUpgrade p q -> (input : UIRModule) -> LinkedProof p imports input ->
                    Swept src place p q input -> Either VerifyError (out : UIRModule ** Subset (LinkedProof q imports out) (\_ => Revision src place place p q input out))
checkSwept _ input lp (SweptUnchanged ev) = Right (input ** Element lp ev)
checkSwept up input lp (SweptChanged fs delta ev) = do
  ok <- checkSameSpaceDelta up imports input lp fs delta
  Right (MkUIRModule input.roots input.nextFn input.sums input.closures fs ** Element ok ev)

export sweep : {0 stable, task : FnGraph -> Type} -> (0 src : PassInput hw imports) -> (0 place : Maybe LayoutTable) -> (0 p : Phase) ->
               (input : UIRModule) -> (0 linked : LinkedProof p imports input) ->
               (decide : (f : FnGraph) -> ST s (Verdict (stable f) (task f))) ->
               (worker : (f : FnGraph) -> task f -> ST s (Edit place p (plainAt place hw input) f)) ->
               (changed : FnId -> ST s ()) -> ST s (Swept src place p p input)
sweep {hw} {stable} {task} src place p input linked decide worker changed = walk False input.fns [] Begin (\_, rest => rest) where
  walk : Bool -> (fs, acc : List FnGraph) -> (0 trace : Sweep place p (plainAt place hw input) stable task input.fns fs acc) ->
         ((xs : List FnGraph) -> DeltaRow fs xs -> DeltaRow input.fns (reverseOnto xs acc)) -> ST s (Swept src place p p input)
  walk False [] _ _ _ = pure (SweptUnchanged (Still linked))
  walk True [] acc trace resume = pure (SweptChanged (reverse acc) (resume [] DeltaNil) (Bodies linked trace))
  walk dirty (f :: fs) acc trace resume = decide f >>= \case
    Reuse why => walk dirty fs (f :: acc) (Kept trace (Reuse why)) (\xs, tl => resume (f :: xs) (DeltaKeep tl))
    Run job => worker f job >>= \edit => useEdit edit
      (walk dirty fs (f :: acc) (Kept trace (Run job)) (\xs, tl => resume (f :: xs) (DeltaKeep tl)))
      (\g, rule => changed f.fnId >> walk True fs (g :: acc) (Changed trace job rule) (\xs, tl => resume (g :: xs) (DeltaReplace tl)))

public export
data ArrayFnDone : (0 plain : List Nat) -> (0 f : FnGraph) -> Type where
  FnDoneSame : (0 done : CompleteArrayFn f) -> ArrayFnDone plain f
  FnDoneEdit : (after : FnGraph) -> {0 grp : Group f after} -> (0 rule : Rule Nothing PhPostDefunc plain f after grp) -> (0 done : CompleteArrayFn after) -> ArrayFnDone plain f

export chainFnDone : {0 f, g : FnGraph} -> {0 g1 : Group f g} -> (gLive : FnGraph) -> {0 eqG : gLive = g} ->
                       (0 first : Rule Nothing PhPostDefunc plain f g g1) -> ArrayFnDone plain g -> ArrayFnDone plain f
chainFnDone gLive {eqG = Refl} first (FnDoneSame done) = FnDoneEdit gLive first done
chainFnDone _ first (FnDoneEdit h second done) = FnDoneEdit h (chainRule first second) done

export sweepArraysST : (0 src : PassInput hw imports) -> (input : UIRModule) -> (0 linked : LinkedProof PhPostDefunc imports input) ->
                       (worker : (f : FnGraph) -> ST s (Either PullLookupError (ArrayFnDone (plainAt Nothing hw input) f))) ->
                       ST s (Either PullLookupError (Swept src Nothing PhPostDefunc PhPostArrays input))
sweepArraysST {hw} src input linked worker = walk input.fns [] Begin [] (\_, rest => rest) where
  0 revAll : All p xs -> All p ys -> All p (reverseOnto ys xs)
  revAll [] ys = ys; revAll (px :: pxs) ys = revAll pxs (px :: ys)
  walk : (fs, acc : List FnGraph) -> (0 trace : Sweep Nothing PhPostDefunc (plainAt Nothing hw input) (\_ => ()) (\_ => ()) input.fns fs acc) ->
         (0 doneAcc : All CompleteArrayFn acc) -> ((xs : List FnGraph) -> DeltaRow fs xs -> DeltaRow input.fns (reverseOnto xs acc)) ->
         ST s (Either PullLookupError (Swept src Nothing PhPostDefunc PhPostArrays input))
  walk [] acc trace doneAcc resume = pure (Right (SweptChanged (reverse acc) (resume [] DeltaNil) (CompleteArrays (Bodies linked trace) (revAll doneAcc []))))
  walk (f :: fs) acc trace doneAcc resume = do
    Right res <- worker f | Left err => pure (Left err)
    case res of
      FnDoneSame ok => walk fs (f :: acc) (Kept trace (Run ())) (ok :: doneAcc) (\xs, tl => resume (f :: xs) (DeltaKeep tl))
      FnDoneEdit g rule ok => walk fs (g :: acc) (Changed trace () rule) (ok :: doneAcc) (\xs, tl => resume (g :: xs) (DeltaReplace tl))

export 0 admitRenewal : {0 d : Demands} -> {0 alloc : MemoryAllocation d} ->
            {0 change : Repaid alloc.outFns} ->
            {0 checked : LinkedProof PhPostMemory imports (ownedGraph d change.bodies)} ->
            (0 _ : allocateRowsWithNotes imports cfg protect table d = Right alloc) ->
            (0 _ : renew cfg table d alloc protect = Just change) ->
            (0 _ : LinkedProof PhPostMemory imports (ownedGraph d change.bodies)) ->
            (0 _ : Promises table (ownedGraph d change.bodies) checked) ->
            (0 _ : Charged table (ownedGraph d change.bodies).roots (linkedSignatures checked) change.bodies) ->
            Revision src (Just table) (Just table) PhPostMemory PhPostMemory (ownedGraph d alloc.outFns) (ownedGraph d change.bodies)
admitRenewal = Renewed
