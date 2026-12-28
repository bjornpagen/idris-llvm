-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped UOp rewrite pass backed by `Linear.ST`: algebraic/constant folding,
||| scoped CSE with memory-barrier eviction, Miné DBM guard elimination,
||| switch folding and selection, string-concat flattening, constructor eta,
||| reachability DCE, and simultaneous non-root scalar parameter splitting.
module UOp.Pass.Rewrite

import Array
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Front
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.Pass.Body
import public UOp.Pass.Dce
import UOp.Pass.DivConst
import UOp.Pass.InlineFold
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.OptNotes
import public UOp.Pass.RewritePure
import UOp.Pass.STTables
import public UOp.Pass.Zone
import UOp.Props
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record RewriteStats where
  constructor MkRewriteStats
  folded, csed, guardsEliminated, switchesFolded, dced : Nat

public export
Eq RewriteStats where
  a == b =
    a.folded == b.folded && a.csed == b.csed && a.guardsEliminated == b.guardsEliminated &&
    a.switchesFolded == b.switchesFolded && a.dced == b.dced

public export
Show RewriteStats where
  show s =
    "RewriteStats{folded=" ++ show s.folded ++ ", csed=" ++ show s.csed ++
    ", guards=" ++ show s.guardsEliminated ++ ", switches=" ++ show s.switchesFolded ++
    ", dced=" ++ show s.dced ++ "}"

export
zeroRewriteStats : RewriteStats
zeroRewriteStats = MkRewriteStats 0 0 0 0 0

addRewriteStats : RewriteStats -> RewriteStats -> RewriteStats
addRewriteStats a b = MkRewriteStats (a.folded + b.folded) (a.csed + b.csed)
  (a.guardsEliminated + b.guardsEliminated) (a.switchesFolded + b.switchesFolded) (a.dced + b.dced)

public export
record ScalarSplitStats where
  constructor MkScalarSplitStats
  paramsSplit, callsRewritten : Nat

zeroScalarSplitStats : ScalarSplitStats
zeroScalarSplitStats = MkScalarSplitStats 0 0

public export
Eq ScalarSplitStats where
  a == b = a.paramsSplit == b.paramsSplit && a.callsRewritten == b.callsRewritten

public export
Show ScalarSplitStats where
  show s = "ScalarSplit{params=" ++ show s.paramsSplit ++ ", calls=" ++ show s.callsRewritten ++ "}"

public export
data RewriteError
  = ErrPureDepCycle UOpId
  | ErrRegionCycle RegionId
  | ErrMalformedSpine RegionId
  | ErrInvalidSplitPlan FnId
  | ErrMissingRef UOpId
  | ErrMissingRegion RegionId

public export
Eq RewriteError where
  ErrPureDepCycle a == ErrPureDepCycle b = a == b
  ErrRegionCycle a == ErrRegionCycle b = a == b
  ErrMalformedSpine a == ErrMalformedSpine b = a == b
  ErrInvalidSplitPlan a == ErrInvalidSplitPlan b = a == b
  ErrMissingRef a == ErrMissingRef b = a == b
  ErrMissingRegion a == ErrMissingRegion b = a == b
  _ == _ = False

public export
Show RewriteError where
  show (ErrPureDepCycle u) = "pure dependency cycle at v" ++ show u
  show (ErrRegionCycle r) = "region/splice cycle at r" ++ show r
  show (ErrMalformedSpine r) = "malformed spine in region r" ++ show r
  show (ErrInvalidSplitPlan f) = "invalid split plan for fn" ++ show f
  show (ErrMissingRef u) = "missing definition reference v" ++ show u
  show (ErrMissingRegion r) = "missing region reference r" ++ show r

public export
record FoldedBody where
  constructor MkFoldedBody
  graph : FnGraph
  changed : Bool

data Rules = Projections | SwitchesOnly | Optimizing HwTarget (List Nat) (CallPermissions ShareAndDiscard)

record RwST (0 s : Type) where
  constructor MkRwST
  rules : Rules
  constructors : ConstructorRows
  tails : STMap UOpId s (Slots UOpId)
  nodes : STMap UOpId s UOpNode
  args : STMap UOpId s BlockArg
  rgns : STMap RegionId s RegionNode
  moves : STMap RegionId s RegionId
  nextId : STRef s (Bound Definitions)
  aliases : STMap UOpId s UOpId
  aliasVis : STRef s (Bound Definitions, STSet UOpId s)
  pureVisiting : STMap UOpId s ()
  rgnCap : Bound Regions
  rgnVis : STSet RegionId s
  keepBinding : STSet UOpId s
  pureDone : STMap UOpId s ()
  foldedRef, csedRef, guardsRef, switchesRef : STRef s Nat

aliasVisForST : RwST s -> ST s (Bound Definitions, STSet UOpId s)
aliasVisForST st = do
  n <- readSTRef st.nextId
  (cap, vis) <- readSTRef st.aliasVis
  ifST (n.size <= cap.size)
    (pure (n, vis))
    (do let nextCap = boundAt (max n.size (cap.size + cap.size))
        vis' <- newSTBitSet nextCap
        writeSTRef st.aliasVis (nextCap, vis')
        pure (n, vis'))

resolveSt : RwST s -> UOpId -> ST s (Either RewriteError UOpId)
resolveSt st u = do
  (n, vis) <- aliasVisForST st
  map (maybe (Left (ErrPureDepCycle u)) Right)
      (resolveSubstCapST n st.aliases vis (const (pure True)) u)

setAliasSt : RwST s -> UOpId -> UOpId -> ST s ()
setAliasSt st from to = whenST (from /= to) (insertNatMap st.aliases from to)

allocConstSt : RwST s -> RegionId -> ConstVal -> ST s UOpId
allocConstSt st home cv = do
  cid <- allotST st.nextId
  insertNatMap st.nodes cid (mkConstNode cid home cv)
  pure cid

recordFactsSt : RwST s -> GuardZone s -> UOpId -> ST s ()
recordFactsSt _ Nothing _ = pure ()
recordFactsSt st (Just dbm) u = do
  (cap, vis) <- aliasVisForST st
  recordScalarFactsST cap st.nodes st.aliases vis u dbm

foldToAliasST : RwST s -> GuardZone s -> UOpId -> UOpId -> ST s (Either RewriteError UOpId)
foldToAliasST st dbm u raw = do
  Right t <- resolveSt st raw | Left err => pure (Left err)
  setAliasSt st u t
  insertNatMap st.pureDone u ()
  modifySTRef st.foldedRef S
  recordFactsSt st dbm t
  pure (Right t)

foldToConstST : RwST s -> GuardZone s -> RegionId -> UOpId -> ConstVal -> ST s UOpId
foldToConstST st dbm home u cv = do
  cid <- allocConstSt st home cv
  setAliasSt st u cid
  insertNatMap st.pureDone u ()
  insertNatMap st.pureDone cid ()
  modifySTRef st.foldedRef S
  recordFactsSt st dbm cid
  pure cid

dominatingScopesFor : RegionId -> ScopeStack -> ScopeStack
dominatingScopesFor _ [] = []
dominatingScopesFor target (l :: ls) =
  if l.rgnId == target then l :: ls else if l.isolated then [] else dominatingScopesFor target ls

updateScopeLayer : RegionId -> (ScopeLayer -> ScopeLayer) -> ScopeStack -> ScopeStack
updateScopeLayer _ _ [] = []
updateScopeLayer target f (l :: ls) =
  if l.rgnId == target then f l :: ls else if l.isolated then l :: ls else l :: updateScopeLayer target f ls

constantST : RwST s -> UOpId -> ST s (Maybe ConstVal)
constantST st u = map (\case
  Just nd => case nd.instr of
    InstConst cv => Just cv
    _ => Nothing
  Nothing => Nothing) (lookupNatMap st.nodes u)

cseOrKeepST : RegionId -> UOpNode -> Bool -> ScopeStack -> GuardZone s -> RwST s -> ST s (Bool, UOpId, ScopeStack)
cseOrKeepST layerR nd doFacts sc dbm st =
  let u = nd.nodeId
      keep = \sc' => do whenST doFacts (recordFactsSt st dbm u); insertNatMap st.pureDone u (); pure (True, u, sc')
  in case lookupCse (dominatingScopesFor layerR sc) nd of
       Just hit => ifST (hit == u) (keep sc) (setAliasSt st u hit >> insertNatMap st.pureDone u () >> modifySTRef st.csedRef S >> pure (False, hit, sc))
       Nothing => keep (updateScopeLayer layerR (insertCseLayer nd) sc)

simplifyST : RwST s -> UOpNode -> UOpNode -> ST s (Either RewriteError SimplifyOutcome)
simplifyST st original n =
  if isNil n.src then pure (Right SimpNone) else do
    defs <- newSTRef (the (List (UOpId, Either Ty UOpNode)) [])
    aliases <- newSTRef (zip original.src n.src)
    errRef <- newSTRef (the (Maybe RewriteError) Nothing)
    let capture = \u => do
          m <- lookupNatMap st.nodes u
          case m of
            Just v => modifySTRef defs ((u, Right v) ::)
            Nothing => whenJustST !(lookupNatMap st.args u) (\arg => modifySTRef defs ((u, Left arg.argTy) ::))
          pure m
    forEachST (if original.src == n.src then n.src else original.src ++ n.src) $ \u =>
      whenST (isNothing !(readSTRef errRef)) $ do
        Just v <- capture u | Nothing => pure ()
        whenST (floatingRecipe v) $ forEachST v.src $ \x =>
          whenST (isNothing !(readSTRef errRef)) $ do
            Right y <- resolveSt st x | Left err => writeSTRef errRef (Just err)
            modifySTRef aliases ((x, y) ::)
            child <- capture x; whenST (x /= y) (ignore (capture y))
            case n.instr of
              InstWhere => whenJustST child (\opnd => case opnd.src of [_, k] => whenST (floatingRecipe opnd) (ignore (capture k)); _ => pure ())
              _ => pure ()
    case !(readSTRef errRef) of
      Just err => pure (Left err)
      Nothing => do
        ds <- readSTRef defs; pairs <- readSTRef aliases
        let get = \u => case lookup u ds of Just (Right v) => Just v; _ => Nothing
            ty = \u => map (either id (.ty)) (lookup u ds)
            res = \u => fromMaybe u (lookup u pairs)
        case trySimplifyPureWith ty get res n of
          SimpNone => case st.rules of
            Optimizing _ _ _ => pure (Right (if floatingRecipe n then maybe SimpNone SimpRecipe (tryPeepNodeWith get res get original n) else SimpNone))
            _ => pure (Right SimpNone)
          simple => pure (Right simple)

materialize : RwST s -> RegionId -> GuardZone s -> ScopeStack -> PureKey -> ST s (UOpId, ScopeStack)
materialize st home dbm sc key = do
  (u, end) <- map allot (readSTRef st.nextId)
  let v = recipeNode u home key
  case lookupCse (dominatingScopesFor home sc) v of
    Just hit => pure (hit, sc)
    Nothing => writeSTRef st.nextId end >> insertNatMap st.nodes u v >> insertNatMap st.pureDone u () >>
               recordFactsSt st dbm u >> pure (u, updateScopeLayer home (insertCseLayer v) sc)

install : RwST s -> RegionId -> GuardZone s -> ScopeStack -> PeepExpr -> ST s (Either RewriteError (UOpId, ScopeStack))
install st _ _ sc (PVar u) = map (map (, sc)) (resolveSt st u)
install st h db sc (PConst c) = map Right (materialize st h db sc (PKConst c))
install st h db sc (PCast op ty x {scalar}) = do
  Right (u, nxt) <- install st h db sc x | Left err => pure (Left err)
  map Right (materialize st h db nxt (PKCast op ty u {scalar}))
install st h db sc (PUnary op ty x {one}) = do
  Right (u, nxt) <- install st h db sc x | Left err => pure (Left err)
  map Right (materialize st h db nxt (PKAlu op ty [u] {size = one}))
install st h db sc (PBin op ty x y {two}) = do
  Right (u, n1) <- install st h db sc x | Left err => pure (Left err)
  Right (v, n2) <- install st h db n1 y | Left err => pure (Left err)
  map Right (materialize st h db n2 (PKAlu op ty [u, v] {size = two}))

mutual
  resolvePureST : Nat -> ScopeStack -> GuardZone s -> UOpId -> RwST s -> ST s (Either RewriteError (UOpId, ScopeStack))
  resolvePureST Z _ _ u _ = pure (Left (ErrPureDepCycle u))
  resolvePureST (S fuel) sc dbm rawU st = do
    Right u <- resolveSt st rawU | Left err => pure (Left err)
    ifST !(containsNatMap st.pureDone u)
      (do whenJustST dbm (\z => whenST (isNothing !(lookupVarDbm z u)) (recordFactsSt st dbm u)); pure (Right (u, sc)))
      (do False <- containsNatMap st.pureVisiting u | True => pure (Left (ErrPureDepCycle u))
          Just nd <- lookupNatMap st.nodes u | Nothing => do
            Just _ <- lookupNatMap st.args u | Nothing => pure (Left (ErrMissingRef u))
            pure (Right (u, sc))
          if not (floatingRecipe nd) then pure (Right (u, sc)) else do
            insertNatMap st.pureVisiting u ()
            res <- do
              Right (rSrc, sc1) <- resolvePureListST fuel sc dbm nd.src st | Left err => pure (Left err)
              home <- movedHome st.moves nd.home
              let nd1 = relabelNode u home nd rSrc
              insertNatMap st.nodes u nd1
              Right sOut <- simplifyST st nd nd1 | Left err => pure (Left err)
              case sOut of
                SimpAlias t => map (map (\r => (r, sc1))) (foldToAliasST st dbm u t)
                SimpConst cv => map (\r => Right (r, sc1)) (foldToConstST st dbm nd1.home u cv)
                SimpRewriteNode newInstr newSrc {ok} {arity} {contextual} => do
                  Right (Remapped rSrc2 same, sc2) <- resolvePureListST fuel sc1 dbm newSrc st | Left err => pure (Left err)
                  let nd2 = (mkPureNode nd1.nodeId nd1.ty nd1.home rSrc2 newInstr {ok}
                              {arity = rewrite same in arity} {result = rewrite contextual in Refl}).node
                  insertNatMap st.nodes u nd2; insertNatMap st.pureDone u (); modifySTRef st.foldedRef S
                  recordFactsSt st dbm u
                  pure (Right (u, updateScopeLayer nd2.home (insertCseLayer nd2) sc2))
                SimpNone => do (_, resId, sc2) <- cseOrKeepST nd1.home nd1 True sc1 dbm st; pure (Right (resId, sc2))
                SimpRecipe plan => do
                  Right (v, sc2) <- install st nd1.home dbm sc1 plan | Left err => pure (Left err)
                  map (map (\r => (r, sc2))) (foldToAliasST st dbm u v)
            deleteNatMap st.pureVisiting u
            pure res)

  resolvePureListST : Nat -> ScopeStack -> GuardZone s -> (xs : List UOpId) -> RwST s -> ST s (Either RewriteError (Remap xs, ScopeStack))
  resolvePureListST _ sc _ [] _ = pure (Right (sameSrc [], sc))
  resolvePureListST fuel sc dbm (u :: us) st = do
    Right (u1, sc1) <- resolvePureST fuel sc dbm u st | Left err => pure (Left err)
    Right (Remapped us1 same, sc2) <- resolvePureListST fuel sc1 dbm us st | Left err => pure (Left err)
    pure (Right (Remapped (u1 :: us1) (cong S same), sc2))

export strConcat : UOpNode -> Bool
strConcat nd = case nd.instr of InstExtCall (BuiltinCall SymStrConcat) => True; _ => False

flattenAndMergeStrsST : RwST s -> RegionId -> List UOpId -> ST s (List UOpId)
flattenAndMergeStrsST st home us = do
  (out, run) <- foldListST flat ([], []) us
  map reverse (flush out run)
  where
    flush : List UOpId -> List (UOpId, String) -> ST s (List UOpId)
    flush out [] = pure out
    flush out [(u, _)] = pure (u :: out)
    flush out run = map (:: out) (allocConstSt st home (CStr (fastConcat (reverse (map snd run)))))
    add : (List UOpId, List (UOpId, String)) -> UOpId -> Maybe UOpNode -> ST s (List UOpId, List (UOpId, String))
    add acc@(out, run) u nd = case map (.instr) nd of
      Just (InstConst (CStr "")) => pure acc
      Just (InstConst (CStr s)) => pure (out, (u, s) :: run)
      _ => do done <- flush out run; pure (u :: done, [])
    flat : (List UOpId, List (UOpId, String)) -> UOpId -> ST s (List UOpId, List (UOpId, String))
    flat acc u = do
      nd <- lookupNatMap st.nodes u
      case nd of
        Just n => if strConcat n then foldListST (\a, x => lookupNatMap st.nodes x >>= add a x) acc n.src else add acc u nd
        Nothing => add acc u nd

remember : UOpId -> ConInfo -> ScopeStack -> ScopeStack
remember _ _ [] = []
remember u info (l :: ls) = {cons := insertOptMap u info l.cons} l :: ls

liveTag : ScopeStack -> Maybe UOpNode -> Maybe UOpId
liveTag sc (Just n) = case (n.instr, n.src) of
  (InstTag, [u]) => if lookupCse sc n == Just n.nodeId then Just u else Nothing
  _ => Nothing
liveTag _ _ = Nothing

checkConEtaST : RwST s -> ScopeStack -> Nat -> Nat -> List UOpId -> ST s (Maybe UOpId)
checkConEtaST st sc sid cid src = do
  Just cell <- fields 0 Nothing src | Nothing => pure Nothing
  False <- testBitST st.keepBinding cell | True => pure Nothing
  Just (TSum actual) <- lookupValueTyST st.nodes st.args cell | _ => pure Nothing
  let Just row = SM.lookup sid st.constructors | Nothing => pure Nothing
      Just fs = slotAt cid row | Nothing => pure Nothing
      True = actual == sid && length fs == length src && variant cell (slotCount row) | False => pure Nothing
  Just (InstCon _ _ (OpenFields _ _)) <- map (map (.instr)) (lookupNatMap st.nodes cell) | _ => pure (Just cell)
  pure Nothing
  where
    variant : UOpId -> Nat -> Bool
    variant _ 1 = True
    variant u count = case lookupCon sc u of
      Just (BuiltCell c) => c == cid
      Just (CheckedTag k) => k == cast cid
      Just (DefaultEdgeOf arms def) => defaultCtor count arms def == Just cid
      Nothing => False
    fields : Nat -> Maybe UOpId -> List UOpId -> ST s (Maybe UOpId)
    fields _ cell [] = pure cell
    fields i base (f :: fs) = do
      Just n <- lookupNatMap st.nodes f | Nothing => pure Nothing
      let [u] = n.src | _ => pure Nothing
      let True = n.instr == InstField sid cid i && maybe True (== u) base && lookupCse sc n == Just f | False => pure Nothing
      fields (S i) (Just u) fs

-- A live constructor witnesses the field value until the next heap barrier.
-- A scalar copy out of a fresh cell cannot transfer the cell's credit.
readProjection : RwST s -> ScopeStack -> UOpNode -> ST s SimplifyOutcome
readProjection st sc n = case (n.instr, n.src) of
  (InstField sid cid i, [u]) => do
    Just cell <- lookupNatMap st.nodes u | Nothing => pure SimpNone
    let InstCon s c hm = cell.instr | _ => pure SimpNone
    let True = sid == s && cid == c | False => pure SimpNone
    let plainOk = case st.rules of
          Optimizing _ plain _ => elem sid plain || case hm of
            FreshCell => isUnboxedScalar n.ty && independentValue n.ty
            _ => False
          _ => True
    True <- pure plainOk | False => pure SimpNone
    Just (BuiltCell tag) <- pure (lookupCon sc u) | _ => pure SimpNone
    True <- pure (tag == cid) | False => pure SimpNone
    discOk <- case st.rules of
      Optimizing _ _ _ => allListST (\(j, v) => if j == i then pure True else safeDiscard v) (indexFrom 0 cell.src)
      _ => pure True
    True <- pure discOk | False => pure SimpNone
    select u (fieldAccess (packedField (UOp.Op.holeMask hm) i) cell.src)
  (InstTag, [u]) => case lookupCon sc u of
    Just (BuiltCell c) => pure (SimpConst (canonicalBits W32 Unsigned (cast c)))
    Just (CheckedTag key) => pure (SimpConst (canonicalBits W32 Unsigned key))
    _ => map (\case Just (CAtom _ c) => SimpConst (canonicalBits W32 Unsigned (cast c)); _ => SimpNone) (constantST st u)
  _ => pure SimpNone
  where
    safeDiscard : UOpId -> ST s Bool
    safeDiscard v = do
      Just m <- lookupNatMap st.nodes v | Nothing => do
        Just a <- lookupNatMap st.args v | Nothing => pure False
        pure (independentValue a.argTy && a.argMode /= Unique)
      pure (nodeDroppable m && case m.instr of
        InstConst (CAtom _ _) => True
        _ => independentValue m.ty)
    select : {0 pos : Maybe Nat} -> {0 ys : List UOpId} -> UOpId -> FieldAccess pos ys -> ST s SimplifyOutcome
    select _ (FirstInput x) = pure (SimpAlias x)
    select u (LaterInput j xs) = do
      row <- lookupST st.tails u >>= maybe (let r = slotsOf xs in insertST st.tails u r $> r) pure
      pure (maybe SimpNone SimpAlias (slotAt j row))
    select _ _ = pure SimpNone

-- The same two keys feed dispatch whether the discriminant is a bit, a
-- choice of literals, or the live tag of a choice of constructed values.
-- Keep the disappearing payloads among the obligations for speculation.
binaryKeys : RwST s -> ScopeStack -> UOpId -> Maybe UOpNode -> Maybe Ty ->
             ST s (Maybe (UOpId, Integer, Integer, List UOpId))
binaryKeys _ _ u _ (Just TBool) = pure (Just (u, 1, 0, []))
binaryKeys st sc _ source _ = do
  let tagged = liveTag sc source
  Just n <- maybe (pure source) (lookupST st.nodes) tagged | Nothing => pure Nothing
  let (InstWhere, [c, x, y]) = (n.instr, n.src) | _ => pure Nothing
  Just TBool <- lookupValueTyST st.nodes st.args c | _ => pure Nothing
  Just a <- lookupST st.nodes x | Nothing => pure Nothing
  Just b <- lookupST st.nodes y | Nothing => pure Nothing
  pure $ case tagged of
    Nothing => do
      t <- switchConstKey a
      f <- switchConstKey b
      pure (c, t, f, [])
    Just _ => do
      t <- tag n.ty a
      f <- tag n.ty b
      pure (c, t, f, a.src ++ b.src)
  where
    tag : Ty -> UOpNode -> Maybe Integer
    tag ty n = do
      (sid, cid) <- matchConOrAtom n
      let True = ty == TSum sid | False => Nothing
          key = maskBits W32 (cast cid)
      case (n.instr, lookupCon sc n.nodeId) of
        (InstConst _, _) => Just key
        (InstCon _ _ FreshCell, Just (BuiltCell k)) => if cid == k then Just key else Nothing
        _ => Nothing

-- No body is copied. Only a leaf's floating, total scalar recipes can
-- change home. A failed match leaves all arms in the lexical traversal.
selectLeaves : RwST s -> ScopeStack -> UOpNode -> (Integer -> RegionId) ->
               (UOpId, Integer, Integer, List UOpId) -> ST s (Either RewriteError Bool)
selectLeaves st sc sw route (cond, yes, no, payload) = do
  Just owner <- lookupST st.rgns sw.home | Nothing => pure (Left (ErrMissingRegion sw.home))
  let False = isIsolatedKind owner.kind | True => pure (Right False)
  Just a <- leaf (route yes) | Nothing => pure (Right False)
  Just b <- leaf (route no) | Nothing => pure (Right False)
  let True = a.instr == b.instr && length a.src == length b.src | False => pure (Right False)
      Just finish = exitWith a.instr | Nothing => pure (Right False)
  Just picks <- mapStrictST pair (zip a.src b.src) | Nothing => pure (Right False)
  cap <- readSTRef st.nextId
  True <- readyValuesST st.nodes st.args cap available (cond :: payload ++ a.src ++ b.src)
    | False => pure (Right False)
  Right out <- mapCheckedST render picks | Left err => pure (Left err)
  insertST st.moves a.home sw.home
  insertST st.moves b.home sw.home
  insertST st.nodes sw.nodeId (finish out)
  modifySTRef st.switchesRef S
  pure (Right True)
  where
    leaf : RegionId -> ST s (Maybe UOpNode)
    leaf r = do
      Just rn <- lookupST st.rgns r | Nothing => pure Nothing
      let True = rn.kind == RgnSwitchArm && rn.parent == Just sw.home &&
                 null rn.args && null rn.stmts && null rn.decls | False => pure Nothing
      lookupST st.nodes rn.term

    exitWith : Instruction -> Maybe (List UOpId -> UOpNode)
    exitWith InstReturn = Just (\xs => (mkTermNode sw.nodeId sw.home xs InstReturn).node)
    exitWith (InstJump j) = Just (\xs => (mkTermNode sw.nodeId sw.home xs (InstJump j)).node)
    exitWith _ = Nothing

    available : UOpId -> ST s (Maybe Bool)
    available u = map (map (\a => classifyCapture (a.argTy, a.argMode) == PureCap)) (lookupST st.args u)

    pair : (UOpId, UOpId) -> ST s (Maybe PureKey)
    pair (x, y) = do
      Just t <- lookupValueTyST st.nodes st.args x | Nothing => pure Nothing
      Just f <- lookupValueTyST st.nodes st.args y | Nothing => pure Nothing
      let True = t == f && isUnboxedScalar t && independentValue t | False => pure Nothing
          IsFalse scalar = decideBool (isManagedTy t) | IsTrue _ => pure Nothing
      pure (Just (PKWhere t cond x y {scalar}))

    emit : PureKey -> ST s (Either RewriteError UOpId)
    emit key = map (Right . fst) (materialize st sw.home Nothing sc key)

    -- Simplify the boolean carrier here. The ordinary scalar rewrite
    -- still owns comparison signedness and floating-point semantics.
    render : PureKey -> ST s (Either RewriteError UOpId)
    render k@(PKWhere TBool _ _ _) = do
      let n = recipeNode sw.nodeId sw.home k
      Right out <- simplifyST st n n | Left err => pure (Left err)
      case out of
        SimpAlias u => pure (Right u)
        SimpRewriteNode (InstAlu AluNot) [u] => emit (PKAlu AluNot TBool [u])
        _ => emit k
    render k = emit k

inputsST : Nat -> ScopeStack -> GuardZone s -> (xs : List UOpId) -> RwST s -> ST s (Either RewriteError (Remap xs, ScopeStack))
inputsST fuel sc dbm xs st = case st.rules of
  SwitchesOnly => pure (Right (sameSrc xs, sc))
  Projections => do
    res <- checkProj xs
    pure (map (\r => (r, sc)) res)
  Optimizing _ _ _ => resolvePureListST fuel sc dbm xs st
  where
    checkProj : (ys : List UOpId) -> ST s (Either RewriteError (Remap ys))
    checkProj [] = pure (Right (sameSrc []))
    checkProj (x :: rest) = do
      Right r <- resolveSt st x | Left err => pure (Left err)
      hasN <- containsNatMap st.nodes r
      hasA <- if hasN then pure True else containsNatMap st.args r
      if not hasA
        then pure (Left (ErrMissingRef r))
        else do
          Right (Remapped rs same) <- checkProj rest | Left err => pure (Left err)
          pure (Right (Remapped (r :: rs) (cong S same)))

mutual
  rewriteStmtST : Nat -> RegionId -> UOpId -> ScopeStack -> GuardZone s -> RwST s -> ST s (Either RewriteError (Maybe UOpId, ScopeStack))
  rewriteStmtST rgnFuel curR sid sc dbm st = do
    Just nd <- lookupNatMap st.nodes sid | Nothing => pure (Left (ErrMissingRef sid))
    pFuel <- map (S . (.size)) (readSTRef st.nextId)
    Right (rSrc, sc1) <- inputsST pFuel sc dbm nd.src st | Left err => pure (Left err)
    let nd1 = relabelNode sid curR nd rSrc
        keep = the (Either RewriteError (Maybe UOpId, ScopeStack)) (Right (Just sid, sc1))
        gone = the (Either RewriteError (Maybe UOpId, ScopeStack)) (Right (Nothing, sc1))
        full = case st.rules of Optimizing _ _ _ => True; _ => False
        afterWrite = \n, ls => if instInvalidatesHeapReads n.instr then barrierHeapReads ls else ls
        share : UOpNode -> ScopeStack -> ST s (Either RewriteError (Maybe UOpId, ScopeStack))
        share = \n, s0 => do (k, _, s1) <- cseOrKeepST n.home n (isHeapReadOp n.op) s0 dbm st; pure (Right (if k then Just n.nodeId else Nothing, s1))
    insertNatMap st.nodes sid nd1
    if nd1.op == OpField || nd1.op == OpTag || (full && (isHeapReadOp nd1.op || nd1.op == OpCast)) then do
      False <- testBitST st.keepBinding sid | True => pure keep
      Right simp <- (if nd1.op == OpCast then simplifyST st nd nd1 else map Right (readProjection st sc1 nd1))
        | Left err => pure (Left err)
      case simp of
        SimpAlias target => do
          Right _ <- foldToAliasST st dbm sid target | Left err => pure (Left err)
          pure (Right (Nothing, sc1))
        SimpConst cv => do
          insertNatMap st.nodes sid (mkConstNode sid curR cv); modifySTRef st.foldedRef S; recordFactsSt st dbm sid; pure gone
        _ => case st.rules of
          Optimizing _ _ _ => if nd1.op == OpCast then recordFactsSt st dbm sid $> keep else share nd1 sc1
          _ => pure (Right (Just sid, updateScopeLayer curR (insertCseLayer nd1) sc1))
      else case (nd1.instr, st.rules) of
      (InstGuard kind _ _, _) => do
        let Just check = guardCondition kind nd1.src | Nothing => pure keep
        used <- testBitST st.keepBinding sid
        (cap, aVis) <- aliasVisForST st
        red <- if used || not full then pure False else checkGuardRedundantST cap st.nodes st.aliases aVis check dbm
        sc2 <- case (check.condition, !(map (liveTag sc1) (lookupNatMap st.nodes check.subject))) of
          (MatchesTag rhs, Just cell) => case !(constantST st rhs) of
            Just (CBits W32 Unsigned i) => pure (remember cell (CheckedTag (maskBits W32 i)) sc1)
            _ => pure sc1
          _ => pure sc1
        if red then setAliasSt st sid check.subject >> modifySTRef st.guardsRef S >> pure (Right (Nothing, sc2))
               else recordGuardFactsST sid check dbm $> Right (Just sid, sc2)
      (InstExtCall (BuiltinCall SymStrConcat), Optimizing _ _ _) => do
        flat <- flattenAndMergeStrsST st curR nd1.src
        case flat of
          [] => foldToConstST st dbm curR sid (CStr "") $> gone
          [one] => do
            Right _ <- foldToAliasST st dbm sid one | Left err => pure (Left err)
            pure gone
          _ => whenST (flat /= nd1.src) (insertNatMap st.nodes sid (mkStmtNode sid TStr curR flat (InstExtCall (BuiltinCall SymStrConcat)) {result=Refl}).node >> modifySTRef st.foldedRef S) >> pure keep
      (InstExtCall (BuiltinCall bs), Optimizing _ _ _) => do
        args <- mapStrictST (constantST st) nd1.src
        case args >>= foldBuiltinExtCallWithTy bs nd1.ty of
          Just cv => foldToConstST st dbm curR sid cv $> gone
          Nothing => if isPureExtNode nd1 then share nd1 sc1
                     else pure (Right (Just sid, if isPureAllocatingBuiltin bs then sc1 else afterWrite nd1 sc1))
      (InstExtCall _, _) => pure (Right (Just sid, afterWrite nd1 sc1))
      (InstCall callee, Optimizing _ _ permit) => if canShare permit callee then share nd1 sc1 else pure (Right (Just sid, barrierHeapReads sc1))
      (InstReuse _ cid _, _) => pure (Right (Just sid, remember sid (CheckedTag (cast cid)) (afterWrite nd1 sc1)))
      (InstCon sId cId hm, _) => do
        False <- testBitST st.keepBinding sid | True => pure keep
        eta <- case hm of
          FreshCell => do p <- checkConEtaST st sc1 sId cId nd.src; if isJust p || nd.src == nd1.src then pure p else checkConEtaST st sc1 sId cId nd1.src
          _ => pure Nothing
        case eta of
          Just base => setAliasSt st sid base >> modifySTRef st.foldedRef S >> pure gone
          Nothing => pure (Right (Just sid, remember sid (BuiltCell cId) sc1))
      _ => do
        errRef <- newSTRef (the (Maybe RewriteError) Nothing)
        forEachST (childRegionsOfNode nd1) (\childR => whenST (isNothing !(readSTRef errRef)) $
          case !(lookupNatMap st.rgns childR) of
            Nothing => writeSTRef errRef (Just (ErrMissingRegion childR))
            Just child =>
              let iso = isIsolatedKind child.kind in
              withChildRegionZoneST iso dbm (\cDbm => do
                res <- rewriteRegionST rgnFuel childR (if iso then [] else barrierHeapReads sc1) cDbm st
                case res of Left e => writeSTRef errRef (Just e); Right () => pure ()))
        case !(readSTRef errRef) of
          Just err => pure (Left err)
          Nothing => recordFactsSt st dbm sid $> Right (Just sid, afterWrite nd1 sc1)

  rewriteRegionTailST : Nat -> RegionId -> List SpineItem -> List SpineItem -> UOpId -> ScopeStack -> GuardZone s -> RwST s -> ST s (Either RewriteError ())
  rewriteRegionTailST Z curR _ _ _ _ _ _ = pure (Left (ErrRegionCycle curR))
  rewriteRegionTailST (S fuel) curR rev (Execute u :: rest) termId sc dbm st = do
    Right (kept, next) <- case st.rules of
      SwitchesOnly => do
        Just n <- lookupNatMap st.nodes u | Nothing => pure (Left (ErrMissingRef u))
        errRef <- newSTRef (the (Maybe RewriteError) Nothing)
        forEachST (childRegionsOfNode n) (\r =>
          whenST (isNothing !(readSTRef errRef)) $ do
            res <- rewriteRegionST fuel r [] Nothing st
            case res of Left e => writeSTRef errRef (Just e); Right () => pure ())
        pure (maybe (Right (Just u, sc)) Left !(readSTRef errRef))
      _ => rewriteStmtST fuel curR u sc dbm st
      | Left err => pure (Left err)
    rewriteRegionTailST (S fuel) curR (maybe rev (\v => Execute v :: rev) kept) rest termId next dbm st
  rewriteRegionTailST (S fuel) curR rev (Declare child :: rest) termId sc dbm st = do
    res <- withChildRegionZoneST False dbm (\z => rewriteRegionST fuel child (barrierHeapReads sc) z st)
    case res of
      Left err => pure (Left err)
      Right () => rewriteRegionTailST (S fuel) curR (Declare child :: rev) rest termId sc dbm st
  rewriteRegionTailST (S rgnFuel) curR keptRev1 [] termId sc1 dbm st = do
    Just tn <- lookupNatMap st.nodes termId | Nothing => pure (Left (ErrMissingRef termId))
    pFuel <- map (S . (.size)) (readSTRef st.nextId)
    Right (rSrc, sc2) <- inputsST pFuel sc1 dbm tn.src st | Left err => pure (Left err)
    let tn1 = relabelNode termId curR tn rSrc
        fin = whenJustST !(lookupNatMap st.rgns curR) (\rn => insertNatMap st.rgns curR (withSpine ({term := termId} rn) (reverse keptRev1)))
    insertNatMap st.nodes termId tn1
    case (tn1.instr, tn1.src) of
      (InstSwitch arms defR, [scrut]) => do
        msn <- lookupNatMap st.nodes scrut
        let key = case st.rules of Projections => Nothing; _ => msn >>= switchConstKey
        selected <- maybe (pure Nothing) (\k => spliceArm st.moves st.rgns curR (dispatch k arms defR)) key
        case (selected, st.rules) of
          (Just (body, exit), _) => modifySTRef st.switchesRef S >> insertST st.nodes termId (mkUnitTombstoneNode termId curR) >> rewriteRegionTailST rgnFuel curR keptRev1 body exit sc2 dbm st
          (Nothing, SwitchesOnly) => do
            fin
            errRef <- newSTRef (the (Maybe RewriteError) Nothing)
            forEachST (switchTargets arms defR) (\a => whenST (isNothing !(readSTRef errRef)) $ do
              res <- rewriteRegionST rgnFuel a [] Nothing st
              case res of Left e => writeSTRef errRef (Just e); Right () => pure ())
            pure (maybe (Right ()) Left !(readSTRef errRef))
          (Nothing, _) => do
            fin; ty <- lookupValueTyST st.nodes st.args scrut
            keys <- case st.rules of
              Projections => binaryKeys st sc2 scrut msn ty
              _ => pure Nothing
            Right False <- maybe (pure (Right False)) (selectLeaves st sc2 tn1 (\k => dispatch k arms defR)) keys
              | Right True => pure (Right ())
              | Left err => pure (Left err)
            let subject = liveTag sc2 msn
            errRef <- newSTRef (the (Maybe RewriteError) Nothing)
            forEachST (switchEntries arms defR) (\(armR, fact) => whenST (isNothing !(readSTRef errRef)) $ do
              (cap, aVis) <- aliasVisForST st
              let entry = case (subject, fact) of
                    (Just u, SoleKey k) => remember u (CheckedTag k) sc2
                    (Just u, _) => if armR == defR && isNothing (lookupCon sc2 u) then remember u (DefaultEdgeOf arms defR) sc2 else sc2
                    _ => sc2
              res <- withSwitchEntryST cap st.nodes st.args st.aliases aVis dbm scrut (ty == Just TBool) fact (rewriteRegionST rgnFuel armR entry dbm st)
              case res of Left e => writeSTRef errRef (Just e); Right () => pure ())
            pure (maybe (Right ()) Left !(readSTRef errRef))
      _ => fin $> Right ()

  rewriteRegionST : Nat -> RegionId -> ScopeStack -> GuardZone s -> RwST s -> ST s (Either RewriteError ())
  rewriteRegionST Z curR _ _ _ = pure (Left (ErrRegionCycle curR))
  rewriteRegionST (S rgnFuel) curR sc dbm st = do
    False <- testBitST st.rgnVis curR | True => pure (Left (ErrRegionCycle curR))
    Just rn <- lookupNatMap st.rgns curR | Nothing => pure (Left (ErrMissingRegion curR))
    Right body <- pure (orderedSpine rn) | Left _ => pure (Left (ErrMalformedSpine curR))
    setBitST st.rgnVis curR
    res <- rewriteRegionTailST (S rgnFuel) curR [] body rn.term (pushScopeLayer curR (isIsolatedKind rn.kind) sc) dbm st
    clearBitST st.rgnVis curR
    pure res

walkBodyST : Rules -> ConstructorRows -> FnGraph -> ST s (Either RewriteError (FnGraph, RewriteStats))
walkBodyST rules rows fg = do
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
      scratch = case rules of
        SwitchesOnly => emptyBound
        _ => nCap
  nodes <- newSTNatMap nCap
  rgns <- newSTNatMap rCap
  aliases <- newSTNatMap scratch
  pDone <- newSTNatMap scratch
  keep <- newSTBitSet scratch
  nextRef <- newSTRef nCap
  tails <- newSTTable emptyBound
  moves <- newSTTable emptyBound
  fRef <- newSTRef Z
  cRef <- newSTRef Z
  gRef <- newSTRef Z
  sRef <- newSTRef Z
  need <- foldListST (\used, nd => do
    insertNatMap nodes nd.nodeId nd
    case rules of
      SwitchesOnly => pure ()
      _ => case (nd.instr, nd.src) of
        (InstReset _, x :: _) => setBitST keep x
        (InstExtCall (RustCall _), us) => forEachST us (setBitST keep)
        _ => pure ()
    pure (used || usesBounds nd.instr)) False fg.nodes
  forEachST fg.regions (\rn => insertNatMap rgns rn.rgnId rn)
  args <- case rules of SwitchesOnly => newSTTable emptyBound; _ => argumentTableST nCap fg.regions
  aVis <- newSTBitSet scratch
  aVisRef <- newSTRef (scratch, aVis)
  pVis <- newSTNatMap scratch
  rVis <- newSTBitSet rCap
  let st = MkRwST rules rows tails nodes args rgns moves nextRef aliases aVisRef pVis rCap rVis keep pDone fRef cRef gRef sRef
  dbm <- case rules of Optimizing _ _ _ => ifST need (map Just newSTDbm) (pure Nothing); _ => pure Nothing
  Right () <- rewriteRegionST (S (S (length fg.regions))) fg.root [] dbm st | Left err => pure (Left err)
  fC <- readSTRef fRef
  cC <- readSTRef cRef
  gC <- readSTRef gRef
  sC <- readSTRef sRef
  (finalCap, remapVis) <- aliasVisForST st
  let remapped : UOpNode -> ST s (Either RewriteError UOpNode)
      remapped nd = do
        let fixed = case rules of Projections => not (floatingRecipe nd); _ => False
        h <- if sC == 0 || fixed then pure nd.home else movedHome moves nd.home
        Right ss <- resolveRemapCapST finalCap st.aliases remapVis (const (pure True)) nd.src | Left bad => pure (Left (ErrPureDepCycle bad))
        pure (Right (relabelNode nd.nodeId h nd ss))
      stats = MkRewriteStats fC cC gC sC 0
  case rules of
    SwitchesOnly => ifST (sC == 0) (pure (Right (fg, stats))) $ do
      ns <- mapListST (\n => do v <- lookupNatMapOr nodes n.nodeId n; maybe (pure v) (\r => pure (rehomeNode r v)) !(lookupST moves v.home)) fg.nodes
      rs <- mapListST (movedParent moves) (catMaybes !(mapListST (lookupST rgns . (.rgnId)) fg.regions))
      pure (Right (withGraphBody ns rs fg, stats))
    Projections => ifST (fC == 0 && sC == 0) (pure (Right (fg, stats))) $ do
      Right ns <- mapCheckedST (\n => if !(containsNatMap aliases n.nodeId) then pure (Right (mkUnitTombstoneNode n.nodeId n.home)) else remapped n) !(valuesNatMap nodes)
        | Left err => pure (Left err)
      rs <- mapListST (\r => map (fromMaybe r) (lookupNatMap rgns r.rgnId)) fg.regions
      pure (Right (withGraphBody ns rs fg, stats))
    Optimizing _ _ _ => ifST (fC == 0 && cC == 0 && gC == 0 && sC == 0) (pure (Right (fg, stats))) $ do
      Right ns <- mapCheckedST remapped !(valuesNatMap nodes)
        | Left err => pure (Left err)
      live <- valuesNatMap rgns
      rs <- if sC == 0 then pure live else mapListST (movedParent moves) live
      pure (Right (withGraphBody ns rs fg, stats))

public export
data LocalFold : Type -> Type where
  LocalFields : ConstructorRows -> LocalFold ()
  LocalSwitches : LocalFold ()

-- Local field/switch folding returning the rewritten body and whether any fold fired.
export
foldLocalST : LocalFold () -> FnGraph -> ST s (Either RewriteError FoldedBody)
foldLocalST choice g =
  let (rules, rows, rel, cnt) = case choice of
        LocalFields rs => (Projections, rs, \n => n.op == OpField || n.op == OpTag || n.op == OpSwitch, \s => s.folded + s.switchesFolded)
        LocalSwitches => (SwitchesOnly, SM.empty, \n => n.op == OpSwitch, (.switchesFolded))
  in if anyList rel g.nodes
       then do
         Right (out, stats) <- walkBodyST rules rows g | Left err => pure (Left err)
         pure (Right (MkFoldedBody out (cnt stats /= 0)))
       else pure (Right (MkFoldedBody g False))

data ParamSplit = KeepParam | SplitParam Nat (List Ty)
record FnSplitPlan where
  constructor MkFnSplitPlan
  origArity : Nat
  splits : List ParamSplit

singleCtorTable : List (Nat, List (List Ty)) -> SM.SortedMap Nat (List Ty)
singleCtorTable = foldl (\acc, (sid, cs) => case cs of
  [fs] => if length fs >= 2 && all (\t => t /= TUnit && not (isStrictlyLinearTy t) && slotElementOk RetainSlot t) fs
            then SM.insert sid fs acc else acc
  _ => acc) SM.empty

data SplitOutcome : (0 input : UIRModule) -> Type where
  SplitUnchanged : List OptNote -> SplitOutcome input
  SplitChanged   : (out : List FnGraph) -> ScalarSplitStats -> List OptNote -> SplitOutcome input

-- One plan rewrites each internal signature and its direct and tail calls.
-- Fields keep their parameter's ownership mode.
expandSplits : (m : UIRModule) -> OptNoteLog s -> ST s (SplitOutcome m)
expandSplits m notes = do
  let singleMap = singleCtorTable m.sums
      arityOf = factsFrom Nothing m.nextFn (map (\fg => (fg.fnId, map (length . (.args)) (fastRootRegion fg))) m.fns)
  if null singleMap then pure (SplitUnchanged []) else do
    hits <- newSTIdTable m.nextFn (Just (the (SM.SortedMap Nat ()) SM.empty))
    blk <- newSTRef (the (SM.SortedMap Nat ()) SM.empty)
    let blockTy = \t => case t of TSum sid => modifySTRef blk (SM.insert sid ()); _ => pure ()
    forEachST m.fns (\fg => do
      defs <- definitionTableST fg
      let close = writeIdTable hits fg.fnId Nothing
          blockSrcs = \xs => forEachST xs (\u => whenJustST !(lookupST defs u) (blockTy . defTy))
      whenST (exposedRoot m.roots fg) close
      forPromisedSumsST fg (\sid => modifySTRef blk (SM.insert sid ()) >> close)
      forEachST fg.nodes (\nd => case nd.instr of
        InstExtCall _ => blockTy nd.ty >> blockSrcs nd.src
        InstAlloc AllocCaf => blockTy nd.ty >> blockSrcs nd.src
        InstReset _ => blockSrcs nd.src
        InstReuse sid _ _ => modifySTRef blk (SM.insert sid ())
        InstIsUnique => blockSrcs nd.src
        InstHole _ => blockTy nd.ty >> blockSrcs nd.src
        InstCon sid _ (OpenFields _ _) => modifySTRef blk (SM.insert sid ())
        _ => whenJustST (directCall nd) (\ct =>
          if factAt arityOf ct.callee /= Just (length nd.src)
            then writeIdTable hits ct.callee Nothing
            else forEachST (indexFrom 0 nd.src) (\(idx, u) => do
              Just (Result arg) <- lookupST defs u | _ => pure ()
              InstCon sid 0 FreshCell <- pure arg.instr | _ => pure ()
              whenST (not (isStaticCell arg) && isJust (SM.lookup sid singleMap))
                (modifyIdTable hits ct.callee (map (SM.insert idx ())))))))
    blocked <- readSTRef blk
    (pCount, planRows) <- foldListST (\acc@(tot, rows), fg => do
      Just (Just sites) <- readIdTable hits fg.fnId | _ => pure acc
      Just root <- pure (fastRootRegion fg) | Nothing => pure acc
      let choose : Nat -> BlockArg -> ST s (ParamSplit, Nat)
          choose idx a = case a.argTy of
            TSum sid => case SM.lookup sid singleMap of
              Just fs => if a.argMode == Unique || isJust (SM.lookup sid blocked) || isNothing (SM.lookup idx sites)
                           || not (onlyProjected fg idx a sid (length fs))
                         then pure (KeepParam, 0)
                         else emitOptNoteST notes PassScalarSplit fg.fnName (SubjParam idx) (OptApplied (AppScalarSplitLoop (length fs))) >>
                              pure (SplitParam sid fs, 1)
              Nothing => pure (KeepParam, 0)
            _ => pure (KeepParam, 0)
      (sp, cnt) <- foldListST (\(ps, c), (i, a) => map (\(p, d) => (p :: ps, c + d)) (choose i a)) ([], the Nat 0) (indexFrom 0 root.args)
      pure (if cnt == 0 then acc else (tot + cnt, (fg.fnId, Just (MkFnSplitPlan (length root.args) (reverse sp))) :: rows))) (the Nat 0, []) m.fns
    if pCount == 0 then pure (SplitUnchanged !(readOptNotesST notes)) else do
      let plans = factsFrom Nothing m.nextFn planRows
      callsRef <- newSTRef (the Nat 0)
      fns' <- mapListST (rewriteSplitFn plans callsRef) m.fns
      pure (SplitChanged fns' (MkScalarSplitStats pCount !(readSTRef callsRef)) !(readOptNotesST notes))
  where
    onlyProjected : FnGraph -> Nat -> BlockArg -> Nat -> Nat -> Bool
    onlyProjected fg slotIdx arg sid nF = all (\nd =>
      if not (elem arg.argId nd.src) then True
      else case (nd.instr, nd.src) of
        (InstField fsid 0 fi, [x]) => x == arg.argId && fsid == sid && fi < nF
        (InstTag, [x]) => x == arg.argId
        _ => maybe False (\ct => ct.callee == fg.fnId && maybe False ((== length nd.src) . length . (.args)) (fastRootRegion fg) && all (\(i, u) => u /= arg.argId || i == slotIdx) (indexFrom 0 nd.src)) (directCall nd)) fg.nodes
    expandArgs : STRef s (Bound Definitions) -> STMap UOpId s (List UOpId) -> List BlockArg -> List ParamSplit -> ST s (List BlockArg)
    expandArgs nRef pMap (a :: as) (SplitParam _ fTys :: ps) = do
      let newAs = freshArgs !(readSTRef nRef) (map (\t => (t, a.argMode)) fTys)
      writeSTRef nRef (spanning (.argId) !(readSTRef nRef) newAs); insertST pMap a.argId (map argId newAs)
      map (newAs ++) (expandArgs nRef pMap as ps)
    expandArgs nRef pMap (a :: as) (KeepParam :: ps) = map (a ::) (expandArgs nRef pMap as ps)
    expandArgs _ _ as _ = pure as
    rewriteSplitFn : FnFacts (Maybe FnSplitPlan) -> STRef s Nat -> FnGraph -> ST s FnGraph
    rewriteSplitFn plans callsRef fg = do
      let myPlan = factAt plans fg.fnId
          hasCall = any (\n => maybe False (isJust . factAt plans . (.callee)) (directCall n)) fg.nodes
      if isNothing myPlan && not hasCall then pure fg else do
        let cap0 = definitionCapacity fg
            rCap = regionCapacity fg
        nextRef <- newSTRef cap0
        nm <- loadNodeTblST fg.nodes
        rm <- loadRgnTblST fg.regions
        rVis <- newSTBitSet rCap
        paramMap <- newSTTable cap0
        subst <- newSTTable cap0
        erased <- newSTBitSet cap0
        repls <- newSTTable cap0
        preStmts <- newSTTable cap0
        added <- newSTVec 16
        rootArgs' <- case (myPlan, fastRootRegion fg) of
          (Just pl, Just root) =>
            if length root.args == pl.origArity
              then expandArgs nextRef paramMap root.args pl.splits
              else pure root.args
          (_, Just root) => pure root.args
          (_, Nothing) => pure []
        whenJustST myPlan (\_ => forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
          (InstField _ 0 fi, [p]) => whenJustST !(lookupST paramMap p) (\fids =>
            whenJustST (listNth fi fids) (\fid => insertST subst nd.nodeId fid >> insertST repls nd.nodeId (mkUnitTombstoneNode nd.nodeId nd.home) >> setBitST erased nd.nodeId))
          (InstTag, [p]) => whenST !(containsST paramMap p) (insertST repls nd.nodeId (knownTag nd 0) >> setBitST erased nd.nodeId)
          _ => pure ()))
        let projLoop : RegionId -> Nat -> Nat -> List Ty -> UOpId -> ST s (List UOpId)
            projLoop _ _ _ [] _ = pure []
            projLoop h sid fi (t :: ts) u = do
              fid <- allotST nextRef; _ <- pushSTVec added (mkStmtNode fid t h [u] (InstField sid 0 fi) {result = Refl}).node
              map (fid ::) (projLoop h sid (S fi) ts u)
            fields : RegionId -> Nat -> List Ty -> UOpId -> ST s (List UOpId, List UOpId)
            fields h sid tys u = case !(lookupST paramMap u) of
              Just xs => pure (xs, [])
              Nothing => case !(findKnownConST rCap rVis nm rm h u) of
                Just (k, 0, xs) => if k == sid && length xs == length tys then pure (xs, []) else map (\a => (a, a)) (projLoop h sid 0 tys u)
                _ => map (\a => (a, a)) (projLoop h sid 0 tys u)
            expandCall : RegionId -> List ParamSplit -> List UOpId -> ST s (List UOpId, List UOpId)
            expandCall h (KeepParam :: ps) (u :: us) = map (\(rs, pr) => (u :: rs, pr)) (expandCall h ps us)
            expandCall h (SplitParam sid fTys :: ps) (u :: us) = do (xs, lds) <- fields h sid fTys u; (rs, pr) <- expandCall h ps us; pure (xs ++ rs, lds ++ pr)
            expandCall _ _ us = pure (us, [])
        forEachST fg.nodes (\nd => whenJustST (directCall nd) (\ct => whenJustST (factAt plans ct.callee) (\pl =>
          whenST (length nd.src == pl.origArity) $ do
            (newSrc, pre) <- expandCall nd.home pl.splits nd.src
            unlessST (null pre) (insertST preStmts nd.nodeId pre)
            insertST repls nd.nodeId (retargetCall nd ct.callee newSrc)
            modifySTRef callsRef S)))
        let remap = \nd => map (withNodeSrc nd) (remapSrcM (\u => lookupNatMapOr subst u u) nd.src)
        baseN <- mapListST (\nd => lookupNatMapOr repls nd.nodeId nd >>= remap) fg.nodes
        extraN <- mapListST remap !(toListSTVec added)
        rgns' <- mapListST (\rn => do
          rn1 <- expandStmtsST (\u => if !(testBitST erased u) then pure [] else map (++ [u]) (lookupNatMapOr preStmts u [])) rn
          termPre <- lookupNatMapOr preStmts rn.term []
          let rn2 = if null termPre then rn1 else { stmts $= (++ termPre) } rn1
          pure (if rn2.rgnId == fg.root then { args := rootArgs' } rn2 else rn2)) fg.regions
        pure (compactInline ({ nodes := baseN ++ extraN, regions := rgns' } fg))

export
data Simplified : (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 input : UIRModule) -> Type where
  Done : (out : UIRModule) -> RewriteStats -> ScalarSplitStats -> List OptNote ->
         (0 pinned : out.roots = input.roots) -> Simplified hw cfg input

export (.simplified) : Simplified hw cfg input -> UIRModule
(.simplified) (Done m _ _ _ _) = m
export (.rewriteStats) : Simplified hw cfg input -> RewriteStats
(.rewriteStats) (Done _ r _ _ _) = r
export (.splitStats) : Simplified hw cfg input -> ScalarSplitStats
(.splitStats) (Done _ _ s _ _) = s
export (.splitNotes) : Simplified hw cfg input -> List OptNote
(.splitNotes) (Done _ _ _ ns _) = ns

export
0 simplifiedRoots : (r : Simplified hw cfg input) -> r.simplified.roots = input.roots
simplifiedRoots (Done _ _ _ _ pinned) = pinned

-- Splitting replaces parameters and callers together. Only the new graph
-- can authorize sharing or discarding calls in the settling walk.
export
rewriteRows : (hw : HwTarget) -> (cfg : OptNotesConfig) -> (src : UIRModule) ->
              List Nat -> (FnGraph -> Maybe FnGraph) -> Either RewriteError (Simplified hw cfg src)
rewriteRows hw cfg src plain headProjection = runST $ \s => do
  let rows = constructorRows src.sums
  stats <- newSTRef {s} zeroRewriteStats
  let visit : CallPermissions ShareAndDiscard -> FnGraph -> ST s (Either RewriteError FnGraph)
      visit facts f = case headProjection f of
        Just g => do
          modifySTRef stats (addRewriteStats (MkRewriteStats 1 0 0 0 1))
          pure (Right g)
        Nothing => do
          Right (fg, raw) <- walkBodyST (Optimizing hw plain facts) rows f
            | Left err => pure (Left err)
          let (g, dced) = dceAndCompact facts fg
          modifySTRef stats (addRewriteStats ({ dced := dced } raw))
          if raw == zeroRewriteStats && dced == 0 then pure (Right f) else
            case sameSignatureDec g f of
              Yes _ => pure (Right g)
              No _ => pure (Left (ErrInvalidSplitPlan f.fnId))
  Right bodies <- mapCheckedST (visit (rewritePermissions src)) src.fns | Left err => pure (Left err)
  notes <- newOptNoteLog cfg
  let build : List FnGraph -> UIRModule
      build fs = MkUIRModule src.roots src.nextFn src.sums src.closures fs
  result <- expandSplits (build bodies) notes
  case result of
    SplitUnchanged ns => do
      final <- readSTRef stats
      pure (Right (Done (build bodies) final zeroScalarSplitStats ns Refl))
    SplitChanged fs counts ns => do
      Right settled <- mapCheckedST (visit (rewritePermissions (build fs))) fs
        | Left err => pure (Left err)
      final <- readSTRef stats
      pure (Right (Done (build settled) final counts ns Refl))
