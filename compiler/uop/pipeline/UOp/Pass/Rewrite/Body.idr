-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Pass.Rewrite.Body

import Array
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import public UOp.Pass.Dce
import UOp.Pass.DivConst
import UOp.Pass.Inline.Fold
import UOp.Pass.Inline.Graph
import public UOp.Pass.Rewrite.Pure
import public UOp.Pass.Zone
import UOp.Props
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

data Rules = Projections | SwitchesOnly | Optimizing (List Nat) (CallPermissions ShareAndDiscard)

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
  rgnVis : STSet RegionId s
  keepBinding : STSet UOpId s
  pureDone : STMap UOpId s Bool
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

nonRootDiscardST : RwST s -> UOpId -> ST s Bool
nonRootDiscardST st u = do
  False <- testBitST st.keepBinding u | True => pure False
  case !(lookupNatMap st.pureDone u) of
    Just ok => pure ok
    Nothing => case !(lookupNatMap st.nodes u) of
      Nothing => map (maybe False (\a => a.argMode /= Unique)) (lookupNatMap st.args u)
      Just m  => pure (not (floatingRecipe m))

recipeNonRootDiscardST : RwST s -> UOpNode -> ST s Bool
recipeNonRootDiscardST st nd =
  if not (floatingRecipe nd) then pure True
  else if not (nodeDroppable nd) then pure False
  else allListST (nonRootDiscardST st) nd.src

foldToAliasST : RwST s -> GuardZone s -> UOpId -> UOpId -> ST s (Either RewriteError UOpId)
foldToAliasST st dbm u raw = do
  Right t <- resolveSt st raw | Left err => pure (Left err)
  tDisc <- nonRootDiscardST st t
  setAliasSt st u t
  insertNatMap st.pureDone u tDisc
  modifySTRef st.foldedRef S
  recordFactsSt st dbm t
  pure (Right t)

foldToConstST : RwST s -> GuardZone s -> RegionId -> UOpId -> ConstVal -> ST s UOpId
foldToConstST st dbm home u cv = do
  cid <- allocConstSt st home cv
  setAliasSt st u cid
  insertNatMap st.pureDone u True
  insertNatMap st.pureDone cid True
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
  Just nd => case nd.instr of InstConst cv => Just cv; _ => Nothing
  Nothing => Nothing) (lookupNatMap st.nodes u)

cseOrKeepST : RegionId -> UOpNode -> Bool -> ScopeStack -> GuardZone s -> RwST s -> ST s (Bool, UOpId, ScopeStack)
cseOrKeepST layerR nd doFacts sc dbm st =
  let u = nd.nodeId
      keep = \sc' => do
        whenST doFacts (recordFactsSt st dbm u)
        disc <- recipeNonRootDiscardST st nd
        insertNatMap st.pureDone u disc
        pure (True, u, sc')
  in case lookupCse (dominatingScopesFor layerR sc) nd of
       Just hit => ifST (hit == u) (keep sc) (do
         hitDisc <- nonRootDiscardST st hit
         setAliasSt st u hit
         insertNatMap st.pureDone u hitDisc
         modifySTRef st.csedRef S
         pure (False, hit, sc))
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
            Optimizing _ _ => pure (Right (if floatingRecipe n then maybe SimpNone SimpRecipe (tryPeepNodeWith res get original n) else SimpNone))
            _ => pure (Right SimpNone)
          simple => pure (Right simple)

materialize : RwST s -> RegionId -> GuardZone s -> ScopeStack -> PureKey -> ST s (UOpId, ScopeStack)
materialize st home dbm sc key = do
  (u, end) <- map allot (readSTRef st.nextId)
  let v = recipeNode u home key
  case lookupCse (dominatingScopesFor home sc) v of
    Just hit => pure (hit, sc)
    Nothing => do
      disc <- recipeNonRootDiscardST st v
      writeSTRef st.nextId end >> insertNatMap st.nodes u v >> insertNatMap st.pureDone u disc >>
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
              let droppedOk : List UOpId -> ST s Bool
                  droppedOk kept = allListST (\x => if elem x kept then pure True else nonRootDiscardST st x) nd1.src
                  keepHere : ST s (Either RewriteError (UOpId, ScopeStack))
                  keepHere = do (_, resId, sc2) <- cseOrKeepST nd1.home nd1 True sc1 dbm st; pure (Right (resId, sc2))
              case sOut of
                SimpAlias t =>
                  ifST !(droppedOk [t])
                    (map (map (\r => (r, sc1))) (foldToAliasST st dbm u t))
                    keepHere
                SimpConst cv =>
                  ifST !(droppedOk [])
                    (map (\r => Right (r, sc1)) (foldToConstST st dbm nd1.home u cv))
                    keepHere
                SimpRewriteNode newInstr newSrc {ok} {arity} {contextual} => do
                  Right (Remapped rSrc2 same, sc2) <- resolvePureListST fuel sc1 dbm newSrc st | Left err => pure (Left err)
                  reorderOk <- case (nd1.instr, nd1.src, newInstr, rSrc2) of
                    (InstWhere, [_, t1, f1], InstWhere, [_, t2, f2]) =>
                      if t1 /= t2 || f1 /= f2
                        then do
                          dT <- nonRootDiscardST st t1
                          dF <- nonRootDiscardST st f1
                          pure (dT || dF)
                        else pure True
                    _ => pure True
                  canRewrite <- if reorderOk then droppedOk rSrc2 else pure False
                  ifST canRewrite
                    (do let nd2 = (mkPureNode nd1.nodeId nd1.ty nd1.home rSrc2 newInstr {ok}
                                    {arity = rewrite same in arity} {result = rewrite contextual in Refl}).node
                        insertNatMap st.nodes u nd2; modifySTRef st.foldedRef S
                        deleteNatMap st.pureVisiting u
                        resolvePureST fuel sc2 dbm u st)
                    keepHere
                SimpNone => keepHere
                SimpRecipe plan =>
                  ifST !(droppedOk (peepVars plan))
                    (do Right (v, sc2) <- install st nd1.home dbm sc1 plan | Left err => pure (Left err)
                        map (map (\r => (r, sc2))) (foldToAliasST st dbm u v))
                    keepHere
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
    let plainOk = case (st.rules, hm) of
          (_, OpenFields _ _) => False
          (Optimizing plain _, FreshCell)  => elem sid plain || (isUnboxedScalar n.ty && independentValue n.ty)
          (Optimizing plain _, StaticCell) => elem sid plain
          _ => True
    True <- pure plainOk | False => pure SimpNone
    Just (BuiltCell tag) <- pure (lookupCon sc u) | _ => pure SimpNone
    True <- pure (tag == cid) | False => pure SimpNone
    let packed = packedField (UOp.Op.Memory.holeMask hm) i
    discOk <- case packed of
      Nothing => pure False
      Just pi => allListST (\(j, v) => if j == pi then pure True else safeDiscard v) (indexFrom 0 cell.src)
    True <- pure discOk | False => pure SimpNone
    select u (fieldAccess packed cell.src)
  (InstTag, [u]) => case lookupCon sc u of
    Just (BuiltCell c) => do
      ok <- case !(lookupNatMap st.nodes u) of
        Just cell => case cell.instr of
          InstCon _ _ _ => allListST safeDiscard cell.src
          _ => pure True
        Nothing => pure True
      pure (if ok then SimpConst (canonicalBits W32 Unsigned (cast c)) else SimpNone)
    Just (CheckedTag key) => pure (SimpConst (canonicalBits W32 Unsigned key))
    _ => map (\case Just (CAtom _ c) => SimpConst (canonicalBits W32 Unsigned (cast c)); _ => SimpNone) (constantST st u)
  _ => pure SimpNone
  where
    safeDiscard : UOpId -> ST s Bool
    safeDiscard rawV = do
      Right v <- resolveSt st rawV | Left _ => pure False
      False <- testBitST st.keepBinding v | True => pure False
      case !(lookupNatMap st.nodes v) of
        Nothing => case !(lookupNatMap st.args v) of
          Nothing => pure False
          Just a  => pure (independentValue a.argTy && a.argMode /= Unique)
        Just m =>
          let valOk = case m.instr of
                InstConst (CAtom _ _) => True
                _ => independentValue m.ty
          in if not valOk then pure False
             else if not (floatingRecipe m) then pure True
             else if not (nodeDroppable m) then pure False
             else map (fromMaybe False) (lookupNatMap st.pureDone v)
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
binaryKeys _ _ u source (Just TBool) = do
  -- The switch already demands this comparison. Keep the exact predicate
  -- in the select and check its inputs without speculating any arm recipe.
  let roots = case map viewNode source of
        Just (_, xs, InstAlu op) => case (aluSpec op).rule of
          RFloatCmp => xs
          _ => [u]
        _ => [u]
  pure (Just (u, 1, 0, roots))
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
      pure (c, t, f, [c])
    Just _ => do
      t <- tag n.ty a
      f <- tag n.ty b
      pure (c, t, f, c :: a.src ++ b.src)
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
selectLeaves st sc sw route (cond, yes, no, roots) = do
  Just owner <- lookupST st.rgns sw.home | Nothing => pure (Left (ErrMissingRegion sw.home))
  let False = isIsolatedKind owner.kind | True => pure (Right False)
  Just a <- leaf (route yes) | Nothing => pure (Right False)
  Just b <- leaf (route no) | Nothing => pure (Right False)
  let True = a.instr == b.instr && length a.src == length b.src | False => pure (Right False)
      Just finish = exitWith a.instr | Nothing => pure (Right False)
  Just picks <- mapStrictST pair (zip a.src b.src) | Nothing => pure (Right False)
  cap <- readSTRef st.nextId
  True <- readyValuesST st.nodes st.args cap available (roots ++ a.src ++ b.src)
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

eachST : List a -> (a -> ST s (Either e ())) -> ST s (Either e ())
eachST [] _ = pure (Right ())
eachST (x :: xs) visit = do
  Right () <- visit x | Left err => pure (Left err)
  eachST xs visit

inputsST : Nat -> ScopeStack -> GuardZone s -> (xs : List UOpId) -> RwST s -> ST s (Either RewriteError (Remap xs, ScopeStack))
inputsST fuel sc dbm xs st = case st.rules of
  SwitchesOnly => pure (Right (sameSrc xs, sc))
  Projections => map (map (, sc)) (checkProj xs)
  Optimizing _ _ => resolvePureListST fuel sc dbm xs st
  where
    checkProj : (ys : List UOpId) -> ST s (Either RewriteError (Remap ys))
    checkProj [] = pure (Right (sameSrc []))
    checkProj (x :: rest) = do
      Right r <- resolveSt st x | Left err => pure (Left err)
      True <- ifST !(containsNatMap st.nodes r) (pure True) (containsNatMap st.args r)
        | False => pure (Left (ErrMissingRef r))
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
        full = case st.rules of Optimizing _ _ => True; _ => False
        afterWrite = \n, ls => if instrInvalidatesHeapReads n.instr then barrierHeapReads ls else ls
        share : UOpNode -> ScopeStack -> ST s (Either RewriteError (Maybe UOpId, ScopeStack))
        share = \n, s0 => do (k, _, s1) <- cseOrKeepST n.home n (isHeapReadOp n.op) s0 dbm st; pure (Right (if k then Just n.nodeId else Nothing, s1))
    insertNatMap st.nodes sid nd1
    if nd1.op == OpField || nd1.op == OpTag || (full && (isHeapReadOp nd1.op || nd1.op == OpCast)) then do
      False <- testBitST st.keepBinding sid | True => pure keep
      Right simp <- (if nd1.op == OpCast then simplifyST st nd nd1 else map Right (readProjection st sc1 nd1))
        | Left err => pure (Left err)
      case simp of
        SimpAlias target => do
          okTarget <- nonRootDiscardST st target
          if okTarget
            then do
              Right _ <- foldToAliasST st dbm sid target | Left err => pure (Left err)
              pure (Right (Nothing, sc1))
            else case st.rules of
              Optimizing _ _ => if nd1.op == OpCast then recordFactsSt st dbm sid $> keep else share nd1 sc1
              _ => pure (Right (Just sid, updateScopeLayer curR (insertCseLayer nd1) sc1))
        SimpConst cv => do
          insertNatMap st.nodes sid (mkConstNode sid curR cv); insertNatMap st.pureDone sid True; modifySTRef st.foldedRef S; recordFactsSt st dbm sid; pure gone
        _ => case st.rules of
          Optimizing _ _ => if nd1.op == OpCast then recordFactsSt st dbm sid $> keep else share nd1 sc1
          _ => pure (Right (Just sid, updateScopeLayer curR (insertCseLayer nd1) sc1))
      else case (nd1.instr, st.rules) of
      (InstGuard kind _ _, _) => do
        let Just check = guardCondition kind nd1.src | Nothing => pure keep
        used <- testBitST st.keepBinding sid
        (cap, aVis) <- aliasVisForST st
        red <- if used || not full then pure False else checkGuardRedundantST cap st.nodes st.aliases aVis check dbm
        dropArgsOk <- if red then allListST (\v => if v == check.subject then pure True else nonRootDiscardST st v) nd1.src else pure False
        sc2 <- case (check.condition, !(map (liveTag sc1) (lookupNatMap st.nodes check.subject))) of
          (MatchesTag rhs, Just cell) => case !(constantST st rhs) of
            Just (CBits W32 Unsigned i) => pure (remember cell (CheckedTag (maskBits W32 i)) sc1)
            _ => pure sc1
          _ => pure sc1
        if red && dropArgsOk then setAliasSt st sid check.subject >> modifySTRef st.guardsRef S >> pure (Right (Nothing, sc2))
                             else recordGuardFactsST sid check dbm $> Right (Just sid, sc2)
      (InstExtCall (BuiltinCall SymStrConcat), Optimizing _ _) => do
        flat <- flattenAndMergeStrsST st curR nd1.src
        case flat of
          [] => foldToConstST st dbm curR sid (CStr "") $> gone
          [one] => do
            Right _ <- foldToAliasST st dbm sid one | Left err => pure (Left err)
            pure gone
          _ => whenST (flat /= nd1.src) (insertNatMap st.nodes sid (mkStmtNode sid TStr curR flat (InstExtCall (BuiltinCall SymStrConcat)) {result=Refl}).node >> modifySTRef st.foldedRef S) >> pure keep
      (InstExtCall (BuiltinCall bs), Optimizing _ _) => do
        args <- mapStrictST (constantST st) nd1.src
        case args >>= foldBuiltinExtCallWithTy bs nd1.ty of
          Just cv => foldToConstST st dbm curR sid cv $> gone
          Nothing => if isPureExtNode nd1 then share nd1 sc1
                     else pure (Right (Just sid, if isPureAllocatingBuiltin bs then sc1 else afterWrite nd1 sc1))
      (InstExtCall _, _) => pure (Right (Just sid, afterWrite nd1 sc1))
      (InstCall callee, Optimizing _ permit) => if canShare permit callee then share nd1 sc1 else pure (Right (Just sid, barrierHeapReads sc1))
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
        Right () <- eachST (childRegionsOfNode nd1) (\r => do
          Just child <- lookupNatMap st.rgns r | Nothing => pure (Left (ErrMissingRegion r))
          let iso = isIsolatedKind child.kind
          withChildRegionZoneST iso dbm (\z => rewriteRegionST rgnFuel r (if iso then [] else barrierHeapReads sc1) z st))
          | Left err => pure (Left err)
        recordFactsSt st dbm sid $> Right (Just sid, afterWrite nd1 sc1)

  rewriteRegionTailST : Nat -> RegionId -> List SpineItem -> List SpineItem -> UOpId -> ScopeStack -> GuardZone s -> RwST s -> ST s (Either RewriteError ())
  rewriteRegionTailST Z curR _ _ _ _ _ _ = pure (Left (ErrRegionCycle curR))
  rewriteRegionTailST (S fuel) curR rev (Execute u :: rest) termId sc dbm st = do
    Right (kept, next) <- case st.rules of
      SwitchesOnly => do
        Just n <- lookupNatMap st.nodes u | Nothing => pure (Left (ErrMissingRef u))
        map (map (const (Just u, sc))) (eachST (childRegionsOfNode n) (\r => rewriteRegionST fuel r [] Nothing st))
      _ => rewriteStmtST fuel curR u sc dbm st
      | Left err => pure (Left err)
    rewriteRegionTailST (S fuel) curR (maybe rev (\v => Execute v :: rev) kept) rest termId next dbm st
  rewriteRegionTailST (S fuel) curR rev (Declare child :: rest) termId sc dbm st = do
    Right () <- withChildRegionZoneST False dbm (\z => rewriteRegionST fuel child (barrierHeapReads sc) z st)
      | Left err => pure (Left err)
    rewriteRegionTailST (S fuel) curR (Declare child :: rev) rest termId sc dbm st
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
            eachST (switchTargets arms defR) (\r => rewriteRegionST rgnFuel r [] Nothing st)
          (Nothing, _) => do
            fin; ty <- lookupValueTyST st.nodes st.args scrut
            keys <- case st.rules of
              Projections => binaryKeys st sc2 scrut msn ty
              _ => pure Nothing
            Right False <- maybe (pure (Right False)) (selectLeaves st sc2 tn1 (\k => dispatch k arms defR)) keys
              | Right True => pure (Right ())
              | Left err => pure (Left err)
            let subject = liveTag sc2 msn
            eachST (switchEntries arms defR) (\(armR, fact) => do
              (cap, aVis) <- aliasVisForST st
              let entry = case (subject, fact) of
                    (Just u, SoleKey k) => remember u (CheckedTag k) sc2
                    (Just u, _) => if armR == defR && isNothing (lookupCon sc2 u) then remember u (DefaultEdgeOf arms defR) sc2 else sc2
                    _ => sc2
              withSwitchEntryST cap st.nodes st.args st.aliases aVis dbm scrut (ty == Just TBool) fact (rewriteRegionST rgnFuel armR entry dbm st))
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

public export
data SpineMode : Type where
  SpineSwitches    : SpineMode
  SpineProjections : ConstructorRows -> SpineMode
  SpineOptimize    : (0 plain : List Nat) -> (0 facts : CallPermissions ShareAndDiscard) -> (0 rows : ConstructorRows) -> SpineMode

rulesMode : Rules -> ConstructorRows -> SpineMode
rulesMode SwitchesOnly _ = SpineSwitches
rulesMode Projections rows = SpineProjections rows
rulesMode (Optimizing plain facts) rows = SpineOptimize plain facts rows

-- A walk can replace the ordered operations, never the function identity or mode.
export
data SpineEdit : (0 mode : SpineMode) -> (0 input : FnGraph) -> Type where
  EditedOps : List UOpNode -> List RegionNode -> SpineEdit mode f

walkBodyST : (rules : Rules) -> (rows : ConstructorRows) -> (f : FnGraph) ->
             ST s (Either RewriteError (Maybe (SpineEdit (rulesMode rules rows) f), RewriteStats))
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
        (InstReset _, us) => forEachST us (setBitST keep)
        (InstExtCall (RustCall _), us) => forEachST us (setBitST keep)
        _ => pure ()
    pure (used || usesBounds nd.instr)) False fg.nodes
  forEachST fg.regions (\rn => do
    insertNatMap rgns rn.rgnId rn
    case rules of
      SwitchesOnly => pure ()
      _ => forEachST rn.args (\a => whenST (a.argMode == Unique) (setBitST keep a.argId)))
  args <- case rules of SwitchesOnly => newSTTable emptyBound; _ => argumentTableST nCap fg.regions
  aVis <- newSTBitSet scratch
  aVisRef <- newSTRef (scratch, aVis)
  pVis <- newSTNatMap scratch
  rVis <- newSTBitSet rCap
  let st = MkRwST rules rows tails nodes args rgns moves nextRef aliases aVisRef pVis rVis keep pDone fRef cRef gRef sRef
  dbm <- case rules of Optimizing _ _ => ifST need (map Just newSTDbm) (pure Nothing); _ => pure Nothing
  Right () <- rewriteRegionST (S (S (length fg.regions))) fg.root [] dbm st | Left err => pure (Left err)
  let stats = MkRewriteStats !(readSTRef fRef) !(readSTRef cRef) !(readSTRef gRef) !(readSTRef sRef) 0
      sC = stats.switchesFolded
  (finalCap, remapVis) <- aliasVisForST st
  let remapped : UOpNode -> ST s (Either RewriteError UOpNode)
      remapped nd = do
        -- A folded value has no second demand. Retaining a partial
        -- recipe here would force DCE to keep its obsolete operation.
        let retire = case rules of Projections => True; _ => floatingRecipe nd
        False <- ifST retire (containsNatMap aliases nd.nodeId) (pure False)
          | True => pure (Right (mkUnitTombstoneNode nd.nodeId nd.home))
        let fixed = case rules of Projections => not (floatingRecipe nd); _ => False
        h <- if sC == 0 || fixed then pure nd.home else movedHome moves nd.home
        Right ss <- resolveRemapCapST finalCap st.aliases remapVis (const (pure True)) nd.src | Left bad => pure (Left (ErrPureDepCycle bad))
        pure (Right (relabelNode nd.nodeId h nd ss))
  case rules of
    SwitchesOnly => ifST (sC == 0) (pure (Right (Nothing, stats))) $ do
      ns <- mapListST (\n => do v <- lookupNatMapOr nodes n.nodeId n; maybe (pure v) (\r => pure (rehomeNode r v)) !(lookupST moves v.home)) fg.nodes
      rs <- mapListST (movedParent moves) (catMaybes !(mapListST (lookupST rgns . (.rgnId)) fg.regions))
      pure (Right (Just (EditedOps ns rs), stats))
    Projections => ifST (stats.folded == 0 && sC == 0) (pure (Right (Nothing, stats))) $ do
      Right ns <- mapCheckedST remapped !(valuesNatMap nodes)
        | Left err => pure (Left err)
      rs <- mapListST (\r => map (fromMaybe r) (lookupNatMap rgns r.rgnId)) fg.regions
      pure (Right (Just (EditedOps ns rs), stats))
    Optimizing _ _ => ifST (stats == zeroRewriteStats) (pure (Right (Nothing, stats))) $ do
      Right ns <- mapCheckedST remapped !(valuesNatMap nodes)
        | Left err => pure (Left err)
      live <- valuesNatMap rgns
      rs <- if sC == 0 then pure live else mapListST (movedParent moves) live
      pure (Right (Just (EditedOps ns rs), stats))

public export
data LocalFold : SpineMode -> Type where
  LocalFields   : (rs : ConstructorRows) -> LocalFold (SpineProjections rs)
  LocalSwitches : LocalFold SpineSwitches

localEditsST : {0 mode : SpineMode} -> LocalFold mode -> (f : FnGraph) -> ST s (Either RewriteError (Maybe (SpineEdit mode f)))
localEditsST (LocalFields rs) g =
  ifST (anyList (\n => n.op == OpField || n.op == OpTag || n.op == OpSwitch) g.nodes)
    (map (map fst) (walkBodyST Projections rs g)) (pure (Right Nothing))
localEditsST LocalSwitches g =
  ifST (anyList (\n => n.op == OpSwitch) g.nodes)
    (map (map fst) (walkBodyST SwitchesOnly SM.empty g)) (pure (Right Nothing))

public export
record FoldedBody where
  constructor MkFoldedBody
  graph : FnGraph
  changed : Bool

export
installOps : {0 mode : SpineMode} -> (f : FnGraph) -> Maybe (SpineEdit mode f) -> FoldedBody
installOps f Nothing = MkFoldedBody f False
installOps f (Just (EditedOps ns rs)) = MkFoldedBody (withGraphBody ns rs f) True

export
foldLocalST : {0 mode : SpineMode} -> LocalFold mode -> FnGraph -> ST s (Either RewriteError FoldedBody)
foldLocalST choice f = map (map (installOps f)) (localEditsST choice f)

export
optimizeOpsST : (plain : List Nat) -> (facts : CallPermissions ShareAndDiscard) -> (rows : ConstructorRows) -> (f : FnGraph) ->
                ST s (Either RewriteError (Maybe (SpineEdit (SpineOptimize plain facts rows) f), RewriteStats))
optimizeOpsST plain facts = walkBodyST (Optimizing plain facts)
