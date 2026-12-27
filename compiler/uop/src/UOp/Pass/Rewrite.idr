-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped UOp rewrite pass backed by `Linear.ST`: algebraic/constant folding,
||| scoped CSE with memory-barrier eviction, Miné DBM guard elimination,
||| constant switch folding, string-concat flattening, constructor eta,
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
import UOp.Op
import UOp.Pass
import public UOp.Pass.Dce
import UOp.Pass.DivConst
import UOp.Pass.InlineFold
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.OptNotes
import public UOp.Pass.RewritePure
import UOp.Pass.STTables
import UOp.Pass.Sweep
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

public export Eq RewriteStats where
  a == b = a.folded == b.folded && a.csed == b.csed && a.guardsEliminated == b.guardsEliminated
        && a.switchesFolded == b.switchesFolded && a.dced == b.dced

public export Show RewriteStats where
  show s = "RewriteStats{folded=" ++ show s.folded ++ ", csed=" ++ show s.csed
        ++ ", guards=" ++ show s.guardsEliminated ++ ", switches=" ++ show s.switchesFolded
        ++ ", dced=" ++ show s.dced ++ "}"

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

public export Eq ScalarSplitStats where
  a == b = a.paramsSplit == b.paramsSplit && a.callsRewritten == b.callsRewritten

public export Show ScalarSplitStats where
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
  uses : STIdTable UOpId s Nat
  tails : STMap UOpId s (Slots UOpId)
  nodes : STMap UOpId s UOpNode
  args : STMap UOpId s BlockArg
  rgns : STMap RegionId s RegionNode
  moves : STMap RegionId s RegionId
  nextId : STRef s (Bound Definitions)
  aliases : STMap UOpId s UOpId
  aliasVis : STSet UOpId s
  pureVisiting : STSet UOpId s
  rgnCap : Bound Regions
  rgnVis : STSet RegionId s
  keepBinding : STSet UOpId s
  pureDone : STMap UOpId s ()
  foldedRef, csedRef, guardsRef, switchesRef : STRef s Nat

resolveSt : RwST s -> UOpId -> ST s (Either RewriteError UOpId)
resolveSt st u = do
  n <- readSTRef st.nextId
  map (maybe (Left (ErrPureDepCycle u)) Right)
      (resolveSubstCapST n st.aliases st.aliasVis (const (pure True)) u)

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
  cap <- readSTRef st.nextId
  recordScalarFactsST cap st.nodes st.aliases st.aliasVis u dbm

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
            Optimizing hw _ _ => pure (Right (maybe SimpNone SimpRecipe (selectScalarPure (hwHasFma hw) ty get res original n)))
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
      (do False <- testBitST st.pureVisiting u | True => pure (Left (ErrPureDepCycle u))
          Just nd <- lookupNatMap st.nodes u | Nothing => do
            Just _ <- lookupNatMap st.args u | Nothing => pure (Left (ErrMissingRef u))
            pure (Right (u, sc))
          if not (floatingRecipe nd) then pure (Right (u, sc)) else do
            setBitST st.pureVisiting u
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
            clearBitST st.pureVisiting u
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

-- Bug #6 fix: only fold `InstField` from a live, barrier-valid `BuiltCell`
-- (stale `st.uses == 1` bypass removed); under `Optimizing`, require `elem sid plain`
-- and safe non-linear/pure discarded sibling fields.
readProjection : RwST s -> ScopeStack -> UOpNode -> ST s SimplifyOutcome
readProjection st sc n = case (n.instr, n.src) of
  (InstField sid cid i, [u]) => do
    Just cell <- lookupNatMap st.nodes u | Nothing => pure SimpNone
    let InstCon s c hm = cell.instr | _ => pure SimpNone
    let True = sid == s && cid == c | False => pure SimpNone
    let plainOk = case st.rules of
          Optimizing _ plain _ => elem sid plain
          _ => True
    True <- pure plainOk | False => pure SimpNone
    Just (BuiltCell _) <- pure (lookupCon sc u) | _ => pure SimpNone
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
      pure (independentValue m.ty && instrDroppable m.instr)
    select : {0 pos : Maybe Nat} -> {0 ys : List UOpId} -> UOpId -> FieldAccess pos ys -> ST s SimplifyOutcome
    select _ (FirstInput x) = pure (SimpAlias x)
    select u (LaterInput j xs) = do
      row <- lookupST st.tails u >>= maybe (let r = slotsOf xs in insertST st.tails u r $> r) pure
      pure (maybe SimpNone SimpAlias (slotAt j row))
    select _ _ = pure SimpNone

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
          pure (Right (Nothing, if nd1.op == OpField then updateScopeLayer curR (insertCseLayer nd1) sc1 else sc1))
        SimpConst cv => do
          insertNatMap st.nodes sid (mkConstNode sid curR cv); modifySTRef st.foldedRef S; recordFactsSt st dbm sid; pure gone
        _ => case st.rules of
          Optimizing _ _ _ => if nd1.op == OpCast then recordFactsSt st dbm sid $> keep else share nd1 sc1
          _ => pure (Right (Just sid, updateScopeLayer curR (insertCseLayer nd1) sc1))
      else case (nd1.instr, st.rules) of
      (InstGuard kind _ _, _) => do
        let Just check = guardCondition kind nd1.src | Nothing => pure keep
        used <- testBitST st.keepBinding sid
        cap <- readSTRef st.nextId
        red <- if used || not full then pure False else checkGuardRedundantST cap st.nodes st.aliases st.aliasVis check dbm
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
            let subject = liveTag sc2 msn
            errRef <- newSTRef (the (Maybe RewriteError) Nothing)
            forEachST (switchEntries arms defR) (\(armR, fact) => whenST (isNothing !(readSTRef errRef)) $ do
              cap <- readSTRef st.nextId
              let entry = case (subject, fact) of
                    (Just u, SoleKey k) => remember u (CheckedTag k) sc2
                    (Just u, _) => if armR == defR && isNothing (lookupCon sc2 u) then remember u (DefaultEdgeOf arms defR) sc2 else sc2
                    _ => sc2
              res <- withSwitchEntryST cap st.nodes st.args st.aliases st.aliasVis dbm scrut (ty == Just TBool) fact (rewriteRegionST rgnFuel armR entry dbm st)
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
  uses <- newSTIdTable scratch Z
  moves <- newSTTable emptyBound
  fRef <- newSTRef Z
  cRef <- newSTRef Z
  gRef <- newSTRef Z
  sRef <- newSTRef Z
  need <- foldListST (\used, nd => do
    insertNatMap nodes nd.nodeId nd
    case rules of
      SwitchesOnly => pure ()
      _ => do
        forEachST nd.src (\u => modifyIdTable uses u S)
        case (nd.instr, nd.src) of
          (InstReset _, x :: _) => setBitST keep x
          (InstExtCall (RustCall _), us) => forEachST us (setBitST keep)
          _ => pure ()
    pure (used || usesBounds nd.instr)) False fg.nodes
  forEachST fg.regions (\rn => insertNatMap rgns rn.rgnId rn)
  args <- case rules of SwitchesOnly => newSTTable emptyBound; _ => argumentTableST nCap fg.regions
  aVis <- newSTBitSet scratch
  pVis <- newSTBitSet scratch
  rVis <- newSTBitSet rCap
  let st = MkRwST rules rows uses tails nodes args rgns moves nextRef aliases aVis pVis rCap rVis keep pDone fRef cRef gRef sRef
  dbm <- case rules of Optimizing _ _ _ => ifST need (map Just newSTDbm) (pure Nothing); _ => pure Nothing
  Right () <- rewriteRegionST (S (S (length fg.regions))) fg.root [] dbm st | Left err => pure (Left err)
  fC <- readSTRef fRef
  cC <- readSTRef cRef
  gC <- readSTRef gRef
  sC <- readSTRef sRef
  let remapped : UOpNode -> ST s (Either RewriteError UOpNode)
      remapped nd = do
        h <- if sC == 0 then pure nd.home else movedHome moves nd.home
        cap <- readSTRef st.nextId
        Right ss <- resolveRemapCapST cap st.aliases st.aliasVis (const (pure True)) nd.src | Left bad => pure (Left (ErrPureDepCycle bad))
        pure (Right (relabelNode nd.nodeId h nd ss))
      mapNodesChecked : (UOpNode -> ST s (Either RewriteError UOpNode)) ->
                        List UOpNode -> List UOpNode -> ST s (Either RewriteError (List UOpNode))
      mapNodesChecked _ [] acc = pure (Right (reverse acc))
      mapNodesChecked f (n :: rest) acc = do
        Right n' <- f n | Left err => pure (Left err)
        mapNodesChecked f rest (n' :: acc)
      stats = MkRewriteStats fC cC gC sC 0
  case rules of
    SwitchesOnly => ifST (sC == 0) (pure (Right (fg, stats))) $ do
      ns <- mapListST (\n => do v <- lookupNatMapOr nodes n.nodeId n; maybe (pure v) (\r => pure (rehomeNode r v)) !(lookupST moves v.home)) fg.nodes
      rs <- mapListST (movedParent moves) (catMaybes !(mapListST (lookupST rgns . (.rgnId)) fg.regions))
      pure (Right (withGraphBody ns rs fg, stats))
    Projections => ifST (fC == 0) (pure (Right (fg, stats))) $ do
      Right ns <- mapNodesChecked (\n => if !(containsNatMap aliases n.nodeId) then pure (Right (mkUnitTombstoneNode n.nodeId n.home)) else remapped (fromMaybe n !(lookupNatMap nodes n.nodeId))) fg.nodes []
        | Left err => pure (Left err)
      rs <- mapListST (\r => map (fromMaybe r) (lookupNatMap rgns r.rgnId)) fg.regions
      pure (Right (withGraphBody ns rs fg, stats))
    Optimizing _ _ _ => ifST (fC == 0 && cC == 0 && gC == 0 && sC == 0) (pure (Right (fg, stats))) $ do
      Right ns <- mapNodesChecked remapped !(valuesNatMap nodes) []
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
        LocalFields rs => (Projections, rs, \n => n.op == OpField || n.op == OpTag, (.folded))
        LocalSwitches => (SwitchesOnly, SM.empty, \n => n.op == OpSwitch, (.switchesFolded))
  in if anyList rel g.nodes
       then do
         Right (out, stats) <- walkBodyST rules rows g | Left err => pure (Left err)
         pure (Right (MkFoldedBody out (cnt stats /= 0)))
       else pure (Right (MkFoldedBody g False))

public export moduleTypeEnv : UIRModule -> TypeEnv
moduleTypeEnv m = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums)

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

public export
record SplitCallEdit where
  constructor MkSplitCallEdit
  callerFn : FnId
  callNode : UOpId
  calleeFn : FnId
  oldSrc   : List UOpId
  newSrc   : List UOpId

public export
record SplitEditWitness where
  constructor MkSplitEditWitness
  splitFns  : List (FnId, List BlockArg, List BlockArg)
  callEdits : List SplitCallEdit
  deltas    : EditDeltas

zeroSplitWitness : SplitEditWitness
zeroSplitWitness = MkSplitEditWitness [] [] zeroDeltas

data SplitOutcome : (0 input : UIRModule) -> Type where
  SplitUnchanged : List OptNote -> SplitOutcome input
  SplitChanged   : (out : UIRModule) -> ScalarSplitStats -> SplitEditWitness -> List OptNote -> SplitOutcome input

-- Simultaneous caller+callee scalar parameter splitting (no heuristic 4/12 cutoffs,
-- non-root only, exact `(Ty, OwnershipMode)` preservation). Returns full witness
-- recording every split signature and every rewritten call/tail-call site.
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
      let choose = \idx, a => case a.argTy of
            TSum sid => case SM.lookup sid singleMap of
              Just fs => if a.argMode == Unique || isJust (SM.lookup sid blocked) || isNothing (SM.lookup idx sites)
                           || not (onlyProjected fg idx a sid (length fs))
                         then pure (KeepParam, 0)
                         else emitOptNoteST notes PassScalarSplit fg.fnName (SubjParam idx) (OptApplied (AppScalarSplitLoop (length fs))) >>
                              pure (SplitParam sid fs, 1)
              Nothing => pure (KeepParam, 0)
            _ => pure (KeepParam, 0)
      (sp, cnt) <- foldListST (\(ps, c), (i, a) => map (\(p, d) => (p :: ps, c + d)) (choose i a)) ([], 0) (indexFrom 0 root.args)
      pure (if cnt == 0 then acc else (tot + cnt, (fg.fnId, Just (MkFnSplitPlan (length root.args) (reverse sp))) :: rows))) (0, []) m.fns
    if pCount == 0 then pure (SplitUnchanged !(readOptNotesST notes)) else do
      let plans = factsFrom Nothing m.nextFn planRows
      callsRef <- newSTRef (the Nat 0)
      splitFnsRef <- newSTRef (the (List (FnId, List BlockArg, List BlockArg)) [])
      callEditsRef <- newSTRef (the (List SplitCallEdit) [])
      removedRef <- newSTRef (the Nat 0)
      addedRef <- newSTRef (the Nat 0)
      fns' <- mapListST (\fg => rewriteSplitFn plans callsRef splitFnsRef callEditsRef removedRef addedRef fg) m.fns
      let witness = MkSplitEditWitness !(readSTRef splitFnsRef) !(readSTRef callEditsRef)
                      (MkEditDeltas !(readSTRef removedRef) !(readSTRef addedRef) 0 0 0 0 0 0 0)
      pure (SplitChanged ({ fns := fns' } m) (MkScalarSplitStats pCount !(readSTRef callsRef)) witness !(readOptNotesST notes))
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
    rewriteSplitFn : FnFacts (Maybe FnSplitPlan) -> STRef s Nat ->
                     STRef s (List (FnId, List BlockArg, List BlockArg)) ->
                     STRef s (List SplitCallEdit) -> STRef s Nat -> STRef s Nat -> FnGraph -> ST s FnGraph
    rewriteSplitFn plans callsRef splitFnsRef callEditsRef removedRef addedRef fg = do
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
              then do
                newAs <- expandArgs nextRef paramMap root.args pl.splits
                modifySTRef splitFnsRef ((fg.fnId, root.args, newAs) ::)
                pure newAs
              else pure root.args
          (_, Just root) => pure root.args
          (_, Nothing) => pure []
        whenJustST myPlan (\_ => forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
          (InstField _ 0 fi, [p]) => whenJustST !(lookupST paramMap p) (\fids =>
            whenJustST (listNth fi fids) (\fid => insertST subst nd.nodeId fid >> insertST repls nd.nodeId (mkUnitTombstoneNode nd.nodeId nd.home) >> setBitST erased nd.nodeId >> modifySTRef removedRef S))
          (InstTag, [p]) => whenST !(containsST paramMap p) (insertST repls nd.nodeId (knownTag nd 0) >> setBitST erased nd.nodeId >> modifySTRef removedRef S)
          _ => pure ()))
        let projLoop : RegionId -> Nat -> Nat -> List Ty -> UOpId -> ST s (List UOpId)
            projLoop _ _ _ [] _ = pure []
            projLoop h sid fi (t :: ts) u = do
              fid <- allotST nextRef; _ <- pushSTVec added (mkStmtNode fid t h [u] (InstField sid 0 fi) {result = Refl}).node
              modifySTRef addedRef S
              map (fid ::) (projLoop h sid (S fi) ts u)
            fields = \h, sid, tys, u => case !(lookupST paramMap u) of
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
            modifySTRef callEditsRef (MkSplitCallEdit fg.fnId nd.nodeId ct.callee nd.src newSrc ::)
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
  Done : UIRModule -> RewriteStats -> ScalarSplitStats -> SplitEditWitness -> List OptNote -> Simplified hw cfg input

export (.simplified) : Simplified hw cfg input -> UIRModule
(.simplified) (Done m _ _ _ _) = m
export (.rewriteStats) : Simplified hw cfg input -> RewriteStats
(.rewriteStats) (Done _ r _ _ _) = r
export (.splitStats) : Simplified hw cfg input -> ScalarSplitStats
(.splitStats) (Done _ _ s _ _) = s
export (.splitWitness) : Simplified hw cfg input -> SplitEditWitness
(.splitWitness) (Done _ _ _ w _) = w
export (.splitNotes) : Simplified hw cfg input -> List OptNote
(.splitNotes) (Done _ _ _ _ ns) = ns

export
(.rewriteDeltas) : Simplified hw cfg input -> EditDeltas
(.rewriteDeltas) s =
  let r = s.rewriteStats
      removed = r.dced + r.folded + r.csed + r.guardsEliminated + r.switchesFolded
  in addDeltas (MkEditDeltas removed 0 0 0 0 0 0 0 0) s.splitWitness.deltas

export
simplifyAfterArrays : (hw : HwTarget) -> (0 origin : SourceGraph hw imports) -> (cfg : OptNotesConfig) ->
                      {0 source : VerifiedModule PhPostArrays imports} ->
                      (1 job : Pipeline.Start SimplifyAt (hw, cfg) source) ->
                      Either RewriteError
                        (Change {a=Simplified hw cfg source.mod} origin Nothing Nothing PhPostArrays PhPostArrays source.mod (.simplified))
simplifyAfterArrays hw origin cfg job = takeInput job $ \(Given input) => runST $ \s => do
  let src = input.mod
      old = rewritePermissions src
      rows = constructorRows src.sums
  stats <- newSTRef zeroRewriteStats
  errRef <- newSTRef (the (Maybe RewriteError) Nothing)
  let visit = \plain, facts, f => do
        Nothing <- pure (project plain f) | Just paid => modifySTRef stats (\a => addRewriteStats a (MkRewriteStats 1 0 0 0 1)) >> pure paid
        case runST (\t => walkBodyST {s=t} (Optimizing hw plain facts) rows f) of
          Left err => writeSTRef errRef (Just err) >> pure keep
          Right (fg1, raw) => do
            let (g, dced) = dceAndCompact facts fg1
            modifySTRef stats (\a => addRewriteStats a ({ dced := dced } raw))
            if raw == zeroRewriteStats && dced == 0 then pure keep
              else case sameSignatureDec g f of
                Yes _ => pure (offer g)
                No _  => writeSTRef errRef (Just (ErrInvalidSplitPlan f.fnId)) >> pure keep
  cold <- sweep {stable = \_ => Void} {task = \_ => ()}
                origin Nothing PhPostArrays src input.linked (\_ => pure (Run ())) (\f, _ => visit (copied hw src) old f) (\_ => pure ())
  case !(readSTRef errRef) of
    Just err => pure (Left err)
    Nothing => do
      notes <- newOptNoteLog cfg
      out <- expandSplits (output cold) notes
      case out of
        SplitUnchanged ns =>
          pure (Right (Revised (Done (output cold) !(readSTRef stats) zeroScalarSplitStats zeroSplitWitness ns) (evidence cold)))
        SplitChanged splitMod counts witness ns =>
          pure (Right (Revised (Done splitMod !(readSTRef stats) counts witness ns) (compose (evidence cold))))
