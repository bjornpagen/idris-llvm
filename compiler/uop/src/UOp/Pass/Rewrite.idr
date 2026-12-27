-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped UOp rewrite pass backed by `Linear.ST` (`STNatMap`, `STBitSet`,
||| `STVec`, and flat `48x48` `STDbm` with O(1) snapshot/rollback):
||| algebraic/constant folding, scoped CSE with memory-barrier eviction,
||| Miné DBM guard elimination, constant switch folding, string-concat
||| flattening, constructor eta, reachability DCE, and cold-branch `OpCon` sinking.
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
import UOp.Typed
import UOp.Types
import UOp.TargetProofs
import UOp.Pass.Aegraph
import UOp.Pass.InlineFold
import UOp.Pass.InlineGraph
import UOp.Pass.InlineUtil
import UOp.Pass.OptNotes
import UOp.Pass.STTables
import public UOp.Pass.Zone
import public UOp.Pass.RewritePure
import public UOp.Pass.Dce
import UOp.Pass

%hide Prelude.(>>)
%default total

-- Rewrite statistics

public export
record RewriteStats where
  constructor MkRewriteStats
  folded, csed, guardsEliminated, switchesFolded, dced : Nat

public export
Eq RewriteStats where
  a == b = a.folded == b.folded && a.csed == b.csed && a.guardsEliminated == b.guardsEliminated
        && a.switchesFolded == b.switchesFolded && a.dced == b.dced

public export
Show RewriteStats where
  show s = "RewriteStats{folded=" ++ show s.folded ++ ", csed=" ++ show s.csed
        ++ ", guards=" ++ show s.guardsEliminated ++ ", switches=" ++ show s.switchesFolded
        ++ ", dced=" ++ show s.dced ++ "}"

public export zeroRewriteStats : RewriteStats; zeroRewriteStats = MkRewriteStats 0 0 0 0 0

public export
addRewriteStats : RewriteStats -> RewriteStats -> RewriteStats
addRewriteStats a b = MkRewriteStats
  (a.folded + b.folded) (a.csed + b.csed) (a.guardsEliminated + b.guardsEliminated)
  (a.switchesFolded + b.switchesFolded) (a.dced + b.dced)

-- Mutable `Linear.ST` rewriter state & dense helpers

-- The inliner can use ordered constructor facts before it has either a
-- target recipe or a proof that a call may be shared or discarded.
data Rules = Projections | SwitchesOnly | Optimizing HwTarget (CallPermissions ShareAndDiscard)

record RwST (0 s : Type) where
  constructor MkRwST
  rules : Rules
  constructors : ConstructorRows
  uses : STIdTable UOpId s Nat
  tails : STMap UOpId s (Slots UOpId)
  nodes : STMap UOpId s UOpNode; args : STMap UOpId s BlockArg; rgns : STMap RegionId s RegionNode
  moves : STMap RegionId s RegionId; nextId : STRef s (Bound Definitions); aliases : STMap UOpId s UOpId
  keepBinding : STSet UOpId s; pureDone : STMap UOpId s ()
  foldedRef, csedRef, guardsRef, switchesRef : STRef s Nat

resolveSt : RwST s -> UOpId -> ST s UOpId
resolveSt st u = do n <- readSTRef st.nextId; resolveAliasST (S n.size) st.aliases u

setAliasSt : RwST s -> UOpId -> UOpId -> ST s ()
setAliasSt st from to = whenST (from /= to) (insertNatMap st.aliases from to)

allocConstSt : RwST s -> RegionId -> ConstVal -> ST s UOpId
allocConstSt st home cv = do
  cid <- allotST st.nextId
  insertNatMap st.nodes cid (mkConstNode cid home cv)
  pure cid

recordFactsSt : RwST s -> GuardZone s -> UOpId -> ST s ()
recordFactsSt _ Nothing _ = pure ()
recordFactsSt st (Just dbm) u = do pF <- map (S . (.size)) (readSTRef st.nextId); recordScalarFactsST pF st.nodes st.aliases u dbm

foldToAliasST : RwST s -> GuardZone s -> UOpId -> UOpId -> ST s UOpId
foldToAliasST st dbm u targetRaw = do
  target <- resolveSt st targetRaw
  setAliasSt st u target; insertNatMap st.pureDone u (); modifySTRef st.foldedRef S
  recordFactsSt st dbm target; pure target

foldToConstST : RwST s -> GuardZone s -> RegionId -> UOpId -> ConstVal -> ST s UOpId
foldToConstST st dbm home u cv = do
  cid <- allocConstSt st home cv
  setAliasSt st u cid; insertNatMap st.pureDone u (); insertNatMap st.pureDone cid ()
  modifySTRef st.foldedRef S; recordFactsSt st dbm cid; pure cid

-- Dominance-safe scope helpers & O(1) depth-2 snapshot for `RewritePure`

dominatingScopesFor : RegionId -> ScopeStack -> ScopeStack
dominatingScopesFor _ [] = []
dominatingScopesFor target (l :: ls) =
  if l.rgnId == target then l :: ls else if l.isolated then [] else dominatingScopesFor target ls

updateScopeLayer : RegionId -> (ScopeLayer -> ScopeLayer) -> ScopeStack -> ScopeStack
updateScopeLayer _ _ [] = []
updateScopeLayer target f (l :: ls) =
  if l.rgnId == target then f l :: ls
  else if l.isolated then l :: ls else l :: updateScopeLayer target f ls

constantST : RwST s -> UOpId -> ST s (Maybe ConstVal)
constantST st u = do
  Just nd <- lookupNatMap st.nodes u | Nothing => pure Nothing
  pure (case nd.instr of InstConst cv => Just cv; _ => Nothing)

-- Unified CSE lookup/insertion + pure DAG resolution

cseOrKeepST : RegionId -> UOpNode -> Bool -> ScopeStack -> GuardZone s -> RwST s -> ST s (Bool, UOpId, ScopeStack)
cseOrKeepST layerR nd doFacts sc dbm st =
  let u = nd.nodeId
      keepSelf : ScopeStack -> ST s (Bool, UOpId, ScopeStack)
      keepSelf sc' = do whenST doFacts (recordFactsSt st dbm u); insertNatMap st.pureDone u (); pure (True, u, sc')
  in case lookupCse (dominatingScopesFor layerR sc) nd of
          Just hit =>
            ifST (hit == u) (keepSelf sc) (do
              setAliasSt st u hit; insertNatMap st.pureDone u (); modifySTRef st.csedRef S; pure (False, hit, sc))
          Nothing =>
            keepSelf (updateScopeLayer layerR (insertCseLayer nd) sc)

-- The scalar planner uses only an operand and its immediate inputs.
-- Preserve the old comparison edge until a remainder rewrite has been
-- considered together with its use. Block arguments have types, no opcode.
simplifyST : RwST s -> UOpNode -> UOpNode -> ST s SimplifyOutcome
simplifyST st original n =
  if isNil n.src then pure SimpNone else do
    defs <- newSTRef (the (List (UOpId, Either Ty UOpNode)) [])
    aliases <- newSTRef (zip original.src n.src)
    let capture : UOpId -> ST s (Maybe UOpNode)
        capture u = do
          m <- lookupNatMap st.nodes u
          case m of
            Just v => modifySTRef defs ((u,Right v) ::)
            Nothing => do
              a <- lookupNatMap st.args u
              whenJustST a (\arg => modifySTRef defs ((u,Left arg.argTy) ::))
          pure m
    forEachST (if original.src == n.src then n.src else original.src ++ n.src) $ \u => do
      Just v <- capture u | Nothing => pure ()
      whenST (floatingRecipe v) $ forEachST v.src $ \x => do
        y <- resolveSt st x
        modifySTRef aliases ((x,y) ::)
        child <- capture x
        whenST (x /= y) (map (const ()) (capture y))
        -- A choice between zero and one can reuse the compared bit.
        -- Its mask or shift count is one edge beyond the comparison.
        case n.instr of
          InstWhere => whenJustST child $ \operand => case operand.src of
            [_,k] => whenST (floatingRecipe operand) (map (const ()) (capture k))
            _ => pure ()
          _ => pure ()
    ds <- readSTRef defs
    pairs <- readSTRef aliases
    let get : UOpId -> Maybe UOpNode
        get u = case lookup u ds of Just (Right v) => Just v; _ => Nothing
        ty : UOpId -> Maybe Ty
        ty u = map (either id (.ty)) (lookup u ds)
        resolve = \u => fromMaybe u (lookup u pairs)
    case trySimplifyPureWith ty get resolve n of
      SimpNone => case st.rules of
        Optimizing hw _ => pure (maybe SimpNone SimpRecipe (selectScalar (hwHasFma hw) ty get resolve original n))
        _ => pure SimpNone
      simple => pure simple

-- No second graph, synthetic argument nodes, or speculative fresh IDs.
-- The same scope used by ordinary expressions owns every selected node.
materialize : RwST s -> RegionId -> GuardZone s -> ScopeStack -> PureKey -> ST s (UOpId, ScopeStack)
materialize st home dbm sc key = do
  (u, end) <- map allot (readSTRef st.nextId)
  let v = recipeNode u home key
  case lookupCse (dominatingScopesFor home sc) v of
    Just hit => pure (hit,sc)
    Nothing => do
      writeSTRef st.nextId end
      insertNatMap st.nodes u v
      insertNatMap st.pureDone u ()
      recordFactsSt st dbm u
      pure (u,updateScopeLayer home (insertCseLayer v) sc)

install : RwST s -> RegionId -> GuardZone s -> ScopeStack -> PeepExpr -> ST s (UOpId, ScopeStack)
install st _ _ sc (PVar u) = do v <- resolveSt st u; pure (v,sc)
install st h db sc (PConst c) = materialize st h db sc (PKConst c)
install st h db sc (PCast op ty x {scalar}) = do
  (u,next) <- install st h db sc x
  materialize st h db next (PKCast op ty u {scalar})
install st h db sc (PUnary op ty x {one}) = do
  (u,next) <- install st h db sc x
  materialize st h db next (PKAlu op ty [u] {size = one})
install st h db sc (PBin op ty x y {two}) = do
  (u,next) <- install st h db sc x
  (v,out) <- install st h db next y
  materialize st h db out (PKAlu op ty [u,v] {size = two})

mutual
  resolvePureST : Nat -> ScopeStack -> GuardZone s -> UOpId -> RwST s -> ST s (UOpId, ScopeStack)
  resolvePureST Z sc _ u st = do ru <- resolveSt st u; pure (ru, sc)
  resolvePureST (S fuel) sc dbm rawU st = do
    u <- resolveSt st rawU
    done <- containsNatMap st.pureDone u
    ifST done
      (do whenJustST dbm $ \z => do
            ms <- lookupVarDbm z u
            whenST (isNothing ms) (recordFactsSt st dbm u)
          pure (u, sc))
      (do Just nd <- lookupNatMap st.nodes u | Nothing => pure (u, sc)
          ifST (not (floatingRecipe nd)) (pure (u, sc)) (do
            (rSrc, sc1) <- resolvePureListST fuel sc dbm nd.src st
            home <- movedHome st.moves nd.home
            let nd1 = relabelNode u home nd rSrc
            insertNatMap st.nodes u nd1
            simp <- simplifyST st nd nd1
            case simp of
              SimpAlias targetRaw => do target <- foldToAliasST st dbm u targetRaw; pure (target, sc1)
              SimpConst cv      => do cid <- foldToConstST st dbm nd1.home u cv; pure (cid, sc1)
              SimpRewriteNode newInstr newSrc {ok} {arity} {contextual} => do
                (Remapped rSrc2 same, sc2) <- resolvePureListST fuel sc1 dbm newSrc st
                let nd2 = (mkPureNode nd1.nodeId nd1.ty nd1.home rSrc2 newInstr {ok}
                            {arity = rewrite same in arity} {result = rewrite contextual in Refl}).node
                insertNatMap st.nodes u nd2; insertNatMap st.pureDone u (); modifySTRef st.foldedRef S
                recordFactsSt st dbm u
                let sc3 = updateScopeLayer nd2.home (insertCseLayer nd2) sc2
                pure (u, sc3)
              SimpNone => do
                (_, resId, sc2) <- cseOrKeepST nd1.home nd1 True sc1 dbm st
                pure (resId, sc2)
              SimpRecipe plan => do
                (v,sc2) <- install st nd1.home dbm sc1 plan
                out <- foldToAliasST st dbm u v
                pure (out,sc2)))

  resolvePureListST : Nat -> ScopeStack -> GuardZone s -> (xs : List UOpId) -> RwST s -> ST s (Remap xs, ScopeStack)
  resolvePureListST _ sc _ [] _ = pure (sameSrc [], sc)
  resolvePureListST fuel sc dbm (u :: us) st = do
    (u1, sc1) <- resolvePureST fuel sc dbm u st
    (Remapped us1 same, sc2) <- resolvePureListST fuel sc1 dbm us st
    pure (Remapped (u1 :: us1) (cong S same), sc2)

-- `SymStrConcat` flattening, constructor eta, and switch folding helpers

export
strConcat : UOpNode -> Bool
strConcat nd = case nd.instr of
  InstExtCall (BuiltinCall SymStrConcat) => True
  _ => False

-- Keep a literal run reversed until the next dynamic operand. Only the
-- finished string needs an arena node. A singleton already has one.
flattenAndMergeStrsST : RwST s -> RegionId -> List UOpId -> ST s (List UOpId)
flattenAndMergeStrsST st home us = do
  (out, run) <- foldListST flatten ([], []) us
  map reverse (flush out run)
  where
    flush : List UOpId -> List (UOpId, String) -> ST s (List UOpId)
    flush out [] = pure out
    flush out [(u, _)] = pure (u :: out)
    flush out run = do
      u <- allocConstSt st home (CStr (fastConcat (reverse (map snd run))))
      pure (u :: out)

    add : (List UOpId, List (UOpId, String)) -> UOpId -> Maybe UOpNode ->
          ST s (List UOpId, List (UOpId, String))
    add acc@(out, run) u nd = case map (.instr) nd of
      Just (InstConst (CStr "")) => pure acc
      Just (InstConst (CStr s)) => pure (out, (u, s) :: run)
      _ => do done <- flush out run; pure (u :: done, [])

    flatten : (List UOpId, List (UOpId, String)) -> UOpId ->
              ST s (List UOpId, List (UOpId, String))
    flatten acc u = do
      nd <- lookupNatMap st.nodes u
      case nd of
        Just n => ifST (strConcat n)
                    (foldListST (\a, x => do m <- lookupNatMap st.nodes x; add a x m) acc n.src)
                    (add acc u nd)
        Nothing => add acc u nd

remember : UOpId -> ConInfo -> ScopeStack -> ScopeStack
remember _ _ [] = []
remember u info (l :: ls) = {cons := insertOptMap u info l.cons} l :: ls

-- A discriminator read before a mutation cannot refine the current cell.
liveTag : ScopeStack -> Maybe UOpNode -> Maybe UOpId
liveTag sc (Just n) = case (n.instr, n.src) of
  (InstTag, [u]) => if lookupCse sc n == Just n.nodeId then Just u else Nothing
  _ => Nothing
liveTag _ _ = Nothing

refineTag : RwST s -> ScopeStack -> GuardView UOpId k xs -> ST s ScopeStack
refineTag st sc check = do
  let MatchesTag rhs = check.condition | _ => pure sc
  Just cell <- map (liveTag sc) (lookupNatMap st.nodes check.subject) | Nothing => pure sc
  Just (CBits W32 Unsigned i) <- constantST st rhs | _ => pure sc
  pure (remember cell (CheckedTag (maskBits W32 i)) sc)

-- Ordered reads establish the payload, never the discriminant. Delay the
-- closed-domain default calculation until a reconstruction actually asks.
checkConEtaST : RwST s -> ScopeStack -> Nat -> Nat -> List UOpId -> ST s (Maybe UOpId)
checkConEtaST st sc sid cid src = do
  Just cell <- fields 0 Nothing src | Nothing => pure Nothing
  False <- testBitST st.keepBinding cell | True => pure Nothing
  Just (TSum actual) <- lookupValueTyST st.nodes st.args cell | _ => pure Nothing
  let Just row = SM.lookup sid st.constructors | Nothing => pure Nothing
  let Just fs = slotAt cid row | Nothing => pure Nothing
  let True = actual == sid && length fs == length src && variant cell (slotCount row) | False => pure Nothing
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
      let True = n.instr == InstField sid cid i && maybe True (== u) base &&
                 lookupCse sc n == Just f | False => pure Nothing
      fields (S i) (Just u) fs

finalizeRgnST : RegionId -> List SpineItem -> UOpId -> RwST s -> ST s ()
finalizeRgnST rid rev term st = do
  Just rn <- lookupNatMap st.rgns rid | Nothing => pure ()
  insertNatMap st.rgns rid (withSpine ({term := term} rn) (reverse rev))

shareStmt : UOpNode -> ScopeStack -> GuardZone s -> RwST s -> ST s (Maybe UOpId, ScopeStack)
shareStmt n sc dbm st = do
  (kept, _, next) <- cseOrKeepST n.home n (isHeapReadOp n.op) sc dbm st
  pure (if kept then Just n.nodeId else Nothing, next)

-- A fresh cell consumed solely by this direct projection cannot escape.
-- Substituting its input survives a barrier. Aliases need live scope facts.
readProjection : RwST s -> ScopeStack -> UOpNode -> UOpNode -> ST s SimplifyOutcome
readProjection st sc original n = case (n.instr, n.src) of
  (InstField sid cid i, [u]) => do
    Just cell <- lookupNatMap st.nodes u | Nothing => pure SimpNone
    let InstCon s c hm = cell.instr | _ => pure SimpNone
    let True = sid == s && cid == c | False => pure SimpNone
    case lookupCon sc u of
      Just (BuiltCell _) => select u (fieldAccess (packedField (UOp.Op.holeMask hm) i) cell.src)
      _ => do
        let True = original.src == n.src && cell.home == n.home && hm == FreshCell | False => pure SimpNone
        Just 1 <- readIdTable st.uses u | _ => pure SimpNone
        pure (maybe SimpNone SimpAlias (nthList i cell.src))
  (InstTag, [u]) => case lookupCon sc u of
    Just (BuiltCell c) => pure (tag c)
    Just (CheckedTag key) => pure (SimpConst (canonicalBits W32 Unsigned key))
    _ => do
      Just (CAtom _ c) <- constantST st u | _ => pure SimpNone
      pure (tag c)
  _ => pure SimpNone
  where
    tag : Nat -> SimplifyOutcome
    tag cid = SimpConst (canonicalBits W32 Unsigned (cast cid))

    select : {0 pos : Maybe Nat} -> {0 ys : List UOpId} -> UOpId -> FieldAccess pos ys -> ST s SimplifyOutcome
    select _ NoInput = pure SimpNone
    select _ Unfilled = pure SimpNone
    select _ (FirstInput x) = pure (SimpAlias x)
    select u (LaterInput j xs) = do
      row <- lookupST st.tails u >>= \case
        Just r => pure r
        Nothing => let r = slotsOf xs in insertST st.tails u r $> r
      pure (maybe SimpNone SimpAlias (slotAt j row))

inputsST : Nat -> ScopeStack -> GuardZone s -> (xs : List UOpId) -> RwST s -> ST s (Remap xs, ScopeStack)
inputsST fuel sc dbm xs st = case st.rules of
  SwitchesOnly => pure (sameSrc xs, sc)
  Projections => do ys <- remapSrcM (resolveSt st) xs; pure (ys, sc)
  Optimizing _ _ => resolvePureListST fuel sc dbm xs st

mutual
  rewriteStmtST : Nat -> RegionId -> UOpId -> ScopeStack -> GuardZone s -> RwST s -> ST s (Maybe UOpId, ScopeStack)
  rewriteStmtST rgnFuel curR sid sc dbm st = do
    Just nd <- lookupNatMap st.nodes sid | Nothing => pure (Nothing, sc)
    pFuel <- map (S . (.size)) (readSTRef st.nextId)
    (rSrc, sc1) <- inputsST pFuel sc dbm nd.src st
    let nd1 = relabelNode sid curR nd rSrc
    insertNatMap st.nodes sid nd1
    let keep = (Just sid, sc1)
    let gone = (the (Maybe UOpId) Nothing, sc1)
    let full = case st.rules of Optimizing _ _ => True; _ => False
    if nd1.op == OpField || nd1.op == OpTag || (full && (isHeapReadOp nd1.op || nd1.op == OpCast)) then (do
      False <- testBitST st.keepBinding sid | True => pure keep
      simp <- ifST (nd1.op == OpCast) (simplifyST st nd nd1) (readProjection st sc1 nd nd1)
      case simp of
        SimpAlias target => do
          _ <- foldToAliasST st dbm sid target
          pure (Nothing, if nd1.op == OpField then updateScopeLayer curR (insertCseLayer nd1) sc1 else sc1)
        SimpConst cv => do
          insertNatMap st.nodes sid (mkConstNode sid curR cv)
          modifySTRef st.foldedRef S
          recordFactsSt st dbm sid
          pure gone
        _ => case st.rules of
          Optimizing _ _ => ifST (nd1.op == OpCast) (recordFactsSt st dbm sid $> keep) (shareStmt nd1 sc1 dbm st)
          _ => pure (Just sid, updateScopeLayer curR (insertCseLayer nd1) sc1))
      else case (nd1.instr, st.rules) of
      (InstGuard kind _ _, _) => do
        let Just check = guardCondition kind nd1.src | Nothing => pure keep
        used <- testBitST st.keepBinding sid
        red <- ifST (used || not full) (pure False) (checkGuardRedundantST pFuel st.nodes st.aliases check dbm)
        sc2 <- refineTag st sc1 check
        ifST red (do setAliasSt st sid check.subject; modifySTRef st.guardsRef S; pure (Nothing, sc2))
                 (recordGuardFactsST sid check dbm $> (Just sid, sc2))
      (InstExtCall (BuiltinCall SymStrConcat), Optimizing _ _) => do
        flat <- flattenAndMergeStrsST st curR nd1.src
        case flat of
          [] => foldToConstST st dbm curR sid (CStr "") $> gone
          [one] => foldToAliasST st dbm sid one $> gone
          _ => do
            whenST (flat /= nd1.src) $ do
              insertNatMap st.nodes sid (mkStmtNode sid TStr curR flat (InstExtCall (BuiltinCall SymStrConcat)) {result=Refl}).node
              modifySTRef st.foldedRef S
            pure keep
      (InstExtCall (BuiltinCall bs), Optimizing _ _) => do
        args <- mapStrictST (constantST st) nd1.src
        case args >>= foldBuiltinExtCallWithTy bs nd1.ty of
          Just cv => foldToConstST st dbm curR sid cv $> gone
          Nothing => ifST (isPureExtNode nd1) (shareStmt nd1 sc1 dbm st)
            (pure (Just sid, if isPureAllocatingBuiltin bs then sc1 else afterWrite nd1 sc1))
      (InstExtCall _, _) => pure (Just sid, afterWrite nd1 sc1)
      (InstCall callee, Optimizing _ permit) => ifST (canShare permit callee) (shareStmt nd1 sc1 dbm st)
                                                   (pure (Just sid, barrierHeapReads sc1))
      (InstReuse _ cid _, _) => pure (Just sid, remember sid (CheckedTag (cast cid)) (afterWrite nd1 sc1))
      (InstCon sId cId hm, _) => do
        False <- testBitST st.keepBinding sid | True => pure keep
        eta <- case hm of
          FreshCell => do
            prior <- checkConEtaST st sc1 sId cId nd.src
            ifST (isJust prior || nd.src == nd1.src) (pure prior) (checkConEtaST st sc1 sId cId nd1.src)
          _ => pure Nothing
        case eta of
          Just base => do setAliasSt st sid base; modifySTRef st.foldedRef S; pure gone
          Nothing => pure (Just sid, remember sid (BuiltCell cId) sc1)
      _ => do
        forEachST (childRegionsOfNode nd1) $ \childR => do
          Just child <- lookupNatMap st.rgns childR | Nothing => pure ()
          let iso = isIsolatedKind child.kind
          withChildRegionZoneST iso dbm (\cDbm =>
            rewriteRegionST rgnFuel childR (if iso then [] else barrierHeapReads sc1) cDbm st)
        recordFactsSt st dbm sid
        pure (Just sid, afterWrite nd1 sc1)
    where
      afterWrite : UOpNode -> ScopeStack -> ScopeStack
      afterWrite n layers = if instInvalidatesHeapReads n.instr then barrierHeapReads layers else layers

  rewriteRegionTailST : Nat -> RegionId -> List SpineItem -> List SpineItem -> UOpId -> ScopeStack -> GuardZone s -> RwST s -> ST s ()
  rewriteRegionTailST Z curR rev rest termId _ _ st = finalizeRgnST curR (reverseOnto rev rest) termId st
  rewriteRegionTailST (S fuel) curR rev (Execute u :: rest) termId sc dbm st = do
    (kept, next) <- case st.rules of
      SwitchesOnly => do
        whenJustST !(lookupST st.nodes u) $ \n =>
          forEachST (childRegionsOfNode n) $ \r => rewriteRegionST fuel r [] Nothing st
        pure (Just u, sc)
      _ => rewriteStmtST fuel curR u sc dbm st
    rewriteRegionTailST (S fuel) curR (maybe rev (\v => Execute v :: rev) kept) rest termId next dbm st
  rewriteRegionTailST (S fuel) curR rev (Declare child :: rest) termId sc dbm st = do
    withChildRegionZoneST False dbm (\z => rewriteRegionST fuel child (barrierHeapReads sc) z st)
    rewriteRegionTailST (S fuel) curR (Declare child :: rev) rest termId sc dbm st
  rewriteRegionTailST (S rgnFuel) curR keptRev1 [] termId sc1 dbm st = do
    Just tn <- lookupNatMap st.nodes termId | Nothing => pure ()
    pFuel <- map (S . (.size)) (readSTRef st.nextId)
    (rSrc, sc2) <- inputsST pFuel sc1 dbm tn.src st
    let tn1 = relabelNode termId curR tn rSrc
    insertNatMap st.nodes termId tn1
    case (tn1.instr, tn1.src) of
      (InstSwitch arms defR, [scrut]) => do
        msn <- lookupNatMap st.nodes scrut
        let key = case st.rules of Projections => Nothing; _ => msn >>= switchConstKey
        selected <- case key of
          Nothing => pure Nothing
          Just k => spliceArm st.moves st.rgns curR (dispatch k arms defR)
        case (selected, st.rules) of
          (Just (body, exit), _) => do
            modifySTRef st.switchesRef S
            insertST st.nodes termId (mkUnitTombstoneNode termId curR)
            rewriteRegionTailST rgnFuel curR keptRev1 body exit sc2 dbm st
          (Nothing, SwitchesOnly) => do
            finalizeRgnST curR keptRev1 termId st
            forEachST (switchTargets arms defR) (\a => rewriteRegionST rgnFuel a [] Nothing st)
          (Nothing, _) => do
            finalizeRgnST curR keptRev1 termId st
            ty <- lookupValueTyST st.nodes st.args scrut
            let subject = liveTag sc2 msn
            forEachST (switchEntries arms defR) (\(armR, fact) => do
              pF <- map (S . (.size)) (readSTRef st.nextId)
              let entry = case (subject, fact) of
                    (Just u, SoleKey k) => remember u (CheckedTag k) sc2
                    (Just u, _) => if armR == defR && isNothing (lookupCon sc2 u)
                                      then remember u (DefaultEdgeOf arms defR) sc2 else sc2
                    _ => sc2
              withSwitchEntryST pF st.nodes st.aliases dbm scrut (ty == Just TBool) fact (rewriteRegionST rgnFuel armR entry dbm st))
      _ => finalizeRgnST curR keptRev1 termId st

  rewriteRegionST : Nat -> RegionId -> ScopeStack -> GuardZone s -> RwST s -> ST s ()
  rewriteRegionST Z _ _ _ _ = pure ()
  rewriteRegionST (S rgnFuel) curR sc dbm st = do
    Just rn <- lookupNatMap st.rgns curR | Nothing => pure ()
    Right body <- pure (orderedSpine rn) | Left _ => pure ()
    rewriteRegionTailST (S rgnFuel) curR [] body rn.term (pushScopeLayer curR (isIsolatedKind rn.kind) sc) dbm st

walkBodyST : Rules -> ConstructorRows -> FnGraph -> ST s (FnGraph, RewriteStats)
walkBodyST rules rows fg = do
  let nCap = definitionCapacity fg
      rCap = regionCapacity fg
      scratch = case rules of SwitchesOnly => emptyBound; _ => nCap
  nodes <- newSTNatMap nCap; rgns <- newSTNatMap rCap; aliases <- newSTNatMap scratch; pDone <- newSTNatMap scratch
  keep <- newSTBitSet scratch; nextRef <- newSTRef nCap; tails <- newSTTable emptyBound
  uses <- newSTIdTable scratch Z
  moves <- newSTTable emptyBound
  fRef <- newSTRef (the Nat 0); cRef <- newSTRef (the Nat 0); gRef <- newSTRef (the Nat 0); sRef <- newSTRef (the Nat 0)
  need <- foldListST (\used,nd => do
    insertNatMap nodes nd.nodeId nd
    -- A reset observes constructor identity. Rust slices observe the
    -- checked binder of their extent, not just its integer value.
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
  let st = MkRwST rules rows uses tails nodes args rgns moves nextRef aliases keep pDone fRef cRef gRef sRef
  dbm <- case rules of
    Optimizing _ _ => ifST need (map Just newSTDbm) (pure Nothing)
    _ => pure Nothing
  rewriteRegionST (S (S (length fg.regions))) fg.root [] dbm st
  fC <- readSTRef fRef; cC <- readSTRef cRef; gC <- readSTRef gRef; sC <- readSTRef sRef
  let remapped : UOpNode -> ST s UOpNode
      remapped nd = do
        h <- ifST (sC == 0) (pure nd.home) (movedHome moves nd.home)
        ss <- remapSrcM (resolveSt st) nd.src
        pure (relabelNode nd.nodeId h nd ss)
      stats = MkRewriteStats fC cC gC sC 0
  case rules of
    SwitchesOnly => ifST (sC == 0) (pure (fg, stats)) $ do
      ns <- mapListST (\n => do
        v <- lookupOrST nodes n.nodeId n
        Just r <- lookupST moves v.home | Nothing => pure v
        pure (rehomeNode r v)) fg.nodes
      kept <- mapListST (\r => lookupST rgns r.rgnId) fg.regions
      rs <- mapListST (movedParent moves) (catMaybes kept)
      pure (withGraphBody ns rs fg, stats)
    Projections => ifST (fC == 0) (pure (fg, stats)) $ do
      -- No new ids. Keep the original order and retire eliminated bindings
      -- until the inliner's own reachability and liveness cleanup.
      ns <- mapListST (\n => do
        False <- containsNatMap aliases n.nodeId | True => pure (mkUnitTombstoneNode n.nodeId n.home)
        remapped (fromMaybe n !(lookupNatMap nodes n.nodeId))) fg.nodes
      rs <- mapListST (\r => map (fromMaybe r) (lookupNatMap rgns r.rgnId)) fg.regions
      pure (withGraphBody ns rs fg, stats)
    Optimizing _ _ => do
      ns <- valuesNatMap nodes >>= mapListST remapped
      live <- valuesNatMap rgns
      rs <- ifST (sC == 0) (pure live) (mapListST (movedParent moves) live)
      pure (withGraphBody ns rs fg, stats)

-- These folds are intermediate steps of the inliner's plan. They cannot
-- issue a standalone revision or replace a body in a sweep.
public export
data LocalFold : InlineTask -> Type where
  LocalFields : ConstructorRows -> LocalFold FoldFields
  LocalSwitches : LocalFold FoldSwitches

export
foldLocalST : LocalFold task -> (1 edit : InlineEdit task) -> ST s (FnGraph, Bool)
foldLocalST choice edit = finishInline edit $ \g =>
  let (rules, rows, relevant, count) : (Rules, ConstructorRows, UOpNode -> Bool, RewriteStats -> Nat) =
        case choice of
          LocalFields rs => (Projections, rs, \n => n.op == OpField || n.op == OpTag, (.folded))
          LocalSwitches => (SwitchesOnly, SM.empty, \n => n.op == OpSwitch, (.switchesFolded))
  in ifST (anyList relevant g.nodes)
       (do (out, stats) <- walkBodyST rules rows g
           pure (out, count stats /= 0))
       (pure (g, False))

-- No entry into this body, including its capacity scans, on reuse.
data Visit = First | Edited | Unobserved | DifferentAnswers

rewriteOne : HwTarget -> ConstructorRows -> CallPermissions ShareAndDiscard -> FnGraph -> Visit -> (FnGraph, RewriteStats)
rewriteOne hw rows permit fg why =
  let (fg1, stRaw) = runST (\s => walkBodyST {s} (Optimizing hw permit) rows fg)
      (fg2, dcedCnt) = settleRewrite (RewrittenBody permit fg1)
  in (fg2, { dced := dcedCnt } stRaw)

public export
moduleTypeEnv : UIRModule -> TypeEnv
moduleTypeEnv m = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums)

-- Constant equality normally masks off the bits above a value's width.
-- Keeping an existing body requires its *representation* to agree as well.
sameNodes : List UOpNode -> List UOpNode -> Bool
sameNodes [] [] = True
sameNodes (a :: as) (b :: bs) =
  a == b && (case (a.instr, b.instr) of
    (InstConst (CBits _ _ x), InstConst (CBits _ _ y)) => x == y
    _ => True) && sameNodes as bs
sameNodes _ _ = False

-- Only the first rewrite can establish a fixed point. Either split can
-- destroy it, even for a caller with no change to its own parameters.
data Since : (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 src : UIRModule) -> Type where
  Unknown : Since hw cfg src
  UntouchedFixed : Since hw cfg src
  SplitEdit : Since hw cfg src

prior : {n : Nat} -> Vector n (Since hw cfg src) -> FnGraph -> Since hw cfg src
prior {n} seen f = maybe Unknown (index1 seen) (checkIndex n f.fnId.ordinal)

revisit : {n : Nat} -> (seen : Vector n (Since hw cfg src)) -> (old, fresh : CallPermissions ShareAndDiscard) ->
          (f : FnGraph) -> ST s (Verdict (prior seen f = UntouchedFixed, sameAnswers old fresh f = True) Visit)
revisit seen old fresh f = pure (chooseVisit (prior seen f))
  where
    chooseVisit : (state : Since hw cfg src) -> Verdict (state = UntouchedFixed, sameAnswers old fresh f = True) Visit
    chooseVisit SplitEdit = Run Edited
    chooseVisit Unknown = Run Unobserved
    chooseVisit UntouchedFixed = case decideBool (sameAnswers old fresh f) of
      IsTrue same => Reuse (Refl, same)
      IsFalse _ => Run DifferentAnswers

-- Private aggregate promotion sits between the two sweeps. Its plans and
-- write set never cross the lifetime of this invocation.
public export
record ScalarSplitStats where
  constructor MkScalarSplitStats
  paramsSplit : Nat
  callsRewritten : Nat

public export
zeroScalarSplitStats : ScalarSplitStats
zeroScalarSplitStats = MkScalarSplitStats 0 0

public export
Eq ScalarSplitStats where
  a == b = a.paramsSplit == b.paramsSplit && a.callsRewritten == b.callsRewritten

public export
Show ScalarSplitStats where
  show s = "ScalarSplit{params=" ++ show s.paramsSplit ++ ", calls=" ++ show s.callsRewritten ++ "}"

maxSplitFields : Nat
maxSplitFields = 4

maxSplitArity : Nat
maxSplitArity = 12

data ParamSplit
  = KeepParam
  | SplitParam Nat (List Ty)

record FnSplitPlan where
  constructor MkFnSplitPlan
  origArity : Nat
  splits    : List ParamSplit

singleCtorTable : List (Nat, List (List Ty)) -> SM.SortedMap Nat (List Ty)
singleCtorTable sums = foldl add SM.empty sums
  where
    fieldOk : Ty -> Bool
    fieldOk t = t /= TUnit && not (isStrictlyLinearTy t) && slotElementOk RetainSlot t

    add : SM.SortedMap Nat (List Ty) -> (Nat, List (List Ty)) -> SM.SortedMap Nat (List Ty)
    add acc (sid, [fs]) =
      let n = length fs
      in if n >= 2 && n <= maxSplitFields && all fieldOk fs
           then SM.insert sid fs acc
           else acc
    add acc _ = acc

Marks : Type
Marks = SM.SortedMap Nat ()

-- A closed boundary has no row. Neither a caller before the definition
-- nor one after it can reopen that row by contributing a constructor.
collectSites : UIRModule -> SM.SortedMap Nat (List Ty) ->
               ST s (Marks, STIdTable FnId s (Maybe Marks))
collectSites mod singleMap = do
  hits <- newSTIdTable mod.nextFn (Just (the Marks SM.empty))
  blk <- newSTRef (the Marks SM.empty)
  let block : Nat -> ST s ()
      block sid = modifySTRef blk (SM.insert sid ())
      blockTy : Ty -> ST s ()
      blockTy (TSum sid) = block sid
      blockTy _          = pure ()
  forEachST mod.fns (\fg => do
    defs <- definitionTableST fg
    let close = writeIdTable hits fg.fnId Nothing
        blockSrcs : List UOpId -> ST s ()
        blockSrcs us = forEachST us (\u => whenJustST !(lookupST defs u) (\d => blockTy (defTy d)))
    whenST (exposedRoot mod.roots fg) close
    forPromisedSumsST fg (\sid => block sid >> close)
    forEachST fg.nodes (\nd => case nd.instr of
      InstExtCall _          => blockTy nd.ty >> blockSrcs nd.src
      InstAlloc AllocCaf     => blockTy nd.ty >> blockSrcs nd.src
      InstReset _            => blockSrcs nd.src
      InstReuse sid _ _      => block sid
      InstIsUnique           => blockSrcs nd.src
      InstHole _             => blockTy nd.ty >> blockSrcs nd.src
      InstCon sid _ (OpenFields _ _) => block sid
      _ => whenJustST (directCall nd) (\ct =>
        forEachST (indexFrom 0 nd.src) (\(idx, u) => do
          Just (Result arg) <- lookupST defs u | _ => pure ()
          InstCon sid 0 FreshCell <- pure arg.instr | _ => pure ()
          whenST (not (isStaticCell arg) && isJust (SM.lookup sid singleMap))
            (modifyIdTable hits ct.callee (map (SM.insert idx ())))))))
  pure (!(readSTRef blk), hits)

-- Verify that every use of parameter `arg` inside `fg` is strictly a field
-- projection, tag read, or self-call forwarding at the exact same slot.
paramOnlyProjected : FnGraph -> Nat -> BlockArg -> Nat -> Nat -> Bool
paramOnlyProjected fg slotIdx arg sid nFields = all checkNode fg.nodes
  where
    selfUsesOnlyAtSlot : Nat -> List UOpId -> Bool
    selfUsesOnlyAtSlot _ [] = True
    selfUsesOnlyAtSlot i (u :: us) =
      if u == arg.argId then i == slotIdx && selfUsesOnlyAtSlot (S i) us
      else selfUsesOnlyAtSlot (S i) us

    checkNode : UOpNode -> Bool
    checkNode nd =
      if not (elem arg.argId nd.src) then True
      else case (nd.instr, nd.src) of
        (InstField fsid 0 fi, [x]) => x == arg.argId && fsid == sid && fi < nFields
        (InstTag, [x])             => x == arg.argId
        _ => case directCall nd of
               Just ct => ct.callee == fg.fnId && selfUsesOnlyAtSlot 0 nd.src
               Nothing => False

PlanRows : Type
PlanRows = (Nat, List (FnId, Maybe FnSplitPlan))

planFn : OptNoteLog s -> SM.SortedMap Nat (List Ty) -> Marks ->
         STIdTable FnId s (Maybe Marks) -> PlanRows -> FnGraph -> ST s PlanRows
planFn notes singleMap blocked hits prior@(totalCount, rows) fg = do
  Just (Just sites) <- readIdTable hits fg.fnId | _ => pure prior
  Just root <- pure (fastRootRegion fg) | Nothing => pure prior
  True <- pure (any (\a => case a.argTy of TSum sid => isJust (SM.lookup sid singleMap); _ => False) root.args)
    | False => pure prior
  let arity = length root.args
  (plan, count) <- go sites 0 arity root.args
  pure (if count == 0 then prior else
          (totalCount + count, (fg.fnId, Just (MkFnSplitPlan arity plan)) :: rows))
  where
    choose : Marks -> Nat -> Nat -> BlockArg -> ST s (ParamSplit, Nat)
    choose sites idx ar a = do
      TSum sid <- pure a.argTy | _ => pure (KeepParam, ar)
      Just fs <- pure (SM.lookup sid singleMap) | Nothing => pure (KeepParam, ar)
      let n = length fs
          width = minus (ar + n) 1
          note = emitOptNoteST notes PassScalarSplit fg.fnName (SubjParam idx)
          decline = \why => note (OptDeclined why) >> pure (KeepParam, ar)
      if a.argMode == Unique || isJust (SM.lookup sid blocked) then pure (KeepParam, ar)
        else if isNothing (SM.lookup idx sites) then decline DeclScalarSplitNoConInit
        else if width > maxSplitArity then decline (DeclScalarSplitArityBudget width)
        else if not (paramOnlyProjected fg idx a sid n) then decline DeclScalarSplitEscapesWhole
        else note (OptApplied (AppScalarSplitLoop n)) >> pure (SplitParam sid fs, width)

    go : Marks -> Nat -> Nat -> List BlockArg -> ST s (List ParamSplit, Nat)
    go _ _ _ [] = pure ([], 0)
    go sites idx ar (a :: rest) = do
      (p, width) <- choose sites idx ar a
      (ps, count) <- go sites (S idx) width rest
      pure (p :: ps, case p of KeepParam => count; SplitParam {} => S count)

Plans : Type
Plans = FnFacts (Maybe FnSplitPlan)

data Needed = SplitSelf FnSplitPlan | SplitCaller

-- The same immutable plan decides entry and expands direct and tail calls.
needsSplit : Plans -> FnGraph -> Maybe Needed
needsSplit plans fg = case factAt plans fg.fnId of
  Just pl => Just (SplitSelf pl)
  Nothing => caller fg.nodes
  where
    caller : List UOpNode -> Maybe Needed
    caller [] = Nothing
    caller (n :: ns) = case directCall n >>= (factAt plans . (.callee)) of
      Just _ => Just SplitCaller
      Nothing => caller ns

expand : Plans -> STRef s Nat -> (fg : FnGraph) -> Needed -> ST s (Edit Nothing PhPostArrays plain fg)
expand plans callsRef fg why = do
    let myPlan = case why of SplitSelf pl => Just pl; SplitCaller => Nothing
        cap0 = definitionCapacity fg
        rLim = S (length fg.regions)
    nextRef <- newSTRef cap0
    nm <- loadNodeTblST fg.nodes
    rm <- loadRgnTblST fg.regions
    -- Step 1: expand own root parameters if this function itself is being split.
    paramFieldMap <- newSTTable cap0 -- oldParamId -> List UOpId (fresh field arg IDs)
    rootArgs' <- case (myPlan, fastRootRegion fg) of
      (Just pl, Just root) =>
        if length root.args == pl.origArity
          then expandArgs nextRef paramFieldMap root.args pl.splits
          else pure root.args
      (_, Just root) => pure root.args
      (_, Nothing)   => pure []
    -- Substitute `InstField sid 0 fi (p)` -> `p_fi` and `InstTag (p)` -> `const u32#0`.
    subst <- newSTTable cap0
    erased <- newSTBitSet cap0
    replacements <- newSTTable cap0
    whenST (isJust myPlan) $
      forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
        (InstField _ 0 fi, [p]) => do
          Just fids <- lookupST paramFieldMap p | Nothing => pure ()
          whenJustST (nthList fi fids) (\fid => do
            insertST subst nd.nodeId fid
            insertST replacements nd.nodeId (mkUnitTombstoneNode nd.nodeId nd.home)
            setBitST erased nd.nodeId)
        (InstTag, [p]) => whenST !(containsST paramFieldMap p) $ do
          insertST replacements nd.nodeId (knownTag nd 0)
          setBitST erased nd.nodeId
        _ => pure ())
    -- Step 2: rewrite outgoing calls targeting any split function.
    preStmts <- newSTTable cap0   -- callNodeId -> List UOpId (fresh field loads before call)
    addedNodes <- newSTVec 16
    let projLoop : RegionId -> Nat -> Nat -> List Ty -> UOpId -> ST s (List UOpId)
        projLoop _ _ _ [] _ = pure []
        projLoop home sid fi (t :: ts) u = do
          fid <- allotST nextRef
          let nd = (mkStmtNode fid t home [u] (InstField sid 0 fi) {result = Refl}).node
          _ <- pushSTVec addedNodes nd
          rest <- projLoop home sid (S fi) ts u
          pure (fid :: rest)
        fields : RegionId -> Nat -> List Ty -> UOpId -> ST s (List UOpId, List UOpId)
        fields home sid tys u = do
          Nothing <- lookupST paramFieldMap u | Just xs => pure (xs, [])
          known <- findKnownConST rLim nm rm home u
          let usable = do
                (k, 0, xs) <- known | _ => Nothing
                if k == sid && length xs == length tys then Just xs else Nothing
          Just xs <- pure usable | Nothing => do
            added <- projLoop home sid 0 tys u
            pure (added, added)
          pure (xs, [])
        expandCallArgs : RegionId -> List ParamSplit -> List UOpId ->
                         ST s (List UOpId, List UOpId) -- (newSrcs, prependedStmts)
        expandCallArgs home (KeepParam :: ps) (u :: us) = do
          (rs, pre) <- expandCallArgs home ps us
          pure (u :: rs, pre)
        expandCallArgs home (SplitParam sid fTys :: ps) (u :: us) = do
          (xs, loads) <- fields home sid fTys u
          (rs, pre) <- expandCallArgs home ps us
          pure (xs ++ rs, loads ++ pre)
        expandCallArgs _ _ us = pure (us, [])
    forEachST fg.nodes (\nd => case directCall nd of
      Nothing => pure ()
      Just ct => case factAt plans ct.callee of
        Nothing => pure ()
        Just pl => whenST (length nd.src == pl.origArity) $ do
          (newSrc, pre) <- expandCallArgs nd.home pl.splits nd.src
          unlessST (null pre) (insertST preStmts nd.nodeId pre)
          insertST replacements nd.nodeId (retargetCall nd ct.callee newSrc)
          modifySTRef callsRef S)
    -- Apply substitutions, tombstones, added nodes, and updated regions.
    let resolve : UOpId -> ST s UOpId
        resolve u = lookupOrST subst u u
        remap : UOpNode -> ST s UOpNode
        remap nd = map (withNodeSrc nd) (remapSrcM resolve nd.src)
    extra <- toListSTVec addedNodes
    extraMapped <- mapListST remap extra
    baseNodes <- mapListST (\nd => lookupOrST replacements nd.nodeId nd >>= remap) fg.nodes
    rgns' <- mapListST (\rn => do
      rn1 <- expandStmtsST (\u => do
        er <- testBitST erased u
        ifST er (pure []) $ do
          pre <- lookupOrST preStmts u []
          pure (pre ++ [u])) rn
      -- Handle tail calls at `rn.term` that needed field projections appended before the terminator.
      termPre <- lookupOrST preStmts rn.term []
      let rn2 = if null termPre then rn1 else { stmts $= (++ termPre) } rn1
      pure (if rn2.rgnId == fg.root then { args := rootArgs' } rn2 else rn2)) fg.regions
    let out = settleRewrite (ExpandedBody ({ nodes := baseNodes ++ extraMapped, regions := rgns' } fg))
    pure (offer out)
  where
    expandArgs : STRef s (Bound Definitions) -> STMap UOpId s (List UOpId) ->
                 List BlockArg -> List ParamSplit -> ST s (List BlockArg)
    expandArgs _ _ [] _ = pure []
    expandArgs nRef pMap (a :: as) (KeepParam :: ps) = do
      rest <- expandArgs nRef pMap as ps
      pure (a :: rest)
    expandArgs nRef pMap (a :: as) (SplitParam _ fTys :: ps) = do
      base <- readSTRef nRef
      let newAs = freshArgs base (map (\t => (t, a.argMode)) fTys)
      writeSTRef nRef (spanning (.argId) base newAs)
      insertST pMap a.argId (map argId newAs)
      rest <- expandArgs nRef pMap as ps
      pure (newAs ++ rest)
    expandArgs _ _ as [] = pure as

export
data Simplified : (0 hw : HwTarget) -> (0 cfg : OptNotesConfig) -> (0 input : UIRModule) -> Type where
  Done : UIRModule -> RewriteStats -> ScalarSplitStats -> List OptNote -> Simplified hw cfg input

export (.simplified) : Simplified hw cfg input -> UIRModule
(.simplified) (Done m _ _ _) = m
export (.rewriteStats) : Simplified hw cfg input -> RewriteStats
(.rewriteStats) (Done _ r _ _) = r
export (.splitStats) : Simplified hw cfg input -> ScalarSplitStats
(.splitStats) (Done _ _ s _) = s
export (.splitNotes) : Simplified hw cfg input -> List OptNote
(.splitNotes) (Done _ _ _ ns) = ns

export
simplifyAfterArrays : (hw : HwTarget) -> (0 origin : SourceGraph hw imports) -> (cfg : OptNotesConfig) ->
                      {0 source : VerifiedModule PhPostArrays imports} ->
                      (1 job : Pipeline.Start SimplifyAt (hw, cfg) source) ->
                      Change {a=Simplified hw cfg source.mod} origin Nothing PhPostArrays PhPostArrays source.mod (.simplified)
simplifyAfterArrays hw origin cfg job = takeInput job (\(Given input) => runST (\s => do
  let src = input.mod; old = rewritePermissions src; rows = constructorRows src.sums
      candidates = singleCtorTable src.sums
      maySplit = not (null candidates)
      width = if maySplit then src.nextFn.size else 0
  history <- newSTArray {s} width (the (Since hw cfg src) Unknown)
  stats <- newSTRef zeroRewriteStats
  let visit : (plain : List Nat) -> CallPermissions ShareAndDiscard -> (f : FnGraph) -> Visit -> ST s (Edit Nothing PhPostArrays plain f)
      visit plain facts f why = do
        Nothing <- pure (project plain f) | Just paid => do
          modifySTRef stats (\acc => addRewriteStats acc (MkRewriteStats 1 0 0 0 1))
          pure paid
        let (g, changes) = rewriteOne hw rows facts f why
        modifySTRef stats (\acc => addRewriteStats acc changes)
        let fixed = case why of
              First => maySplit && changes == zeroRewriteStats && g.root == f.root &&
                       g.regions == f.regions && sameNodes g.nodes f.nodes
              _ => False
        ifST fixed (writeSTArrayNat history f.fnId.ordinal UntouchedFixed >> pure keep) (pure (offer g))
      finish : Completed origin Nothing PhPostArrays src -> ScalarSplitStats -> List OptNote ->
               ST s (Change {a=Simplified hw cfg src} origin Nothing PhPostArrays PhPostArrays src (.simplified))
      finish c counts ns = do
        totals <- readSTRef stats
        pure (Revised (Done (output c) totals counts ns) (evidence c))
  cold <- sweep {stable = \_ => Void} {task = \_ => Visit}
                origin Nothing PhPostArrays src (\_ => pure (Run First)) (visit (copied hw src) old) (\_ => pure ())
  let m = output cold
  True <- pure maySplit | False => finish cold zeroScalarSplitStats []
  notes <- newOptNoteLog cfg
  let plan : UIRModule -> ST s PlanRows
      plan input = do
        (blocked, hits) <- collectSites input candidates
        foldListST (planFn notes candidates blocked hits) (0, []) input.fns
  (S count, first) <- plan m | (Z, _) => finish cold zeroScalarSplitStats !(readOptNotesST notes)
  -- Only a positive split reaches here. Both rounds add to the same
  -- write set, including callers whose parameters did not change.
  calls <- newSTRef (the Nat 0)
  let apply : Completed origin Nothing PhPostArrays src -> List (FnId, Maybe FnSplitPlan) -> ST s (Completed origin Nothing PhPostArrays src)
      apply prior rows = do
        let input = output prior; plans = factsFrom Nothing input.nextFn rows
        done <- sweep {stable = \f => needsSplit plans f = Nothing} {task = \_ => Needed}
                      origin Nothing PhPostArrays input (\f => pure (planned (needsSplit plans f))) (expand plans calls)
                      (\id => writeSTArrayNat history id.ordinal SplitEdit)
        pure (followedBy prior done)
  mid <- apply cold first
  (more, second) <- plan (output mid)
  split <- ifST (more == 0) (pure mid) (apply mid second)
  let out = output split; fresh = rewritePermissions out
  seen <- freezeSTArray history
  warm <- sweep {stable = \f => (prior seen f = UntouchedFixed, sameAnswers old fresh f = True)}
                {task = \_ => Visit} origin Nothing PhPostArrays out (revisit seen old fresh) (visit (copied hw out) fresh) (\_ => pure ())
  let counts = MkScalarSplitStats (S count + more) !(readSTRef calls)
  finish (followedBy split warm) counts !(readOptNotesST notes)))
