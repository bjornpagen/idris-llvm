-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Schedule indexing, lexical visibility and demands at each region entry.
module UOp.Arena.Scope

import Data.Bits
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Arena.Declare
import UOp.Arena.Error
import UOp.Arena.Graph
import UOp.Arena.Index
import UOp.Bits
import UOp.ExtSym
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Types

%default total

-- Restart at zero for each owner. Consing reverses each row, but the
-- ordinal is always the source position, including repeated operands.
numberRows : (row -> List a) -> (row -> a -> Nat -> b) -> List row -> List b
numberRows items make = foldr (\r, acc =>
  fst (foldl (\(xs, i), x => (make r x i :: xs, S i)) (acc, Z) (items r))) []

NodeMap : Type
NodeMap = ById UOpId Definition

RgnMap : Type
RgnMap = ById RegionId RegionNode

nodeAt : UOpId -> NodeMap -> Maybe UOpNode
nodeAt k nodes = case atId k nodes of
  Just (Result n) => Just n
  _ => Nothing

operandTypes : NodeMap -> List UOpId -> Either VerifyError (List Ty)
operandTypes nodes = traverse (\u => maybe (Left (ErrMissingNode u)) (Right . defTy) (atId u nodes))

data BodySignature
  = TransferTarget RegionId Nat Nat
  | SwitchArmTarget UOpId
  | IndexBody Nat Ty UOpId
  | UpdateBody UOpId
  | CapturedBody UOpId (List (Ty, OwnershipMode)) Ty

export
Bodies : Type
Bodies = SM.SortedMap RegionId BodySignature

bodyResult : NodeMap -> BodySignature -> Maybe Ty
bodyResult _ (TransferTarget _ _ _) = Nothing
bodyResult _ (SwitchArmTarget _) = Nothing
bodyResult _ (IndexBody _ t _) = Just t
bodyResult _ (CapturedBody _ _ t) = Just t
bodyResult nodes (UpdateBody buf) = do
  b <- atId buf nodes
  TLArray 1 t <- pure (defTy b) | _ => Nothing
  Just t

bindBody : UOpId -> RegionId -> BodySignature -> Bodies -> Either VerifyError Bodies
bindBody u body sig seen = case SM.lookup body seen of
  Just _ => Left (ErrTypeMismatch u (TCRMultipleBodyOwners body))
  Nothing => Right (SM.insert body sig seen)

bindSwitchArm : UOpId -> Bodies -> RegionId -> Either VerifyError Bodies
bindSwitchArm u seen body = case SM.lookup body seen of
  Nothing => Right (SM.insert body (SwitchArmTarget u) seen)
  Just (SwitchArmTarget owner) =>
    if owner == u then Right seen else Left (ErrTypeMismatch u (TCRMultipleBodyOwners body))
  Just _ => Left (ErrTypeMismatch u (TCRMultipleBodyOwners body))

declarations : Bodies -> RegionNode -> Either VerifyError Bodies
declarations seen r = go (length r.stmts) 0 0 r.decls seen
  where
    go : (size, prev, ordinal : Nat) -> List (Nat, RegionId) -> Bodies -> Either VerifyError Bodies
    go _ _ _ [] acc = Right acc
    go size prev ordinal ((pos, dest) :: ds) acc = do
      unless (prev <= pos && pos <= size) (Left (ErrBadChildRegion r.rgnId dest))
      more <- bindBody r.term dest (TransferTarget r.rgnId pos ordinal) acc
      go size pos (S ordinal) ds more

valueBody : ClosureTable -> Bodies -> UOpNode -> Either VerifyError Bodies
valueBody families seen nd = case nd.instr of
  InstSwitch arms defR => foldlM (bindSwitchArm nd.nodeId) seen (defR :: map snd arms)
  InstLambda cid body => case atRank cid families of
    Nothing => Left (ErrClosureSigMismatch nd.nodeId cid ClosUndeclaredLambda)
    Just sig => bindBody nd.nodeId body (CapturedBody nd.nodeId sig.argParams sig.resTy) seen
  InstMemoDelay _ body => case nd.ty of
    TMemo t => bindBody nd.nodeId body (CapturedBody nd.nodeId [] t) seen
    _ => Left (ErrTypeMismatch nd.nodeId (TCRInvalidOp nd.op [] nd.ty))
  InstReduce step _ body => bindBody nd.nodeId body (IndexBody 1 step.stateTy nd.nodeId) seen
  InstRange _ body => bindBody nd.nodeId body (IndexBody 1 TUnit nd.nodeId) seen
  InstArrayBuild _ body => case arrayBuildOutput nd.ty of
    Just (rank, t) => bindBody nd.nodeId body (IndexBody rank t nd.nodeId) seen
    _ => Left (ErrTypeMismatch nd.nodeId TCRInvalidArrayBuild)
  InstArrayUpdate body => case nd.src of
    [buf, _] => bindBody nd.nodeId body (UpdateBody buf) seen
    _ => Left (ErrTypeMismatch nd.nodeId TCRInvalidArrayUpdate)
  _ => Right seen

cycleRoot : UOpNode -> Bool
cycleRoot n = floatingRecipe n && not (isNil n.src)

buildNodeMap : FnGraph -> Either VerifyError NodeMap
buildNodeMap fg =
  let (cnt0, revRes) = foldl (\(n, acc), nd => (S n, (nd.nodeId, Result nd) :: acc)) (0, []) fg.nodes
      (cnt, revAll) = foldl (\st, r =>
        foldl (\(n, acc), a => (S n, (a.argId, Argument r.rgnId a) :: acc)) st r.args) (cnt0, revRes) fg.regions
  in buildById cnt ErrDuplicateNodeId (reverse revAll)

buildRgnMap : List RegionNode -> Either VerifyError RgnMap
buildRgnMap rs = buildById (length rs) ErrDuplicateRegionId (map (\rn => (rn.rgnId, rn)) rs)

-- Each row carries its outstanding predecessors and scheduled successors.
-- Keep parallel edges on both sides so a shared suffix is visited just once.
TransferRows : Type
TransferRows = SM.SortedMap RegionId (Nat, List RegionId)

||| Within a verified function only jumps can close a cycle through child
||| entries. Callers can skip this check when their scan found no jumps.
||| This discharges only control transfers, never calls or loop progress.
export
acyclicTransfers : FnGraph -> Bool
acyclicTransfers fg = isJust $ do
  Right nodes <- pure (buildNodeMap fg) | _ => Nothing
  rows <- foldlM (schedule nodes) SM.empty fg.regions
  counted <- foldlM (\acc, (_, (_, out)) => foldlM incoming acc out) rows (SM.toList rows)
  let ready = mapMaybe (\(_, (n, out)) => if n == 0 then Just out else Nothing) (SM.toList counted)
  -- Removing one ready row per region succeeds exactly for a DAG.
  foldlM remove (counted, ready) fg.regions
  where
    entry : NodeMap -> List RegionId -> UOpId -> Maybe (List RegionId)
    entry nodes out u = do
      nd <- nodeAt u nodes
      case nd.instr of
        -- Declaring a target or suspending code does not enter its body.
        InstLambda _ _ => Just out
        InstMemoDelay _ _ => Just out
        _ => Just (nodeRefRegions nd ++ out)

    schedule : NodeMap -> TransferRows -> RegionNode -> Maybe TransferRows
    schedule nodes rows rn = do
      term <- nodeAt rn.term nodes
      out <- foldlM (entry nodes) (nodeRefRegions term) rn.stmts
      pure (SM.insert rn.rgnId (0, out) rows)

    incoming : TransferRows -> RegionId -> Maybe TransferRows
    incoming rows r = do
      (n, out) <- SM.lookup r rows
      pure (SM.insert r (S n, out) rows)

    Queue : Type
    Queue = (TransferRows, List (List RegionId))

    release : Queue -> RegionId -> Maybe Queue
    release (rows, ready) r = do
      (S n, out) <- SM.lookup r rows | _ => Nothing
      pure (SM.insert r (n, out) rows, if n == 0 then out :: ready else ready)

    remove : Queue -> RegionNode -> Maybe Queue
    remove (_, []) _ = Nothing
    remove (rows, out :: ready) _ = foldlM release (rows, ready) out

-- Bindings are numbered only within their owning block. This one index
-- establishes uniqueness, distinguishes scheduled scalars from recipes,
-- and supplies the lexical limits of statement-owned bodies.
Positions : Type
Positions = ById UOpId Nat

positions : List RegionNode -> Either VerifyError Positions
positions rs =
  let rows = numberRows (.stmts) (\_, u, i => (u, i)) rs
  in buildById (length rows) ErrDuplicateEffectfulStmt rows

-- A value body resets the jump environment and return contract. Its
-- branches, joins and loops all inherit the same result destination.
export
data Point : Type where
  AtExit : Point
  AtBinding : Nat -> Point
  AtDeclaration : (position, ordinal : Nat) -> Point

precedes : Nat -> Point -> Bool
precedes _ AtExit = True
precedes i (AtBinding pos) = i < pos
precedes i (AtDeclaration pos _) = i < pos

record RegionScope where
  constructor InRegion
  here : RegionId
  inherited : List (RegionId, Point)
  destination : RegionId
  returns : Ty

Scopes : Type
Scopes = SM.SortedMap RegionId RegionScope

-- Each edge freezes the parent environment at its actual entry point.
-- Descendants of a closure or memo see only its explicit captures.
visibleAt : RegionScope -> Point -> RegionId -> Maybe Point
visibleAt scope site owner = if owner == scope.here then Just site
                           else lookup owner scope.inherited

entryPoint : Positions -> Maybe BodySignature -> Either VerifyError Point
entryPoint _ (Just (TransferTarget _ pos ord)) = Right (AtDeclaration pos ord)
entryPoint slots (Just (IndexBody _ _ u)) = case atId u slots of
  Just pos => Right (AtBinding pos)
  Nothing => Left (ErrTypeMismatch u TCRUnscheduledBodyOwner)
entryPoint _ _ = Right AtExit

checkAllReachesRoot : RgnMap -> Nat -> RegionId -> Ty ->
                      NodeMap -> Bodies -> Positions -> List RegionNode -> Either VerifyError Scopes
checkAllReachesRoot rgnMap rgnCount root retTy nodes yields slots =
  goAll (SM.insert root (InRegion root [] root retTy) SM.empty)
  where
    extend : Scopes -> RegionScope -> List RegionNode -> Either VerifyError Scopes
    extend verified _ [] = Right verified
    extend verified parent (rn :: rs) = do
      let sig = SM.lookup rn.rgnId yields
      site <- entryPoint slots sig
      let path = if isIsolatedKind rn.kind then [] else (parent.here, site) :: parent.inherited
      scope <- if isValueSubRgnKind rn.kind
                 then case sig >>= bodyResult nodes of
                   Nothing  => Left (ErrTypeMismatch rn.term (TCRUnownedRegion rn.kind rn.rgnId))
                   Just ret => Right (InRegion rn.rgnId path rn.rgnId ret)
                 else Right (InRegion rn.rgnId path parent.destination parent.returns)
      extend (SM.insert rn.rgnId scope verified) scope rs

    walk : Nat -> Scopes -> SS.SortedSet RegionId -> List RegionNode -> RegionId ->
           Either VerifyError Scopes
    walk Z _ _ _ c = Left (ErrCyclicRegionTree c)
    walk (S k) verified seen trail c =
      case SM.lookup c verified of
        Just parent => extend verified parent trail
        Nothing => if SS.contains c seen then Left (ErrCyclicRegionTree c)
          else case atId c rgnMap of
            Nothing => Left (ErrMissingRegion c)
            Just rn => case rn.parent of
              Nothing => Left (ErrOrphanRegion c)
              Just p  => walk k verified (SS.insert c seen) (rn :: trail) p

    goAll : Scopes -> List RegionNode -> Either VerifyError Scopes
    goAll verified [] = Right verified
    goAll verified (rn :: rest) = do
      next <- walk (S rgnCount) verified SS.empty [] rn.rgnId
      goAll next rest

-- These tables belong to one exact body. They witness placement and
-- visibility only. Instruction types and ownership are checked separately.
export
data Schedule : (0 g : FnGraph) -> Type where
  Scheduled : NodeMap -> RgnMap -> Positions -> Scopes -> Schedule g

export
indexSchedule : ClosureTable -> (g : FnGraph) -> Either VerifyError (Schedule g, Bodies)
indexSchedule families fg = do
  rgnMap  <- buildRgnMap fg.regions
  -- Root region must exist with parent = Nothing and kind = RgnFnBody
  case atId fg.root rgnMap of
    Nothing => Left (ErrMissingRegion fg.root)
    Just rootRn =>
      if rootRn.parent == Nothing && rootRn.kind == RgnFnBody
        then Right ()
        else Left (ErrBadRootRegion fg.root)
  nodeMap <- buildNodeMap fg
  labels <- foldlM declarations SM.empty fg.regions
  yields <- foldlM (valueBody families) labels fg.nodes
  let rgnCount = length fg.regions
  slots <- positions fg.regions
  scopes <- checkAllReachesRoot rgnMap rgnCount fg.root fg.retTy nodeMap yields slots fg.regions
  Right (Scheduled nodeMap rgnMap slots scopes, yields)

||| Build an authenticated `Schedule` for one function graph under a closed
||| closure-signature environment.
export
indexFunctionSchedule : ClosEnv -> (g : FnGraph) -> Either VerifyError (UOp.Arena.Scope.Schedule g)
indexFunctionSchedule closures fg = map fst (indexSchedule (ranked closures) fg)

||| Query the exact in-scope `(UOpId, Ty)` bindings visible at `uid` inside
||| `rid` using an authenticated `Schedule`. Returns `Nothing` if `rid` or
||| `uid` is missing, wrong-region, or unscheduled; respects isolated region
||| boundaries and ancestor entry points without exposing later statements.
export
inScheduleScope : UOp.Arena.Scope.Schedule g -> RegionId -> UOpId -> Maybe (List (UOpId, Ty))
inScheduleScope (Scheduled nodeMap rgnMap slots scopes) rid uid = do
  rn <- atId rid rgnMap
  nd <- nodeAt uid nodeMap
  guard (nd.home == rid)
  scope <- SM.lookup rid scopes
  site <- if uid == rn.term
            then Just AtExit
            else do
              pos <- atId uid slots
              Just (AtBinding pos)
  let here = regionBinds rn site
      ancs = concatMap ancestorBinds (reverse scope.inherited)
  Just (ancs ++ here)
  where
    stmtBinds : List UOpId -> Point -> List (UOpId, Ty)
    stmtBinds [] _ = []
    stmtBinds (u :: us) pt =
      let keep = case (atId u slots, pt) of
                   (Just pos, _) => precedes pos pt
                   (Nothing, _)  => False
      in if keep
           then case nodeAt u nodeMap of
                  Just n  => (u, n.ty) :: stmtBinds us pt
                  Nothing => stmtBinds us pt
           else []

    regionBinds : RegionNode -> Point -> List (UOpId, Ty)
    regionBinds rn pt = map (\a => (a.argId, a.argTy)) rn.args ++ stmtBinds rn.stmts pt

    ancestorBinds : (RegionId, Point) -> List (UOpId, Ty)
    ancestorBinds (ar, pt) = maybe [] (`regionBinds` pt) (atId ar rgnMap)

-- A guard establishes its own result. A literal establishes precisely
-- those unary checks justified by its represented value.
public export
establishesUnary : GuardKind -> UOpNode -> Bool
establishesUnary needed n = case n.instr of
  InstConst c => case (needed, c) of
    (GuardNonZero, CBits w _ v) => nonZeroLiteral (CBits w Unsigned v)
    (GuardNonZero, CBig v) => v /= 0
    (GuardFinite, CF64 bits) => isFiniteF64Bits bits
    _ => False
  InstGuard kind _ _ => (needed == GuardNonZero || needed == GuardFinite) && kind == needed
  _ => False

-- Lexical guard facts propagated top-down across the verified region tree
-- in O(N log N) instead of rescanning ancestor spines at each demand.
record GuardFacts where
  constructor MkGuardFacts
  nonZero     : SS.SortedSet UOpId
  finite      : SS.SortedSet UOpId
  knownTags   : SS.SortedSet (UOpId, Integer)
  upperBounds : SM.SortedMap UOpId Integer

emptyGuardFacts : GuardFacts
emptyGuardFacts = MkGuardFacts SS.empty SS.empty SS.empty SM.empty

recordUpper : UOpId -> Integer -> GuardFacts -> GuardFacts
recordUpper v bnd facts =
  let tight = maybe bnd (min bnd) (SM.lookup v facts.upperBounds)
  in {upperBounds $= SM.insert v tight} facts

-- A set flag proves its comparison on exactly the value tested. In
-- where p q p the false arm returns p itself, so a set result requires
-- q. In where p x 0 it requires p. Each follows one recipe edge only.
nonZeroUpperBound : List UOpNode -> NodeMap -> UOpId -> Maybe (UOpId, Integer)
nonZeroUpperBound [] _ _ = Nothing
nonZeroUpperBound (_ :: rest) nodes flag = do
  n <- nodeAt flag nodes
  case (n.instr, n.src) of
    (InstAlu AluULt, [x, lim]) => do
      ln <- nodeAt lim nodes
      InstConst (CBits w Unsigned k) <- pure ln.instr | _ => Nothing
      Just (x, maskBits w k)
    (InstWhere, [p, q, alt]) =>
      if p == alt then nonZeroUpperBound rest nodes q else do
        z <- nodeAt alt nodes
        InstConst (CBits _ _ 0) <- pure z.instr | _ => Nothing
        nonZeroUpperBound rest nodes p
    _ => Nothing

recordSet : UOpId -> Maybe (UOpId, Integer) -> GuardFacts -> GuardFacts
recordSet v implied facts =
  let f = {nonZero $= SS.insert v} facts
  in maybe f (\(x, bnd) => recordUpper x bnd f) implied

recordStmtFact : List UOpNode -> NodeMap -> GuardFacts -> UOpNode -> GuardFacts
recordStmtFact inventory nodes facts n = case (n.instr, n.src) of
  (InstGuard GuardNonZero _ _, [v]) => recordSet v (nonZeroUpperBound inventory nodes v) facts
  (InstGuard GuardFinite  _ _, [v]) => {finite $= SS.insert v} facts
  (InstGuard GuardTag     _ _, [v, k]) => fromMaybe facts $ do
    tn <- nodeAt v nodes
    kn <- nodeAt k nodes
    (InstTag, [subj], InstConst (CBits W32 Unsigned i)) <- pure (tn.instr, tn.src, kn.instr) | _ => Nothing
    Just ({knownTags $= SS.insert (subj, maskBits W32 i)} facts)
  _ => facts

data SwitchFactsView
  = SWDefaultOnly
  | SWSingleArm RegionId Integer RegionId SwitchFact
  | SWMap (SM.SortedMap RegionId SwitchFact)

lookupSwitchFact : SwitchFactsView -> RegionId -> Maybe SwitchFact
lookupSwitchFact SWDefaultOnly _ = Nothing
lookupSwitchFact (SWSingleArm armR k defR defFact) child =
  if child == armR then Just (SoleKey k)
  else if child == defR then Just defFact
  else Nothing
lookupSwitchFact (SWMap m) child = SM.lookup child m

record SwitchContext where
  constructor MkSwitchContext
  scrutinee : UOpId
  implied   : Maybe (UOpId, Integer)
  entryView : SwitchFactsView
  tagInfo   : Maybe (UOpId, Ranked (Ranked Ty), Maybe Integer)
  defArm    : RegionId

buildSwitchContext : List UOpNode -> Declarations -> NodeMap -> UOpId -> Maybe SwitchContext
buildSwitchContext inventory ix nodes termId = do
  tn <- nodeAt termId nodes
  ([v], InstSwitch arms def) <- pure (tn.src, tn.instr) | _ => Nothing
  let entryView = case arms of
        [] => SWDefaultOnly
        [(k, armR)] =>
          if armR == def then SWDefaultOnly
          else SWSingleArm armR k def (if k == 0 then ExcludesZero else AnyKey)
        _ => SWMap (SM.fromList (switchEntries arms def))
      tagInfo = do
        tagNd <- nodeAt v nodes
        guard (tagNd.instr == InstTag)
        [subj] <- pure tagNd.src | _ => Nothing
        subjDef <- atId subj nodes
        TSum sid <- pure (defTy subjDef) | _ => Nothing
        ctors <- constructorsAt ix sid
        let defC = map cast (defaultCtor (rankCount ctors) arms def)
        Just (subj, ctors, defC)
  Just (MkSwitchContext v (nonZeroUpperBound inventory nodes v) entryView tagInfo def)

applySwitchFacts : Maybe SwitchContext -> RegionId -> GuardFacts -> GuardFacts
applySwitchFacts Nothing _ facts = facts
applySwitchFacts (Just sc) child facts =
  let f1 = case lookupSwitchFact sc.entryView child of
             Just (SoleKey k) =>
               let f0 = if k /= 0 then recordSet sc.scrutinee sc.implied facts else facts
               in if k >= 0 then recordUpper sc.scrutinee (k + 1) f0 else f0
             Just ExcludesZero => recordSet sc.scrutinee sc.implied facts
             _                 => facts
  in case sc.tagInfo of
       Nothing => f1
       Just (subj, ctors, defC) =>
         let mTag : Maybe Integer
             mTag = if child == sc.defArm then defC
                    else case lookupSwitchFact sc.entryView child of
                      Just (SoleKey k) => map (\(Element c _) => cast c) (constructorKey (rankCount ctors) k)
                      _ => Nothing
         in case mTag of
              Just tag => {knownTags $= SS.insert (subj, tag)} f1
              Nothing  => f1

-- Even a dead recipe must denote a finite expression. The same operand
-- walk handles disconnected components and stops at established bindings.
export
checkRecipeGraph : Schedule g -> List UOpNode -> Either VerifyError ()
checkRecipeGraph (Scheduled nodes _ slots _) inventory = ignore (foldlM root SS.empty inventory)
  where
    known : SS.SortedSet UOpId -> UOpId -> Bool
    known seen u = SS.contains u seen || isJust (atId u slots) || isNothing (nodeAt u nodes)

    root : SS.SortedSet UOpId -> UOpNode -> Either VerifyError (SS.SortedSet UOpId)
    root seen n = if cycleRoot n then
        foldRecipes inventory (\u => nodeAt u nodes) known ErrCyclicPureDag
                    (\nd, prior => Right (SS.insert nd.nodeId prior)) [n.nodeId] seen
      else Right seen

-- Each entry has independent dynamic demands. A scheduled scalar is an
-- established value, never a recipe to re-execute at its consumer.
-- Returns the direct child regions paired with their exact entry guard facts.
checkDemands : Bool -> Declarations -> NodeMap -> Positions -> Bodies -> RegionScope ->
               List UOpNode -> RegionNode -> GuardFacts -> List RegionNode ->
               Either VerifyError (List (RegionNode, GuardFacts))
checkDemands isPre ix nodes slots bodies scope inventory rn factsIn kids = do
  let (isoRev, byPos, exitRev) = foldl addChild ([], SM.empty, []) kids
  (_, seen, endFacts, remPending, readyRev) <- foldlM stepStmt (0, SS.empty, factsIn, byPos, []) rn.stmts
  _ <- execute AtExit True seen endFacts rn.term
  let remKids = reverse $ foldl (\acc, (_, cs) =>
        foldl (\a, c => (c, endFacts) :: a) acc (reverse cs)) [] (SM.toList remPending)
      swCtx = buildSwitchContext inventory ix nodes rn.term
      exitKids = map (\c => (c, applySwitchFacts swCtx c.rgnId endFacts)) (reverse exitRev)
      isoKids = map (, emptyGuardFacts) (reverse isoRev)
  Right (reverse readyRev ++ remKids ++ exitKids ++ isoKids)
  where
    Seen : Type
    Seen = SS.SortedSet UOpId

    ByPos : Type
    ByPos = SM.SortedMap Nat (List RegionNode)

    addChild : (List RegionNode, ByPos, List RegionNode) -> RegionNode ->
               (List RegionNode, ByPos, List RegionNode)
    addChild (iso, byPos, exit) c =
      if isIsolatedKind c.kind then (c :: iso, byPos, exit)
      else case SM.lookup c.rgnId bodies of
        Just (TransferTarget _ pos _) =>
          (iso, SM.insert pos (c :: fromMaybe [] (SM.lookup pos byPos)) byPos, exit)
        Just (IndexBody _ _ ownerU) => case atId ownerU slots of
          Just pos => (iso, SM.insert pos (c :: fromMaybe [] (SM.lookup pos byPos)) byPos, exit)
          Nothing  => (iso, byPos, c :: exit)
        _ => (iso, byPos, c :: exit)

    -- Only floating literals have neither schedule nor prerequisites.
    ready : Point -> Seen -> UOpId -> Bool
    ready point seen u = case atId u nodes of
      Just (Argument _ _) => True
      Just (Result n) => case atId u slots of
        Nothing => case n.instr of InstConst _ => True; _ => SS.contains u seen
        Just pos => maybe False (precedes pos) (visibleAt scope point n.home)
      Nothing => False

    fetch : UOpId -> Maybe UOpNode
    fetch u = if isJust (atId u slots) then Nothing else nodeAt u nodes

    hasUnary : GuardKind -> GuardFacts -> UOpId -> Bool
    hasUnary k facts d =
      maybe False (establishesUnary k) (nodeAt d nodes)
      || SS.contains d (case k of GuardNonZero => facts.nonZero; _ => facts.finite)

    hasVariant : GuardFacts -> Integer -> UOpId -> Bool
    hasVariant facts c d =
      (case nodeAt d nodes of
         Just n => case n.instr of
           InstCon _ actual _ => cast actual == c
           _ => False
         Nothing => False)
      || SS.contains (d, c) facts.knownTags

    constUint : UOpId -> Maybe Integer
    constUint x = do
      xn <- nodeAt x nodes
      InstConst (CBits w Unsigned k) <- pure xn.instr | _ => Nothing
      Just (maskBits w k)

    finTyFits : UOpId -> Integer -> Bool
    finTyFits src bnd = maybe False (\d => maybe False (<= bnd) (tyFinBound (defTy d))) (atId src nodes)

    rawFits : GuardFacts -> UOpId -> Integer -> Bool
    rawFits facts v bnd =
      maybe False (<= bnd) (SM.lookup v facts.upperBounds) || finTyFits v bnd ||
      case nodeAt v nodes of
        Just n => case (n.instr, n.src) of
          (InstConst (CBits w Unsigned val), []) => maskBits w val < bnd
          (InstCast CastBitcast, [src]) => finTyFits src bnd
          _ => False
        Nothing => False

    -- The unsigned successor may widen at a word boundary. Subtract
    -- the addend from the exclusive bound in mathematical integers.
    offsetFits : GuardFacts -> Integer -> UOpId -> UOpId -> Bool
    offsetFits facts bnd x y = case constUint y of
      Nothing => False
      Just k => case nodeAt x nodes of
        Just n => case (n.instr, n.src) of
          (InstCast CastZExt, [src]) => rawFits facts src (bnd - k)
          _ => rawFits facts x (bnd - k)
        Nothing => rawFits facts x (bnd - k)

    provedBelow : GuardFacts -> UOpId -> Integer -> Bool
    provedBelow facts v bnd =
      rawFits facts v bnd || case nodeAt v nodes of
        Just n => case (n.instr, n.src) of
          (InstCast CastZExt, [src]) => rawFits facts src bnd
          (InstCast CastTrunc, [src]) => maybe False (<= bnd) (SM.lookup src facts.upperBounds)
          (InstAlu AluAdd, [x, y]) => offsetFits facts bnd x y || offsetFits facts bnd y x
          (InstAlu AluURem, [_, d]) => maybe False (\m => m > 0 && m <= bnd) (constUint d)
          (InstAlu AluAnd, [a, b]) => maybe False (< bnd) (constUint a) || maybe False (< bnd) (constUint b)
          _ => False
        Nothing => False

    require : GuardFacts -> UOpId -> UOpNode -> Either VerifyError ()
    require facts use n = case (n.instr, n.src) of
      -- Source images must justify the exact constructor before any
      -- transformation can erase its discriminator or move the load.
      (InstField t c _, [v]) => when isPre $ case constructorsAt ix t of
        Just ctors => unless (rankCount ctors == 1 || hasVariant facts (cast c) v)
          (Left (ErrTypeMismatch n.nodeId (TCRUnprovedVariant (TSum t) (cast c) v)))
        Nothing => Left (ErrOpenType (TSum t))
      (InstHole (HoleField fidx), [v]) => when isPre $ case (atId v nodes, n.ty) of
        (Just subj, THolePtr holeTy) => case defTy subj of
          TSum t => case constructorsAt ix t of
            Just ctors =>
              let checkKnown : Nat -> Bool -> Bool -> Bool
                  checkKnown Z     seenAny matched = not seenAny || matched
                  checkKnown (S c) seenAny matched =
                    if hasVariant facts (cast c) v
                      then checkKnown c True (matched || (atRank c ctors >>= atRank fidx) == Just holeTy)
                      else checkKnown c seenAny matched
              in unless (checkKnown (rankCount ctors) False False)
                   (Left (ErrTypeMismatch n.nodeId (TCRInvalidOp n.op [TSum t] n.ty)))
            Nothing => Left (ErrOpenType (TSum t))
          _ => Right ()
        _ => Right ()
      (InstAlu op, [_, d]) =>
        when (aluRequiresNonZero op && not (hasUnary GuardNonZero facts d))
          (Left (ErrTypeMismatch n.nodeId (TCRUnprovedNonZero d use)))
      (InstCast op, [v]) => do
        when (castNeedsFinite op && not (hasUnary GuardFinite facts v))
          (Left (ErrTypeMismatch n.nodeId (TCRUnprovedFinite v use)))
        case castFinBoundRequired op (maybe TUnit defTy (atId v nodes)) n.ty of
          Just b => unless (provedBelow facts v (cast b))
            (Left (ErrTypeMismatch n.nodeId (TCRUnprovedFinBound v (cast b) use)))
          Nothing => Right ()
      _ => Right ()

    execute : Point -> Bool -> Seen -> GuardFacts -> UOpId -> Either VerifyError (Seen, UOpNode)
    execute site terminal seen facts u = do
      Just n <- pure (nodeAt u nodes) | Nothing => Left (ErrMissingNode u)
      unless (n.home == rn.rgnId) (Left (ErrTypeMismatch u (TCRWrongScheduledRegion rn.rgnId)))
      unless (terminal == (opRole n.op == RoleTerm))
             (Left (if terminal then ErrNonTerminatorAsTerm n.op u else ErrTerminatorInStmts n.op u))
      live <- case dropWhile (ready site seen) n.src of
        [] => Right seen
        rest => foldRecipes inventory fetch (ready site) (\v => ErrUseBeforeDef u v rn.rgnId)
                   (\v, prev => require facts u v $> SS.insert v.nodeId prev) rest seen
      require facts u n
      Right (live, n)

    stepStmt : (Nat, Seen, GuardFacts, ByPos, List (RegionNode, GuardFacts)) -> UOpId ->
               Either VerifyError (Nat, Seen, GuardFacts, ByPos, List (RegionNode, GuardFacts))
    stepStmt (pos, seen, facts, pending, acc) u = do
      let (pending', acc') = case SM.lookup pos pending of
            Nothing => (pending, acc)
            Just cs => (SM.delete pos pending, map (, facts) cs ++ acc)
      (seen', nd) <- execute (AtBinding pos) False seen facts u
      Right (S pos, seen', recordStmtFact inventory nodes facts nd, pending', acc')

-- A view describes how to address its backing. Only a subsequent
-- index or view consumes that description without storing a pointer.
checkNodeInputs : RegionScope -> Point -> Bool -> NodeMap -> UOpId -> RegionId -> List UOpId -> Either VerifyError (List Ty)
checkNodeInputs _ _ _ _ _ _ [] = Right []
checkNodeInputs scope site base nodeMap ndId ndHome (s :: rest) =
  case atId s nodeMap of
    Nothing => Left (ErrMissingNode s)
    Just sn =>
      let viewOk : Either VerifyError ()
          viewOk = case sn of
            Result src => if src.op == OpArrayView && not base
                            then Left (ErrTypeMismatch ndId TCRArrayViewEscapes)
                            else Right ()
            Argument _ _ => Right ()
      in case viewOk of
        Left err => Left err
        Right () => case visibleAt scope site (defHome sn) of
          Nothing => Left (ErrOperandNotDominating s (defHome sn) ndHome)
          Just _ => map (defTy sn ::) (checkNodeInputs scope site False nodeMap ndId ndHome rest)

export
checkNodeHeader : Declarations -> Schedule g -> UOpNode ->
                  Either VerifyError (Ty, List Ty)
checkNodeHeader ix (Scheduled nodeMap rgnMap slots scopes) nd =
  case declaredTy ix nd.ty of
    Left err => Left err
    Right () =>
      let position = atId nd.nodeId slots
          isTerm = opRole nd.op == RoleTerm
      in if isTerm && isJust position
        then Left (ErrTerminatorInStmts nd.op nd.nodeId)
        else if not isTerm && not (floatingRecipe nd) && isNothing position
          then Left (ErrFloatingStmt nd.op nd.nodeId)
        else case SM.lookup nd.home scopes of
          Nothing => Left (ErrMissingRegion nd.home)
          Just scope =>
            case atId nd.home rgnMap of
              Nothing => Left (ErrMissingRegion nd.home)
              Just rn =>
                if isTerm && nd.nodeId /= rn.term
                  then Left (ErrFloatingStmt nd.op nd.nodeId)
                  else
                    let site = if nd.nodeId == rn.term then AtExit
                               else maybe AtExit AtBinding position
                    in case checkNodeInputs scope site (nd.op == OpArrayIndex || nd.op == OpArrayView) nodeMap nd.nodeId nd.home nd.src of
                      Left err => Left err
                      Right tys => Right (scope.returns, tys)

addParentEdge : SM.SortedMap RegionId (List RegionNode) -> RegionNode ->
                SM.SortedMap RegionId (List RegionNode)
addParentEdge acc rn = case rn.parent of
  Nothing => acc
  Just p  => SM.insert p (rn :: fromMaybe [] (SM.lookup p acc)) acc

checkBodyJump : RgnMap -> Scopes -> Bodies -> RegionScope -> RegionId -> Either VerifyError ()
checkBodyJump regions scopes bodies scope target = do
  Just dest <- pure (SM.lookup target scopes) | Nothing => Left (ErrMissingRegion target)
  Just rn <- pure (atId target regions) | Nothing => Left (ErrMissingRegion target)
  unless (dest.destination == scope.destination) bad
  case transferClass scope.here (scope.here :: map fst scope.inherited) rn of
    Just EnterJoin => do
      Just (TransferTarget parent _ slot) <- pure (SM.lookup target bodies) | _ => bad
      case visibleAt scope AtExit parent of
        Just AtExit => Right ()
        Just (AtDeclaration _ ordinal) => unless (slot < ordinal) bad
        _ => bad
    Just EnterLoop => Right ()
    Just RepeatLoop => Right ()
    Nothing => bad
  where
    bad : Either VerifyError ()
    bad = Left (ErrBadJumpTarget scope.here target)

checkBodyRegion : Bool -> Declarations -> RegionId -> List UOpNode -> NodeMap -> RgnMap ->
                  Scopes -> Bodies -> Positions -> RegionNode -> GuardFacts -> List RegionNode ->
                  Either VerifyError (List (RegionNode, GuardFacts))
checkBodyRegion isPre ix rootId allNodes nodeMap rgnMap scopes bodies slots rn factsIn kids = do
  Just scope <- pure (SM.lookup rn.rgnId scopes) | Nothing => Left (ErrMissingRegion rn.rgnId)
  traverse_ (declaredTy ix . argTy) rn.args
  traverse_ (checkDeclaration rgnMap) rn.decls
  case SM.lookup rn.rgnId bodies of
    Just (TransferTarget owner _ _) =>
      unless (rn.parent == Just owner && isLabelKind rn.kind) missingOwner
    Just (SwitchArmTarget _) => do
      unless (rn.kind == RgnSwitchArm) missingOwner
      require []
    Just (CapturedBody u ps _) => do
      Just alloc <- pure (nodeAt u nodeMap) | Nothing => Left (ErrMissingNode u)
      captures <- operandTypes nodeMap alloc.src
      require (ps ++ map (\t => (t, Owned)) captures)
    Just (IndexBody n _ _) => require (replicate n (TInt W64 Signed, Borrow))
    Just (UpdateBody _) => require [(scope.returns, Owned)]
    Nothing => case rn.kind of
      RgnFnBody => unless (rn.rgnId == rootId) (Left (ErrBadRootRegion rn.rgnId))
      _ => missingOwner
  childWork <- checkDemands isPre ix nodeMap slots bodies scope allNodes rn factsIn kids
  Just tn <- pure (nodeAt rn.term nodeMap) | Nothing => Left (ErrMissingNode rn.term)
  case tn.instr of
    InstJump toR => checkBodyJump rgnMap scopes bodies scope toR
    _ => Right ()
  Right childWork
  where
    missingOwner : Either VerifyError ()
    missingOwner = Left (ErrTypeMismatch rn.term (TCRUnownedRegion rn.kind rn.rgnId))

    require : List (Ty, OwnershipMode) -> Either VerifyError ()
    require specs = unless (map argSpec rn.args == specs)
      (Left (ErrTypeMismatch rn.term (TCRRegionArgMismatch rn.rgnId)))

    checkDeclaration : RgnMap -> (Nat, RegionId) -> Either VerifyError ()
    checkDeclaration regions (_, dest) = case atId dest regions of
      Nothing => Left (ErrMissingRegion dest)
      Just child => unless (child.parent == Just rn.rgnId && isLabelKind child.kind)
                      (Left (ErrBadChildRegion rn.rgnId dest))

walkBodyTree : Bool -> Declarations -> RegionId -> List UOpNode -> Nat -> NodeMap -> RgnMap ->
               Scopes -> Bodies -> Positions -> SM.SortedMap RegionId (List RegionNode) ->
               RegionNode -> GuardFacts -> Nat -> List (RegionId, SubtreeSpan) ->
               Either VerifyError (Nat, List (RegionId, SubtreeSpan))
walkBodyTree _ _ _ _ Z _ _ _ _ _ _ rn _ _ _ = Left (ErrCyclicRegionTree rn.rgnId)
walkBodyTree isPre ix rootId allNodes (S k) nodeMap rgnMap scopes bodies slots childrenMap rn factsIn enter acc = do
  let kids = reverse (fromMaybe [] (SM.lookup rn.rgnId childrenMap))
  childWork <- checkBodyRegion isPre ix rootId allNodes nodeMap rgnMap scopes bodies slots rn factsIn kids
  (exit, acc1) <- foldlM (\(clk, sub), (c, f) => walkBodyTree isPre ix rootId allNodes k nodeMap rgnMap scopes bodies slots childrenMap c f clk sub)
                         (S enter, acc) childWork
  Right (exit, (rn.rgnId, MkSubtreeSpan enter exit) :: acc1)

-- Only lexical placement survives in the checked body. The ownership
-- and return contracts of child regions are needed only during the walk.
export
checkRegionTree : Bool -> Declarations -> (fg : FnGraph) -> Schedule fg -> Bodies ->
                  Either VerifyError (List (RegionId, SubtreeSpan))
checkRegionTree isPre ix fg (Scheduled nodes regions slots scopes) yields =
  let children = foldl addParentEdge SM.empty fg.regions
  in case atId fg.root regions of
       Nothing => Left (ErrMissingRegion fg.root)
       Just root => map snd (walkBodyTree isPre ix fg.root fg.nodes (S (length fg.regions))
                               nodes regions scopes yields slots children root emptyGuardFacts 0 [])

export
scheduleDef : Schedule g -> UOpId -> Maybe Definition
scheduleDef (Scheduled nodes _ _ _) u = atId u nodes

export
scheduleNode : Schedule g -> UOpId -> Maybe UOpNode
scheduleNode (Scheduled nodes _ _ _) u = nodeAt u nodes

export
scheduleRegion : Schedule g -> RegionId -> Maybe RegionNode
scheduleRegion (Scheduled _ regions _ _) r = atId r regions

export
schedulePosition : Schedule g -> UOpId -> Bool
schedulePosition (Scheduled _ _ slots _) u = isJust (atId u slots)

export
scheduleVisible : Schedule g -> (siteR, ownerR : RegionId) -> Maybe Point
scheduleVisible (Scheduled _ _ _ scopes) siteR ownerR = do
  scope <- SM.lookup siteR scopes
  visibleAt scope AtExit ownerR

export
argumentOrdinals : FnGraph -> ById UOpId Nat
argumentOrdinals fg =
  let rows = numberRows (.args) (\_, a, i => (a.argId, i)) fg.regions
  in byIdFromPairsWithSize (length fg.nodes + length rows) rows
