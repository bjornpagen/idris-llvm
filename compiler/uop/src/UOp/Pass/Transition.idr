-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Find the reachable constructor dispatches of closed workers after
||| defunctionalization. A state is an arm, so constructors that already
||| share code (including the default) need no separate table entries.
module UOp.Pass.Transition

import Concurrent.Parallel
import Data.DPair
import Data.List
import Data.Maybe
import Data.So
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass
import UOp.Pass.DefuncGraph
import UOp.Pass.InlineGraph
import UOp.Pass.STTables
import UOp.Switch
import UOp.Types
import UOp.Typed

%hide Prelude.(>>)
%default total

record Dispatch where
  constructor OnTag
  owner : String
  base : Nat
  root : RegionId
  term : UOpId
  scrutinee : UOpId
  slot : Nat
  formal : UOpId
  sid : Nat
  cases : List (Integer, RegionId)
  states : SM.SortedMap RegionId Nat
  order : List (RegionId, Nat)
  labels : SM.SortedMap Integer Nat

dispatchOf : List1 FnId -> Nat -> FnGraph -> Maybe Dispatch
dispatchOf entry base g = do
  _ <- guard (not (exposedRoot entry g))
  r <- fastRootRegion g
  sw <- lookupNode r.term g.nodes
  InstSwitch cs def <- pure sw.instr | _ => Nothing
  [t] <- pure sw.src | _ => Nothing
  tag <- lookupNode t g.nodes
  _ <- guard (tag.instr == InstTag && not (null cs) && all (\(k, _) => k >= 0 && k <= 4294967295) cs)
  [v] <- pure tag.src | _ => Nothing
  (i, p) <- parameterAt r v
  TSum s <- pure p.argTy | _ => Nothing
  let start = S base
      (_, states, reversed, labels) =
        foldl add (S start, SM.insert def start SM.empty, [(def,start)], SM.empty) cs
  pure (OnTag g.fnName base r.rgnId r.term t i v s cs states (reverse reversed) labels)
  where
    Inventory : Type
    Inventory = (Nat, SM.SortedMap RegionId Nat, List (RegionId, Nat), SM.SortedMap Integer Nat)

    add : Inventory -> (Integer, RegionId) -> Inventory
    add (next, states, acc, labels) (k, r) =
      let install = \q => if isJust (SM.lookup k labels) then labels else SM.insert k q labels
      in case SM.lookup r states of
        Just at => (next, states, acc, install at)
        Nothing => (S next, SM.insert r next states, (r, next) :: acc, install next)

Workers : Type
Workers = FnFacts (Maybe Dispatch)

-- State zero seeds unconditional calls. The root denotes an unknown
-- argument. Shared destinations occupy one state, independent of raw IDs.
indexWorker : List1 FnId -> (Nat, List (FnId, Dispatch)) -> FnGraph -> (Nat, List (FnId, Dispatch))
indexWorker entry acc@(base, ws) g = case dispatchOf entry base g of
  Nothing => acc
  Just d => (base + S (length d.order), (g.fnId, d) :: ws)

-- An arm guards only calls made inside it. Calls in other regions are
-- conservatively unconditional, including calls made before dispatch.
transfers : Workers -> STNatMap s (List (Nat, String, RegionId)) -> FnGraph -> ST s ()
transfers ws es g =
  let calls = mapMaybe site g.nodes in
  unlessST (null calls) (do
    ns <- loadNodeTblST g.nodes
    let owner = factAt ws g.fnId
    forEachST calls (\(call, d, actual) => do
      arg <- case actual of
        Nothing => pure Nothing
        Just u => lookupST ns u
      let dest = case arg >>= matchConOrAtom of
            Just (sid, cid) => if sid == d.sid then fromMaybe (S d.base) (SM.lookup (cast cid) d.labels) else d.base
            Nothing => d.base
      let src = fromMaybe 0 (owner >>= (\a => SM.lookup call.home a.states))
      consNatMap es src (dest, d.owner, d.root)))
  where
    site : UOpNode -> Maybe (UOpNode, Dispatch, Maybe UOpId)
    site n = do
      call <- directCall n
      d <- factAt ws call.callee
      let actual = listNth d.slot n.src
      -- Forwarding the same formal to the same dispatch cannot add a state.
      toMaybe (g.fnId /= call.callee || actual /= Just d.formal) (n, d, actual)

-- The worklist deduplicates at insertion. Independently check closure
-- over the recorded rows, including entry and every unknown-argument fan.
-- Each edge names a region of the function that its target belongs to.
reachable : Nat -> Workers -> List (FnId, Dispatch) -> List FnGraph -> ST s (Either VerifyError (STBitSet s))
reachable cap ws rows fs = do
  es <- newSTNatMap cap
  forEachST rows (\(_, d) => insertST es d.base (map (\(r, at) => (at, d.owner, r)) d.order))
  forEachST fs (transfers ws es)
  wl <- newVisitWorklist cap
  _ <- pushWorklist wl 0
  drainVisitOnce wl (\i => lookupOrST es i [] >>= pushAllWorklist wl . map fst)
  live <- toListNatMap es >>= filterListST (isVisited wl . fst)
  lost <- filterListST (map not . isVisited wl . fst) (concatMap snd live)
  pure (case lost of
    [] => Right (visitedSet wl)
    (_, name, r) :: _ => Left (ErrInFunction name (ErrOrphanRegion r)))

-- No DCE of statements or operands here. Keep every region structurally
-- reachable through the new terminator and the original statements.
retain : FnGraph -> Either VerifyError FnGraph
retain g = runST (\s => do
  ns <- loadNodeTblST {s} g.nodes
  rs <- loadRgnTblST g.regions
  let cap = regionCapacity g
  reachableIds <- collectReachableRegionsST cap ns rs g.root
  keep <- newSTBitSet cap
  forEachST reachableIds (setBitST keep)
  nodes <- newSTBitSet (definitionCapacity g)
  regions <- newSTBitSet cap
  forEachST g.nodes (\n => do live <- testBitST keep n.home; unlessST live (setBitST nodes n.nodeId))
  forEachST g.regions (\r => do live <- testBitST keep r.rgnId; unlessST live (setBitST regions r.rgnId))
  compactFnGraphCheckedST g nodes regions (const (pure False)))

-- Every column observes the same immutable tag. Its edge is exactly one
-- simultaneous assignment. Empty products and shared defaults need no
-- distinguished operand, and a repeated operand is still a repeated use.
record Cell where
  constructor Arrive
  jump : UOpId
  inputs : List UOpId

record Column where
  constructor Select
  target : RegionNode
  cells : List Cell
  labels : SM.SortedMap Integer Cell
  other : Cell

-- A nonlocal capture must be a ready scalar of the same activation.
-- Constants can change home. A latent operation, allocation or a field
-- read needs its original path and cannot be recovered by value equality.
columns : FnGraph -> RegionNode -> Dispatch -> List Column
columns g root d =
  let nm = SM.fromList (map (\n => (n.nodeId, n)) g.nodes)
      rm = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
      readyArgs = SS.fromList (map (.argId) (filter (\a => a.argMode /= Unique && independentValue a.argTy) root.args))
  in gather (flip SM.lookup nm) (flip SM.lookup rm) readyArgs g.regions g.root
  where
    gather : (UOpId -> Maybe UOpNode) -> (RegionId -> Maybe RegionNode) ->
             SS.SortedSet UOpId -> List RegionNode -> RegionId -> List Column
    gather _ _ _ [] _ = []
    gather node region param (_ :: more) here = case readColumn of
      Nothing => []
      Just c => c :: gather node region param more c.target.rgnId
      where
        ready : UOpId -> Bool
        ready u = case node u of
          Nothing => SS.contains u param
          Just n => case n.instr of
            InstConst (CAtom _ _) => True
            InstConst _ => independentValue n.ty
            _ => False

        cell : RegionNode -> RegionId -> Maybe (RegionId, Cell)
        cell next rid = do
          r <- region rid
          _ <- guard (r.parent == Just here && r.kind == RgnSwitchArm &&
                 null r.stmts && null r.args && null r.decls)
          jump <- node r.term
          _ <- guard (jump.instr == InstJump next.rgnId &&
                 length jump.src == length next.args && all ready jump.src)
          pure (rid, Arrive r.term jump.src)

        readColumn : Maybe Column
        readColumn = do
          r <- region here
          ([(0, next)], [t]) <- pure (r.decls, r.stmts) | _ => Nothing
          join <- region next
          _ <- guard (join.kind == RgnJoin && join.parent == Just here &&
                 all (\a => a.argMode == Owned) join.args)
          tag <- node t
          sw <- node r.term
          InstSwitch cs def <- pure sw.instr | _ => Nothing
          _ <- guard (tag.instr == InstTag && tag.src == [d.formal] && sw.src == [t])
          arrivals <- traverse (cell join) (switchTargets cs def)
          let table = SM.fromList arrivals
          fallback <- SM.lookup def table
          selected <- traverse (\(k,r) => map (k,) (SM.lookup r table)) cs
          pure (Select join (map snd arrivals) (SM.fromList (reverse selected)) fallback)

-- Refine just the explicit columns' keys, plus their joint complement.
-- Identical products share an arm. The count of rows and operand uses
-- cannot exceed the transfer storage removed from the original graph.
record Product where
  constructor Merged
  available : Nat
  choices : SM.SortedMap (List UOpId) RegionId
  routes : List (Integer, RegionId)
  edges : List UOpNode
  bodies : List RegionNode
  nextNode : Bound Definitions
  nextRegion : Bound Regions

edge : RegionId -> RegionId -> List UOpId -> Product -> Maybe (RegionId, Product)
edge owner dest xs p = case SM.lookup xs p.choices of
  Just r => Just (r,p)
  Nothing => do
    let cost = S (length xs)
        (r, regions) = allot p.nextRegion
        (k, nodes) = allot p.nextNode
    _ <- guard (cost <= p.available)
    let j = (mkTermNode k r xs (InstJump dest)).node
        arm = MkRegionNode r (Just owner) RgnSwitchArm [] [] [] k
    pure (r, Merged (minus p.available cost) (SM.insert xs r p.choices)
                    p.routes (j :: p.edges) (arm :: p.bodies) nodes regions)

zipColumns : FnGraph -> RegionId -> List Column -> Maybe (RegionId, Product)
zipColumns g dest cols = do
  let budget = foldl (\n, x => n + S (length x.inputs)) 0 (concatMap (.cells) cols)
      initial = Merged budget SM.empty [] [] [] (definitionCapacity g) (regionCapacity g)
      keys = SS.fromList (concatMap (map fst . SM.toList . (.labels)) cols)
  (other, p) <- edge g.root dest (concatMap (\c => c.other.inputs) cols) initial
  result <- foldlM (add other) p (Prelude.toList keys)
  pure (other, result)
  where
    add : RegionId -> Product -> Integer -> Maybe Product
    add other acc k = do
      let row = concatMap (\c => (fromMaybe c.other (SM.lookup k c.labels)).inputs) cols
      (r, next) <- edge g.root dest row acc
      pure (if other == r then next else {routes $= ((k,r) ::)} next)

-- The last join receives all the old parameters in order. Its original
-- continuation stays in place. Any alternate entrance or untransported
-- capture of an intermediate scope rules out the entire edit.
fuse : FnGraph -> Dispatch -> Maybe FnGraph
fuse g d = do
  root <- fastRootRegion g
  ([(0, _)], [_]) <- pure (root.decls, root.stmts) | _ => Nothing
  cols@(_ :: second :: rest) <- pure (columns g root d) | _ => Nothing
  let end = (last (second :: rest)).target.rgnId
      params = concatMap (\c => c.target.args) cols
      edges = concatMap (.cells) cols
      jumps = SS.fromList (map (.jump) edges)
      atoms = SS.fromList (concatMap (.inputs) edges)
      joins = SS.fromList (map (\c => c.target.rgnId) cols)
      middle = \n => n.home /= end && SS.contains n.home joins
      removed = SS.fromList (map (.nodeId) (filter (\n => middle n && not (SS.contains n.nodeId atoms)) g.nodes))
      legal = \n => (middle n || all (\v => not (SS.contains v removed)) n.src) &&
        case n.instr of
          InstJump k => not (SS.contains k joins) || SS.contains n.nodeId jumps
          _ => True
  _ <- guard (all legal g.nodes)
  (other, rows) <- zipColumns g end cols
  let switch = (mkTermNode d.term g.root [d.scrutinee] (InstSwitch (reverse rows.routes) other)).node
      move = \n => if n.nodeId == d.term then switch
                   else if SS.contains n.nodeId atoms then rehomeNode g.root n else n
      adopt = \r => if r.rgnId == end then { parent := Just g.root, args := params } r
                    else if r.rgnId == g.root then { decls := [(0,end)] } r
                    else if SS.contains r.rgnId joins then {args := []} r else r
  pure ({ nodes := map move g.nodes ++ reverse rows.edges,
          regions := map adopt g.regions ++ reverse rows.bodies } g)

-- Dispatch can also establish a fact about its input. For example, an
-- arm excluding zero can divide by the tag. Reassigning the default or
-- splicing that arm would remove the witness at the point of demand.
selectorOnly : Dispatch -> UOpNode -> Bool
selectorOnly d n = n.nodeId == d.term || not (elem d.scrutinee n.src)

project : (g : FnGraph) -> (d : Dispatch) -> (0 exclusive : So (all (selectorOnly d) g.nodes)) ->
          RegionId -> List RegionId -> Either VerifyError FnGraph
project g d _ def rs = do
  let live = SS.fromList rs
      cs = filter (\(_, r) => SS.contains r live && r /= def) d.cases
  if null cs then mapFst (ErrInFunction g.fnName) (splice def) >>= retain else do
    let next = (mkTermNode d.term d.root [d.scrutinee] (InstSwitch cs def)).node
    retain ({ nodes $= replaceNode next } g)
  where
    spine : RegionNode -> Either VerifyError (List SpineItem)
    spine = mapFst (\(ErrInvalidDeclOffset r) => ErrBadRootRegion r) . orderedSpine

    splice : RegionId -> Either VerifyError FnGraph
    splice r = do
      Just arm <- pure (lookupRegion r g.regions) | Nothing => Left (ErrMissingRegion r)
      if arm.parent /= Just g.root || not (null arm.args) then Left (ErrBadChildRegion g.root r) else do
        Just root <- pure (fastRootRegion g) | Nothing => Left (ErrMissingRegion g.root)
        before <- spine root
        after <- spine arm
        let merged = withSpine ({term := arm.term} root) (before ++ after)
        let move = \n => if n.home == r then rehomeNode g.root n else n
            adopt = \b => if b.rgnId == g.root then merged
                         else if b.parent == Just r then { parent := Just g.root } b else b
        Right ({ nodes $= map move . filter (\n => n.nodeId /= d.term),
                 regions $= map adopt . filter (\b => b.rgnId /= r) } g)

-- Compaction can renumber the root and its arguments. Keep the external
-- identity and prove agreement on the parameters in declaration order.
rebind : (f : FnGraph) -> FnGraph ->
         Either VerifyError (Subset FnGraph (\g => graphSignature g = graphSignature f))
rebind f g = install f.rootArgs g.rootArgs Refl Refl
  where
    install : (xs,ys : Maybe (List BlockArg)) ->
              (0 before : f.rootArgs = xs) -> (0 after : g.rootArgs = ys) ->
              Either VerifyError (Subset FnGraph (\h => graphSignature h = graphSignature f))
    install (Just xs) (Just ys) before after =
      case argumentAgreement ys xs of
        ENo _ => Left (ErrInFunction f.fnName (ErrBadRootRegion g.root))
        EYes same =>
          let 0 sides : Maybe (List BlockArg) -> List (Ty, OwnershipMode)
              sides = \args => maybe [] (map argSpec) args
          in Right (Element (MkFnGraph f.fnId f.fnName f.retTy g.root g.nodes g.regions)
              (cong (\ps => MkFnSig f.fnId ps f.retTy)
                    (trans (cong sides after) (trans same (sym (cong sides before))))))
    install _ _ _ _ = Left (ErrInFunction f.fnName (ErrMissingRegion g.root))

-- Only rewritten entries are owed. Discovery reads the original module
-- throughout. Retained rows are the original graph values.
export
optimizeTransitions : (0 src : SourceGraph hw imports) -> {0 v : VerifiedModule PhPostDefunc imports} ->
  (1 job : Pipeline.Start TransitionsAt () v) -> Either VerifyError (Change src Nothing PhPostDefunc PhPostDefunc v.mod
    (\(r : BodyRevision (\_ => ()) v.mod.fns) => revisedModule v.mod r))
optimizeTransitions src job = takeInput job (\(Given (MkVerifiedModule m@(MkUIRModule _ _ _ _ fs) _)) => do
    let (cap, rows) = foldl (indexWorker m.roots) (1, []) m.fns
    let same = Pass.Revised (Arena.Revised fs [] (retained fs)) unchanged
    if null rows then Right same else runST (\s => do
      let ws = factsFrom Nothing m.nextFn (map (\(f, d) => (f, Just d)) rows)
      Right seen <- reachable {s} cap ws rows m.fns | Left err => pure (Left err)
      Right r <- lower fs seen ws fs [] [] (\_,_,rest => rest) | Left err => pure (Left err)
      pure (Right (if null r.pending then same else Pass.Revised r))))
  where
    0 retained : (fs : List FnGraph) -> BodyEdits (\_ => ()) fs fs []
    retained [] = Unedited
    retained (_ :: fs) = RetainedBody () (retained fs)

    edit : STBitSet s -> Workers -> FnGraph -> ST s (Either VerifyError (Maybe FnGraph))
    edit seen ws g = do
      Just d <- pure (factAt ws g.fnId) | Nothing => pure (Right Nothing)
      full <- testBitST seen d.base
      live <- ifST full (pure d.order) (filterListST (testBitST seen . snd) d.order)
      pure $ if full || length live == length d.order
        then traverse retain (fuse g d)
        else case map fst live of
          [] => Right Nothing
          rs@(def :: _) => case choose (all (selectorOnly d) g.nodes) of
            Left only => Just <$> project g d only def rs
            Right _ => Right Nothing

    lower : (0 source : List FnGraph) -> STBitSet s -> Workers -> (fs, out, todo : List FnGraph) ->
            (0 resume : (xs,ys : List FnGraph) -> BodyEdits (\_ => ()) fs xs ys ->
                       BodyEdits (\_ => ()) source (reverseOnto xs out) (reverseOnto ys todo)) ->
            ST s (Either VerifyError (BodyRevision (\_ => ()) source))
    lower _ _ _ [] out todo resume =
      pure (Right (Arena.Revised (reverseOnto [] out) (reverseOnto [] todo) (resume [] [] Unedited)))
    lower source seen ws (f :: more) out todo resume = do
      Right result <- edit seen ws f | Left err => pure (Left err)
      case result of
        Nothing => lower source seen ws more (f :: out) todo
          (\xs,ys,rest => resume (f :: xs) ys (RetainedBody () rest))
        Just changed => case rebind f changed of
          Left err => pure (Left err)
          Right (Element g same) => lower source seen ws more (g :: out) (g :: todo)
            (\xs,ys,rest => resume (g :: xs) (g :: ys) (ReplacedBody same rest))
