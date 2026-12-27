-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Prune unreachable constructor dispatch arms on closed non-root workers.
module UOp.Pass.Transition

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
import UOp.TargetProofs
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
      (_, states, rev, labels) = foldl add (S start, SM.insert def start SM.empty, [(def, start)], SM.empty) cs
  pure (OnTag g.fnName base r.rgnId r.term t i v s cs states (reverse rev) labels)
  where
    add : (Nat, SM.SortedMap RegionId Nat, List (RegionId, Nat), SM.SortedMap Integer Nat) ->
          (Integer, RegionId) -> (Nat, SM.SortedMap RegionId Nat, List (RegionId, Nat), SM.SortedMap Integer Nat)
    add (next, states, acc, labels) (k, r) =
      let install = \q => if isJust (SM.lookup k labels) then labels else SM.insert k q labels
      in case SM.lookup r states of
        Just at => (next, states, acc, install at)
        Nothing => (S next, SM.insert r next states, (r, next) :: acc, install next)

Workers : Type
Workers = FnFacts (Maybe Dispatch)

indexWorker : List1 FnId -> (Nat, List (FnId, Dispatch)) -> FnGraph -> (Nat, List (FnId, Dispatch))
indexWorker entry acc@(base, ws) g = case dispatchOf entry base g of
  Nothing => acc
  Just d => (base + S (length d.order), (g.fnId, d) :: ws)

transfers : Workers -> STNatMap s (List (Nat, String, RegionId)) -> FnGraph -> ST s ()
transfers ws es g =
  let calls = mapMaybe site g.nodes in
  unlessST (null calls) $ do
    ns <- loadNodeTblST g.nodes
    let owner = factAt ws g.fnId
    forEachST calls (\(call, d, actual) => do
      arg <- case actual of Nothing => pure Nothing; Just u => lookupST ns u
      let dest = case arg >>= matchConOrAtom of
            Just (sid, cid) => if sid == d.sid then fromMaybe (S d.base) (SM.lookup (cast cid) d.labels) else d.base
            Nothing => d.base
          src = fromMaybe 0 (owner >>= (\a => SM.lookup call.home a.states))
      consNatMap es src (dest, d.owner, d.root))
  where
    site : UOpNode -> Maybe (UOpNode, Dispatch, Maybe UOpId)
    site n = do
      call <- directCall n
      d <- factAt ws call.callee
      let actual = listNth d.slot n.src
      toMaybe (g.fnId /= call.callee || actual /= Just d.formal) (n, d, actual)

reachable : Nat -> Workers -> List (FnId, Dispatch) -> List FnGraph -> ST s (Either VerifyError (VisitedView Nat s))
reachable cap ws rows fs = do
  es <- newSTNatMap cap
  forEachST rows (\(_, d) => insertST es d.base (map (\(r, at) => (at, d.owner, r)) d.order))
  forEachST fs (transfers ws es)
  wl <- newVisitWorklist cap
  _ <- pushWorklist wl 0
  seen <- drainToVisited wl (\i => lookupOrST es i [] >>= pushAllWorklist wl . map fst)
  live <- toListNatMap es >>= filterListST (memberVisited seen . fst)
  lost <- filterListST (map not . memberVisited seen . fst) (concatMap snd live)
  pure $ case lost of
    [] => Right seen
    (_, name, r) :: _ => Left (ErrInFunction name (ErrOrphanRegion r))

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
  forEachST g.nodes (\n => unlessST !(testBitST keep n.home) (setBitST nodes n.nodeId))
  forEachST g.regions (\r => unlessST !(testBitST keep r.rgnId) (setBitST regions r.rgnId))
  compactFnGraphCheckedST g nodes regions (const (pure False)))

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
        before <- spine root; after <- spine arm
        let merged = withSpine ({term := arm.term} root) (before ++ after)
            move = \n => if n.home == r then rehomeNode g.root n else n
            adopt = \b => if b.rgnId == g.root then merged else if b.parent == Just r then { parent := Just g.root } b else b
        Right ({ nodes $= map move . filter (\n => n.nodeId /= d.term),
                 regions $= map adopt . filter (\b => b.rgnId /= r) } g)

rebind : (f : FnGraph) -> FnGraph ->
         Either VerifyError (Subset FnGraph (\g => graphSignature g = graphSignature f))
rebind f g = install f.rootArgs g.rootArgs Refl Refl
  where
    install : (xs, ys : Maybe (List BlockArg)) ->
              (0 before : f.rootArgs = xs) -> (0 after : g.rootArgs = ys) ->
              Either VerifyError (Subset FnGraph (\h => graphSignature h = graphSignature f))
    install (Just xs) (Just ys) before after = case argumentAgreement ys xs of
      ENo _ => Left (ErrInFunction f.fnName (ErrBadRootRegion g.root))
      EYes same =>
        let 0 sides : Maybe (List BlockArg) -> List (Ty, OwnershipMode)
            sides = \args => maybe [] (map argSpec) args
        in Right (Element (MkFnGraph f.fnId f.fnName f.retTy g.root g.nodes g.regions)
            (cong (\ps => MkFnSig f.fnId ps f.retTy)
                  (trans (cong sides after) (trans same (sym (cong sides before))))))
    install _ _ _ _ = Left (ErrInFunction f.fnName (ErrMissingRegion g.root))

public export
record TransitionEvidence (0 source : List FnGraph) where
  constructor MkTransitionEvidence
  revision : BodyRevision (\_ => ()) source

export
optimizeTransitions : (0 src : SourceGraph hw imports) -> {0 v : VerifiedModule PhPostDefunc imports} ->
  (1 job : Pipeline.Start TransitionsAt () v) -> Either VerifyError (Change {a=BodyRevision (\_ => ()) v.mod.fns}
    src Nothing Nothing PhPostDefunc PhPostDefunc v.mod (revisedModule v.mod))
optimizeTransitions src job = takeInput job (\(Given (MkVerifiedModule m@(MkUIRModule _ _ _ _ fs) linked)) => do
  let (cap, rows) = foldl (indexWorker m.roots) (1, []) m.fns
      same = Pass.Revised (Arena.Revised fs [] (retained fs)) (unchanged linked)
  if null rows then Right same else runST (\s => do
    let ws = factsFrom Nothing m.nextFn (map (\(f, d) => (f, Just d)) rows)
    Right seen <- reachable {s} cap ws rows m.fns | Left err => pure (Left err)
    Right r <- lower fs seen ws fs [] [] (\_, _, rest => rest) | Left err => pure (Left err)
    pure (Right (if null r.pending then same else Pass.Revised r))))
  where
    0 retained : (fs : List FnGraph) -> BodyEdits (\_ => ()) fs fs []
    retained [] = Unedited
    retained (_ :: fs) = RetainedBody () (retained fs)

    edit : VisitedView Nat s -> Workers -> FnGraph -> ST s (Either VerifyError (Maybe FnGraph))
    edit seen ws g = do
      Just d <- pure (factAt ws g.fnId) | Nothing => pure (Right Nothing)
      full <- memberVisited seen d.base
      live <- ifST full (pure d.order) (filterListST (memberVisited seen . snd) d.order)
      pure $ if full || length live == length d.order then Right Nothing
        else case map fst live of
          [] => Right Nothing
          rs@(def :: _) => case choose (all (selectorOnly d) g.nodes) of
            Left only => Just <$> project g d only def rs
            Right _ => Right Nothing

    lower : (0 source : List FnGraph) -> VisitedView Nat s -> Workers -> (fs, out, todo : List FnGraph) ->
            (0 resume : (xs, ys : List FnGraph) -> BodyEdits (\_ => ()) fs xs ys ->
                       BodyEdits (\_ => ()) source (reverseOnto xs out) (reverseOnto ys todo)) ->
            ST s (Either VerifyError (BodyRevision (\_ => ()) source))
    lower _ _ _ [] out todo resume =
      pure (Right (Arena.Revised (reverseOnto [] out) (reverseOnto [] todo) (resume [] [] Unedited)))
    lower source seen ws (f :: more) out todo resume = do
      Right result <- edit seen ws f | Left err => pure (Left err)
      case result of
        Nothing => lower source seen ws more (f :: out) todo (\xs, ys, rest => resume (f :: xs) ys (RetainedBody () rest))
        Just changed => case rebind f changed of
          Left err => pure (Left err)
          Right (Element g same) => lower source seen ws more (g :: out) (g :: todo)
            (\xs, ys, rest => resume (g :: xs) (g :: ys) (ReplacedBody same rest))
