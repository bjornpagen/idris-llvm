-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Diagnostic origins for values that depend on an erased premise. These
||| facts cannot justify an optimisation or change which checks execute.
module Front.Lower.Premise

import Data.List
import Data.Maybe
import Data.SortedMap
import Data.SortedSet as Seen
import UOp.Arena
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

public export
data Origin = Transport Loc | ReturnedTransport Loc | Coordinate Loc (Maybe Integer) | Stored Origin

public export
Eq Origin where
  Transport a == Transport b = a == b
  ReturnedTransport a == ReturnedTransport b = a == b
  Coordinate a n == Coordinate b m = a == b && n == m
  Stored a == Stored b = a == b
  _ == _ = False

public export
Sites : Type
Sites = List (FnId, UOpId, Origin)

-- Nothing represents the result of a function, not any particular return.
-- Field slot `Just i` tracks field `i` of a constructed cell separately so
-- sibling fields never smear origins across each other.
Vertex : Type
Vertex = (FnId, Maybe UOpId, Maybe Nat)

-- Stored content does not justify an array's extent. An element recovers
-- its own evidence only when it is loaded.
data Route = Alias Vertex | Copy Vertex | StoreAt Vertex | LoadFrom Vertex | MetadataOf Vertex

Edges : Type
Edges = SortedMap Vertex (List Route)

alias : Vertex -> Vertex -> Edges -> Edges
alias a b = insertWith (++) a [Alias b]

link : Vertex -> Vertex -> Edges -> Edges
link a b = insertWith (++) a [Copy b]

-- Index only call boundaries up front. When different invocations share a
-- body, an origin from just one of them cannot identify its failing check.
Callers : Type
Callers = SortedMap FnId (List Vertex)

calls : Callers -> (FnId, FnGraph) -> Callers
calls initial (fn, fg) = foldl visit initial fg.nodes
  where
    visit : Callers -> UOpNode -> Callers
    visit acc nd = case nd.instr of
      InstCall target => insertWith (++) target [(fn, Just nd.nodeId, Nothing)] acc
      InstTailCall target => if fn == target then acc else insertWith (++) target [(fn, Nothing, Nothing)] acc
      _ => acc

-- A backedge via a chain of single-caller functions, including generated
-- case blocks, is part of the original invocation. Classify a callee
-- once, even if many call sites ask to enter its body.
entry : Nat -> Callers -> (FnId, FnGraph) -> Maybe (FnId, RegionNode)
entry totalFns callers (target, fg) = do
  case lookup target callers of
    Just paths@(_ :: _ :: _) => guard (not (scan False paths))
    _ => pure ()
  (target,) <$> fastRootRegion fg
  where
    back : Nat -> SortedSet FnId -> FnId -> Bool
    back Z _ _ = False
    back (S k) seen fn =
      if fn == target then True else if Seen.contains fn seen then False else
        case lookup fn callers of
          Just [(parent, _, _)] => back k (Seen.insert fn seen) parent
          _ => False

    scan : Bool -> List Vertex -> Bool
    scan _ [] = False
    scan have ((fn, _, _) :: rest) =
      if back totalFns Seen.empty fn then scan have rest else have || scan True rest

-- Follow operands and terminal decisions. A nested switch can witness a
-- failed premise even when the excluding test was on an outer scrutinee.
routes : Callers -> SortedMap FnId RegionNode -> FnId -> FnGraph -> Edges -> Edges
routes callers roots fn fg start =
  let regions = fromList (map (\r => (r.rgnId, r)) fg.regions)
      extents = foldDefinitions (\s, u, t => if hasStoredExtent t then Seen.insert u s else s) Seen.empty fg
      exits = fromMaybe [] (lookup fn callers)
      edges = foldl (\acc, v => alias (fn, Nothing, Nothing) v acc) start exits
   in foldl (add regions extents) edges fg.nodes
  where
    here : UOpId -> Vertex
    here i = (fn, Just i, Nothing)

    fieldSlot : UOpId -> Nat -> Vertex
    fieldSlot i slot = (fn, Just i, Just slot)

    send : List UOpId -> Route -> Edges -> Edges
    send ids route table = foldl (\acc, u => insertWith (++) (here u) [route] acc) table ids

    forward : List UOpId -> FnId -> List UOpId -> Edges -> Edges
    forward (x :: xs) target (p :: ps) acc =
      forward xs target ps (alias (here x) (target, Just p, Nothing) acc)
    forward _ _ _ acc = acc

    arm : SortedMap RegionId RegionNode -> Vertex -> Edges -> RegionId -> Edges
    arm regions src acc rid = case lookup rid regions of
      Just r => link src (here r.term) acc
      Nothing => acc

    linkConFields : UOpId -> Nat -> List UOpId -> Edges -> Edges
    linkConFields _ _ [] acc = acc
    linkConFields cellId idx (u :: us) acc =
      linkConFields cellId (S idx) us (link (here u) (fieldSlot cellId idx) acc)

    add : SortedMap RegionId RegionNode -> SortedSet UOpId -> Edges -> UOpNode -> Edges
    add regions extents acc nd =
      let out = here nd.nodeId
          result : Vertex = (fn, Nothing, Nothing)
       in case nd.instr of
         InstCall target => case lookup target roots of
           Just r => forward nd.src target r.params acc
           Nothing => acc
         InstTailCall target => case lookup target roots of
           Just r =>
             let enter = link out (target, Just r.term, Nothing) acc
                 leave = link out result enter
              in forward nd.src target r.params leave
           Nothing => acc
         InstReturn => send nd.src (Alias result) acc
         InstSwitch cases other =>
           foldl (arm regions out) (send nd.src (Copy out) acc) (other :: map snd cases)
         InstJump rid => case lookup rid regions of
           Nothing => acc
           Just r => forward nd.src fn r.params (link out (here r.term) acc)
         InstCon _ _ _ => linkConFields nd.nodeId 0 nd.src acc
         InstField _ _ i => case nd.src of
           [cell] => link (here cell) out (link (fieldSlot cell i) out acc)
           _ => acc
         InstLambda _ rid => case lookup rid regions of
           Just r => forward nd.src fn (drop (minus (length r.params) (length nd.src)) r.params) acc
           Nothing => acc
         InstMemoDelay _ rid => case lookup rid regions of
           Just r => forward nd.src fn (drop (minus (length r.params) (length nd.src)) r.params) acc
           Nothing => acc
         InstTag => send nd.src (MetadataOf out) acc
         InstAlloc AllocIORef => send nd.src (StoreAt out) acc
         InstStore => case nd.src of
           [ref, val] => send [val] (StoreAt (here ref)) acc
           [arr, _, val] => send [val] (StoreAt (here arr)) acc
           _ => acc
         -- The old element comes back. Marking the array with the new one here
         -- would reach the old one too: marks keep no order within a function.
         InstExchange _ _ => send (take 1 nd.src) (LoadFrom out) acc
         InstLoad => case nd.src of
           [arr, _] => send [arr] (LoadFrom out) acc
           [obj] => send [obj] (if Seen.contains obj extents then MetadataOf out else LoadFrom out) acc
           _ => acc
         InstGuard GuardInBounds _ _ => acc
         _ => send nd.src (Copy out) acc

-- Each vertex can move from no origin to one origin, and finally to an
-- ambiguous origin. Ambiguity preserves the failing operation's own site.
Marks : Type
Marks = SortedMap Vertex (Maybe Origin)

step : Maybe Origin -> Route -> Maybe (Vertex, Maybe Origin)
step tag (Alias v) = Just (v, tag)
step tag (Copy v) = Just (v, tag)
step (Just (Stored _)) (MetadataOf _) = Nothing
step tag (MetadataOf v) = Just (v, tag)
step tag (StoreAt v) = Just (v, map Stored tag)
step (Just (Stored src)) (LoadFrom v) = Just (v, Just src)
step Nothing (LoadFrom v) = Just (v, Nothing)
step _ (LoadFrom _) = Nothing

-- A forwarded value may have a mark for each constructor field. Include
-- those slots even for parameters and results with no local constructor.
graphSize : (Nat, Nat) -> FnGraph -> (Nat, Nat)
graphSize (count, width) fg =
  let start = (S (count + sum (map (length . (.params)) fg.regions)), width)
   in foldl add start fg.nodes
  where
    add : (Nat, Nat) -> UOpNode -> (Nat, Nat)
    add (n, w) nd = (S n, case nd.instr of
                             InstCon {} => max w (length nd.src)
                             _ => w)

routesFrom : Vertex -> Edges -> List Route
routesFrom u@(fn, obj, Just slot) edges =
  fromMaybe [] (lookup u edges) ++
    mapMaybe (\case Alias (target, dest, _) => Just (Alias (target, dest, Just slot)); _ => Nothing)
             (fromMaybe [] (lookup (fn, obj, Nothing) edges))
routesFrom u edges = fromMaybe [] (lookup u edges)

follow : Nat -> Nat ->
         Callers -> SortedMap FnId RegionNode -> SortedMap FnId FnGraph ->
         Edges -> Marks -> List (Vertex, Maybe Origin) -> (Marks, SortedMap FnId FnGraph)
follow _ _ _ _ pending _ visited [] = (visited, pending)
follow pendLeft latLeft callers roots pending edges visited item@((u@(fn, _, _), incoming) :: todo) =
  case lookup fn pending of
    Just fg => case pendLeft of
      S pk => follow pk latLeft callers roots (delete fn pending)
                     (routes callers roots fn fg edges) visited item
      Z => (visited, pending)
    Nothing =>
      let dropHead : () -> (Marks, SortedMap FnId FnGraph)
          dropHead () = follow pendLeft latLeft callers roots pending edges visited todo
          spread : Maybe Origin -> (Marks, SortedMap FnId FnGraph)
          spread tag = case latLeft of
            S lk =>
              let more = foldl (\xs, r => maybe xs (\x => xs :< x) (step tag r)) [<] (routesFrom u edges)
              in follow pendLeft lk callers roots pending edges (insert u tag visited) (more <>> todo)
            Z => (visited, pending)
       in case lookup u visited of
         Nothing => spread incoming
         Just Nothing => dropHead ()
         Just old => if old == incoming then dropHead () else case (old, incoming) of
           (Just (Transport a), Just (Coordinate b _)) => if a == b then dropHead () else spread Nothing
           (Just (Coordinate a _), Just (Transport b)) => if a == b then spread (Just (Transport b)) else spread Nothing
           _ => spread Nothing

-- A hash-consed numeral may also be used outside the conversion that
-- supplied the proof. In that case no origin describes the value itself.
source : SortedMap FnId FnGraph -> (FnId, UOpId, Origin) -> Maybe (Vertex, Maybe Origin)
source table (i, u, loc) =
  let site : Maybe (Vertex, Maybe Origin) = Just ((i, Just u, Nothing), Just loc)
   in case loc of
     Transport _ => site
     -- The returned value can be an alias used earlier at its original type.
     ReturnedTransport at => Just ((i, Nothing, Nothing), Just (Transport at))
     Stored _ => Nothing
     Coordinate _ _ => do
       fg <- lookup i table
       case find ((== u) . nodeId) fg.nodes of
         Nothing => if any (elem u . (.params)) fg.regions then site else Nothing
         Just n => case n.instr of
           InstConst _ => case filter (elem u . (.src)) fg.nodes of
             _ :: _ :: _ => Nothing
             _ => site
           _ => site

annotateNode : Marks -> FnId -> UOpNode -> UOpNode
annotateNode marks fn nd = case (nd.instr, nd.src) of
  (InstCrash CrashPremiseFalse _, _) => case mark nd.nodeId of
    Just (Transport loc) => (mkTermNode nd.nodeId nd.home nd.src (InstCrash CrashPremiseFalse loc)).node
    Just (Coordinate loc _) => (mkTermNode nd.nodeId nd.home nd.src (InstCrash CrashPremiseFalse loc)).node
    _ => nd
  (InstGuard GuardInBounds CrashIndexOutOfBounds _, [idx, len]) =>
    case (mark idx, mark len) of
      (ix, Just (Transport loc)) =>
        if isNothing ix || ix == Just (Transport loc)
          then (mkStmtNode nd.nodeId nd.ty nd.home [idx, len] (InstGuard GuardInBounds CrashPremiseFalse loc)).node
          else nd
      (Just (Coordinate loc (Just _)), Nothing) =>
        (mkStmtNode nd.nodeId nd.ty nd.home [idx, len] (InstGuard GuardInBounds CrashIndexOutOfBounds loc)).node
      _ => nd
  _ => nd
  where
    mark : UOpId -> Maybe Origin
    mark u = fromMaybe Nothing (lookup (fn, Just u, Nothing) marks)

||| Compute per-function node-annotation transforms from premise origins so
||| graph assembly and `CarriedUses` authorization share one producer.
export
attributePlan : Sites -> List FnGraph -> List (FnGraph, Maybe (UOpNode -> UOpNode))
attributePlan [] fns = map (\f => (f, Nothing)) fns
attributePlan sites fns =
  let indexed = map (\f => (f.fnId, f)) fns
      totalFns = length fns
      (count, width) = foldl graphSize (0, 0) fns
      totalLat = 3 * count * S width
      callers = foldl calls empty indexed
      roots = fromList (mapMaybe (entry totalFns callers) indexed)
      table = fromList indexed
      sources = mapMaybe (source table) sites
      (marks, untouched) = follow totalFns totalLat callers roots table empty empty sources
   in map (\(i, f) => if isJust (lookup i untouched) then (f, Nothing) else (f, Just (annotateNode marks i))) indexed

export
attribute : Sites -> List FnGraph -> List FnGraph
attribute sites fns =
  map (\(f, mAdj) => maybe f (\adj => { nodes $= map adj } f) mAdj) (attributePlan sites fns)
