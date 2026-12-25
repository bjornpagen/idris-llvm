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
data Origin = Transport Loc | Coordinate Loc (Maybe Integer) | Stored Origin

public export
Eq Origin where
  Transport a == Transport b = a == b
  Coordinate a n == Coordinate b m = a == b && n == m
  Stored a == Stored b = a == b
  _ == _ = False

public export
Sites : Type
Sites = List (String, UOpId, Origin)

-- Nothing represents the result of a function, not any particular return.
Vertex : Type
Vertex = (String, Maybe UOpId)

-- Stored content does not justify an array's extent. An element recovers
-- its own evidence only when it is loaded.
data Route = Copy Vertex | StoreAt Vertex | LoadFrom Vertex | MetadataOf Vertex

Edges : Type
Edges = SortedMap Vertex (List Route)

link : Vertex -> Vertex -> Edges -> Edges
link a b = insertWith (++) a [Copy b]

-- Index only call boundaries up front. When different invocations share a
-- body, an origin from just one of them cannot identify its failing check.
Callers : Type
Callers = SortedMap String (List Vertex)

calls : Callers -> (String, FnGraph) -> Callers
calls initial (fn, fg) = foldl visit initial fg.nodes
  where
    visit : Callers -> UOpNode -> Callers
    visit acc nd = case nd.instr of
      InstCall target => insertWith (++) target [(fn, Just nd.nodeId)] acc
      InstTailCall target => if fn == target then acc else insertWith (++) target [(fn, Nothing)] acc
      _ => acc

-- A backedge via a chain of single-caller functions, including generated
-- case blocks, is part of the original invocation.
covering
shared : Callers -> String -> List Vertex -> Bool
shared callers target = scan False
  where
    back : SortedSet String -> String -> Bool
    back seen fn =
      if fn == target then True else if Seen.contains fn seen then False else
        case lookup fn callers of
          Just [(parent, _)] => back (Seen.insert fn seen) parent
          _ => False

    scan : Bool -> List Vertex -> Bool
    scan _ [] = False
    scan have ((fn, _) :: rest) =
      if back Seen.empty fn then scan have rest else have || scan True rest

-- Follow operands and terminal decisions. A nested switch can witness a
-- failed premise even when the excluding test was on an outer scrutinee.
covering
routes : Callers -> SortedMap String RegionNode -> String -> FnGraph -> Edges -> Edges
routes callers roots fn fg start =
  let regions = fromList (map (\r => (r.rgnId, r)) fg.regions)
      extents = foldDefinitions (\s, u, t => if hasStoredExtent t then Seen.insert u s else s) Seen.empty fg
      exits = fromMaybe [] (lookup fn callers)
      edges = foldl (\acc, v => link (fn, Nothing) v acc) start exits
   in foldl (add regions extents) edges fg.nodes
  where
    here : UOpId -> Vertex
    here i = (fn, Just i)

    send : List UOpId -> Route -> Edges -> Edges
    send ids route table = foldl (\acc, u => insertWith (++) (here u) [route] acc) table ids

    forward : List UOpId -> String -> List UOpId -> Edges -> Edges
    forward (x :: xs) target (p :: ps) acc =
      forward xs target ps (link (here x) (target, Just p) acc)
    forward _ _ _ acc = acc

    entry : String -> Maybe RegionNode
    entry target = case lookup target callers of
      Just paths@(_ :: _ :: _) => if shared callers target paths then Nothing else lookup target roots
      _ => lookup target roots

    arm : SortedMap RegionId RegionNode -> Vertex -> Edges -> RegionId -> Edges
    arm regions src acc rid = case lookup rid regions of
      Just r => link src (here r.term) acc
      Nothing => acc

    add : SortedMap RegionId RegionNode -> SortedSet UOpId -> Edges -> UOpNode -> Edges
    add regions extents acc nd =
      let out = here nd.nodeId
          result : Vertex = (fn, Nothing)
       in case nd.instr of
         InstCall target => case entry target of
           Just r => forward nd.src target r.params acc
           Nothing => acc
         InstTailCall target => case entry target of
           Just r =>
             let enter = link out (target, Just r.term) acc
                 leave = link out result enter
              in forward nd.src target r.params leave
           Nothing => acc
         InstReturn => send nd.src (Copy result) acc
         InstSwitch cases other =>
           foldl (arm regions out) (send nd.src (Copy out) acc) (other :: map snd cases)
         InstJump rid => case lookup rid regions of
           Nothing => acc
           Just r => forward nd.src fn r.params (link out (here r.term) acc)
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
step tag (Copy v) = Just (v, tag)
step (Just (Stored _)) (MetadataOf _) = Nothing
step tag (MetadataOf v) = Just (v, tag)
step tag (StoreAt v) = Just (v, map Stored tag)
step (Just (Stored src)) (LoadFrom v) = Just (v, Just src)
step Nothing (LoadFrom v) = Just (v, Nothing)
step _ (LoadFrom _) = Nothing

-- Local use edges exist only for functions whose operands can be reached.
covering
follow : Callers -> SortedMap String RegionNode -> SortedMap String FnGraph ->
         Edges -> Marks -> List (Vertex, Maybe Origin) -> (Marks, SortedMap String FnGraph)
follow _ _ pending _ visited [] = (visited, pending)
follow callers roots pending edges visited ((u@(fn, _), incoming) :: todo) =
  case lookup fn pending of
    Just fg => follow callers roots (delete fn pending) (routes callers roots fn fg edges)
                      visited ((u, incoming) :: todo)
    Nothing =>
      let spread = \tag => follow callers roots pending edges (insert u tag visited)
                                 (mapMaybe (step tag) (fromMaybe [] (lookup u edges)) ++ todo)
       in case lookup u visited of
         Nothing => spread incoming
         Just Nothing => follow callers roots pending edges visited todo
         Just old => if old == incoming then follow callers roots pending edges visited todo else spread Nothing

-- A hash-consed numeral may also be used outside the conversion that
-- supplied the proof. In that case no origin describes the value itself.
source : SortedMap String FnGraph -> (String, UOpId, Origin) -> Maybe (Vertex, Maybe Origin)
source table (i, u, loc) =
  let site = Just ((i, Just u), Just loc)
   in case loc of
     Transport _ => site
     Stored _ => Nothing
     Coordinate _ _ => do
       fg <- lookup i table
       case find ((== u) . nodeId) fg.nodes of
         Nothing => if any (elem u . (.params)) fg.regions then site else Nothing
         Just n => case n.instr of
           InstConst _ => case filter (elem u . src) fg.nodes of
             _ :: _ :: _ => Nothing
             _ => site
           _ => site

annotate : Marks -> String -> FnGraph -> FnGraph
annotate marks fn = { nodes $= map adjust }
  where
    mark : UOpId -> Maybe Origin
    mark u = fromMaybe Nothing (lookup (fn, Just u) marks)

    adjust : UOpNode -> UOpNode
    adjust nd = case (nd.instr, nd.src) of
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

export covering
attribute : Sites -> List FnGraph -> List FnGraph
attribute [] fns = fns
attribute sites fns =
  let indexed = map (\f => (f.fnName, f)) fns
      roots = fromList (mapMaybe (\(i, f) => (\r => (i, r)) <$> find ((== f.root) . rgnId) f.regions) indexed)
      table = fromList indexed
      sources = mapMaybe (source table) sites
      (marks, untouched) = follow (foldl calls empty indexed) roots table empty empty sources
   in map (\(i, f) => if isJust (lookup i untouched) then f else annotate marks i f) indexed
