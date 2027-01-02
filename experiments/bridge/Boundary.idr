-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2027 Bjorn Pagen
module Boundary

import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Id
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.TargetProofs
import UOp.Types

%default total

record Split where
  constructor Family
  original, internal : Nat
  fields : List Ty
  receivers : SS.SortedSet FnId

-- The same id in different callers cannot establish a common origin.
record Uses where
  constructor Index
  body : FnGraph
  uses : SM.SortedMap UOpId (List UOpNode)

indexBody : FnGraph -> Uses
indexBody f = Index f (foldl (\t,n => foldl (\m,u => SM.insertWith (++) u [n] m) t n.src) SM.empty f.nodes)

readers : Uses -> UOpId -> List UOpNode
readers g u = fromMaybe [] (SM.lookup u g.uses)

-- A field-only parameter can change representation only if *all* its
-- arguments came from fresh calls, never an alias or a reference load.
projection : Nat -> RegionId -> UOpNode -> Bool
projection sid h n = case n.instr of
  InstField s 0 _ => s == sid && n.home == h
  _ => False

receiver : Nat -> Uses -> Maybe FnId
receiver sid g = do
  Just [a] <- pure g.body.rootArgs | _ => Nothing
  guard (a.argTy == TSum sid && a.argMode == Unique)
  let ns = readers g a.argId
  guard (not (null ns) && all (projection sid g.body.root) ns)
  pure g.body.fnId

-- Direct returns must construct a fresh value immediately before the
-- return. No alias can survive and no effect is crossed by materialization.
validExit : Nat -> Uses -> UOpNode -> Bool
validExit sid g out = case (out.instr,out.src) of
  (InstReturn,[v]) => fromMaybe False $ do
    con <- lookupNode v g.body.nodes
    reg <- lookupRegion out.home g.body.regions
    pure (con.instr == InstCon sid 0 FreshCell && con.home == out.home &&
          head' (reverse reg.stmts) == Just v && readers g v == [out])
  _ => True

freshInput : Uses -> UOpNode -> Bool
freshInput g n = fromMaybe False $ do
  [v] <- pure n.src | _ => Nothing
  p <- lookupNode v g.body.nodes
  InstCall _ _ <- pure p.instr | _ => Nothing
  pure (p.home == n.home && readers g v == [n])

unboxed : Split -> Uses -> UOpNode -> Bool
unboxed plan g n = case readers g n.nodeId of
  [] => False
  [user] => case directCall user of
    Just tgt => n.home == user.home && SS.contains tgt.callee plan.receivers
    Nothing => projection plan.original n.home user
  ns => all (projection plan.original n.home) ns

ordinary : Nat -> UOpNode -> Bool
ordinary sid n = n.ty == TSum sid && n.op == OpCall

planFamily : HwTarget -> Nat -> UIRModule -> List Uses -> Maybe Split
planFamily hw sid m gs = do
  [fields] <- lookup sid m.sums | _ => Nothing
  guard (length fields >= 2 && length fields <= hwResultLeaves hw && all isPrimScalarTy fields)
  let local = \g => not (elem g.body.fnId (forget m.roots) || isGpuKernelFn g.body)
      producers = filter (\g => g.body.retTy == TSum sid) gs
      returns = \g => filter (\n => n.op == OpReturn) g.body.nodes
  guard (any (not . null . returns) producers && all (\g => local g && all (validExit sid g) (returns g)) producers)
  let eligible = SS.fromList (mapMaybe (receiver sid) (filter local gs))
      bad : Uses -> List FnId
      bad g = mapMaybe (\n => do
        c <- directCall n
        guard (SS.contains c.callee eligible && not (freshInput g n))
        pure c.callee) g.body.nodes
      ports = foldl (flip SS.delete) eligible (concatMap bad gs)
      plan = Family sid (S (foldl max 0 (map fst m.sums))) fields ports
      sites = concatMap (\g => map (unboxed plan g) (filter (ordinary sid) g.body.nodes)) gs
  guard (elem True sites && elem False sites)
  pure plan

privateArg : Split -> FnGraph -> BlockArg -> BlockArg
privateArg p f a = if SS.contains f.fnId p.receivers && a.argTy == TSum p.original
                     then {argTy := TSum p.internal} a else a

-- Insert a single box at the old statement, using its original id. Multiple
-- downstream uses still name that same definition. Tail transfers never
-- acquire a continuation. Declaration boundaries move with the expansion.
bridge : Split -> STRef s (Bound Definitions) -> UOpNode -> ST s (List UOpNode)
bridge p next n = do
  v <- allotST next
  let intro = relabelNode v n.home n (sameSrc n.src)
  fs <- mapListST (\(i,ty) => do
    u <- allotST next
    pure (allocatedNode u ty n.home [v] (InstField p.internal 0 i))) (number 0 p.fields)
  pure (intro :: fs ++ [allocatedNode n.nodeId (TSum p.original) n.home (map nodeId fs) (InstCon p.original 0 FreshCell)])
  where
    number : Nat -> List Ty -> List (Nat,Ty)
    number _ [] = []
    number i (t :: ts) = (i,t) :: number (S i) ts

edit : Split -> Uses -> FnGraph
edit p g = runST (\s => do
  let f = g.body
      prod = f.retTy == TSum p.original
      within = SS.contains f.fnId p.receivers
      exits = SS.fromList (concatMap (\n => if n.op == OpReturn then n.src else []) f.nodes)
      actual = SS.fromList (concatMap (\n => if ordinary p.original n && unboxed p g n then [n.nodeId] else []) f.nodes)
      formal = if within then map argId (fromMaybe [] f.rootArgs) else []
      usesNew = \u => SS.contains u actual || elem u formal
  next <- newSTRef {s} (definitionCapacity f)
  extras <- newSTRef {s} (the (SM.SortedMap UOpId (List UOpId)) SM.empty)
  let emit : UOpNode -> ST s (List UOpNode)
      emit n = case (n.instr,n.src) of
        (InstCall k at,_) => if n.ty /= TSum p.original then pure [n] else do
          let inner = allocatedNode n.nodeId (TSum p.internal) n.home n.src (InstCall k at)
          if usesNew n.nodeId then pure [inner] else do
            rows <- bridge p next inner
            modifySTRef extras (SM.insert n.nodeId (map nodeId rows))
            pure rows
        (InstCon _ _ _,_) => if prod && SS.contains n.nodeId exits
           then pure [allocatedNode n.nodeId (TSum p.internal) n.home n.src (InstCon p.internal 0 FreshCell)] else pure [n]
        (InstField _ _ i,[v]) => if usesNew v
           then pure [allocatedNode n.nodeId n.ty n.home [v] (InstField p.internal 0 i)] else pure [n]
        _ => pure [n]
  ns <- mapListST emit f.nodes
  spans <- readSTRef extras
  let fix : RegionNode -> ST s RegionNode
      fix r = expandStmtsST (\v => pure (fromMaybe [v] (SM.lookup v spans)))
                            (if r.rgnId == f.root then {args $= map (privateArg p f)} r else r)
  rs <- mapListST fix f.regions
  pure ({nodes := concat ns, regions := rs, retTy := if prod then TSum p.internal else f.retTy} f))

-- Read the two admitted schedules in lockstep. Only a direct producer
-- call may expand. Everything else keeps its identity, even the optional
-- source location on calls, which plain instruction equality ignores.
samePlace : Instruction -> Instruction -> Bool
samePlace (InstCall _ x) (InstCall _ y) = x == y
samePlace (InstTailCall _ x) (InstTailCall _ y) = x == y
samePlace _ _ = True

copied : Nat -> Nat -> UOpNode -> UOpNode -> Bool
copied old inner a b =
  a.nodeId == b.nodeId && a.home == b.home && a.src == b.src &&
  if ordinary old a
    then b.ty == TSum inner && a.instr == b.instr && samePlace a.instr b.instr
    else (a == b && samePlace a.instr b.instr) || case a.instr of
      InstField i 0 j => i == old && a.ty == b.ty && b.instr == InstField inner 0 j
      InstCon i 0 FreshCell => i == old && b.instr == InstCon inner 0 FreshCell
      _ => False

projections : Nat -> UOpNode -> Nat -> List Ty -> List UOpNode -> Bool
projections _ _ _ [] [] = True
projections inner call i (t :: ts) (n :: ns) =
  n.instr == InstField inner 0 i && n.home == call.home &&
  n.src == [call.nodeId] && n.ty == t && projections inner call (S i) ts ns
projections _ _ _ _ _ = False

-- Derive the statement expansions from the proposal. The original
-- producer and its original users always agree on the last id.
correspond : Nat -> Nat -> List Ty -> List UOpNode -> List UOpNode ->
             Maybe (List (UOpId, List UOpId))
correspond _ _ _ [] [] = Just []
correspond old inner types (a :: xs) (b :: ys) =
  if a.nodeId == b.nodeId then do
    guard (copied old inner a b)
    correspond old inner types xs ys
  else do
    guard (ordinary old a && a.instr == b.instr && samePlace a.instr b.instr &&
           b.ty == TSum inner && a.home == b.home && a.src == b.src)
    let (fields,later) = splitAt (length types) ys
    guard (projections inner b 0 types fields)
    box :: rest <- pure later | _ => Nothing
    guard (box == allocatedNode a.nodeId (TSum old) a.home (map nodeId fields) (InstCon old 0 FreshCell))
    more <- correspond old inner types xs rest
    pure ((a.nodeId, b.nodeId :: map nodeId fields ++ [a.nodeId]) :: more)
correspond _ _ _ _ _ = Nothing

-- Region declarations belong between statements, never inside a bridge.
row : Nat -> Nat -> List Ty -> List FnId -> FnGraph -> FnGraph -> Maybe Nat
row old inner types roots src dst = do
  guard (src.fnId == dst.fnId && src.fnName == dst.fnName && src.root == dst.root)
  let local = not (elem src.fnId roots || isGpuKernelFn src)
  if src.retTy == TSum old then guard (local && dst.retTy == TSum inner)
                           else guard (src.retTy == dst.retTy)
  spans <- correspond old inner types src.nodes dst.nodes
  let index = SM.fromList spans
      fix : BlockArg -> BlockArg
      fix a = if a.argTy == TSum old && a.argMode == Unique
                 then {argTy := TSum inner} a else a
      same : RegionNode -> RegionNode -> Bool
      same a b =
        let wide = runST (\s => expandStmtsST (\v => pure (fromMaybe [v] (SM.lookup v index))) a)
        in wide == b || (local && a.rgnId == src.root && length a.args == 1 &&
                         {args $= map fix} wide == b)
  guard (length src.regions == length dst.regions && all id (zipWith same src.regions dst.regions))
  pure (length spans)

export
bridges : Nat -> Nat -> UIRModule -> UIRModule -> Maybe Nat
bridges old inner before after = do
  [fields] <- lookup old before.sums | _ => Nothing
  guard (isNothing (lookup inner before.sums) && all isPrimScalarTy fields &&
         before.sums ++ [(inner,[fields])] == after.sums && before.roots == after.roots &&
         before.nextFn.size == after.nextFn.size && before.closures == after.closures &&
         length before.fns == length after.fns)
  let check = row old inner fields (forget before.roots)
  map sum (sequence (zipWith check before.fns after.fns))

export
trial : HwTarget -> Nat -> VerifiedModule PhPostArrays UOp.ExtSym.noImports -> Maybe UIRModule
trial hw sid source = do
  let m = source.mod
      gs = map indexBody m.fns
  p <- planFamily hw sid m gs
  let result = {sums $= (++ [(p.internal,[p.fields])]), fns := map (edit p) gs} m
  Right _ <- pure (checkLinked PhPostArrays UOp.ExtSym.noImports result) | _ => Nothing
  Just (S _) <- pure (bridges sid p.internal m result) | _ => Nothing
  let table = computeLayouts result hw
  Just (HeapCell h c) <- pure (map (.repr) (findSum sid table)) | _ => Nothing
  guard (map (.repr) (findSum sid (computeLayouts m hw)) == Just (HeapCell h c))
  Just (InlineUnion _ _ _) <- pure (map (.repr) (findSum p.internal table)) | _ => Nothing
  pure result
