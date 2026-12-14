-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Close remaining delays over ordinary payload sums. A force invokes
||| a named dispatcher so its entire evaluation, including installation
||| of the result, participates in ordinary ownership and frame planning.
module UOp.Pass.Suspension

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncCollect
import UOp.Pass.DefuncLift
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- The reference has stable identity. Its one payload is either the
-- black hole, the cached answer, or one of the closed environments.
record Family (0 s : Type) where
  constructor Group
  sid : Nat
  answer : Ty
  entry : Nat
  sites : STVec s Nat

record Registry (0 s : Type) where
  constructor RegistryOf
  base : Nat
  first : Nat
  groups : STRef s (List (Ty, Family s))
  allSites : STVec s LambdaSite
  sources : STTable s (OrigST s)
  staticCells : Bool

forceName : Nat -> String
forceName sid = "__idris_force_" ++ show sid

intern : Registry s -> Ty -> ST s (Family s)
intern reg ty = do
  rows <- readSTRef reg.groups
  Nothing <- pure (lookup ty rows) | Just f => pure f
  let i = length rows
  fs <- newSTVec 4
  let f = Group (reg.base + i) ty (reg.first + i + i) fs
  writeSTRef reg.groups ((ty,f) :: rows)
  pure f

mutual
  closeTy : Registry s -> Ty -> ST s Ty
  closeTy reg (TMemo a) = do
    ty <- closeTy reg a
    group <- intern reg ty
    pure (TIORef (TSum group.sid))
  closeTy reg (TProd ts) = map TProd (closeList reg ts)
  closeTy reg (TArray r a) = map (TArray r) (closeTy reg a)
  closeTy reg (TLArray r a) = map (TLArray r) (closeTy reg a)
  closeTy reg (TIOArray a) = map TIOArray (closeTy reg a)
  closeTy reg (TIORef a) = map TIORef (closeTy reg a)
  closeTy reg (THolePtr a) = map THolePtr (closeTy reg a)
  closeTy reg (TVec n a) = map (TVec n) (closeTy reg a)
  closeTy _ t = pure t

  closeList : Registry s -> List Ty -> ST s (List Ty)
  closeList _ [] = pure []
  closeList reg (t :: ts) = do
    t' <- closeTy reg t
    rest <- closeList reg ts
    pure (t' :: rest)

mutual
  suspended : Ty -> Bool
  suspended (TMemo _) = True
  suspended (TProd ts) = someTy ts
  suspended (TArray _ a) = suspended a
  suspended (TLArray _ a) = suspended a
  suspended (TIOArray a) = suspended a
  suspended (TIORef a) = suspended a
  suspended (THolePtr a) = suspended a
  suspended (TVec _ a) = suspended a
  suspended _ = False

  someTy : List Ty -> Bool
  someTy [] = False
  someTy (t :: ts) = suspended t || someTy ts

tagTy : Ty
tagTy = TInt W32 Unsigned

record Rewrite (0 s : Type) where
  constructor Editing
  source : Nat
  regions : STTable s RegionNode
  limit : Nat
  fresh : STRef s Nat
  before : STTable s (List UOpId)
  extra : STVec s UOpNode

-- Read and guard at the original force so black holes retain the exact
-- failure location. The loaded payload stays owned across the busy store.
replace : Registry s -> Rewrite s -> UOpNode -> ST s (Maybe UOpNode)
replace reg edit n = do
  let u = n.nodeId
      h = n.home
  case (n.instr, n.ty, n.src) of
    (InstMemoDelay caf r, TMemo a, caps) => do
      Just body <- lookupST edit.regions r | Nothing => pure Nothing
      ty <- closeTy reg a
      family <- intern reg ty
      let sid = family.sid
      i <- lenSTVec reg.allSites
      cid <- map (2 +) (pushSTVec family.sites i)
      depth <- regionDepthST edit.limit edit.regions r
      let name = "__idris_suspend_" ++ show i
      _ <- pushSTVec reg.allSites (MkLambdaSite edit.source sid depth cid i u r name (map argSpec body.args))
      v <- readSTRef edit.fresh
      writeSTRef edit.fresh (S v)
      ifST (isNil caps) (do
        _ <- pushSTVec edit.extra (mkPureNode v 0 (TSum sid) h [] (InstConst (CAtom sid cid))).node
        pure ()) (do
        _ <- pushSTVec edit.extra (mkStmtNode v 0 (TSum sid) h caps (InstCon sid cid 0)).node
        insertST edit.before u [v])
      let k = if caf && reg.staticCells then AllocCaf else AllocIORef
      pure (Just (mkStmtNode u 0 (TIORef (TSum sid)) h [v] (InstAlloc k)).node)
    (InstMemoForce loc, a, [ref]) => do
      ty <- closeTy reg a
      family <- intern reg ty
      v <- readSTRef edit.fresh
      let t = S v
          g = S t
      writeSTRef edit.fresh (S g)
      _ <- pushSTVec edit.extra (mkStmtNode v 0 (TSum family.sid) h [ref] InstLoad).node
      _ <- pushSTVec edit.extra (mkStmtNode t 0 tagTy h [v] InstTag).node
      _ <- pushSTVec edit.extra (mkStmtNode g 0 tagTy h [t] (InstGuard GuardNonZero CrashSuspensionForcedItself loc)).node
      insertST edit.before u [v,t,g]
      pure (Just (mkStmtNode u 0 ty h [ref,v,g] (InstCall family.entry (forceName family.sid))).node)
    _ => do
      ty <- closeTy reg n.ty
      pure (Just ({ty := ty} n))

prepare : Registry s -> (Nat, FnGraph) -> ST s (Maybe FnGraph)
prepare reg (i, f) =
  if not (foldDefinitions (\yes,_,t => yes || suspended t) (suspended f.retTy) f)
    then pure (Just f)
    else do
      ret <- closeTy reg f.retTy
      rows <- mapListST (\r => do
        args <- mapListST (\a => do ty <- closeTy reg a.argTy; pure ({argTy := ty} a)) r.args
        pure ({args := args} r)) f.regions
      let cap = definitionCapacity f
      rm <- loadRgnTblST rows
      next <- newSTRef cap
      edits <- newSTTable cap
      extras <- newSTVec 8
      let edit = Editing i rm (S (length rows)) next edits extras
      Just ns <- mapStrictST (replace reg edit) f.nodes | Nothing => pure Nothing
      added <- toListSTVec edit.extra
      rs <- mapListST (expandStmtsST (\u => do
        Just xs <- lookupST edit.before u | _ => pure [u]
        pure (xs ++ [u]))) rows
      let fg = MkFnGraph f.fnName ret f.root (ns ++ added) rs
      whenST (any (\n => n.op == OpMemoDelay) f.nodes) $ do
        source <- mkOrigST fg
        insertST reg.sources i source
      pure (Just fg)

-- The entry takes the payload that was read. Cache hits do no writes.
-- On a miss, install Running before the evaluator can observe this cell
-- again. The two stores and the non-tail evaluation are ordinary IR.
entryPoint : Family s -> ResolvedFamily -> FnGraph
entryPoint f dispatch =
  let state = TSum f.sid
      answer = f.answer
      args = [MkBlockArg 0 (TIORef state) Borrow, MkBlockArg 1 state Owned, MkBlockArg 2 tagTy Owned]
      nodes = [ (mkTermNode 3 0 TUnit 0 [2] (InstSwitch [(1,1)] 2)).node
              , (mkStmtNode 4 0 answer 1 [1] (InstField f.sid 1 0)).node
              , (mkTermNode 5 0 TUnit 1 [4] InstReturn).node
              , (mkPureNode 6 0 state 2 [] (InstConst (CAtom f.sid 0))).node
              , (mkStmtNode 7 0 TUnit 2 [0,6] InstStore).node
              , (mkStmtNode 8 0 answer 2 [1] (InstCall dispatch.dispatchFnIdx dispatch.dispatchName)).node
              , (mkStmtNode 9 0 state 2 [8] (InstCon f.sid 1 0)).node
              , (mkStmtNode 10 0 TUnit 2 [0,9] InstStore).node
              , (mkTermNode 11 0 TUnit 2 [8] InstReturn).node ]
      blocks = [ MkRegionNode 0 Nothing RgnFnBody args [] [] 3
               , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [4] 5
               , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [7,8,9,10] 11 ]
  in MkFnGraph (forceName f.sid) answer 0 nodes blocks

-- Evaluation is a zero-argument closure call over the same environment
-- representation, relocation and dispatcher as an ordinary application.
finish : Registry s -> List FnGraph -> List (Nat, List (List Ty)) -> String -> ST s (Either String UIRModule)
finish reg originals sums main = do
  families <- map (map snd . reverse) (readSTRef reg.groups)
  sites <- toListSTVec reg.allSites
  let start = reg.first + 2 * length families
  table <- newSTTable (length sites)
  forEachST (indexFrom 0 sites) (\(i,site) => insertST table i ({liftedFnIdx := start + i} site))
  lifted <- newSTTable (length sites)
  rmap <- newSTTable 32
  nmap <- newSTTable 64
  todo <- newSTVec 32
  regs <- newSTVec 32
  nodes <- newSTVec 64
  Just _ <- mapStrictST (\i => do
    Just site <- lookupST table i | _ => pure Nothing
    Just src <- lookupST reg.sources site.fnIdx | _ => pure Nothing
    Just fam <- pure (find (\g => g.sid == site.closId) families) | _ => pure Nothing
    Right fn <- extractBodyST src site fam.answer rmap nmap todo regs nodes | _ => pure Nothing
    insertST lifted i fn
    pure (Just ())) (sortLiftOrder sites)
    | Nothing => pure (Left "incomplete suspension body relocation")
  Just impl <- mapStrictST (\(i,_) => lookupST lifted i) (indexFrom 0 sites)
    | Nothing => pure (Left "missing suspension body")
  Just fs <- mapStrictST (\(i,fg) => do
    Just src <- lookupST reg.sources i | Nothing => pure (Just fg)
    Right out <- finalizeOrigST src | _ => pure Nothing
    pure (Just out)) (indexFrom 0 originals)
    | Nothing => pure (Left "a suspension still references a detached body")
  Just groups <- mapStrictST (\f => do
    ids <- toListSTVec f.sites
    Just shapes <- mapStrictST (\i => do
      Just site <- lookupST table i | _ => pure Nothing
      pure (Just (map fst site.capParams))) ids | _ => pure Nothing
    let sig = MkResolvedClosSig [] f.answer False
        call = MkResolvedFamily f.sid f.sid (S f.entry) ("__idris_resume_" ++ show f.sid) sig ids
    body <- buildDispatcherST call table
    pure (Just ((f.sid, [] :: [f.answer] :: shapes), [entryPoint f call, body]))) families
    | Nothing => pure (Left "incomplete suspension family")
  pure (Right (MkUIRModule main (sums ++ map fst groups) (fs ++ concatMap snd groups ++ impl)))

export
closeSuspensions : Bool -> UIRModule -> Either String UIRModule
closeSuspensions statics m = runST (\s => do
  let top = foldl (\k, (i,_) => max k (S i)) 0 m.sums
  groups <- newSTRef {s} []
  sites <- newSTVec 16
  sources <- newSTTable (length m.fns)
  let reg = RegistryOf top (length m.fns) groups sites sources statics
  sums <- mapListST (\(i,cs) => do rows <- mapListST (closeList reg) cs; pure (i,rows)) m.sums
  Just fns <- mapStrictST (prepare reg) (indexFrom 0 m.fns)
    | Nothing => pure (Left "missing suspension body")
  finish reg fns sums m.entryName)
