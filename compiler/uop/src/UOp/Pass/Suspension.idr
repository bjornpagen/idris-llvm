-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Close remaining delays over ordinary payload sums. A force invokes
||| a named dispatcher so its entire evaluation, including installation
||| of the result, participates in ordinary ownership and frame planning.
module UOp.Pass.Suspension

import Data.List
import Data.Maybe
import Data.Vect
import Linear.ST
import UOp.DisplayName
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncCollect
import UOp.Pass.DefuncLift
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- The reference has stable identity. Its one payload is either the
-- black hole, the cached answer, or one of the closed environments.
record Family (0 s : Type) where
  constructor Group
  sid : Nat
  answer : Ty
  force, resume : FnId
  sites : STVec s LambdaSite

record Registry (0 s : Type) where
  constructor RegistryOf
  base : Nat
  groups : STRef s (List (Ty, Family s))
  supply : STRef s (Bound Functions)
  staticCells : Bool

forceName : Nat -> String
forceName sid = "__idris_force_" ++ show sid

intern : Registry s -> Ty -> ST s (Family s)
intern reg ty = do
  rows <- readSTRef reg.groups
  Nothing <- pure (lookup ty rows) | Just f => pure f
  let i = length rows
  fs <- newSTVec 4
  force <- allotST reg.supply
  resume <- allotST reg.supply
  let f = Group (reg.base + i) ty force resume fs
  writeSTRef reg.groups ((ty,f) :: rows)
  pure f

closing : Registry s -> Closing s Suspensions
closing reg = Suspend (\ty => map (.sid) (intern reg ty))

tagTy : Ty
tagTy = TInt W32 Unsigned

record Rewrite (0 s : Type) where
  constructor Editing
  number : Nat
  source : FnId
  root : RegionId
  regions : STMap RegionId s RegionNode
  limit : Nat
  fresh : STRef s (Bound Definitions)
  before : STMap UOpId s (List UOpId)
  extra : STVec s UOpNode

-- Read and guard at the original force so black holes retain the exact
-- failure location. The loaded payload stays owned across the busy store.
replace : Registry s -> Rewrite s -> UOpNode -> ST s (Either VerifyError UOpNode)
replace reg edit n = do
  let u = n.nodeId
      h = n.home
  case (n.instr, n.ty, n.src) of
    (InstMemoDelay caf r, TMemo a, caps) => do
      Just body <- lookupST edit.regions r | Nothing => pure (Left (ErrMissingRegion r))
      Right ty <- closeType (closing reg) a | Left err => pure (Left err)
      family <- intern reg ty
      let sid = family.sid
      cid <- map (2 +) (lenSTVec family.sites)
      Right depth <- regionDepthST edit.limit edit.regions edit.root r | Left err => pure (Left err)
      let name = suspensionPrefix ++ show edit.number ++ "_" ++ show u
      fn <- allotST reg.supply
      _ <- pushSTVec family.sites (MkLambdaSite edit.source sid depth cid u r fn name (map argSpec body.args))
      v <- allotST edit.fresh
      ifST (isNil caps) (do
        _ <- pushSTVec edit.extra (mkPureNode v (TSum sid) h [] (InstConst (CAtom sid cid))).node
        pure ()) (do
        _ <- pushSTVec edit.extra (mkStmtNode v (TSum sid) h caps (InstCon sid cid FreshCell)).node
        insertST edit.before u [v])
      let cell : (k : AllocKind) -> {auto 0 one : allocArity k = 1} -> UOpNode
          cell k {one} = (mkStmtNode u (TIORef (TSum sid)) h [v] (InstAlloc k) {arity = one}).node
      pure (Right (if caf && reg.staticCells then cell AllocCaf else cell AllocIORef))
    (InstMemoForce loc, a, [ref]) => do
      Right ty <- closeType (closing reg) a | Left err => pure (Left err)
      family <- intern reg ty
      v <- allotST edit.fresh
      t <- allotST edit.fresh
      g <- allotST edit.fresh
      _ <- pushSTVec edit.extra (mkStmtNode v (TSum family.sid) h [ref] InstLoad).node
      _ <- pushSTVec edit.extra (mkStmtNode t tagTy h [v] InstTag).node
      _ <- pushSTVec edit.extra (mkStmtNode g tagTy h [t] (InstGuard GuardNonZero CrashSuspensionForcedItself loc)).node
      insertST edit.before u [v,t,g]
      pure (Right (mkStmtNode u ty h [ref,v] (InstCall family.force)).node)
    _ => map (map (\ty => withNodeTyAndSrc ty n (sameSrc n.src))) (closeType (closing reg) n.ty)

prepare : Registry s -> (Nat, FnGraph) -> ST s (Either VerifyError FnGraph)
prepare reg (i, f) =
  if allClosed Suspensions f then pure (Right f)
    else map (mapFst (ErrInFunction f.fnName)) $ do
      let env = closing reg
      Right ret <- closeType env f.retTy | Left err => pure (Left err)
      Right rows <- closeRegions env f.regions | Left err => pure (Left err)
      let cap = definitionCapacity f
      rm <- loadRgnTblST rows
      next <- newSTRef cap
      edits <- newSTTable cap
      extras <- newSTVec 8
      let edit = Editing i f.fnId f.root rm (length rows) next edits extras
      Right ns <- mapCheckedST (replace reg edit) f.nodes | Left err => pure (Left err)
      added <- toListSTVec edit.extra
      rs <- mapListST (expandStmtsST (\u => do
        Just xs <- lookupST edit.before u | _ => pure [u]
        pure (xs ++ [u]))) rows
      pure (Right (MkFnGraph f.fnId f.fnName ret f.root (ns ++ added) rs))

-- The entry takes the payload that was read. Cache hits do no writes.
-- On a miss, install Running before the evaluator can observe this cell
-- again. The two stores and the non-tail evaluation are ordinary IR.
entryPoint : Family s -> FnGraph
entryPoint f =
  let state = TSum f.sid
      answer = f.answer
      [cell, held, tag, branch, cached, hit, running, enter, value, filled, leave, miss] = fst (allotAll 12 emptyBound)
      [entry, cachedArm, runArm] = fst (allotAll 3 emptyBound)
      args = [MkBlockArg cell (TIORef state) Borrow, MkBlockArg held state Owned]
      nodes = [ (mkStmtNode tag tagTy entry [held] InstTag).node
              , (mkTermNode branch entry [tag] (InstSwitch [(1,cachedArm)] runArm)).node
              , (mkStmtNode cached answer cachedArm [held] (InstField f.sid 1 0)).node
              , (mkTermNode hit cachedArm [cached] InstReturn).node
              , (mkPureNode running (TSum f.sid) runArm [] (InstConst (CAtom f.sid 0))).node
              , (mkStmtNode enter TUnit runArm [cell,running] InstStore).node
              , (mkStmtNode value answer runArm [held] (InstCall f.resume)).node
              , (mkStmtNode filled (TSum f.sid) runArm [value] (InstCon f.sid 1 FreshCell)).node
              , (mkStmtNode leave TUnit runArm [cell,filled] InstStore).node
              , (mkTermNode miss runArm [value] InstReturn).node ]
      blocks = [ MkRegionNode entry Nothing RgnFnBody args [] [tag] branch
               , MkRegionNode cachedArm (Just entry) RgnSwitchArm [] [] [cached] hit
               , MkRegionNode runArm (Just entry) RgnSwitchArm [] [] [enter,value,filled,leave] miss ]
  in MkFnGraph f.force (forceName f.sid) answer entry nodes blocks

-- Evaluation is a zero-argument closure call over the same environment
-- representation, relocation and dispatcher as an ordinary application.
finish : Registry s -> UIRModule -> ST s (Either VerifyError UIRModule)
finish reg m = do
  families <- map (map snd . reverse) (readSTRef reg.groups)
  entries <- mapListST (\f => do
    arms <- toListSTVec f.sites
    let sig = MkClosSig [] f.answer
    pure (f, MkResolvedFamily f.sid f.sid f.resume ("__idris_resume_" ++ show f.sid) sig arms)) families
  rmap <- newSTTable emptyBound
  nmap <- newSTTable emptyBound
  todo <- newSTVec 32
  regs <- newSTVec 32
  nodes <- newSTVec 64
  let sites = concatMap (\(f, fam) => map (\site => (site, f.answer)) fam.sites) entries
  sources <- liftSourcesST fst sites m
  Right impl <- mapCheckedST (\(site, answer) => do
    Just src <- lookupST sources site.source | _ => pure (Left (ErrMissingNode site.lamNodeId))
    map (mapFst (ErrInFunction site.liftedName)) (extractBodyST src site answer rmap nmap todo regs nodes))
    (sortBy (\a, b => compareSites (fst a) (fst b)) sites) | Left err => pure (Left err)
  Right fs <- finalizeSourcesST sources m.fns | Left err => pure (Left err)
  groups <- mapListST (\(f, call) => do
    let shapes = map (map fst . capParams) call.sites
    body <- buildDispatcherST call
    pure ((f.sid, [] :: [f.answer] :: shapes), the (List FnGraph) [entryPoint f, body])) entries
  pure (Right (MkUIRModule m.entry !(readSTRef reg.supply) (m.sums ++ map fst groups) [] (fs ++ concatMap snd groups ++ impl)))

export
closeSuspensions : Bool -> UIRModule -> Either VerifyError UIRModule
closeSuspensions statics m = runST (\s => do
  let top = foldl (\k, (i,_) => max k (S i)) 0 m.sums
  groups <- newSTRef {s} []
  supply <- newSTRef m.nextFn
  let reg = RegistryOf top groups supply statics
  Right sums <- mapCheckedST (closeSum (closing reg)) m.sums | Left err => pure (Left err)
  Right fns <- mapCheckedST (prepare reg) (indexFrom 0 m.fns) | Left err => pure (Left err)
  finish reg ({ sums := sums, fns := fns } m))
