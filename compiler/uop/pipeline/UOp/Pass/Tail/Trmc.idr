-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Only the last self-call in evaluation order can pass its destination
||| through a constructor. Earlier calls remain intact and need a peeled
||| entry and tail worker. Only a local loop may promote borrowed arguments.
module UOp.Pass.Tail.Trmc

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Pass.Destination
import UOp.Pass.Graph
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.STTables
import UOp.Pass.Tail.Loop

%hide Prelude.(>>)
%default total

public export
record TrmcArm where
  constructor MkTrmcArm
  call      : UOpNode
  topId     : UOpId
  cell      : UOpNode
  field     : Nat
  postDrops : List (UOpId, UOpId)

public export
data TrmcShape = TrmcSingleLoop (List Nat) | TrmcSplitWorker

destination : LayoutTable -> FnId -> Ty -> Nat -> UOpId -> List (UOpId, UOpId) -> UOpNode -> UOpNode -> Maybe TrmcArm
destination layouts self ty arity top pDrops call con = do
  InstCall callee _ <- Just call.instr | _ => Nothing
  _ <- guard (callee == self && call.ty == ty && length call.src == arity)
  case (con.instr, con.src) of
    (InstCon sid cid FreshCell, fields) => do
      _ <- guard (con.ty == TSum sid)
      i <- findStmtIdx call.nodeId fields
      mask <- destinationMask layouts sid cid i call.ty
      let cell = (mkStmtNode con.nodeId (TSum sid) con.home (removeAt i fields) (InstCon sid cid (formation mask))).node
      pure (MkTrmcArm call top cell i pDrops)
    (InstReuse sid cid plan, tok :: fields) => do
      _ <- guard (con.ty == TSum sid && needsToken plan && reuseHoleMask plan == 0)
      i <- findStmtIdx call.nodeId fields
      mask <- destinationMask layouts sid cid i call.ty
      let keep = reuseMask plan
      _ <- guard (prim__and_Bits64 keep mask == 0)
      let cell = (mkStmtNode con.nodeId (TSum sid) con.home (tok :: removeAt i fields)
                    (InstReuse sid cid (OpenReuse (keepsTag plan) keep mask))).node
      pure (MkTrmcArm call top cell i pDrops)
    _ => Nothing

-- Each constructor wraps the preceding result once. A retain for an
-- immutable projected field stays immediately before its construction.
-- A post-call `DropFull` of a temporary passed to a borrowed parameter is
-- also recorded so single-loop TRMC can promote that loop parameter to `Owned`.
findArm : LayoutTable -> STFnArena s -> STIdTable UOpId s Nat -> Nat ->
          RegionNode -> ST s (Maybe TrmcArm)
findArm layouts arena uses arity rn = do
  Just term <- lookupNodeST arena rn.term | Nothing => pure Nothing
  (InstReturn, [top]) <- pure (term.instr, term.src) | _ => pure Nothing
  walk top Nothing False [] (reverse rn.stmts)
  where
    walk : UOpId -> Maybe UOpNode -> Bool -> List (UOpId, UOpId) -> List UOpId -> ST s (Maybe TrmcArm)
    walk _ _ _ _ [] = pure Nothing
    walk top outer sawDup pDrops (u :: us) = do
      Just n <- lookupNodeST arena u | Nothing => pure Nothing
      Just count <- readIdTable uses u | Nothing => pure Nothing
      True <- pure (n.home == rn.rgnId) | False => pure Nothing
      case (outer, n.instr, n.src, count) of
        (Just parent, InstDup, [v], 0) => do
          True <- pure (parent.op == OpCon && elem v parent.src) | False => pure Nothing
          Just candidate <- lookupNodeST arena v | Nothing => pure Nothing
          let (ty, [p], InstField _ _ _) = viewNode candidate | _ => pure Nothing
          Just owner <- lookupST arena.argMap p | Nothing => pure Nothing
          if owner.argMode == Borrow && immutableLeaf ty
            then walk top outer True pDrops us
            else pure Nothing
        (Just parent, InstDrop DropFull, [v], 0) =>
          if v /= top && not (elem v parent.src)
            then walk top outer sawDup ((n.nodeId, v) :: pDrops) us
            else pure Nothing
        (_, _, _, 1) => case outer of
          Nothing => if u == top && n.ty == arena.retTy
                       then walk top (Just n) False pDrops us else pure Nothing
          Just parent => case n.instr of
            InstCall _ _ => pure (destination layouts arena.fnId arena.retTy arity top pDrops n parent)
            _ => if sawDup then pure Nothing else case enclosingField layouts parent n of
              Just _ => walk top (Just n) False pDrops us
              Nothing => pure Nothing
        _ => pure Nothing

public export
record TrmcPlan (0 s : Type) (0 f : FnGraph) where
  constructor MkTrmcPlan
  body             : RegionNode
  arena            : STFnArena s
  removed          : STSet UOpId s
  fnRetBS          : STSet RegionId s
  arms             : List TrmcArm
  armRgnBS         : STSet RegionId s
  shape            : TrmcShape

insertUniq : Nat -> List Nat -> List Nat
insertUniq x [] = [x]
insertUniq x (y :: ys) = if x == y then y :: ys else if x < y then x :: y :: ys else y :: insertUniq x ys

-- True iff `u` transitively derives from any node ID in `targets` via
-- field projections, aliases, or selects (fails closed on cycle/unseen).
dependsOnAnyST : STFnArena s -> STSet UOpId s -> UOpId -> ST s Bool
dependsOnAnyST arena targets start = do
  nCap <- readSTRef arena.nextNode
  hit <- newSTRef False
  res <- visitOnceCheckedST nCap [start] (\u => do
    isTgt <- testBitST targets u
    ifST isTgt (writeSTRef hit True >> pure []) $ do
      Just nd <- lookupNodeST arena u | Nothing => pure []
      pure $ case loanParents nd of
        ps@(_ :: _) => ps
        [] => case nd.instr of
          InstDup => nd.src
          _       => [])
  case res of
    Left _  => pure True
    Right _ => readSTRef hit

-- Reject promoting a Borrow slot if an unpromoted Borrow operand in the same
-- self-call derives from it (otherwise dropping the owner leaves the view dangling).
validatePostDropsST : LayoutTable -> STFnArena s -> STIdTable UOpId s Nat -> RegionNode -> List TrmcArm -> ST s (Maybe (List Nat))
validatePostDropsST layouts arena uses body arms = do
  Just slots <- go [] arms | Nothing => pure Nothing
  nCap <- readSTRef arena.nextNode
  ok <- allListST (viewsSafe nCap slots) arms
  pure (if ok then Just slots else Nothing)
  where
    promote : List UOpId -> List Nat -> List (UOpId, UOpId) -> ST s (Maybe (List Nat))
    promote _ acc [] = pure (Just acc)
    promote args acc ((_, v) :: rest) = do
      -- The drop accounts for one use. A matching call operand must be the only other one.
      Just 2 <- readIdTable uses v | _ => pure Nothing
      let Just slot = findStmtIdx v args | Nothing => pure Nothing
      let Just arg = listNth slot body.args | Nothing => pure Nothing
      let True = arg.argMode == Borrow && isTrackedLayoutTy arg.argTy layouts | False => pure Nothing
      promote args (insertUniq slot acc) rest

    go : List Nat -> List TrmcArm -> ST s (Maybe (List Nat))
    go acc [] = pure (Just acc)
    go acc (a :: rest) = do
      let True = a.topId == a.cell.nodeId | False => pure Nothing
      Just slots <- promote a.call.src acc a.postDrops | Nothing => pure Nothing
      go slots rest

    viewsSafe : Bound Definitions -> List Nat -> TrmcArm -> ST s Bool
    viewsSafe nCap slots a = do
      promoted <- newSTBitSet nCap
      forEachST slots (\slot => whenJustST (listNth slot body.args) (\arg => setBitST promoted arg.argId))
      forEachST a.postDrops (\(_, v) => setBitST promoted v)
      checkArgs promoted 0 a.call.src
      where
        checkArgs : STSet UOpId s -> Nat -> List UOpId -> ST s Bool
        checkArgs _ _ [] = pure True
        checkArgs promoted idx (u :: us) = do
          let isProm = elem idx slots
              isBorrow = maybe False (\arg => arg.argMode == Borrow) (listNth idx body.args)
          if isProm || not isBorrow
            then checkArgs promoted (S idx) us
            else do
              dangling <- dependsOnAnyST arena promoted u
              if dangling then pure False else checkArgs promoted (S idx) us

-- Explain the first failed constructor suffix in the same return regions.
declineReason : STFnArena s -> STSet RegionId s -> List RegionNode -> ST s OptDeclineReason
declineReason arena exits [] = pure DeclTrmcNoConsWrap
declineReason arena exits (r :: rs) = do
  True <- testBitST exits r.rgnId | False => declineReason arena exits rs
  Just term <- lookupNodeST arena r.term | Nothing => declineReason arena exits rs
  let (InstReturn, [top]) = (term.instr, term.src) | _ => declineReason arena exits rs
  Just con <- lookupNodeST arena top | Nothing => declineReason arena exits rs
  True <- pure (con.op == OpCon || con.op == OpReuse) | False => declineReason arena exits rs
  let (u :: prev :: _) = reverse r.stmts | _ => pure DeclTrmcNoConsWrap
  True <- pure (u == top) | False => pure DeclTrmcNoConsWrap
  Just n <- lookupNodeST arena prev | Nothing => declineReason arena exits rs
  pure (if n.instr == InstCall arena.fnId Nothing then DeclTrmcNonHoleField else DeclTrmcInterveningStmt n.op)

export
planTrmcST : OptNoteLog s -> LayoutTable -> (f : FnGraph) -> ST s (Maybe (TrmcPlan s f))
planTrmcST notes layouts f = do
  let decline : ST s OptDeclineReason -> ST s (Maybe (TrmcPlan s f))
      decline reason = do
        whenST (optNotesMatches notes.cfg f.fnName && anyList (\n => n.instr == InstCall f.fnId Nothing) f.nodes) $
          do emitOptNoteST notes PassTrmc f.fnName SubjFn (OptDeclined !reason)
        pure Nothing
  let TSum _ = f.retTy | _ => decline (pure DeclTrmcNonSumReturn)
  let False = hasLoopBlockingOps f || isGpuKernelFn f | True => decline (pure DeclTrmcBlockingOps)
  arena <- loadFnArenaST f
  Just body <- lookupRegionST arena f.root | Nothing => pure Nothing
  let arity = length body.args
  nCap <- readSTRef arena.nextNode
  rCap <- readSTRef arena.nextRgn
  uses <- countNodeUsesTableST nCap f.nodes
  exits <- computeFnRetRgnsST arena.rgnMap f.regions rCap
  regions <- newSTBitSet rCap
  calls <- newSTBitSet nCap
  let collect : List TrmcArm -> RegionNode -> ST s (List TrmcArm)
      collect acc r = do
        True <- testBitST exits r.rgnId | False => pure acc
        Just a <- findArm layouts arena uses arity r | Nothing => pure acc
        setBitST regions r.rgnId
        setBitST calls a.call.nodeId
        pure (a :: acc)
      other : UOpNode -> ST s Bool
      other n = do
        True <- pure (n.instr == InstCall f.fnId Nothing) | False => pure False
        True <- testBitST exits n.home | False => pure False
        map not (testBitST calls n.nodeId)
      reject = decline (declineReason arena exits f.regions)
  arms <- map reverse (foldListST collect [] f.regions)
  False <- pure (null arms) | True => reject
  split <- anyListST other f.nodes
  let accept : TrmcShape -> ST s (Maybe (TrmcPlan s f))
      accept shape = pure (Just (MkTrmcPlan body arena calls exits arms regions shape))
  if allList (null . (.postDrops)) arms
    then accept (if split then TrmcSplitWorker else TrmcSingleLoop [])
    else do
      False <- pure (split || anyList (\n => n.instr == InstTailCall f.fnId Nothing) f.nodes) | True => reject
      Just slots <- validatePostDropsST layouts arena uses body arms | Nothing => reject
      accept (TrmcSingleLoop slots)

-- Keeping the scrutinee just to recycle it across recursion can force
-- an unbounded stack of saved owners. Prefer a loan when each result
-- constructor immediately wraps a self call. This decision grants no
-- rewrite rights. The counted suffix must still satisfy findArm.
export
freshResultsST : LayoutTable -> FnGraph -> Nat -> STMap UOpId s UOpNode -> STMap RegionId s RegionNode -> ST s Bool
freshResultsST layouts fg arity nodes regions = allListST eligible fg.nodes
  where
    eligible : UOpNode -> ST s Bool
    eligible n = if n.op /= OpCon || n.ty /= fg.retTy then pure True else do
      Just r <- lookupST regions n.home | Nothing => pure False
      Just candidate <- lookupST nodes r.term | Nothing => pure False
      let (_, [v], InstReturn) = viewNode candidate | _ => pure False
      True <- pure (v == n.nodeId) | False => pure False
      top :: prev :: _ <- pure (reverse r.stmts) | _ => pure False
      Just call <- lookupST nodes prev | Nothing => pure False
      pure (top == v && isJust (destination layouts fg.fnId fg.retTy arity v [] call n))
