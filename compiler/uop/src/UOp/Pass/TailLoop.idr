-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared tail-pass primitives in flat O(1) `Linear.ST` (`STTables`):
||| `NF_MUST_TAIL`, `STFnArena` mutable graph builder,
||| O(R) memoized region-chain bitsets, iterative Tarjan call-graph SCCs over
||| sparse adjacency lists, trailing-gap safety checks, state-loop
||| wrapping, and self-recursive `OpTailCall` -> a loop label with `OpJump` promotion.
module UOp.Pass.TailLoop

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import public UOp.Pass.InlineUtil
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.STTables

%hide Prelude.(>>)
%default total

-- Canonical UOpNode bit flags

public export
nfMustTail : Bits16
nfMustTail = 2

public export
hasFlag : Bits16 -> Bits16 -> Bool
hasFlag fl bit = (fl .&. bit) /= 0

public export
insertAfterIdx : Nat -> a -> List a -> List a
insertAfterIdx _ v [] = [v]
insertAfterIdx Z v (x :: xs) = x :: v :: xs
insertAfterIdx (S k) v (x :: xs) = x :: insertAfterIdx k v xs

public export
dropPrefixN : Nat -> List a -> List a
dropPrefixN Z xs = xs
dropPrefixN _ [] = []
dropPrefixN (S k) (_ :: xs) = dropPrefixN k xs

-- Mutable O(1) FnGraph editor (`STFnArena`)

public export
record STFnArena (0 s : Type) where
  constructor MkSTFnArena
  fnName    : String
  retTy     : Ty
  rootRef   : STRef s RegionId
  nodeMap   : STNatMap s UOpNode
  argMap    : STNatMap s BlockArg
  nodeOrder : STVec s UOpId
  rgnMap    : STNatMap s RegionNode
  rgnOrder  : STVec s RegionId
  nextNode  : STRef s UOpId
  nextRgn   : STRef s RegionId

public export
newEmptyFnArenaST : String -> Ty -> Nat -> Nat -> ST s (STFnArena s)
newEmptyFnArenaST name rTy initNCap initRCap = do
  aMap  <- newSTNatMap 4
  rtRef <- newSTRef (the RegionId 0)
  nMap  <- newSTNatMap (max 4 initNCap)
  nOrd  <- newSTVec (max 4 initNCap)
  rMap  <- newSTNatMap (max 4 initRCap)
  rOrd  <- newSTVec (max 4 initRCap)
  nxtN  <- newSTRef (the UOpId 0)
  nxtR  <- newSTRef (the RegionId 1)
  let root0 = MkRegionNode 0 Nothing RgnFnBody [] [] [] 0
  insertNatMap rMap 0 root0
  _ <- pushSTVec rOrd 0
  pure (MkSTFnArena name rTy rtRef nMap aMap nOrd rMap rOrd nxtN nxtR)

public export
loadFnArenaST : FnGraph -> ST s (STFnArena s)
loadFnArenaST fg = do
  let nCap = definitionCapacity fg
  let rCap = regionCapacity fg
  aMap  <- argumentTableST (max 4 (length fg.regions)) fg.regions
  rtRef <- newSTRef fg.root
  nMap  <- newSTNatMap nCap
  nOrd  <- newSTVec (max 4 (length fg.nodes))
  rMap  <- newSTNatMap rCap
  rOrd  <- newSTVec (max 4 (length fg.regions))
  nxtN  <- newSTRef nCap
  nxtR  <- newSTRef rCap
  forEachST fg.nodes (\nd => do
    insertNatMap nMap nd.nodeId nd
    _ <- pushSTVec nOrd nd.nodeId
    pure ())
  forEachST fg.regions (\rn => do
    insertNatMap rMap rn.rgnId rn
    _ <- pushSTVec rOrd rn.rgnId
    pure ())
  pure (MkSTFnArena fg.fnName fg.retTy rtRef nMap aMap nOrd rMap rOrd nxtN nxtR)

public export
allocFreshNodeIdST : STFnArena s -> ST s UOpId
allocFreshNodeIdST arena = do
  nid <- readSTRef arena.nextNode
  writeSTRef arena.nextNode (S nid)
  pure nid

public export
appendCheckedNodeST : STFnArena s -> CheckedNode role -> ST s UOpId
appendCheckedNodeST arena cn = do
  let nd = cn.node
  insertNatMap arena.nodeMap nd.nodeId nd
  _ <- pushSTVec arena.nodeOrder nd.nodeId
  pure nd.nodeId

-- Argument and statement results share one value namespace. Binding
-- the argument to a region fixes its slot, including after a prepend.
public export
freshArgST : STFnArena s -> Ty -> OwnershipMode -> ST s BlockArg
freshArgST arena ty mode = do
  u <- allocFreshNodeIdST arena
  pure (MkBlockArg u 0 ty mode)

public export
appendFreshPureST : STFnArena s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                    {auto 0 ok : opRole (instructionOp ins) = RolePure} -> ST s UOpId
appendFreshPureST arena flags ty home srcs ins {ok} = do
  nid <- allocFreshNodeIdST arena
  appendCheckedNodeST arena (mkPureNode nid flags ty home srcs ins {ok})

public export
appendFreshStmtST : STFnArena s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                    {auto 0 ok : opRole (instructionOp ins) = RoleStmt} -> ST s UOpId
appendFreshStmtST arena flags ty home srcs ins {ok} = do
  nid <- allocFreshNodeIdST arena
  appendCheckedNodeST arena (mkStmtNode nid flags ty home srcs ins {ok})

public export
appendFreshTermST : STFnArena s -> Bits16 -> Ty -> RegionId -> List UOpId -> (ins : Instruction) ->
                    {auto 0 ok : opRole (instructionOp ins) = RoleTerm} ->
                    {auto 0 trOk : InstTrustedUnreachable ins} -> ST s UOpId
appendFreshTermST arena flags ty home srcs ins {ok} {trOk} = do
  nid <- allocFreshNodeIdST arena
  appendCheckedNodeST arena (mkTermNode nid flags ty home srcs ins {ok} {trOk})

public export
lookupNodeST : STFnArena s -> UOpId -> ST s (Maybe UOpNode)
lookupNodeST arena = lookupNatMap arena.nodeMap

public export
lookupRegionST : STFnArena s -> RegionId -> ST s (Maybe RegionNode)
lookupRegionST arena = lookupNatMap arena.rgnMap

public export
putNodeST : STFnArena s -> UOpNode -> ST s ()
putNodeST arena nd = do
  has <- containsNatMap arena.nodeMap nd.nodeId
  insertNatMap arena.nodeMap nd.nodeId nd
  unlessST has $ do
    _ <- pushSTVec arena.nodeOrder nd.nodeId
    nxt <- readSTRef arena.nextNode
    whenST (S nd.nodeId > nxt) (writeSTRef arena.nextNode (S nd.nodeId))

unbindArgsST : STFnArena s -> RegionNode -> ST s ()
unbindArgsST arena rn = forEachST rn.args (deleteNatMap arena.argMap . argId)

public export
putRegionST : STFnArena s -> RegionNode -> ST s ()
putRegionST arena rn = do
  prev <- lookupRegionST arena rn.rgnId
  case prev of
    Just old => unbindArgsST arena old
    Nothing => do
      _ <- pushSTVec arena.rgnOrder rn.rgnId
      nxt <- readSTRef arena.nextRgn
      whenST (S rn.rgnId > nxt) (writeSTRef arena.nextRgn (S rn.rgnId))
  insertNatMap arena.rgnMap rn.rgnId rn
  forEachST rn.args (\a => do
    insertNatMap arena.argMap a.argId a
    nxt <- readSTRef arena.nextNode
    whenST (S a.argId > nxt) (writeSTRef arena.nextNode (S a.argId)))

public export
appendFreshRootRegionST : STFnArena s -> List BlockArg -> List (Nat, RegionId) ->
                          List UOpId -> UOpId -> ST s RegionId
appendFreshRootRegionST arena args decls stmts term = do
  rid <- readSTRef arena.nextRgn
  putRegionST arena (MkRegionNode rid Nothing RgnFnBody args decls stmts term)
  pure rid

public export
appendFreshChildRegionST : STFnArena s -> RegionId -> RegionKind -> List BlockArg ->
                           List UOpId -> UOpId -> ST s RegionId
appendFreshChildRegionST arena par kind args stmts term = do
  rid <- readSTRef arena.nextRgn
  putRegionST arena (MkRegionNode rid (Just par) kind args [] stmts term)
  pure rid

public export
deleteNodeST : STFnArena s -> UOpId -> ST s ()
deleteNodeST arena = deleteNatMap arena.nodeMap

public export
deleteRegionST : STFnArena s -> RegionId -> ST s ()
deleteRegionST arena rid = do
  old <- lookupRegionST arena rid
  whenJustST old (unbindArgsST arena)
  deleteNatMap arena.rgnMap rid

public export
freezeFnArenaST : STFnArena s -> ST s FnGraph
freezeFnArenaST arena = do
  rt   <- readSTRef arena.rootRef
  nLen <- lenSTVec arena.nodeOrder
  nOut <- newSTVec nLen
  forRangeST 0 nLen (\i => do
    mUid <- readSTVec arena.nodeOrder i
    whenJustST mUid (\uid => do
      mNd <- lookupNatMap arena.nodeMap uid
      whenJustST mNd (\nd => do _ <- pushSTVec nOut nd; pure ())))
  rLen <- lenSTVec arena.rgnOrder
  rOut <- newSTVec rLen
  forRangeST 0 rLen (\i => do
    mRid <- readSTVec arena.rgnOrder i
    whenJustST mRid (\rid => do
      mRn <- lookupNatMap arena.rgnMap rid
      whenJustST mRn (\rn => do _ <- pushSTVec rOut rn; pure ())))
  nds  <- toListSTVec nOut
  rgns <- toListSTVec rOut
  pure (MkFnGraph arena.fnName arena.retTy rt nds rgns)

public export
compactFnArenaST : STFnArena s -> STBitSet s -> ST s FnGraph
compactFnArenaST arena removedBS = do
  -- Filter in the old namespace. Only a complete relocation may install
  -- dense IDs, or a use of a removed value could name an unrelated survivor.
  fg <- freezeFnArenaST arena
  let kept = \u => map not (testBitST removedBS u)
  nodes <- filterListST (kept . (.nodeId)) fg.nodes
  regions <- mapListST (\rn => do
    stmts <- filterListST kept rn.stmts
    pure (retainBindings rn stmts)) fg.regions
  pure (normalizeDenseIds ({ nodes := nodes, regions := regions } fg))

-- Unified O(R) memoized region-chain bitset evaluator

public export
data RgnStep = RgnStopFalse | RgnStopTrue | RgnFollowParent

||| Evaluate a parent-chain property across every region in strict O(R) using
||| a 4-state `STIdTable` (0=unseen, 1=false, 2=true, 3=visiting) and `STVec`.
public export
computeRgnPredSetST : STNatMap s RegionNode -> List RegionNode -> Nat ->
                      (RegionNode -> RgnStep) -> ST s (STBitSet s)
computeRgnPredSetST rgnMap rgns rCap stepFn = do
  let cap = max 1 rCap
  let rCnt = length rgns
  state <- newSTIdTable cap (the Nat 0)
  outBS <- newSTBitSet cap
  trail <- newSTVec (max 4 (min rCnt 32))
  curR  <- newSTRef (the (Maybe RegionId) Nothing)
  resR  <- newSTRef (the Nat 1)
  forEachST rgns (\rn0 => do
    st0 <- readIdTableOr state rn0.rgnId 0
    whenST (st0 == 0) $ do
      clearSTVec trail
      writeSTRef curR (Just rn0.rgnId)
      writeSTRef resR 1
      whileFuelST (S rCnt) $ do
        mc <- readSTRef curR
        case mc of
          Nothing => pure False
          Just cur => do
            st <- readIdTableOr state cur 0
            ifST (st == 1 || st == 2)
              (do writeSTRef resR st; pure False)
              (ifST (st == 3)
                (do writeSTRef resR 1; pure False)
                (do writeIdTable state cur 3
                    _ <- pushSTVec trail cur
                    mRn <- lookupNatMap rgnMap cur
                    case mRn of
                      Nothing => do writeSTRef resR 1; pure False
                      Just rn => case stepFn rn of
                        RgnStopFalse    => do writeSTRef resR 1; pure False
                        RgnStopTrue     => do writeSTRef resR 2; pure False
                        RgnFollowParent => case rn.parent of
                          Nothing => do writeSTRef resR 1; pure False
                          Just p  => do writeSTRef curR (Just p); pure True))
      ans <- readSTRef resR
      tLen <- lenSTVec trail
      forRangeST 0 tLen (\i => do
        mR <- readSTVec trail i
        whenJustST mR (\r => do
          writeIdTable state r ans
          whenST (ans == 2) (setBitST outBS r))))
  pure outBS

public export
computeFnRetRgnsST : STNatMap s RegionNode -> List RegionNode -> Nat -> ST s (STBitSet s)
computeFnRetRgnsST rgnMap rgns rCap =
  computeRgnPredSetST rgnMap rgns rCap (\rn =>
    if isValueSubRgnKind rn.kind then RgnStopFalse
    else case rn.parent of Nothing => RgnStopTrue; Just _ => RgnFollowParent)

public export
computeInLoopRgnsST : STNatMap s RegionNode -> List RegionNode -> Nat -> ST s (STBitSet s)
computeInLoopRgnsST rgnMap rgns rCap =
  computeRgnPredSetST rgnMap rgns rCap (\rn =>
    if rn.kind == RgnLoop then RgnStopTrue
    else case rn.parent of Nothing => RgnStopFalse; Just _ => RgnFollowParent)

public export
computeDescRgnsST : STNatMap s RegionNode -> List RegionNode -> Nat -> RegionId -> ST s (STBitSet s)
computeDescRgnsST rgnMap rgns rCap anc =
  computeRgnPredSetST rgnMap rgns rCap (\rn =>
    if rn.rgnId == anc then RgnStopTrue
    else case rn.parent of Nothing => RgnStopFalse; Just _ => RgnFollowParent)

-- Exact O(N + E) use-count table

public export
countNodeUsesTableST : Nat -> List UOpNode -> ST s (STIdTable s Nat)
countNodeUsesTableST nCap nodes = do
  tbl <- newSTIdTable (max 1 nCap) (the Nat 0)
  forEachST nodes (\nd => forEachST nd.src (\u => modifyIdTable tbl u S))
  pure tbl

-- The caller accounts for the exact constructors or accumulator update
-- it replaces. Any other scheduled read, release or mutation must keep
-- its position after the recursive call, so it prevents this rewrite.
export
hasCleanTrailingGapST : STNatMap s UOpNode -> RegionNode -> Nat ->
                        (UOpId -> Bool) -> ST s Bool
hasCleanTrailingGapST nodeMap rn callStmtIdx replaced =
  allListST (\u => if replaced u then pure True
                     else map (maybe False floatingRecipe) (lookupNatMap nodeMap u))
            (dropPrefixN (S callStmtIdx) rn.stmts)

public export
hasLoopBlockingOps : FnGraph -> Bool
hasLoopBlockingOps fg =
  any (not . null . decls) fg.regions || any (\nd => nd.op == OpHole) fg.nodes

-- State-loop wrapping shared by TRMC & AccumLoop (in STFnArena)

public export
record StateLoopInfo where
  constructor MkStateLoopInfo
  newRootR    : RegionId
  loopR       : RegionId
  initStateId : UOpId
  loopStateId : UOpId
  entryArity  : Nat

-- Destination holes introduce a statement. A constant accumulator does
-- not. The seed fixes the instruction, type and entry placement together.
public export
data LoopSeed = Destination Ty | IdentityValue ConstVal OwnershipMode

-- The original arguments become loop arguments without changing IDs.
-- Only the entry jump transfers the initial values.
public export
enterLoopST : STFnArena s -> RegionNode -> List UOpId -> List (BlockArg, UOpId) -> ST s RegionId
enterLoopST arena body initial state = do
  root <- readSTRef arena.nextRgn
  args <- mapListST (\a => do
    u <- allocFreshNodeIdST arena
    pure ({argId := u} a)) body.args
  let actuals = map snd state ++ map argId args
  jump <- appendFreshTermST arena 0 TUnit root actuals (InstJump body.rgnId)
  rid <- appendFreshRootRegionST arena args [(length initial, body.rgnId)] initial jump
  putRegionST arena ({parent := Just rid, kind := RgnLoop, args := map fst state ++ body.args} body)
  writeSTRef arena.rootRef rid
  pure rid

public export
wrapFnBodyInStateLoopST : STFnArena s -> RegionNode -> LoopSeed -> ST s StateLoopInfo
wrapFnBodyInStateLoopST arena body seed = do
  newRootR <- readSTRef arena.nextRgn
  (initStateId, stateTy, stateMode, initial) <- case seed of
    Destination result => do
      let hole = THolePtr result
      u <- appendFreshStmtST arena 0 hole newRootR [] (InstHole HoleRoot)
      pure (u, hole, Owned, [u])
    IdentityValue k mode => do
      u <- appendFreshPureST arena 0 (constTy k) newRootR [] (InstConst k)
      pure (u, constTy k, mode, [])
  state <- freshArgST arena stateTy stateMode
  root <- enterLoopST arena body initial [(state, initStateId)]
  pure (MkStateLoopInfo root body.rgnId initStateId state.argId (length body.args))

public export
rewriteTermToJumpST : STFnArena s -> UOpId -> UOpId -> List UOpId -> RegionId -> ST s ()
rewriteTermToJumpST arena termId stateVal args loopR = do
  mTn <- lookupNodeST arena termId
  whenJustST mTn (\tn =>
    putNodeST arena (mkTermNode termId 0 TUnit tn.home (stateVal :: args) (InstJump loopR)).node)

public export
rewriteStateLoopExitsST : STFnArena s -> STBitSet s -> StateLoopInfo ->
                          (RegionId -> ST s Bool) ->
                          (RegionId -> UOpId -> Bool -> ST s UOpId) -> ST s ()
rewriteStateLoopExitsST arena fnRetBS lp skipRgn finishVal = do
  rLen <- lenSTVec arena.rgnOrder
  forRangeST 0 rLen (\i => do
    mRid <- readSTVec arena.rgnOrder i
    whenJustST mRid (\rid => do
      skip <- ifST (rid == lp.newRootR) (pure True) $ do
        sk <- skipRgn rid
        ifST sk (pure True) (do fr <- testBitST fnRetBS rid; pure (not fr))
      unlessST skip $ do
        mRn <- lookupRegionST arena rid
        whenJustST mRn (\rn => do
          mTc <- lookupNodeST arena rn.term
          whenJustST mTc (\tc =>
            case (tc.instr, tc.src) of
              (InstReturn, [v]) => do
                resId <- finishVal rid v False
                mTn <- lookupNodeST arena rn.term
                whenJustST mTn (\tn => putNodeST arena ({ src := [resId] } tn))
              (InstTailCall cid nm, tcSrc) =>
                ifST (nm == arena.fnName && length tcSrc == lp.entryArity)
                  (rewriteTermToJumpST arena rn.term lp.loopStateId tcSrc lp.loopR)
                  (do callId <- appendFreshStmtST arena 0 arena.retTy rid tcSrc (InstCall cid nm)
                      mRn1 <- lookupRegionST arena rid
                      whenJustST mRn1 (\rn1 => putRegionST arena ({ stmts := rn1.stmts ++ [callId] } rn1))
                      resId <- finishVal rid callId True
                      putNodeST arena (mkTermNode rn.term 0 TUnit rid [resId] InstReturn).node)
              _ => pure ()))))

-- Interprocedural call-graph Iterative Tarjan SCC in Linear.ST

public export
record CallGraphInfo where
  constructor MkCallGraphInfo
  adj        : List (Nat, List Nat)
  nonTailAdj : List (Nat, List Nat)
  sccs       : List (List Nat)

public export
lookupNatAdj : Nat -> List (Nat, List Nat) -> List Nat
lookupNatAdj _ [] = []
lookupNatAdj k ((k', vs) :: rest) = if k == k' then vs else lookupNatAdj k rest

public export
record STCallGraph (0 s : Type) where
  constructor MkSTCallGraph
  nFns   : Nat
  adjTbl : STIdTable s (List Nat)
  ntTbl  : STIdTable s (List Nat)
  sccs   : List (List Nat)

buildNameIndexMap : Nat -> List FnGraph -> StrMap Nat -> StrMap Nat
buildNameIndexMap _ [] acc = acc
buildNameIndexMap i (fg :: rest) acc =
  let acc1 = case smLookup fg.fnName acc of Just _ => acc; Nothing => smInsert fg.fnName i acc
  in buildNameIndexMap (S i) rest acc1

-- Callers are scanned once, in order. A callee needs only its latest
-- caller and whether that caller has made a non-tail call yet.
data LastEdge = NoEdge | TailFrom Nat | NonTailFrom Nat

||| Iterative Tarjan over dense vertex IDs. Components are returned sink first.
export
strongComponentsST : STIdTable s (List Nat) -> ST s (List (List Nat))

||| O(F + E + N log F) interprocedural call graph and iterative Tarjan SCC
||| decomposition with O(F + E) graph storage.
public export
computeCallGraphST : UIRModule -> ST s (STCallGraph s)
computeCallGraphST mod = do
  let nFns    = length mod.fns
  let nameMap = buildNameIndexMap 0 mod.fns smEmpty
  seen     <- newSTIdTable nFns NoEdge
  adjTbl   <- newSTIdTable nFns (the (List Nat) [])
  ntTbl    <- newSTIdTable nFns (the (List Nat) [])
  fnIdxRef <- newSTRef (the Nat 0)
  forEachST mod.fns (\fg => do
    u <- readSTRef fnIdxRef
    writeSTRef fnIdxRef (S u)
    unlessST (fg.fnName == "idris_main" || isGpuKernelFn fg) $ do
      let rCap = regionCapacity fg
      rMap <- newSTNatMap rCap
      forEachST fg.regions (\rn => insertNatMap rMap rn.rgnId rn)
      fnRetBS <- computeFnRetRgnsST rMap fg.regions rCap
      forEachST fg.nodes (\nd => do
        inRet <- testBitST fnRetBS nd.home
        let edge = \ordinary, nm =>
              whenJustST (smLookup nm nameMap) (\v => do
                prev <- readIdTableOr seen v NoEdge
                let hasEdge = case prev of
                                TailFrom c => c == u
                                NonTailFrom c => c == u
                                NoEdge => False
                    hasNonTail = case prev of
                                   NonTailFrom c => c == u
                                   _ => False
                unlessST hasEdge (modifyIdTable adjTbl u (v ::))
                ifST ordinary
                  (unlessST hasNonTail $ do
                    modifyIdTable ntTbl u (v ::)
                    writeIdTable seen v (NonTailFrom u))
                  (unlessST hasEdge (writeIdTable seen v (TailFrom u))))
        whenST inRet $ case nd.instr of
          InstCall _ nm => edge True nm
          InstTailCall _ nm => edge False nm
          _ => pure ()))
  sccs <- strongComponentsST adjTbl
  pure (MkSTCallGraph nFns adjTbl ntTbl sccs)

strongComponentsST adjTbl = do
  let nFns = idTableCap adjTbl
  totalEdges <- foldIdTable (\n, _, vs => n + length vs) 0 adjTbl
  -- Each iteration consumes an edge or closes a vertex, plus one empty pop.
  let dfsFuel = S (nFns + totalEdges)
  disc      <- newSTIdTable nFns (the Nat 0)
  low       <- newSTIdTable nFns (the Nat 0)
  onStk     <- newSTBitSet nFns
  tarjanStk <- newSTVec (max 4 (min nFns 64))
  callStk   <- newSTVec (max 4 (min nFns 64))
  sccsVec   <- newSTVec (max 4 (min nFns 64))
  timerRef  <- newSTRef (the Nat 1)
  forRangeST 0 nFns (\start => do
    d0 <- readIdTableOr disc start 0
    whenST (d0 == 0) $ do
      t0 <- readSTRef timerRef
      writeSTRef timerRef (S t0)
      writeIdTable disc start t0
      writeIdTable low  start t0
      setBitST onStk start
      _ <- pushSTVec tarjanStk start
      ns0 <- readIdTableOr adjTbl start []
      _ <- pushSTVec callStk (start, ns0)
      whileFuelST dfsFuel $ do
        mTop <- popSTVec callStk
        case mTop of
          Nothing => pure False
          Just (u, []) => do
            du <- readIdTableOr disc u 0
            lu <- readIdTableOr low  u 0
            whenST (lu == du) $ do
              compRef <- newSTRef (the (List Nat) [])
              whileFuelST (S nFns) $ do
                mW <- popSTVec tarjanStk
                case mW of
                  Nothing => pure False
                  Just w  => do
                    clearBitST onStk w
                    modifySTRef compRef (w ::)
                    pure (w /= u)
              comp <- readSTRef compRef
              _ <- pushSTVec sccsVec comp
              pure ()
            mPar <- popSTVec callStk
            case mPar of
              Nothing => pure True
              Just (p, pRem) => do
                lp <- readIdTableOr low p 0
                whenST (lu < lp) (writeIdTable low p lu)
                _ <- pushSTVec callStk (p, pRem)
                pure True
          Just (u, v :: rest) => do
            _ <- pushSTVec callStk (u, rest)
            dv <- readIdTableOr disc v 0
            ifST (dv == 0)
              (do tv <- readSTRef timerRef
                  writeSTRef timerRef (S tv)
                  writeIdTable disc v tv
                  writeIdTable low  v tv
                  setBitST onStk v
                  _ <- pushSTVec tarjanStk v
                  nvs <- readIdTableOr adjTbl v []
                  _ <- pushSTVec callStk (v, nvs)
                  pure True)
              (do inS <- testBitST onStk v
                  whenST inS $ do
                    lu <- readIdTableOr low u 0
                    whenST (dv < lu) (writeIdTable low u dv)
                  pure True))
  toListSTVec sccsVec

||| O(F + E) over all SCCs. Singletons only need to check for a self edge.
public export
sccHasIntraNonTailST : STCallGraph s -> STBitSet s -> List Nat -> ST s Bool
sccHasIntraNonTailST cg _ [] = pure False
sccHasIntraNonTailST cg _ [u] = elem u <$> readIdTableOr cg.ntTbl u []
sccHasIntraNonTailST cg scratchBS scc = do
  forEachST scc (setBitST scratchBS)
  hitRef <- newSTRef False
  forEachST scc (\u => do
    hit <- readSTRef hitRef
    unlessST hit $ do
      nts <- readIdTableOr cg.ntTbl u []
      forEachST nts (\v => do
        h2 <- readSTRef hitRef
        unlessST h2 $ do
          inScc <- testBitST scratchBS v
          whenST inScc (writeSTRef hitRef True)))
  forEachST scc (clearBitST scratchBS)
  readSTRef hitRef

public export
computeCallGraphSccs : UIRModule -> CallGraphInfo
computeCallGraphSccs mod = runST (\s => do
  cg <- computeCallGraphST {s} mod
  aRev  <- foldIdTable (\acc, i, vs => (i, vs) :: acc) (the (List (Nat, List Nat)) []) cg.adjTbl
  ntRev <- foldIdTable (\acc, i, vs => (i, vs) :: acc) (the (List (Nat, List Nat)) []) cg.ntTbl
  pure (MkCallGraphInfo (reverse aRev) (reverse ntRev) cg.sccs))

public export
sccHasIntraNonTail : CallGraphInfo -> List Nat -> Bool
sccHasIntraNonTail info scc =
  any (\u => any (\v => elem v scc) (lookupNatAdj u info.nonTailAdj)) scc

||| A non-tail edge within a recursive component requires a frame dispatcher.
||| Self recursion is handled separately when planning TRMC.
public export
nonTailSccNames : (List Nat -> Bool) -> UIRModule -> List String
nonTailSccNames includeScc mod = runST (\s => do
  cg <- computeCallGraphST {s} mod
  scratchBS <- newSTBitSet (max 1 cg.nFns)
  framed    <- newSTBitSet (max 1 cg.nFns)
  forEachST cg.sccs (\scc =>
    whenST (includeScc scc) $ do
      hasNt <- sccHasIntraNonTailST cg scratchBS scc
      whenST hasNt (forEachST scc (setBitST framed)))
  outRef <- newSTRef (the (List String) [])
  idxRef <- newSTRef (the Nat 0)
  forEachST mod.fns (\fg => do
    i <- readSTRef idxRef
    writeSTRef idxRef (S i)
    inM <- testBitST framed i
    whenST inM (modifySTRef outRef (fg.fnName ::)))
  rev <- readSTRef outRef
  pure (reverse rev))

public export
computeMultiFnSccSet : UIRModule -> StrMap ()
computeMultiFnSccSet mod = foldl (\m, nm => smInsert nm () m) smEmpty (nonTailSccNames (\scc => length scc > 1) mod)

-- Pure self-recursive `OpTailCall` -> a loop label with `OpJump` promotion

public export
lowerSelfTailLoopInFn : FnGraph -> Maybe FnGraph
lowerSelfTailLoopInFn fg0 =
  if isNil fg0.nodes || isNil fg0.regions || hasLoopBlockingOps fg0 then Nothing
  else runST (\s => do
    arena   <- loadFnArenaST {s} fg0
    rCap    <- readSTRef arena.nextRgn
    fnRetBS <- computeFnRetRgnsST arena.rgnMap fg0.regions rCap
    Just body <- lookupRegionST arena fg0.root | Nothing => pure Nothing
    let paramLen = length body.args
    hasNonTailRef <- newSTRef False
    forEachST fg0.nodes (\nd => do
      bad <- readSTRef hasNonTailRef
      unlessST bad $
        case nd.instr of
          InstCall _ nm =>
            whenST (nm == fg0.fnName) $ do
              fr <- testBitST fnRetBS nd.home
              whenST fr (writeSTRef hasNonTailRef True)
          _ => pure ())
    hasNonTail <- readSTRef hasNonTailRef
    ifST hasNonTail (pure Nothing) $ do
      selfTailVec <- newSTVec 8
      forEachST fg0.regions (\rn => do
        fr <- testBitST fnRetBS rn.rgnId
        whenST fr $ do
          mTn <- lookupNodeST arena rn.term
          whenJustST mTn (\tn =>
            case tn.instr of
              InstTailCall _ nm =>
                whenST (nm == fg0.fnName && length tn.src == paramLen)
                  (do _ <- pushSTVec selfTailVec rn.rgnId; pure ())
              _ => pure ()))
      stCnt <- lenSTVec selfTailVec
      ifST (stCnt == 0) (pure Nothing) $ do
        _ <- enterLoopST arena body [] []
        forRangeST 0 stCnt (\i => do
          mRid <- readSTVec selfTailVec i
          whenJustST mRid (\rid => do
            mRn <- lookupRegionST arena rid
            whenJustST mRn (\rn => do
              mTn <- lookupNodeST arena rn.term
              whenJustST mTn (\tn =>
                putNodeST arena (mkTermNode tn.nodeId 0 TUnit tn.home tn.src (InstJump body.rgnId)).node))))
        fgOut <- freezeFnArenaST arena
        pure (Just fgOut))
