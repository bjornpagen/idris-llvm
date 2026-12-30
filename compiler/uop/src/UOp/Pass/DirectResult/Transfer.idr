-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Move each closed suffix into its unique producer, packing each caller once.
module UOp.Pass.DirectResult.Transfer

import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Decidable.Equality
import Decidable.Decidable
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Props
import UOp.Proofs.Eval
import UOp.Pass.Carrier
import UOp.Pass.Fold.Plan
import UOp.Pass.Inline.Graph
import UOp.Pass.Tail.Loop
import UOp.Typed
import UOp.Types

%default total

data ExitCon : (0 sid, ctor : Nat) -> (0 con, term : UOpNode) -> Type where
  ExitAtom  : {0 sid, ctor : Nat} -> {0 con, term : UOpNode} ->
              (0 isAtom : con.instr = InstConst (CAtom sid ctor)) ->
              ExitCon sid ctor con term
  ExitFresh : {0 sid, ctor : Nat} -> {0 con, term : UOpNode} ->
              (0 isFresh : con.instr = InstCon sid ctor FreshCell) ->
              (0 sameHome : con.home = term.home) ->
              (0 nonEmpty : not (null con.src) = True) ->
              ExitCon sid ctor con term

record Exit (0 sid : Nat) where
  constructor Returns
  ctor : Nat
  con : UOpNode
  term : UOpNode
  0 retIsReturn : term.op = OpReturn
  0 retReadsCon : term.src = [con.nodeId]
  0 conKind : ExitCon sid ctor con term

record Producer where
  constructor Produces
  body : FnGraph
  sid : Nat
  0 retIsSum : body.retTy = TSum sid
  exits : List (Exit sid)

export allocatesResultCell : Nat -> UOpNode -> Bool
allocatesResultCell sid n = n.ty == TSum sid && (n.op == OpCon || n.op == OpReuse) && not (isImmortalVal n)

%inline
inspect : (x : a) -> Subset a (\y => x = y)
inspect x = Element x Refl

-- A nullary exit selects a continuation without transferring a cell.
-- A payload exit must own the fields at the very end of its activation.
producer : FnGraph -> Maybe Producer
producer g with (inspect g.retTy)
  _ | Element (TSum sid) retIsSum = do
    -- A fixed borrow may keep an owner live until after the call. Only
    -- inferred borrows are recomputed against every new tail edge.
    args <- g.rootArgs
    let True = all (\r => all (\a => a.argMode /= Borrow) r.args) g.regions &&
               all (\r => elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) g.regions | False => Nothing
    (made, nm, rets) <- foldlM (scanNode sid) (Z, SM.empty, []) g.nodes
    guard (made /= 0)
    let rm = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
    es <- traverse (\(Element ret isRet) => exit nm rm sid ret isRet) (reverse rets)
    guard (made == foldl (\k, e => if null e.con.src then k else S k) Z es)
    let cs = SS.fromList (map (\e => e.con.nodeId) es)
    guard (all (\n => n.op == OpReturn || not (any (SS.contains' cs) n.src)) g.nodes)
    pure (Produces g sid retIsSum es)
    where
      returnsHere : UOpNode -> Bool
      returnsHere n = case directCall n of
        Just ct => (ct.kind == TailCall) == (ct.callee == g.fnId)
        Nothing => True
      scanNode : Nat ->
                 (Nat, SM.SortedMap UOpId UOpNode, List (Subset UOpNode (\r => r.op = OpReturn))) ->
                 UOpNode ->
                 Maybe (Nat, SM.SortedMap UOpId UOpNode, List (Subset UOpNode (\r => r.op = OpReturn)))
      scanNode resultSid (made, nm, rets) n = do
        guard (returnsHere n)
        let isCell = n.ty == g.retTy && (n.op == OpCon || n.op == OpReuse || n.op == OpConst)
            made' = if isCell && allocatesResultCell resultSid n then S made else made
            nm' = if isCell then SM.insert n.nodeId n nm else nm
            rets' = case inspect n.op of
              Element OpReturn isRet => Element n isRet :: rets
              _ => rets
        pure (made', nm', rets')
      exit : SM.SortedMap UOpId UOpNode -> SM.SortedMap RegionId RegionNode -> (s : Nat) ->
             (ret : UOpNode) -> (0 isRet : ret.op = OpReturn) -> Maybe (Exit s)
      exit nm rm s ret isRet = case inspect ret.src of
        Element [v] retSrc => do
          con <- SM.lookup v nm
          Yes conEq <- pure (decEq con.nodeId v) | No _ => Nothing
          let 0 readsCon = trans retSrc (cong (\x => [x]) (sym conEq))
          case inspect con.instr of
            Element (InstConst (CAtom cs cid)) isAtom => do
              Yes Refl <- pure (decNat cs s) | No _ => Nothing
              r <- SM.lookup ret.home rm
              guard (r.term == ret.nodeId)
              pure (Returns cid con ret isRet readsCon (ExitAtom isAtom))
            Element (InstCon cs cid FreshCell) isFresh => do
              Yes Refl <- pure (decNat cs s) | No _ => Nothing
              Yes sameHome <- pure (decEq con.home ret.home) | No _ => Nothing
              case inspect (not (null con.src)) of
                Element True nonEmpty => do
                  r <- SM.lookup ret.home rm
                  guard (r.term == ret.nodeId && last' r.stmts == Just v)
                  pure (Returns cid con ret isRet readsCon (ExitFresh isFresh sameHome nonEmpty))
                _ => Nothing
            _ => Nothing
        _ => Nothing
  _ | _ = Nothing

Bindings : Type
Bindings = SM.SortedMap UOpId UOpId

-- Each step consumes one node from the reversed suffix. A projection
-- installs the exact field of this exit under its original definition.
data Split : (0 sid : Nat) -> (0 call : UOpId) -> (0 e : Exit sid) ->
             (0 input, todo : List UOpNode) -> (0 bs : Bindings) -> (0 code : List UOpNode) -> Type where
  Begin : Split sumIdX call e ns ns SM.empty []
  Keep : {0 n : UOpNode} -> (0 absent : elem call n.src = False) ->
         (0 prev : Split sumIdX call e ns (n :: us) bs movedNs) ->
         Split sumIdX call e ns us bs (n :: movedNs)
  Project : {0 n : UOpNode} -> {0 e : Exit sumIdX} -> {0 s,c,i : Nat} -> {0 v : UOpId} ->
            (0 field : n.instr = InstField s c i) ->
            (0 source : (s == sumIdX && c == e.ctor && n.src == [call]) = True) ->
            (0 loaded : slotAt i (slotsOf e.con.src) = Just v) ->
            (0 prev : Split sumIdX call e ns (n :: us) bs movedNs) ->
            Split sumIdX call e ns us (SM.insert n.nodeId v bs) movedNs

record ExitBody (0 sid : Nat) (0 call : UOpId) where
  constructor Resume
  result : Exit sid
  0 input : List UOpNode
  binders : Bindings
  code : List UOpNode
  0 exact : Split sid call result input [] binders code
  0 rawStmts : List UOpId
  stmts : List UOpId
  0 stmtsExact : stmts = filter (\u => isNothing (SM.lookup u binders)) rawStmts
  term : UOpId
  0 termUnprojected : SM.lookup term binders = Nothing
  0 termInCode : any (\n => n.nodeId == term) code = True

record Transfer where
  constructor Connect
  site : UOpNode
  start : FnGraph
  worker : Producer
  captures : List (UOpId, Ty)
  literals : List UOpNode
  branches : List (ExitBody worker.sid site.nodeId)

splitExit : (sid : Nat) -> (call : UOpId) -> (e : Exit sid) ->
            (slots : Slots UOpId) -> (0 table : slots = slotsOf e.con.src) ->
            (ss : List UOpId) -> (t : UOpId) -> {0 input : List UOpNode} ->
            (ns : List UOpNode) -> (bs : Bindings) -> (code : List UOpNode) ->
            (0 exact : Split sid call e input ns bs code) -> Maybe (ExitBody sid call)
splitExit sid call e slots table ss t [] bs code exact =
  case (inspect (SM.lookup t bs), inspect (any (\n => n.nodeId == t) code)) of
    (Element Nothing unproj, Element True present) =>
      Just (Resume e _ bs code exact ss (filter (\u => isNothing (SM.lookup u bs)) ss) Refl t unproj present)
    _ => Nothing
splitExit sid call e slots table ss t (n :: rest) bs code exact =
  case inspect (elem call n.src) of
    Element False use => splitExit sid call e slots table ss t rest bs (n :: code) (Keep use exact)
    Element True _ =>
      let Element (InstField s c i) field = inspect n.instr | _ => Nothing
          Element True source = inspect (s == sid && c == e.ctor && n.src == [call]) | _ => Nothing
          Element (Just v) loaded = inspect (slotAt i slots) | _ => Nothing
      in splitExit sid call e slots table ss t rest (SM.insert n.nodeId v bs) code
           (Project field source (trans (cong (slotAt i) (sym table)) loaded) exact)

continuation : (sid : Nat) -> (call : UOpId) -> Exit sid -> List UOpNode -> List UOpId -> UOpId ->
               Maybe (ExitBody sid call)
continuation sid call e ns ss t = do
  end <- find (\n => n.nodeId == t) ns
  guard (elem end.op [OpReturn, OpTailCall, OpCrash] && all (null . childRegionsOfNode) ns)
  splitExit sid call e (slotsOf e.con.src) Refl ss t ns SM.empty [] Begin

allDistinct : Ord a => List a -> Bool
allDistinct = go SS.empty
  where
    go : SS.SortedSet a -> List a -> Bool
    go _ [] = True
    go seen (x :: xs) = if SS.contains x seen then False else go (SS.insert x seen) xs

-- Every live branch must be matched by exactly one producer exit. Sharing
-- branch bodies would require cloning code or inventing missing fields.
caseArms : FnGraph -> RegionNode -> (p : Producer) -> (call : UOpId) -> UOpId -> Maybe (List (ExitBody p.sid call))
caseArms g root p call tag = do
  let (mTag, mSw, tagOk, homesRev) = foldl scan (Nothing, Nothing, True, SM.empty) g.nodes
  tagNd <- mTag
  guard (tagNd.instr == InstTag && tagNd.src == [call])
  sw <- mSw
  InstSwitch as def <- pure sw.instr | _ => Nothing
  guard (sw.src == [tag] && tagOk)
  let labels = SM.fromList (reverse as)
      targets = map (\e => fromMaybe def (SM.lookup (cast e.ctor) labels)) p.exits
  guard (allDistinct targets && S (length targets) == length g.regions)
  let regions = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
      arm = \(e, r) => do
        rn <- SM.lookup r regions
        guard (rn.kind == RgnSwitchArm && rn.parent == Just g.root && null rn.args)
        ns <- SM.lookup r homesRev
        continuation p.sid call e ns rn.stmts rn.term
  traverse arm (zip p.exits targets)
  where
    scan : (Maybe UOpNode, Maybe UOpNode, Bool, SM.SortedMap RegionId (List UOpNode)) -> UOpNode ->
           (Maybe UOpNode, Maybe UOpNode, Bool, SM.SortedMap RegionId (List UOpNode))
    scan (mTag, mSw, ok, homes) n =
      let mTag' = if isNothing mTag && n.nodeId == tag then Just n else mTag
          mSw' = if isNothing mSw && n.nodeId == root.term then Just n else mSw
          ok' = ok && (n.nodeId == root.term || not (elem tag n.src))
          homes' = SM.insertWith (++) n.home [n] homes
      in (mTag', mSw', ok', homes')

-- A static field crossing the cut must remain a literal in the worker.
-- Carrying its address as a parameter would break the enclosing constant.
-- Reject capturing Unique or Borrow caller parameters: workers only receive
-- fresh Owned captures (downgrading Unique/Borrow violates exclusivity/loans).
captureClosure : FnGraph -> RegionNode -> List UOpNode -> List UOpId -> List UOpId ->
                 Maybe (List (UOpId, Ty), List UOpNode)
captureClosure g root kept pre used = runST (\s => do
  needed <- newSTBitSet {s} (definitionCapacity g)
  _ <- forEachST used (setBitST needed)
  defs <- loadNodeTblST kept
  cells <- staticDependencies (lookupST defs) needed pre
  _ <- forEachST cells (clearBitST needed . (.nodeId))
  inputs <- filterListST (testBitST needed . argId) root.args
  if any (\a => a.argMode /= Owned) inputs
    then pure Nothing
    else do
      values <- filterListST (testBitST needed . (.nodeId)) kept
      let (lits, rest) = partition isImmortalVal values
      if any (\n => n.op == OpArrayView) rest
        then pure Nothing
        else do
          let badIds = map argId (filter (\a => a.argMode /= Owned) root.args)
          dependsOnBad <- case badIds of
            [] => pure False
            _  => do
              res <- visitOnceCheckedST (definitionCapacity g) (map (.nodeId) rest) (\u => do
                Just nd <- lookupST defs u | Nothing => pure []
                pure (loanParents nd))
              case res of
                Left _ => pure True
                Right vis => anyListST (memberVisited vis) badIds
          if dependsOnBad
            then pure Nothing
            else pure (Just (map (\a => (a.argId, a.argTy)) inputs ++ map (\n => (n.nodeId, n.ty)) rest, lits ++ cells)))

-- Reject unprojected fields that carry a surviving borrow, strict linearity,
-- or an unscheduled effectful/guarding computation, and reject duplicating a
-- Unique or strictly-linear field across multiple projections.
fieldsSafe : (p : Producer) -> (callId : UOpId) -> List (ExitBody p.sid callId) -> Bool
fieldsSafe p callId ks =
  let workerArgs = SM.fromList (concatMap (\r => map (\a => (a.argId, a)) r.args) p.body.regions)
      workerNodes = SM.fromList (map (\n => (n.nodeId, n)) p.body.nodes)
      workerScheduled = SS.fromList (concatMap (.stmts) p.body.regions)
      checkBranch : ExitBody p.sid callId -> Bool
      checkBranch k =
        let uses : SM.SortedMap UOpId Nat
            uses = foldl (\acc, u => case SM.lookup u k.binders of
                                       Nothing => acc
                                       Just v  => SM.insertWith (+) v 1 acc)
                         SM.empty (concatMap (.src) k.code)
            dropped = filter (\u => isNothing (SM.lookup u uses)) k.result.con.src
            deps : UOpId -> Maybe (List UOpId)
            deps u = if SS.contains u workerScheduled then Just [] else
              case SM.lookup u workerNodes of
                Just n => discardInputs n
                Nothing => if isJust (SM.lookup u workerArgs) then Just [] else Nothing
            checkField : UOpId -> Bool
            checkField v =
              let cnt = fromMaybe 0 (SM.lookup v uses) in
              if cnt == 0
                then case SM.lookup v workerArgs of
                  Just a => a.argMode == Owned && not (isStrictlyLinearTy a.argTy)
                  Nothing => case SM.lookup v workerNodes of
                    Just n => not (isStrictlyLinearTy n.ty)
                    Nothing => False
                else if cnt > 1
                  then case SM.lookup v workerArgs of
                    Just a => a.argMode /= Unique && not (isStrictlyLinearTy a.argTy)
                    Nothing => case SM.lookup v workerNodes of
                      Just n => not (isStrictlyLinearTy n.ty)
                      Nothing => False
                  else True
        in all checkField k.result.con.src &&
           runST (\s => discardableST {s} (definitionCapacity p.body) dropped (pure . deps))
  in all checkBranch ks

-- Only closed root suffixes move. Everything evaluated before the call
-- stays in the caller, including strict computations whose results die.
plan : FnGraph -> UOpNode -> Producer -> Maybe Transfer
plan g call p = do
  root <- fastRootRegion g
  guard (null root.decls)
  let (pre, _ :: post) = break (== call.nodeId) root.stmts | _ => Nothing
  let early = SS.fromList pre
      kept = filter (\n => n.home == g.root && (SS.contains n.nodeId early || (n.op == OpConst && isImmortalVal n))) g.nodes
      ids = SS.fromList (root.params ++ map (.nodeId) kept)
      known = SS.contains' ids
  guard (all (\n => null (childRegionsOfNode n) && all known n.src) kept && all known call.src)
  let later = filter (\n => n.home == g.root && n.nodeId /= call.nodeId && not (known n.nodeId)) g.nodes
  ks <- case (p.exits, g.regions, post) of
    ([e], [_], _) => map (\k => [k]) (continuation p.sid call.nodeId e (reverse later) (filter (not . known) post) root.term)
    (_, _, [tag]) => do
      guard (all (\n => elem n.nodeId [tag, root.term]) later)
      caseArms g root p call.nodeId tag
    _ => Nothing
  guard (fieldsSafe p call.nodeId ks)
  let used = concatMap (\k => concatMap (.src) k.code) ks
  (env, lits) <- captureClosure g root kept pre used
  let start = { nodes := kept, regions := [{ stmts := pre, term := call.nodeId } root] } g
  pure (Connect call start p env lits ks)

||| A transfer that does not fit the worker's graph, or a promise that the
||| finished module no longer keeps. The name is the promised function.
public export
data DirectError
  = BrokenTransfer VerifyError
  | LostTail String String
  | LostWorker String
  | LostIncoming String
  | LostResult String Ty Ty
  | LostLoop String
  | RebuiltSum String Nat

export
Show DirectError where
  show (BrokenTransfer err) = show err
  show (LostTail owner callee) = owner ++ " lost its tail transfer to " ++ callee
  show (LostWorker name) = name ++ " lost its worker"
  show (LostIncoming name) = name ++ " lost its incoming transfer"
  show (LostResult name ty got) = name ++ " lost its observed result " ++ show ty ++ ", got " ++ show got
  show (LostLoop name) = name ++ " lost its closed scalar loop after frame lowering"
  show (RebuiltSum name sid) = name ++ " rebuilt sum#" ++ show sid ++ " after direct return lowering"

||| Runtime witness of a lowered direct-result transfer checked by `DirectResult`.
public export
record DirectTransferStep where
  constructor MkDirectTransferStep
  callerId   : FnId
  workerId   : FnId
  callerName : String
  workerName : String
  sid        : Nat
  beforeSite : UOpId
  afterSite  : UOpId

-- Substitution, capture transport, root movement, and dense packing witnesses
-- carrying `Split` end-to-end with zero runtime proof overhead.

data StableMap : (0 siteSrc : List UOpId) -> (0 rootArgs : List BlockArg) ->
                 (0 steps : List (Slots UOpId)) -> (0 captured : SS.SortedSet UOpId) ->
                 (0 pos : Nat) -> (0 acc, out : Bindings) -> Type where
  StDone : StableMap siteSrc rootArgs steps captured pos acc acc
  StSkip : (0 rest : StableMap siteSrc rootArgs steps captured (S pos) acc out) ->
           StableMap siteSrc rootArgs steps captured pos acc out
  StBind : {0 v : UOpId} -> {0 param : BlockArg} ->
           (0 inSite : slotAt pos (slotsOf siteSrc) = Just v) ->
           (0 inRoot : slotAt pos (slotsOf rootArgs) = Just param) ->
           (0 isCap : SS.contains v captured = True) ->
           (0 nonLin : (param.argMode /= Unique && not (isStrictlyLinearTy param.argTy)) = True) ->
           (0 allSteps : all (\xs => slotAt pos xs == Just param.argId) steps = True) ->
           (0 fresh : SM.lookup v acc = Nothing) ->
           (0 rest : StableMap siteSrc rootArgs steps captured (S pos) (SM.insert v param.argId acc) out) ->
           StableMap siteSrc rootArgs steps captured pos acc out

buildStable : {0 siteSrc : List UOpId} -> {0 rootArgs : List BlockArg} ->
              (fuel : Nat) ->
              (siteSlots : Slots UOpId) -> (0 siteEq : siteSlots = slotsOf siteSrc) ->
              (rootSlots : Slots BlockArg) -> (0 rootEq : rootSlots = slotsOf rootArgs) ->
              (steps : List (Slots UOpId)) -> (captured : SS.SortedSet UOpId) ->
              (pos : Nat) -> (acc : Bindings) ->
              (out : Bindings ** StableMap siteSrc rootArgs steps captured pos acc out)
buildStable Z _ _ _ _ _ _ _ acc = (acc ** StDone)
buildStable (S k) siteSlots siteEq rootSlots rootEq steps captured pos acc =
  case (inspect (slotAt pos siteSlots), inspect (slotAt pos rootSlots)) of
    (Element (Just v) inS, Element (Just param) inR) =>
      case (inspect (SS.contains v captured),
            inspect (param.argMode /= Unique && not (isStrictlyLinearTy param.argTy)),
            inspect (all (\xs => slotAt pos xs == Just param.argId) steps),
            inspect (SM.lookup v acc)) of
        (Element True isCap, Element True nonLin, Element True allSteps, Element Nothing fresh) =>
          let (out ** rest) = buildStable k siteSlots siteEq rootSlots rootEq steps captured (S pos) (SM.insert v param.argId acc)
              0 inSite0 = trans (cong (slotAt pos) (sym siteEq)) inS
              0 inRoot0 = trans (cong (slotAt pos) (sym rootEq)) inR
          in (out ** StBind inSite0 inRoot0 isCap nonLin allSteps fresh rest)
        _ =>
          let (out ** rest) = buildStable k siteSlots siteEq rootSlots rootEq steps captured (S pos) acc
          in (out ** StSkip rest)
    _ => (acc ** StDone)

data CarryBind : (0 stable : Bindings) -> (0 captures : List (UOpId, Ty)) ->
                 (0 cur : Bound Definitions) -> (0 acc : Bindings) ->
                 (0 carry : List (UOpId, Ty)) -> (0 args : List UOpId) ->
                 (0 params : List BlockArg) -> (0 extras : List UOpId) ->
                 (0 nextCur : Bound Definitions) -> (0 out : Bindings) -> Type where
  CbNil : {0 stable, acc : Bindings} -> {0 cur : Bound Definitions} ->
          CarryBind stable [] cur acc [] [] [] [] cur acc
  CbSkip : {0 stable, acc, out : Bindings} -> {0 u, bound : UOpId} -> {0 t : Ty} ->
           {0 cs, carry : List (UOpId, Ty)} -> {0 cur, nextCur : Bound Definitions} ->
           {0 args, extras : List UOpId} -> {0 params : List BlockArg} ->
           (0 already : SM.lookup u stable = Just bound) ->
           (0 rest : CarryBind stable cs cur acc carry args params extras nextCur out) ->
           CarryBind stable ((u, t) :: cs) cur acc carry args params extras nextCur out
  CbTake : {0 stable, acc, out : Bindings} -> {0 u, freshId : UOpId} -> {0 t : Ty} ->
           {0 cs, carry : List (UOpId, Ty)} -> {0 cur, cur1, nextCur : Bound Definitions} ->
           {0 args, extras : List UOpId} -> {0 params : List BlockArg} ->
           (0 notStable : SM.lookup u stable = Nothing) ->
           (0 notDup : SM.lookup u acc = Nothing) ->
           (0 allotted : allot cur = (freshId, cur1)) ->
           (0 rest : CarryBind stable cs cur1 (SM.insert u freshId acc) carry args params extras nextCur out) ->
           CarryBind stable ((u, t) :: cs) cur acc ((u, t) :: carry) (u :: args)
                     (MkBlockArg freshId t Owned :: params) (freshId :: extras) nextCur out

record CarryResult (0 stable : Bindings) (0 captures : List (UOpId, Ty))
                   (0 cur : Bound Definitions) (0 acc : Bindings) where
  constructor MkCarryResult
  carry : List (UOpId, Ty)
  args : List UOpId
  params : List BlockArg
  extras : List UOpId
  nextCur : Bound Definitions
  sub : Bindings
  0 proofCarry : CarryBind stable captures cur acc carry args params extras nextCur sub

buildCarry : (stable : Bindings) -> (captures : List (UOpId, Ty)) ->
             (cur : Bound Definitions) -> (acc : Bindings) ->
             Either VerifyError (CarryResult stable captures cur acc)
buildCarry _ [] cur acc = Right (MkCarryResult [] [] [] [] cur acc CbNil)
buildCarry stable ((u, t) :: cs) cur acc =
  case inspect (SM.lookup u stable) of
    Element (Just bound) already => do
      MkCarryResult carry args params extras nextCur sub rest <- buildCarry stable cs cur acc
      Right (MkCarryResult carry args params extras nextCur sub (CbSkip already rest))
    Element Nothing notStable =>
      case inspect (SM.lookup u acc) of
        Element (Just _) _ => Left (ErrDuplicateNodeId u)
        Element Nothing notDup =>
          case inspect (allot cur) of
            Element (freshId, cur1) allotted => do
              MkCarryResult carry args params extras nextCur sub rest <-
                buildCarry stable cs cur1 (SM.insert u freshId acc)
              Right (MkCarryResult ((u, t) :: carry) (u :: args)
                       (MkBlockArg freshId t Owned :: params) (freshId :: extras)
                       nextCur sub (CbTake notStable notDup allotted rest))

data FreshNodes : (0 moved : List UOpId) -> (0 cur : Bound Definitions) ->
                  (0 acc : Bindings) -> (0 nextCur : Bound Definitions) -> (0 out : Bindings) -> Type where
  FnNil : FreshNodes [] cur acc cur acc
  FnCons : {0 us : List UOpId} -> {0 cur, cur1, nextCur : Bound Definitions} ->
           {0 acc, out : Bindings} -> {0 u, v : UOpId} ->
           (0 fresh : SM.lookup u acc = Nothing) ->
           (0 allotted : allot cur = (v, cur1)) ->
           (0 rest : FreshNodes us cur1 (SM.insert u v acc) nextCur out) ->
           FreshNodes (u :: us) cur acc nextCur out

buildFreshNodes : (moved : List UOpId) -> (cur : Bound Definitions) -> (acc : Bindings) ->
                  Either VerifyError (nextCur : Bound Definitions ** out : Bindings **
                    FreshNodes moved cur acc nextCur out)
buildFreshNodes [] cur acc = Right (cur ** acc ** FnNil)
buildFreshNodes (u :: us) cur acc =
  case inspect (SM.lookup u acc) of
    Element (Just _) _ => Left (ErrDuplicateNodeId u)
    Element Nothing fresh =>
      case inspect (allot cur) of
        Element (v, cur1) allotted => do
          (nextCur ** out ** rest) <- buildFreshNodes us cur1 (SM.insert u v acc)
          Right (nextCur ** out ** FnCons fresh allotted rest)

-- Substitutions, code motion, calls and regions must preserve order and
-- cardinality. Only the transformed list survives erasure.
mapChecked : {0 a, b : Type} -> (0 rel : a -> b -> Type) ->
             ((x : a) -> Either VerifyError (Subset b (rel x))) ->
             (xs : List a) -> Either VerifyError (Subset (List b) (All2 rel xs))
mapChecked _ _ [] = Right (Element [] Nil2)
mapChecked rel f (x :: xs) = do
  Element y ok <- f x
  Element ys rest <- mapChecked rel f xs
  Right (Element (y :: ys) (Cons2 ok rest))

0 mappedLength : {0 a, b : Type} -> {0 rel : a -> b -> Type} -> {0 xs : List a} -> {0 ys : List b} ->
                 All2 rel xs ys -> length ys = length xs
mappedLength Nil2 = Refl
mappedLength (Cons2 _ rest) = cong S (mappedLength rest)

0 RemapSrc : (UOpId -> Maybe UOpId) -> List UOpId -> List UOpId -> Type
RemapSrc fn = All2 (\x, y => fn x = Just y)

remapSrcChecked : (fn : UOpId -> Maybe UOpId) -> (xs : List UOpId) ->
                  Either VerifyError (Subset (List UOpId) (RemapSrc fn xs))
remapSrcChecked fn = mapChecked (\x, y => fn x = Just y) $ \x =>
  case inspect (fn x) of
    Element Nothing _ => Left (ErrMissingNode x)
    Element (Just y) mapped => Right (Element y mapped)

-- Give `Split`'s proved field bindings precedence over outer substitution IDs.
resolveBranch : Bindings -> Bindings -> UOpId -> Maybe UOpId
resolveBranch sub binders u = SM.lookup u binders <|> SM.lookup u sub

data MovedNode : (0 defSub, proj : Bindings) -> (0 opLookup : UOpId -> Maybe UOpId) ->
                 (0 home : RegionId) -> (0 before, after : UOpNode) -> Type where
  Moved : {0 n : UOpNode} -> {0 newId : UOpId} -> {0 newSrc : List UOpId} ->
          (0 notProj : SM.lookup n.nodeId proj = Nothing) ->
          (0 defMapped : SM.lookup n.nodeId defSub = Just newId) ->
          (0 srcMapped : RemapSrc opLookup n.src newSrc) ->
          MovedNode defSub proj opLookup home n (relabelNode newId home n (Remapped newSrc (mappedLength srcMapped)))

moveCodeChecked : (defSub, proj : Bindings) -> (opLookup : UOpId -> Maybe UOpId) -> (home : RegionId) ->
                  (ns : List UOpNode) ->
                  Either VerifyError (Subset (List UOpNode) (All2 (\x, y => MovedNode defSub proj opLookup home x y) ns))
moveCodeChecked defSub proj opLookup home = mapChecked (\x, y => MovedNode defSub proj opLookup home x y) $ \n => do
  Element Nothing notProj <- pure (inspect (SM.lookup n.nodeId proj)) | _ => Left (ErrDuplicateNodeId n.nodeId)
  Element (Just newId) defMapped <- pure (inspect (SM.lookup n.nodeId defSub)) | _ => Left (ErrMissingNode n.nodeId)
  Element newSrc srcMapped <- remapSrcChecked opLookup n.src
  Right (Element (relabelNode newId home n (Remapped newSrc (mappedLength srcMapped)))
                 (Moved notProj defMapped srcMapped))

0 MovedBranch : {0 sid : Nat} -> {0 callId : UOpId} -> Bindings -> ExitBody sid callId -> List UOpNode -> Type
MovedBranch defSub k = All2 (\x, y => MovedNode defSub k.binders (resolveBranch defSub k.binders) k.result.term.home x y) k.code

moveBranchesChecked : {0 sid : Nat} -> {0 call : UOpId} ->
                      (defSub : Bindings) -> (ks : List (ExitBody sid call)) ->
                      Either VerifyError (Subset (List (List UOpNode)) (All2 (MovedBranch defSub) ks))
moveBranchesChecked defSub = mapChecked (MovedBranch defSub) $ \k =>
  moveCodeChecked defSub k.binders (resolveBranch defSub k.binders) k.result.term.home k.code

data RewrittenCall : (0 selfFn : FnId) -> (0 arity : Nat) -> (0 moreArgs : List UOpId) ->
                     (0 before, after : UOpNode) -> Type where
  RcKeep : {0 n : UOpNode} -> (0 notTail : (n.op /= OpTailCall) = True) ->
           RewrittenCall selfFn arity moreArgs n n
  RcTail : {0 n : UOpNode} -> {0 callee : FnId} ->
           (0 isTail : n.instr = InstTailCall callee) ->
           (0 isSelf : callee = selfFn) ->
           (0 fitsArity : length n.src = arity) ->
           RewrittenCall selfFn arity moreArgs n
             (mkTermNode n.nodeId n.home (n.src ++ moreArgs) (InstTailCall callee)).node

rewriteCallsChecked : (selfFn : FnId) -> (arity : Nat) -> (extras : List UOpId) -> (ns : List UOpNode) ->
                      Either VerifyError (Subset (List UOpNode) (All2 (\x, y => RewrittenCall selfFn arity extras x y) ns))
rewriteCallsChecked selfFn arity extras = mapChecked (\x, y => RewrittenCall selfFn arity extras x y) $ \n =>
  case inspect n.instr of
    Element (InstTailCall name) isTail =>
      case (decEq name selfFn, decNat (length n.src) arity) of
        (Yes isSelf, Yes fitsArity) =>
          Right (Element (mkTermNode n.nodeId n.home (n.src ++ extras) (InstTailCall name)).node
                         (RcTail isTail isSelf fitsArity))
        _ => Left (ErrTypeMismatch n.nodeId (TCRCallSigMismatch (MkCallTarget TailCall name)))
    _ => case inspect (n.op /= OpTailCall) of
      Element True notTail => Right (Element n (RcKeep notTail))
      Element False _ => Left (ErrTypeMismatch n.nodeId (TCRMalformed n.op))

bindRootRegion : RegionId -> List BlockArg -> List UOpId -> RegionNode -> RegionNode
bindRootRegion rootId params cells fixed =
  if fixed.rgnId == rootId
    then { args $= (++ params) } (insertBindings fixed (cells ++ fixed.stmts))
    else fixed

-- A constant returned in an arm can be scheduled in its parent. The old
-- spine and node table must lose the same definitions before moving code.
survives : SM.SortedMap UOpId a -> UOpId -> Bool
survives removed u = isNothing (SM.lookup u removed)

keptWorkerRegion : SM.SortedMap UOpId a -> RegionNode -> RegionNode
keptWorkerRegion removed r = retainBindings r (filter (survives removed) r.stmts)

exitRegionFixed : RegionNode -> List UOpId -> UOpId -> RegionNode
exitRegionFixed r rest end = { stmts $= (++ rest), term := end } r

data RegionFix : (0 sid : Nat) -> (0 call : UOpId) ->
                 (0 defSub : Bindings) ->
                 (0 removed : SM.SortedMap UOpId (Maybe (ExitBody sid call))) ->
                 (0 before, fixed : RegionNode) -> Type where
  FixExit : {0 sid : Nat} -> {0 call : UOpId} -> {0 defSub : Bindings} ->
            {0 removed : SM.SortedMap UOpId (Maybe (ExitBody sid call))} ->
            {0 r : RegionNode} -> {0 k : ExitBody sid call} ->
            {0 rest : List UOpId} -> {0 end : UOpId} ->
            (0 hit : SM.lookup r.term removed = Just (Just k)) ->
            (0 stmtsOk : RemapSrc (flip SM.lookup defSub) k.stmts rest) ->
            (0 termOk : SM.lookup k.term defSub = Just end) ->
            RegionFix sid call defSub removed r (exitRegionFixed r rest end)
  FixRemovedCon : {0 sid : Nat} -> {0 call : UOpId} -> {0 defSub : Bindings} ->
                  {0 removed : SM.SortedMap UOpId (Maybe (ExitBody sid call))} ->
                  {0 r : RegionNode} ->
                  (0 hit : SM.lookup r.term removed = Just Nothing) ->
                  RegionFix sid call defSub removed r r
  FixKeep : {0 sid : Nat} -> {0 call : UOpId} -> {0 defSub : Bindings} ->
            {0 removed : SM.SortedMap UOpId (Maybe (ExitBody sid call))} ->
            {0 r : RegionNode} ->
            (0 miss : SM.lookup r.term removed = Nothing) ->
            RegionFix sid call defSub removed r r

data RegionEdit : (0 sid : Nat) -> (0 call : UOpId) -> (0 rootId : RegionId) ->
                  (0 params : List BlockArg) -> (0 cells : List UOpId) ->
                  (0 defSub : Bindings) ->
                  (0 removed : SM.SortedMap UOpId (Maybe (ExitBody sid call))) ->
                  (0 before, after : RegionNode) -> Type where
  RegEdit : {0 sid : Nat} -> {0 call : UOpId} -> {0 rootId : RegionId} ->
            {0 params : List BlockArg} -> {0 cells : List UOpId} ->
            {0 defSub : Bindings} ->
            {0 removed : SM.SortedMap UOpId (Maybe (ExitBody sid call))} ->
            {0 r, kept, fixed : RegionNode} ->
            (0 exact : keptWorkerRegion removed r = kept) ->
            (0 fixOk : RegionFix sid call defSub removed kept fixed) ->
            RegionEdit sid call rootId params cells defSub removed r
              (bindRootRegion rootId params cells fixed)

rewriteRegionsChecked : {0 sid : Nat} -> {0 call : UOpId} ->
                        (rootId : RegionId) -> (params : List BlockArg) -> (cells : List UOpId) ->
                        (defSub : Bindings) ->
                        (removed : SM.SortedMap UOpId (Maybe (ExitBody sid call))) -> (rs : List RegionNode) ->
                        Either VerifyError (Subset (List RegionNode)
                          (All2 (\x, y => RegionEdit sid call rootId params cells defSub removed x y) rs))
rewriteRegionsChecked {sid} {call} rootId params cells defSub removed =
  mapChecked (\x, y => RegionEdit sid call rootId params cells defSub removed x y) $ \original =>
    let Element r kept = inspect (keptWorkerRegion removed original) in
    case inspect (SM.lookup r.term removed) of
      Element (Just (Just k)) hit => do
        Element rest stmtsOk <- remapSrcChecked (flip SM.lookup defSub) k.stmts
        Element (Just end) termOk <- pure (inspect (SM.lookup k.term defSub)) | _ => Left (ErrMissingNode k.term)
        Right (Element (bindRootRegion rootId params cells (exitRegionFixed r rest end))
                       (RegEdit kept (FixExit hit stmtsOk termOk)))
      Element (Just Nothing) hit => Right (Element (bindRootRegion rootId params cells r) (RegEdit kept (FixRemovedCon hit)))
      Element Nothing miss => Right (Element (bindRootRegion rootId params cells r) (RegEdit kept (FixKeep miss)))

data PackedGraph : (0 raw : FnGraph) -> (0 sites : List UOpId) ->
                   (0 packed : FnGraph) -> (0 sites' : List UOpId) -> Type where
  AlreadyDense : {0 raw : FnGraph} -> {0 sites : List UOpId} ->
                 (0 ok : isDense raw = True) -> PackedGraph raw sites raw sites
  PackedBySites : {0 raw, packed : FnGraph} -> {0 sites, sites' : List UOpId} ->
                  (0 ok : packWithSites raw sites = Right (packed, sites')) ->
                  PackedGraph raw sites packed sites'

packWorkerChecked : (raw : FnGraph) ->
                    Either DirectError (packed : FnGraph ** PackedGraph raw [] packed [])
packWorkerChecked raw with (inspect (isDense raw))
  _ | Element True ok = Right (raw ** AlreadyDense ok)
  _ | Element False _ with (inspect (packWithSites raw []))
    _ | Element (Left (Left err)) _ = Left (BrokenTransfer err)
    _ | Element (Left (Right u)) _ = Left (LostIncoming (raw.fnName ++ " missing site " ++ show u))
    _ | Element (Right (packed, [])) ok = Right (packed ** PackedBySites ok)
    _ | Element (Right (_, _ :: _)) _ = Left (LostTail raw.fnName "worker packed site count mismatch")

tailCallSteps : FnGraph -> List (Slots UOpId)
tailCallSteps fg = mapMaybe (\n => if n.op == OpTailCall then Just (slotsOf n.src) else Nothing) fg.nodes

capturedSet : Transfer -> SS.SortedSet UOpId
capturedSet tr = SS.fromList (map Builtin.fst tr.captures)

movedIds : Transfer -> List UOpId
movedIds tr = map (.nodeId) tr.literals ++ concatMap (\k => map (.nodeId) k.code) tr.branches

removedExits : (tr : Transfer) -> SM.SortedMap UOpId (Maybe (ExitBody tr.worker.sid tr.site.nodeId))
removedExits tr =
  SM.fromList (concatMap (\k => [(k.result.con.nodeId, Nothing), (k.result.term.nodeId, Just k)]) tr.branches)

keptWorkerNodes : {0 sid : Nat} -> {0 call : UOpId} ->
                  SM.SortedMap UOpId (Maybe (ExitBody sid call)) -> FnGraph -> List UOpNode
keptWorkerNodes removedMap fg = filter (survives removedMap . (.nodeId)) fg.nodes

constConCells : List UOpNode -> List UOpId
constConCells constNs = map (.nodeId) (filter (\n => n.op == OpCon) constNs)

rawWorkerGraph : FnGraph -> Ty -> List UOpNode -> List UOpNode -> List (List UOpNode) -> List RegionNode -> FnGraph
rawWorkerGraph origW retT rebuiltNs constNs blockNss rgnNs =
  { retTy := retT
  , nodes := rebuiltNs ++ constNs ++ concat blockNss
  , regions := rgnNs } origW

rawCallerGraph : Transfer -> FnId -> List UOpId -> FnGraph
rawCallerGraph tr workerFn extraArgs =
  { nodes $= (++ [(mkTermNode tr.site.nodeId tr.start.root (tr.site.src ++ extraArgs) (InstTailCall workerFn)).node]) } tr.start

record TransferDerivation (0 origCaller, origWorker, packedCaller, packedWorker : FnGraph)
                          (0 step : DirectTransferStep) where
  constructor Derived
  0 tr : Transfer
  0 sameOrigWorker : tr.worker.body = origWorker
  0 sameSite : step.beforeSite = tr.site.nodeId
  0 sameCallerId : step.callerId = origCaller.fnId
  0 sameWorkerId : step.workerId = origWorker.fnId
  0 sameSid : step.sid = tr.worker.sid
  0 root : RegionNode
  0 hasRoot : fastRootRegion origWorker = Just root
  0 steps : List (Slots UOpId)
  0 stepsOk : steps = tailCallSteps origWorker
  0 stable : Bindings
  0 stableOk : StableMap tr.site.src root.args steps (capturedSet tr) 0 SM.empty stable
  0 carry : List (UOpId, Ty)
  0 args : List UOpId
  0 params : List BlockArg
  0 extras : List UOpId
  0 curAfterCarry : Bound Definitions
  0 carrySub : Bindings
  0 carryOk : CarryBind stable tr.captures (definitionCapacity origWorker) stable
                        carry args params extras curAfterCarry carrySub
  0 curAfterFresh : Bound Definitions
  0 defSub : Bindings
  0 freshOk : FreshNodes (movedIds tr) curAfterCarry carrySub curAfterFresh defSub
  0 constants : List UOpNode
  0 constOk : All2 (\x, y => MovedNode defSub SM.empty (flip SM.lookup defSub) origWorker.root x y) tr.literals constants
  0 blocks : List (List UOpNode)
  0 blocksOk : All2 (MovedBranch defSub) tr.branches blocks
  0 removed : SM.SortedMap UOpId (Maybe (ExitBody tr.worker.sid tr.site.nodeId))
  0 removedOk : removed = removedExits tr
  0 keep : List UOpNode
  0 keepOk : keep = keptWorkerNodes removed origWorker
  0 rebuilt : List UOpNode
  0 rebuiltOk : All2 (\x, y => RewrittenCall origWorker.fnId (length root.args) extras x y) keep rebuilt
  0 cells : List UOpId
  0 cellsOk : cells = constConCells constants
  0 regions : List RegionNode
  0 regionsOk : All2 (\x, y => RegionEdit tr.worker.sid tr.site.nodeId origWorker.root params cells defSub removed x y) origWorker.regions regions
  0 workerRaw : FnGraph
  0 workerRawOk : workerRaw = rawWorkerGraph origWorker tr.start.retTy rebuilt constants blocks regions
  0 workerPacked : PackedGraph workerRaw [] packedWorker []
  0 callerRaw : FnGraph
  0 callerRawOk : callerRaw = rawCallerGraph tr origWorker.fnId args
  0 callerPacked : PackedGraph callerRaw [step.beforeSite] packedCaller [step.afterSite]

||| Sealed evidence that a direct-result transfer carried `Split` through
||| substitution, capture transport, root movement, relabeling, and dense packing.
export
data VerifiedTransfer : Type where
  MkVerifiedTransfer : (step : DirectTransferStep) ->
                       (0 origCaller, origWorker, packedCaller, packedWorker : FnGraph) ->
                       (0 derivation : TransferDerivation origCaller origWorker packedCaller packedWorker step) ->
                       VerifiedTransfer

export
(.step) : VerifiedTransfer -> DirectTransferStep
(.step) (MkVerifiedTransfer s _ _ _ _ _) = s

-- The only outputs of a successful plan are a tail transfer and the
-- worker's branch bodies. The intermediate result has no value slot.
lower : (orig : FnGraph) -> (tr : Transfer) ->
        Either DirectError (callerAfter : FnGraph ** workerAfter : FnGraph ** VerifiedTransfer)
lower origCaller tr =
  case inspect tr.worker.body of
    Element g gEq =>
      case inspect (fastRootRegion g) of
        Element Nothing _ => Left (inFn g (ErrMissingRegion g.root))
        Element (Just root) hasRoot =>
          case inspect (tailCallSteps g) of
            Element steps stepsEq =>
              case buildStable (length root.args) (slotsOf tr.site.src) Refl
                               (slotsOf root.args) Refl steps (capturedSet tr) 0 SM.empty of
                (stable ** stableOk) => do
                  -- An invariant argument already names the capture inside
                  -- the worker. Extend that substitution with fresh arguments.
                  MkCarryResult carry args params extras curAfterCarry carrySub carryOk <-
                    mapFst (inFn g) (buildCarry stable tr.captures (definitionCapacity g) stable)
                  (curAfterFresh ** defSub ** freshOk) <-
                    mapFst (inFn g) (buildFreshNodes (movedIds tr) curAfterCarry carrySub)
                  Element constants constOk <-
                    mapFst (inFn g) (moveCodeChecked defSub SM.empty (flip SM.lookup defSub) g.root tr.literals)
                  Element blocks blocksOk <-
                    mapFst (inFn g) (moveBranchesChecked defSub tr.branches)
                  case inspect (removedExits tr) of
                    Element removed removedEq =>
                      case inspect (keptWorkerNodes removed g) of
                        Element keep keepEq => do
                          Element rebuilt rebuiltOk <-
                            mapFst (inFn g) (rewriteCallsChecked g.fnId (length root.args) extras keep)
                          case inspect (constConCells constants) of
                            Element cells cellsEq => do
                              Element regions regionsOk <-
                                mapFst (inFn g) (rewriteRegionsChecked g.root params cells defSub removed g.regions)
                              case inspect (rawWorkerGraph g tr.start.retTy rebuilt constants blocks regions) of
                                Element workerRaw workerRawEq => do
                                  (packedWorker ** workerPacked) <- packWorkerChecked workerRaw
                                  case inspect (rawCallerGraph tr g.fnId args) of
                                    Element callerRaw callerRawEq => do
                                      when (callerRaw.fnId /= origCaller.fnId) (Left (LostTail origCaller.fnName "lowered caller changed fnId"))
                                      (packedCaller ** afterId ** callerPacked) <- packCallerSiteChecked callerRaw tr.site.nodeId origCaller.fnName
                                      when (packedCaller.fnId /= origCaller.fnId) (Left (LostTail origCaller.fnName "packed caller changed fnId"))
                                      Right (packedCaller ** packedWorker **
                                             MkVerifiedTransfer
                                               (MkDirectTransferStep origCaller.fnId g.fnId origCaller.fnName g.fnName tr.worker.sid tr.site.nodeId afterId)
                                               origCaller g packedCaller packedWorker
                                               (Derived tr gEq Refl Refl Refl Refl root hasRoot steps (sym stepsEq) stable stableOk
                                                        carry args params extras curAfterCarry carrySub carryOk
                                                        curAfterFresh defSub freshOk
                                                        constants constOk blocks blocksOk
                                                        removed (sym removedEq) keep (sym keepEq) rebuilt rebuiltOk
                                                        cells (sym cellsEq) regions regionsOk
                                                        workerRaw (sym workerRawEq) workerPacked
                                                        callerRaw (sym callerRawEq) callerPacked))
  where
    inFn : FnGraph -> VerifyError -> DirectError
    inFn fg = BrokenTransfer . ErrInFunction fg.fnName

    packCallerSiteChecked : (preNorm : FnGraph) -> (siteId : UOpId) -> (fnName : String) ->
                            Either DirectError (packed : FnGraph ** afterId : UOpId **
                              PackedGraph preNorm [siteId] packed [afterId])
    packCallerSiteChecked preNorm siteId fnName with (inspect (isDense preNorm))
      _ | Element True ok = Right (preNorm ** siteId ** AlreadyDense ok)
      _ | Element False _ with (inspect (packWithSites preNorm [siteId]))
        _ | Element (Left (Left err)) _ = Left (BrokenTransfer err)
        _ | Element (Left (Right u)) _ = Left (LostIncoming (fnName ++ " missing site " ++ show u))
        _ | Element (Right (packed, [afterId])) ok = Right (packed ** afterId ** PackedBySites ok)
        _ | Element (Right _) _ = Left (LostTail "direct-results" "packed site count mismatch")

-- A framed observation keeps its scalar interface. A transfer must remain a tail edge.
public export
data ReturnLaw = TransferFields Nat | ObserveAs Ty FoldForm
public export
Footprint : Type
Footprint = SM.SortedMap FnId (String, ReturnLaw)

record Changes where
  constructor Changed
  bodies      : SM.SortedMap FnId FnGraph
  obligations : Footprint
  steps       : List VerifiedTransfer

buildRouteDelta : SM.SortedMap FnId FnGraph -> (fs : List FnGraph) ->
                  (outFns : List FnGraph ** DeltaRow fs outFns)
buildRouteDelta _ [] = ([] ** DeltaNil)
buildRouteDelta bodies (f :: fs) =
  let (ys ** tl) = buildRouteDelta bodies fs in
  case SM.lookup f.fnId bodies of
    Nothing => (f :: ys ** DeltaKeep tl)
    Just g  => (g :: ys ** DeltaReplace tl)

finishRoute : (base : UIRModule) -> (outMod : UIRModule) ->
              DeltaRow base.fns outMod.fns -> (0 sameRoots : outMod.roots = base.roots) ->
              Footprint -> List VerifiedTransfer ->
              ((output : Demands) -> Footprint -> List VerifiedTransfer ->
               DeltaRow base.fns (demandProgram output).fns ->
               (0 same : (demandProgram output).roots = base.roots) -> a) -> a
finishRoute base outMod delta sameRoots obs steps finish =
  finish (observeCalls outMod) obs steps
         (replace {p = \fs => DeltaRow base.fns fs} (sym (cong (.fns) (callsGraph outMod))) delta)
         (trans (cong (.roots) (callsGraph outMod)) sameRoots)

export
routeDirect : (demands : Demands) ->
              ((output : Demands) -> Footprint -> List VerifiedTransfer ->
               DeltaRow (demandProgram demands).fns (demandProgram output).fns ->
               (0 same : (demandProgram output).roots = (demandProgram demands).roots) -> a) ->
              Either DirectError (Maybe a)
routeDirect demands finish = do
  let m = demandProgram demands
      workers = SM.fromList (mapMaybe candidate m.fns)
  if null workers then pure Nothing else do
    -- A frame split would replace the promised transfer with a dispatcher call.
    let groups = nonTailGroups m
        framed = SS.fromList (map fst groups)
        eligible = \g => not (SS.contains g.fnId framed) && not (isGpuKernelFn g)
        direct = foldl (\ws, (fn, _) => SM.delete fn ws) workers groups
    changes <- foldlM (\acc, g => if eligible g then process direct g acc else Right acc)
                      (Changed SM.empty SM.empty []) m.fns
    if null changes.obligations then pure Nothing
      else case buildRouteDelta changes.bodies (demandProgram demands).fns of
        (outFns ** delta) =>
          pure (Just (finishRoute (demandProgram demands)
                                  (MkUIRModule (demandProgram demands).roots (demandProgram demands).nextFn
                                               (demandProgram demands).sums (demandProgram demands).closures outFns)
                                  delta Refl changes.obligations (reverse changes.steps) finish))
  where
    candidate : FnGraph -> Maybe (FnId, Producer)
    candidate f = if soleConsumer demands f.fnId then (f.fnId,) <$> producer f else Nothing

    siteAt : Changes -> FnGraph -> (UOpNode, Producer) -> Maybe Transfer
    siteAt done original (n, p) = do
      guard (isNothing (SM.lookup p.body.fnId done.bodies))
      let g = fromMaybe original (SM.lookup original.fnId done.bodies)
          safe = not . isStrictlyLinearTy
      guard (n.ty == p.body.retTy && n.ty /= g.retTy && safe n.ty)
      t <- plan g n p
      guard (all (safe . snd) t.captures && all (safe . (.ty)) t.literals &&
             all (\k => not (any (allocatesResultCell p.sid) k.code)) t.branches)
      pure t

    process : SM.SortedMap FnId Producer -> FnGraph -> Changes -> Either DirectError Changes
    process workers g done =
      case SM.lookup g.fnId done.bodies of
        Just _  => Right done
        Nothing => case fastRootRegion g of
          Nothing => Right done
          Just root =>
            let select : UOpNode -> Maybe (UOpId, UOpNode, Producer)
                select = \n => do
                  InstCall j <- pure n.instr | _ => Nothing
                  guard (n.home == g.root)
                  (\worker => (n.nodeId, n, worker)) <$> SM.lookup j workers
                calls = SM.fromList (mapMaybe select g.nodes)
            in if null calls then Right done else do
              let findFirst : List UOpId -> Either DirectError (Maybe (callerAfter : FnGraph ** workerAfter : FnGraph ** VerifiedTransfer))
                  findFirst [] = Right Nothing
                  findFirst (u :: us) = case SM.lookup u calls >>= siteAt done g of
                    Nothing => findFirst us
                    Just t => Just <$> lower g t
              Just (packedCaller ** workerAfter ** verified) <- findFirst (reverse root.stmts) | Nothing => Right done
              let synced = verified.step
                  fs = SM.insert g.fnId packedCaller (SM.insert synced.workerId workerAfter done.bodies)
                  obs = SM.insert synced.workerId (synced.workerName, TransferFields synced.sid) done.obligations
              Right (Changed fs obs (verified :: done.steps))
