-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Certify all promised transfer edges in one scan per side of the edit.
module UOp.Pass.DirectResult.Certificate

import Concurrent.Parallel
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedMap as SM
import Decidable.Equality
import UOp.Arena
import UOp.ExtSym
import UOp.Pass.DirectResult.Transfer
import UOp.Pass.Inline.Graph
import UOp.Proofs.Eval
import UOp.Typed
import UOp.Types

%default total

0 eqIdTrue : (a, b : Id space) -> (a == b) = True -> a = b
eqIdTrue a b eq = ordinalInjective (UOp.SumIndex.natEqSound a.ordinal b.ordinal eq)

public export
record WorkerExpect where
  constructor MkWorkerExpect
  callerId   : FnId
  workerId   : FnId
  sid        : Nat
  beforeSite : UOpId
  afterSite  : UOpId

decEqWorkerExpect : (a, b : WorkerExpect) -> Dec (a = b)
decEqWorkerExpect (MkWorkerExpect c1 w1 s1 b1 a1) (MkWorkerExpect c2 w2 s2 b2 a2) =
  case (decEq c1 c2, decEq w1 w2, decEq s1 s2, decEq b1 b2, decEq a1 a2) of
    (Yes Refl, Yes Refl, Yes Refl, Yes Refl, Yes Refl) => Yes Refl
    (No neq, _, _, _, _) => No (\case Refl => neq Refl)
    (_, No neq, _, _, _) => No (\case Refl => neq Refl)
    (_, _, No neq, _, _) => No (\case Refl => neq Refl)
    (_, _, _, No neq, _) => No (\case Refl => neq Refl)
    (_, _, _, _, No neq) => No (\case Refl => neq Refl)

expectOf : DirectTransferStep -> WorkerExpect
expectOf st = MkWorkerExpect st.callerId st.workerId st.sid st.beforeSite st.afterSite

public export
0 BeforeCall : FnGraph -> UOpNode -> CallTarget -> Maybe WorkerExpect -> Type
BeforeCall _ _ _ Nothing = ()
BeforeCall fg nd ct (Just exp) = Either (fg.fnId = exp.workerId, ct.kind = TailCall)
                                       (fg.fnId = exp.callerId, nd.nodeId = exp.beforeSite, ct.kind = DirectCall)

public export
0 AfterCall : CallTarget -> Maybe WorkerExpect -> Type
AfterCall _ Nothing = ()
AfterCall ct (Just _) = ct.kind = TailCall

public export
0 BatchBeforeNodeOk : SM.SortedMap FnId WorkerExpect -> FnGraph -> UOpNode -> Type
BatchBeforeNodeOk wm fg nd =
  case directCall nd of
    Nothing => ()
    Just ct => BeforeCall fg nd ct (SM.lookup ct.callee wm)

public export
0 BatchAfterNodeOk : SM.SortedMap FnId WorkerExpect -> FnGraph -> UOpNode -> Type
BatchAfterNodeOk wm fg nd =
  case directCall nd of
    Nothing => ()
    Just ct => AfterCall ct (SM.lookup ct.callee wm)

public export
0 AllocOkNode : Maybe WorkerExpect -> UOpNode -> Type
AllocOkNode Nothing = \_ => ()
AllocOkNode (Just exp) = NotAllocatesSum exp.sid

public export
0 BatchNoAllocOk : SM.SortedMap FnId WorkerExpect -> FnGraph -> Type
BatchNoAllocOk wm fg = All (AllocOkNode (SM.lookup fg.fnId wm)) fg.nodes

export
0 batchToNoOtherCallNode : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                           {0 st : DirectTransferStep} ->
                           {0 fg : FnGraph} -> {0 nd : UOpNode} ->
                           SM.lookup st.workerId wm = Just (expectOf st) ->
                           BatchBeforeNodeOk wm fg nd ->
                           NoOtherCallToNode st.workerId st.callerId st.beforeSite fg nd
batchToNoOtherCallNode {wm} {st} {nd} lk h with (directCall nd)
  _ | Nothing = ()
  _ | Just ct with (ct.callee == st.workerId) proof eqB
    _ | False = ()
    _ | True  =
      let 0 eqM : (SM.lookup ct.callee wm = Just (expectOf st))
          eqM = trans (cong (\c => SM.lookup c wm) (eqIdTrue ct.callee st.workerId eqB)) lk
      in replace {p = BeforeCall fg nd ct} eqM h

export
0 batchToNoOtherCall : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                       {0 st : DirectTransferStep} ->
                       {0 fns : List FnGraph} ->
                       SM.lookup st.workerId wm = Just (expectOf st) ->
                       All (\fg => All (BatchBeforeNodeOk wm fg) fg.nodes) fns ->
                       All (\fg => All (NoOtherCallToNode st.workerId st.callerId st.beforeSite fg) fg.nodes) fns
batchToNoOtherCall _ [] = []
batchToNoOtherCall lk (x :: xs) = All.mapProperty (batchToNoOtherCallNode lk) x :: batchToNoOtherCall lk xs

export
0 batchToAfterTailNode : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                       {0 st : DirectTransferStep} ->
                       {0 fg : FnGraph} -> {0 nd : UOpNode} ->
                       SM.lookup st.workerId wm = Just (expectOf st) ->
                       BatchAfterNodeOk wm fg nd ->
                       OnlyTailCallToNode st.workerId fg nd
batchToAfterTailNode {wm} {st} {nd} lk h with (directCall nd)
  _ | Nothing = ()
  _ | Just ct with (ct.callee == st.workerId) proof eqB
    _ | False = ()
    _ | True  =
      let 0 eqM : (SM.lookup ct.callee wm = Just (expectOf st))
          eqM = trans (cong (\c => SM.lookup c wm) (eqIdTrue ct.callee st.workerId eqB)) lk
      in replace {p = AfterCall ct} eqM h

export
0 batchToAfterTail : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                   {0 st : DirectTransferStep} ->
                   {0 fns : List FnGraph} ->
                   SM.lookup st.workerId wm = Just (expectOf st) ->
                   All (\fg => All (BatchAfterNodeOk wm fg) fg.nodes) fns ->
                   All (\fg => All (OnlyTailCallToNode st.workerId fg) fg.nodes) fns
batchToAfterTail _ [] = []
batchToAfterTail lk (x :: xs) = All.mapProperty (batchToAfterTailNode lk) x :: batchToAfterTail lk xs

export
0 batchToNoFreshAlloc : {0 wm : SM.SortedMap FnId WorkerExpect} ->
                      {0 st : DirectTransferStep} ->
                      {0 wa : FnGraph} -> {0 fns : List FnGraph} ->
                      wa.fnId = st.workerId ->
                      SM.lookup st.workerId wm = Just (expectOf st) ->
                      All (\fg => BatchNoAllocOk wm fg) fns ->
                      Elem wa fns ->
                      NoFreshSumAlloc st.sid wa
batchToNoFreshAlloc {wm} {st} {wa} eqId lk (h :: _) Here =
  let 0 eqM : (SM.lookup wa.fnId wm = Just (expectOf st))
      eqM = trans (cong (\f => SM.lookup f wm) eqId) lk
  in replace {p = \m => All (AllocOkNode m) wa.nodes} eqM h
batchToNoFreshAlloc eqId lk (_ :: hs) (There el) = batchToNoFreshAlloc eqId lk hs el

export
0 notElemFromMap : {0 xs : List FnId} -> {0 x : FnId} -> {0 v : Type} ->
                 {0 m : SM.SortedMap FnId v} -> {0 val : v} ->
                 All (\r => SM.lookup r m = Nothing) xs ->
                 SM.lookup x m = Just val ->
                 Not (Elem x xs)
notElemFromMap (h :: _)  lk Here      = absurd (trans (sym h) lk)
notElemFromMap (_ :: hs) lk (There el) = notElemFromMap hs lk el

-- Collect membership evidence during the single module scan.
public export
record LocatedFn (0 fns : List FnGraph) where
  constructor MkLocatedFn
  fn      : FnGraph
  0 inFns : Elem fn fns

public export
record LocatedSite (0 fns : List FnGraph) (0 kind : CallKind) where
  constructor MkLocatedSite
  owner      : FnGraph
  node       : UOpNode
  callee     : FnId
  0 ownerIn  : Elem owner fns
  0 nodeIn   : Elem node owner.nodes
  0 callEq   : directCall node = Just (MkCallTarget kind callee)

public export
record TransferStepCert (0 before, after : UIRModule)
                        (0 wm : SM.SortedMap FnId WorkerExpect)
                        (0 st : DirectTransferStep) where
  constructor MkTransferStepCert
  0 workerKeyEq    : SM.lookup st.workerId wm = Just (expectOf st)
  0 distinctFns    : Not (st.callerId = st.workerId)
  0 workerBefore   : FnGraph
  0 workerAfter    : FnGraph
  0 callerBefore   : FnGraph
  0 callerAfter    : FnGraph
  0 obsNode        : UOpNode
  0 tailNode       : UOpNode
  0 workerBIn      : Elem workerBefore before.fns
  0 workerBId      : workerBefore.fnId = st.workerId
  0 workerAIn      : Elem workerAfter after.fns
  0 workerAId      : workerAfter.fnId = st.workerId
  0 callerBIn      : Elem callerBefore before.fns
  0 callerBId      : callerBefore.fnId = st.callerId
  0 callerAIn      : Elem callerAfter after.fns
  0 callerAId      : callerAfter.fnId = st.callerId
  0 callerOrigEq   : st.callerOrig = callerBefore
  0 callerPackedEq : st.callerPacked = callerAfter
  0 obsNodeIn      : Elem obsNode callerBefore.nodes
  0 obsSiteEq      : obsNode.nodeId = st.beforeSite
  0 obsCallEq      : directCall obsNode = Just (MkCallTarget DirectCall st.workerId)
  0 tailNodeIn     : Elem tailNode callerAfter.nodes
  0 tailSiteEq     : tailNode.nodeId = st.afterSite
  0 tailCallEq     : directCall tailNode = Just (MkCallTarget TailCall st.workerId)
  0 packedSite     : DensePackedSite st.callerPrePack callerAfter st.beforeSite st.afterSite
  0 callerSpecsEq  : RootParamSpecs callerAfter = RootParamSpecs callerBefore
  0 rootRetFixed   : callerAfter.retTy = callerBefore.retTy
  0 workerOldSum   : workerBefore.retTy = TSum st.sid
  0 workerNewRet   : workerAfter.retTy = callerBefore.retTy
  0 workerNotSum   : (workerAfter.retTy == TSum st.sid) = False

-- Sealed single-pass batch certificate with positive Elem membership in `before`/`after`.
-- Runtime cost: O(|M_before| log T + |M_after| log T + T log T).
export
data DirectTransferBatch : (0 before, after : UIRModule) -> (0 steps : List DirectTransferStep) -> Type where
  MkDirectTransferBatch :
    (0 wm : SM.SortedMap FnId WorkerExpect) ->
    (0 beforeRootsOk : All (\r => SM.lookup r wm = Nothing) (forget before.roots)) ->
    (0 afterRootsOk  : All (\r => SM.lookup r wm = Nothing) (forget after.roots)) ->
    (0 beforeAll     : All (\fg => All (BatchBeforeNodeOk wm fg) fg.nodes) before.fns) ->
    (0 afterAll      : All (\fg => All (BatchAfterNodeOk wm fg) fg.nodes) after.fns) ->
    (0 noAllocAll    : All (\fg => BatchNoAllocOk wm fg) after.fns) ->
    (0 stepCerts     : All (\step => TransferStepCert before after wm step) steps) ->
    DirectTransferBatch before after steps

public export
data DistinctFnIds : List FnGraph -> Type where
  DFNil  : DistinctFnIds []
  DFCons : {0 f : FnGraph} -> {0 fs : List FnGraph} ->
           (0 fresh : All (\g => Not (g.fnId = f.fnId)) fs) ->
           DistinctFnIds fs -> DistinctFnIds (f :: fs)

0 eqIdSelf : (x : Id space) -> (x == x) = True
eqIdSelf x = UOp.SumIndex.natEqSelf x.ordinal

0 eqIdFalse : (x, y : Id space) -> Not (x = y) -> (x == y) = False
eqIdFalse x y neq = UOp.SumIndex.natNeqBoolFalse x.ordinal y.ordinal (\h => neq (ordinalInjective h))

export
0 findUniqueFn : (fs : List FnGraph) -> DistinctFnIds fs -> (f : FnGraph) -> Elem f fs ->
                 (rid : FnId) -> f.fnId = rid -> find (\g => g.fnId == rid) fs = Just f
findUniqueFn [] _ _ el _ _ = absurd el
findUniqueFn (x :: xs) (DFCons _ _) x Here rid eq with (x.fnId == rid) proof cmp
  _ | True  = Refl
  _ | False = absurd (trans (sym (rewrite eq in eqIdSelf rid)) cmp)
findUniqueFn (x :: xs) (DFCons fresh rest) f (There el) rid eq =
  let 0 neq : Not (f.fnId = x.fnId)
      neq = indexAll el fresh
      0 xNeq : Not (x.fnId = rid)
      xNeq = \h => neq (trans eq (sym h))
      0 xFalse : (x.fnId == rid) = False
      xFalse = eqIdFalse x.fnId rid xNeq
  in rewrite xFalse in findUniqueFn xs rest f el rid eq

0 justInj' : {0 a : Type} -> {0 x, y : a} -> Just x = Just y -> x = y
justInj' Refl = Refl

export
0 fnEqByUniqueId : {0 fns : List FnGraph} -> {0 f1, f2 : FnGraph} -> {0 fid : FnId} ->
                   DistinctFnIds fns ->
                   Elem f1 fns -> f1.fnId = fid ->
                   Elem f2 fns -> f2.fnId = fid ->
                   f1 = f2
fnEqByUniqueId uniq el1 id1 el2 id2 =
  justInj' (trans (sym (findUniqueFn _ uniq f1 el1 fid id1))
                  (findUniqueFn _ uniq f2 el2 fid id2))

export
0 batchToSoleObserver : {0 before, after : UIRModule} -> {0 steps : List DirectTransferStep} ->
                        {0 st : DirectTransferStep} ->
                        (0 uniqBefore : DistinctFnIds before.fns) ->
                        (0 inSteps : Elem st steps) ->
                        DirectTransferBatch before after steps ->
                        SoleObserver before st.callerId st.workerId st.beforeSite
batchToSoleObserver uniqBefore inSteps (MkDirectTransferBatch _ bRoots _ bAll _ _ certs) =
  let 0 cert = indexAll inSteps certs
      0 notRoot = notElemFromMap bRoots cert.workerKeyEq
      0 cHit = findUniqueFn before.fns uniqBefore cert.callerBefore cert.callerBIn st.callerId cert.callerBId
      0 wHit = findUniqueFn before.fns uniqBefore cert.workerBefore cert.workerBIn st.workerId cert.workerBId
      0 uniq = batchToNoOtherCall cert.workerKeyEq bAll
  in MkSoleObserver cert.distinctFns notRoot
       (cert.callerBefore ** cert.obsNode ** (cHit, cert.obsNodeIn, cert.obsSiteEq, cert.obsCallEq))
       (cert.workerBefore ** wHit)
       uniq

export
0 batchToTailTransferEdge : {0 before, after : UIRModule} -> {0 steps : List DirectTransferStep} ->
                            {0 st : DirectTransferStep} ->
                            (0 uniqAfter : DistinctFnIds after.fns) ->
                            (0 inSteps : Elem st steps) ->
                            DirectTransferBatch before after steps ->
                            TailTransferEdge after st.callerId st.workerId st.afterSite
batchToTailTransferEdge uniqAfter inSteps (MkDirectTransferBatch _ _ aRoots _ aAll _ certs) =
  let 0 cert = indexAll inSteps certs
      0 notRoot = notElemFromMap aRoots cert.workerKeyEq
      0 cHit = findUniqueFn after.fns uniqAfter cert.callerAfter cert.callerAIn st.callerId cert.callerAId
      0 wHit = findUniqueFn after.fns uniqAfter cert.workerAfter cert.workerAIn st.workerId cert.workerAId
      0 allTail = batchToAfterTail cert.workerKeyEq aAll
  in MkTailTransferEdge notRoot
       (cert.callerAfter ** cert.tailNode ** (cHit, cert.tailNodeIn, cert.tailSiteEq, cert.tailCallEq))
       (cert.workerAfter ** wHit)
       allTail

decEqCallKind : (a, b : CallKind) -> Dec (a = b)
decEqCallKind DirectCall DirectCall = Yes Refl
decEqCallKind TailCall   TailCall   = Yes Refl
decEqCallKind DirectCall TailCall   = No (\case Refl impossible)
decEqCallKind TailCall   DirectCall = No (\case Refl impossible)

checkRootParamSpecs : (ca, cb : FnGraph) ->
                      Either DirectError (Subset () (\_ => RootParamSpecs ca = RootParamSpecs cb))
checkRootParamSpecs ca cb with (ca.rootArgs) | (cb.rootArgs)
  _ | Just xs | Just ys = case argumentAgreement xs ys of
    EYes eq => Right (Element () (cong Just eq))
    ENo _   => Left (LostResult ca.fnName cb.retTy ca.retTy)
  _ | Nothing | _ = Left (BrokenTransfer (ErrInFunction ca.fnName (ErrMissingRegion ca.root)))
  _ | _ | Nothing = Left (BrokenTransfer (ErrInFunction cb.fnName (ErrMissingRegion cb.root)))

checkAllE : {0 p : a -> Type} ->
            ((x : a) -> Either DirectError (Subset () (\_ => p x))) ->
            (xs : List a) -> Either DirectError (Subset () (\_ => All p xs))
checkAllE _ [] = Right (Element () [])
checkAllE f (x :: xs) = do
  Element () px <- f x
  Element () ps <- checkAllE f xs
  Right (Element () (px :: ps))

buildWorkerMap : List DirectTransferStep -> Either DirectError (SM.SortedMap FnId WorkerExpect)
buildWorkerMap = foldlM (\wm, st =>
  if isJust (SM.lookup st.workerId wm)
     then Left (LostIncoming st.workerName)
     else Right (SM.insert st.workerId (expectOf st) wm)) SM.empty

checkNotInWorkerMap : (wm : SM.SortedMap FnId WorkerExpect) -> (rs : List FnId) ->
                      Either DirectError (Subset () (\_ => All (\r => SM.lookup r wm = Nothing) rs))
checkNotInWorkerMap _ [] = Right (Element () [])
checkNotInWorkerMap wm (r :: rs) with (SM.lookup r wm) proof lk
  _ | Just _  = Left (LostWorker ("root#" ++ show r))
  _ | Nothing = do
    Element () rest <- checkNotInWorkerMap wm rs
    Right (Element () (lk :: rest))

insertFirst : Ord k => k -> v -> SM.SortedMap k v -> SM.SortedMap k v
insertFirst k v m = if isJust (SM.lookup k m) then m else SM.insert k v m

checkBeforeNode : {0 allFns : List FnGraph} ->
                  (wm : SM.SortedMap FnId WorkerExpect) -> (fg : FnGraph) ->
                  (0 ownerIn : Elem fg allFns) -> Maybe WorkerExpect ->
                  (obs : SM.SortedMap FnId (LocatedSite allFns DirectCall)) ->
                  (nd : UOpNode) -> (0 ndIn : Elem nd fg.nodes) ->
                  Either DirectError (SM.SortedMap FnId (LocatedSite allFns DirectCall),
                    Subset () (\_ => BatchBeforeNodeOk wm fg nd))
checkBeforeNode wm fg ownerIn _ obs nd ndIn with (directCall nd) proof dc
  _ | Nothing = Right (obs, Element () ())
  _ | Just ct with (SM.lookup ct.callee wm)
    _ | Nothing  = Right (obs, Element () ())
    _ | Just exp = case (decEq fg.fnId exp.workerId, decEqCallKind ct.kind TailCall) of
      (Yes eqSelf, Yes eqTail) => Right (obs, Element () (Left (eqSelf, eqTail)))
      _ => case (decEq fg.fnId exp.callerId, decEq nd.nodeId exp.beforeSite, decEqCallKind ct.kind DirectCall) of
        (Yes eqC, Yes eqS, Yes eqK) =>
          let 0 callEq : (directCall nd = Just (MkCallTarget DirectCall ct.callee))
              callEq = case ct of MkCallTarget _ _ => rewrite dc in rewrite eqK in Refl
          in Right (insertFirst ct.callee (MkLocatedSite fg nd ct.callee ownerIn ndIn callEq) obs,
                    Element () (Right (eqC, eqS, eqK)))
        _ => Left (LostIncoming fg.fnName)

checkNotAllocNode : (sid : Nat) -> (fnName : String) -> (nd : UOpNode) ->
                    Either DirectError (Subset () (\_ => NotAllocatesSum sid nd))
checkNotAllocNode sid fnName nd with (nodeAllocatesSum sid nd.instr)
  _ | False = Right (Element () Refl)
  _ | True  = Left (RebuiltSum fnName sid)

checkAllocOpt : (mExp : Maybe WorkerExpect) -> (fnName : String) -> (nd : UOpNode) ->
                Either DirectError (Subset () (\_ => AllocOkNode mExp nd))
checkAllocOpt Nothing    _      _  = Right (Element () ())
checkAllocOpt (Just exp) fnName nd = checkNotAllocNode exp.sid fnName nd

checkAfterNode : {0 allFns : List FnGraph} ->
                 (wm : SM.SortedMap FnId WorkerExpect) -> (fg : FnGraph) ->
                 (0 ownerIn : Elem fg allFns) ->
                 (mExp : Maybe WorkerExpect) ->
                 (tails : SM.SortedMap FnId (LocatedSite allFns TailCall)) ->
                 (nd : UOpNode) -> (0 ndIn : Elem nd fg.nodes) ->
                 Either DirectError (SM.SortedMap FnId (LocatedSite allFns TailCall),
                   Subset () (\_ => (BatchAfterNodeOk wm fg nd, AllocOkNode mExp nd)))
checkAfterNode wm fg ownerIn mExp tails nd ndIn = do
  Element () aOk <- checkAllocOpt mExp fg.fnName nd
  checkCall tails aOk
  where
    checkCall : (tails : SM.SortedMap FnId (LocatedSite allFns TailCall)) ->
                (0 aOk : AllocOkNode mExp nd) ->
                Either DirectError (SM.SortedMap FnId (LocatedSite allFns TailCall),
                  Subset () (\_ => (BatchAfterNodeOk wm fg nd, AllocOkNode mExp nd)))
    checkCall ts aOk with (directCall nd) proof dc
      _ | Nothing = Right (ts, Element () ((), aOk))
      _ | Just ct with (SM.lookup ct.callee wm)
        _ | Nothing  = Right (ts, Element () ((), aOk))
        _ | Just exp = case decEqCallKind ct.kind TailCall of
          No _ => Left (LostTail fg.fnName (show ct.callee))
          Yes eqK =>
            let ts1 = if fg.fnId == exp.callerId && nd.nodeId == exp.afterSite
                        then let 0 callEq : (directCall nd = Just (MkCallTarget TailCall ct.callee))
                                 callEq = case ct of MkCallTarget _ _ => rewrite dc in rewrite eqK in Refl
                             in insertFirst ct.callee (MkLocatedSite fg nd ct.callee ownerIn ndIn callEq) ts
                        else ts
            in Right (ts1, Element () (eqK, aOk))

-- Visit a function and its nodes with membership in the original spine.
-- The two sides use the same scan but admit different call edges.
Sites : (0 fs : List FnGraph) -> (0 k : CallKind) -> Type
Sites fs k = SM.SortedMap FnId (LocatedSite fs k)

scanTransfers : {0 k : CallKind} ->
                (wm : SM.SortedMap FnId WorkerExpect) -> (fs : List FnGraph) ->
                (0 valid : FnGraph -> Maybe WorkerExpect -> UOpNode -> Type) ->
                ((fg : FnGraph) -> (0 ownerIn : Elem fg fs) -> (worker : Maybe WorkerExpect) ->
                  Sites fs k -> (nd : UOpNode) -> (0 ndIn : Elem nd fg.nodes) ->
                  Either DirectError (Sites fs k, Subset () (\_ => valid fg worker nd))) ->
                Either DirectError (SM.SortedMap FnId (LocatedFn fs), Sites fs k,
                  Subset () (\_ => All (\fg => All (valid fg (SM.lookup fg.fnId wm)) fg.nodes) fs))
scanTransfers wm fs valid check = scanFns SM.empty SM.empty fs id
  where
    scanNodes : (fg : FnGraph) -> (0 ownerIn : Elem fg fs) -> (worker : Maybe WorkerExpect) ->
                Sites fs k -> (ns : List UOpNode) ->
                (0 liftNd : {0 x : UOpNode} -> Elem x ns -> Elem x fg.nodes) ->
                Either DirectError (Sites fs k, Subset () (\_ => All (valid fg worker) ns))
    scanNodes _ _ _ sites [] _ = Right (sites, Element () [])
    scanNodes fg ownerIn worker sites (nd :: ns) liftNd = do
      (sites1, Element () ok) <- check fg ownerIn worker sites nd (liftNd Here)
      (sites2, Element () rest) <- scanNodes fg ownerIn worker sites1 ns (\el => liftNd (There el))
      Right (sites2, Element () (ok :: rest))

    scanFns : SM.SortedMap FnId (LocatedFn fs) -> Sites fs k -> (gs : List FnGraph) ->
                (0 liftFn : {0 x : FnGraph} -> Elem x gs -> Elem x fs) ->
                Either DirectError (SM.SortedMap FnId (LocatedFn fs), Sites fs k,
                  Subset () (\_ => All (\fg => All (valid fg (SM.lookup fg.fnId wm)) fg.nodes) gs))
    scanFns workers sites [] _ = Right (workers, sites, Element () [])
    scanFns workers sites (fg :: gs) liftFn = do
      let 0 fgIn = liftFn Here
          next = if isJust (SM.lookup fg.fnId wm) then insertFirst fg.fnId (MkLocatedFn fg fgIn) workers else workers
      (sites1, Element () ok) <- scanNodes fg fgIn (SM.lookup fg.fnId wm) sites fg.nodes id
      (workers2, sites2, Element () rest) <- scanFns next sites1 gs (\el => liftFn (There el))
      Right (workers2, sites2, Element () (ok :: rest))

lookupMapChecked : (k : FnId) -> (m : SM.SortedMap FnId a) -> DirectError ->
                   Either DirectError (v : a ** SM.lookup k m = Just v)
lookupMapChecked k m err with (SM.lookup k m) proof lk
  _ | Nothing = Left err
  _ | Just v  = Right (v ** Refl)

checkIdEq : (got, want : Id space) -> DirectError -> Either DirectError (Subset () (\_ => got = want))
checkIdEq got want err = case decEq got want of
  Yes eq => Right (Element () eq)
  No _   => Left err

notInFns : (fn : FnId) -> (fs : List FnGraph) ->
           Either DirectError (Subset () (\_ => All (\g => Not (g.fnId = fn)) fs))
notInFns _ [] = Right (Element () [])
notInFns fn (g :: gs) = case decEq g.fnId fn of
  Yes _ => Left (LostWorker g.fnName)
  No neq => do
    Element () rest <- notInFns fn gs
    Right (Element () (neq :: rest))

checkDistinctFnIds : (fs : List FnGraph) -> Either DirectError (Subset () (\_ => DistinctFnIds fs))
checkDistinctFnIds [] = Right (Element () DFNil)
checkDistinctFnIds (f :: fs) = do
  Element () fresh <- notInFns f.fnId fs
  Element () rest <- checkDistinctFnIds fs
  Right (Element () (DFCons fresh rest))

checkAllBounds : {0 p : a -> Type} -> {0 q : a -> Type} ->
                 ((x : a) -> (0 px : p x) -> Either DirectError (Subset () (\_ => q x))) ->
                 (xs : List a) -> (0 ps : All p xs) ->
                 Either DirectError (Subset () (\_ => All q xs))
checkAllBounds _ [] [] = Right (Element () [])
checkAllBounds f (x :: xs) (px :: rest) = do
  Element () qx <- f x px
  Element () qs <- checkAllBounds f xs rest
  Right (Element () (qx :: qs))

checkStepCert : {0 before, after : UIRModule} ->
                (0 uniqB : DistinctFnIds before.fns) ->
                (0 uniqA : DistinctFnIds after.fns) ->
                (wm : SM.SortedMap FnId WorkerExpect) ->
                (bFns : SM.SortedMap FnId (LocatedFn before.fns)) ->
                (aFns : SM.SortedMap FnId (LocatedFn after.fns)) ->
                (obs : SM.SortedMap FnId (LocatedSite before.fns DirectCall)) ->
                (tails : SM.SortedMap FnId (LocatedSite after.fns TailCall)) ->
                (st : DirectTransferStep) ->
                (0 inBounds : StepInBounds before after st) ->
                Either DirectError (Subset () (\_ => TransferStepCert before after wm st))
checkStepCert uniqB uniqA wm bFns aFns obs tails st (origIn, packIn) = do
  (gotExp ** expLk) <- lookupMapChecked st.workerId wm (LostWorker st.workerName)
  Yes expEq <- pure (decEqWorkerExpect gotExp (expectOf st))
    | No _ => Left (LostIncoming st.workerName)
  No distinct <- pure (decEq st.callerId st.workerId)
    | Yes _ => Left (LostIncoming (st.callerName ++ " == " ++ st.workerName))
  (wbLoc ** _) <- lookupMapChecked st.workerId bFns (LostWorker st.workerName)
  (waLoc ** _) <- lookupMapChecked st.workerId aFns (LostWorker st.workerName)
  (obsLoc ** _) <- lookupMapChecked st.workerId obs (LostIncoming st.callerName)
  (tailLoc ** _) <- lookupMapChecked st.workerId tails (LostTail st.callerName st.workerName)
  Element () wbId <- checkIdEq wbLoc.fn.fnId st.workerId (LostWorker st.workerName)
  Element () waId <- checkIdEq waLoc.fn.fnId st.workerId (LostWorker st.workerName)
  Element () cbId <- checkIdEq obsLoc.owner.fnId st.callerId (LostIncoming st.callerName)
  Element () caId <- checkIdEq tailLoc.owner.fnId st.callerId (LostTail st.callerName st.workerName)
  Element () obsSiteEq <- checkIdEq obsLoc.node.nodeId st.beforeSite (LostIncoming st.callerName)
  Element () obsCalleeEq <- checkIdEq obsLoc.callee st.workerId (LostIncoming st.callerName)
  Element () tailSiteEq <- checkIdEq tailLoc.node.nodeId st.afterSite (LostTail st.callerName st.workerName)
  Element () tailCalleeEq <- checkIdEq tailLoc.callee st.workerId (LostTail st.callerName st.workerName)
  Element () specsEq <- checkRootParamSpecs tailLoc.owner obsLoc.owner
  Yes rootRetEq <- pure (decEqTy tailLoc.owner.retTy obsLoc.owner.retTy)
    | No _ => Left (LostResult st.callerName obsLoc.owner.retTy tailLoc.owner.retTy)
  Yes wOldSum <- pure (decEqTy wbLoc.fn.retTy (TSum st.sid))
    | No _ => Left (LostResult st.workerName (TSum st.sid) wbLoc.fn.retTy)
  Yes wNewRet <- pure (decEqTy waLoc.fn.retTy obsLoc.owner.retTy)
    | No _ => Left (LostResult st.workerName obsLoc.owner.retTy waLoc.fn.retTy)
  let wNotSumOk : Either DirectError (Subset () (\_ => (waLoc.fn.retTy == TSum st.sid) = False))
      wNotSumOk with (waLoc.fn.retTy == TSum st.sid)
        _ | False = Right (Element () Refl)
        _ | True  = Left (RebuiltSum st.workerName st.sid)
  Element () wNotSum <- wNotSumOk
  let 0 origEq : st.callerOrig = obsLoc.owner
      origEq = fnEqByUniqueId uniqB origIn st.callerOrigId obsLoc.ownerIn cbId
      0 packEq : st.callerPacked = tailLoc.owner
      packEq = fnEqByUniqueId uniqA packIn st.callerPackedId tailLoc.ownerIn caId
      0 boundPack : DensePackedSite st.callerPrePack tailLoc.owner st.beforeSite st.afterSite
      boundPack = replace {p = \g => DensePackedSite st.callerPrePack g st.beforeSite st.afterSite} packEq st.packedSite
  Right (Element () (MkTransferStepCert
    (rewrite expLk in cong Just expEq) distinct
    wbLoc.fn waLoc.fn obsLoc.owner tailLoc.owner obsLoc.node tailLoc.node
    wbLoc.inFns wbId waLoc.inFns waId obsLoc.ownerIn cbId tailLoc.ownerIn caId origEq packEq
    obsLoc.nodeIn obsSiteEq (trans obsLoc.callEq (cong (Just . MkCallTarget DirectCall) obsCalleeEq))
    tailLoc.nodeIn tailSiteEq (trans tailLoc.callEq (cong (Just . MkCallTarget TailCall) tailCalleeEq))
    boundPack specsEq rootRetEq wOldSum wNewRet wNotSum))

export
certifyDirectTransfers : (before, after : UIRModule) -> (steps : List DirectTransferStep) ->
                         (0 bounds : All (StepInBounds before after) steps) ->
                         Either DirectError (Subset () (\_ => DirectTransferBatch before after steps))
certifyDirectTransfers before after steps bounds = do
  Element () uniqB <- checkDistinctFnIds before.fns
  Element () uniqA <- checkDistinctFnIds after.fns
  wm <- buildWorkerMap steps
  Element () bRootsOk <- checkNotInWorkerMap wm (forget before.roots)
  Element () aRootsOk <- checkNotInWorkerMap wm (forget after.roots)
  (bFns, obs, Element () bAll) <- scanTransfers {k=DirectCall} wm before.fns
    (\fg, _ => BatchBeforeNodeOk wm fg) (checkBeforeNode wm)
  (aFns, tails, Element () scanned) <- scanTransfers {k=TailCall} wm after.fns
    (\fg, worker, nd => (BatchAfterNodeOk wm fg nd, AllocOkNode worker nd)) (checkAfterNode wm)
  Element () certs <- checkAllBounds (checkStepCert uniqB uniqA wm bFns aFns obs tails) steps bounds
  Right (Element () (MkDirectTransferBatch wm bRootsOk aRootsOk bAll
    (All.mapProperty (\ps => All.mapProperty fst ps) scanned)
    (All.mapProperty (\ps => All.mapProperty snd ps) scanned) certs))
