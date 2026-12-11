-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ownership classification helpers and fuel-free Knaster-Tarski greatest-fixpoint
||| interprocedural borrow inference.
|||
||| Preserves FBIP reuse candidates (`TSum` destructured and rebuilt at the same
||| cell byte size via `UOp.Pass.Layout`) and preserves tail calls (never borrowing
||| a callee parameter when any `OpTailCall` passes an owned value).
module UOp.Pass.Borrow

import Data.Bits
import Data.List
import UOp.Arena
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout

%default total

-- Shared ownership classification helpers (used by Borrow, PerceusLive, Perceus)

public export
nfStaticCell : Bits16
nfStaticCell = 1

public export
isStaticCellFlag : Bits16 -> Bool
isStaticCellFlag fl = (fl .&. nfStaticCell) /= 0

||| Compile-time constants and `.rodata` static cells (`rc == 0`, immortal):
||| never dup'd, never dropped, never reset, and safe across tail calls.
public export
isImmortalVal : UOpNode -> Bool
isImmortalVal nd = nd.op == OpConst || (nd.op == OpCon && isStaticCellFlag nd.flags)

public export
isStrictlyLinearTy : Ty -> Bool
isStrictlyLinearTy TReuseTok    = True
isStrictlyLinearTy (THolePtr _) = True
isStrictlyLinearTy TBuilder     = True
isStrictlyLinearTy _            = False

public export
isPerceusTrackedTy : Ty -> Bool
isPerceusTrackedTy (THolePtr _) = False
isPerceusTrackedTy TReuseTok    = False
isPerceusTrackedTy t            = isManagedTy t

public export
isIsolatedMemRegion : RegionKind -> Bool
isIsolatedMemRegion RgnLambda     = True
isIsolatedMemRegion RgnMemo       = True
isIsolatedMemRegion RgnUpdateBody = True
isIsolatedMemRegion _             = False

public export
dropKindForTy : Ty -> DropKind
dropKindForTy TReuseTok = DropMaybeToken
dropKindForTy _         = DropFull

public export
data ValOwnKind = VOUnmanaged | VOOwned | VOBorrowed | VOBorrowedView

public export
Eq ValOwnKind where
  VOUnmanaged    == VOUnmanaged    = True
  VOOwned        == VOOwned        = True
  VOBorrowed     == VOBorrowed     = True
  VOBorrowedView == VOBorrowedView = True
  _              == _              = False

public export
Show ValOwnKind where
  show VOUnmanaged    = "Unmanaged"
  show VOOwned        = "Owned"
  show VOBorrowed     = "Borrowed"
  show VOBorrowedView = "BorrowedView"

||| Whether a value of type `t` requires Perceus RC tracking under `layouts`.
||| Pure-atom sum types (`maxCellBytes == 0`) are unboxed immediates and need zero RC.
public export
isTrackedLayoutTy : Ty -> LayoutTable -> Bool
isTrackedLayoutTy t layouts =
  if not (isPerceusTrackedTy t) then False
  else case t of
    TSum sid =>
      case findSum sid layouts of
        Just si => si.maxCellBytes > 0
        Nothing => True
    TProd elems => anyTracked elems
    _ => True
  where
    anyTracked : List Ty -> Bool
    anyTracked [] = False
    anyTracked (e :: es) = isTrackedLayoutTy e layouts || anyTracked es

||| Structural ownership classification of a UOp node's result.
public export
classifyValue : UOpNode -> LayoutTable -> ValOwnKind
classifyValue nd layouts =
  if not (isTrackedLayoutTy nd.ty layouts) || isImmortalVal nd
    then VOUnmanaged
    else case nd.op of
      OpParam =>
        case nd.arg of
          ArgParamSlot _ Borrow => VOBorrowed
          _                     => VOOwned
      OpCon        => VOOwned
      OpReuse      => VOOwned
      OpReset      => VOOwned
      OpAlloc      => VOOwned
      OpArrayBuild => VOOwned
      OpMemoDelay  => VOOwned
      OpMemoForce  => VOOwned
      OpExchange   => VOOwned
      OpStrConcat  => VOOwned
      OpStrWrite   => VOOwned
      OpCall       => VOOwned
      OpExtCall    => VOOwned
      OpApply      => VOOwned
      OpLambda     => VOOwned
      OpHole       =>
        case nd.arg of
          ArgHole HoleTake => VOOwned
          _                => VOUnmanaged
      OpCast =>
        case nd.ty of
          TBig => VOOwned
          _    => VOBorrowedView
      OpField      => VOBorrowedView
      OpLoad       => VOBorrowedView
      OpArrayIndex => VOBorrowedView
      OpArrayView  => VOBorrowedView
      OpWhere      => VOBorrowedView
      OpGuard      => VOBorrowedView
      OpReduce     => VOBorrowedView
      OpFrameOp    => VOBorrowedView
      _            => VOUnmanaged

||| Machine-checked invariant: pure-atom sum types (`maxCellBytes == 0`) are
||| never RC-tracked, so Perceus inserts zero `OpDup`/`OpDrop` on enum values.
public export
pureAtomSumUntracked : (sid : Nat) -> (layouts : LayoutTable) -> (si : SumLayoutInfo) ->
                       findSum sid layouts = Just si -> si.maxCellBytes = 0 ->
                       isTrackedLayoutTy (TSum sid) layouts = False
pureAtomSumUntracked sid layouts si fEq zEq =
  rewrite fEq in rewrite zEq in Refl

-- FBIP reuse-candidate preservation check

hasReusableConForSum : FnGraph -> Nat -> LayoutTable -> Bool
hasReusableConForSum fg paramSumId layouts =
  case findSum paramSumId layouts of
    Nothing => False
    Just pSum =>
      if pSum.maxCellBytes == 0 then False
      else any (isMatchingCon pSum) fg.nodes
  where
    isMatchingCon : SumLayoutInfo -> UOpNode -> Bool
    isMatchingCon pSum nd =
      case (nd.op, nd.arg) of
        (OpCon, ArgCon sid cid hmask) =>
          if hmask /= 0 || isStaticCellFlag nd.flags || sid /= paramSumId then False
          else case findCtor cid pSum of
            Nothing => False
            Just c  =>
              if ctorIsAtom c || ctorTotalBytes c < 8 then False
              else any (\pc => not (ctorIsAtom pc) && ctorTotalBytes pc == ctorTotalBytes c) pSum.ctors
        _ => False

isDestructuredInFn : FnGraph -> UOpId -> Bool
isDestructuredInFn fg valId =
  any (\nd => case (nd.op, nd.src) of
                (OpField, s :: _) => s == valId
                (OpTag,   s :: _) => s == valId
                _                 => False) fg.nodes

-- Borrow candidate table indexed by `(fnName, List Bool)`

lookupBorrowRow : String -> List (String, List Bool) -> Maybe (List Bool)
lookupBorrowRow _ [] = Nothing
lookupBorrowRow nm ((k, r) :: rest) = if nm == k then Just r else lookupBorrowRow nm rest

lookupFnByName : String -> List FnGraph -> Maybe FnGraph
lookupFnByName _ [] = Nothing
lookupFnByName nm (fg :: rest) = if fg.fnName == nm then Just fg else lookupFnByName nm rest

listAt : Nat -> List a -> Maybe a
listAt _ [] = Nothing
listAt Z (x :: _) = Just x
listAt (S k) (_ :: xs) = listAt k xs

setAtBool : Nat -> Bool -> List Bool -> List Bool
setAtBool _ _ [] = []
setAtBool Z v (_ :: xs) = v :: xs
setAtBool (S k) v (x :: xs) = x :: setAtBool k v xs

clearBorrowSlot : String -> Nat -> List (String, List Bool) -> List (String, List Bool)
clearBorrowSlot _ _ [] = []
clearBorrowSlot nm slot ((k, r) :: rest) =
  if nm == k then (k, setAtBool slot False r) :: rest
  else (k, r) :: clearBorrowSlot nm slot rest

paramAllowsBorrow : List FnGraph -> List (String, List Bool) -> String -> Nat -> Bool
paramAllowsBorrow fns table calleeNm slot =
  case lookupFnByName calleeNm fns of
    Nothing => False
    Just callee =>
      case listAt slot callee.params of
        Nothing => False
        Just (_, Borrow) => True
        Just (_, _) =>
          case lookupBorrowRow calleeNm table of
            Just row => fromMaybe False (listAt slot row)
            Nothing  => False

isBorrowedInCaller : List FnGraph -> LayoutTable -> List (String, List Bool) ->
                     FnGraph -> UOpId -> Bool
isBorrowedInCaller fns layouts table caller startId =
  go (S (length caller.nodes)) [startId] []
  where
    go : Nat -> List UOpId -> List UOpId -> Bool
    go _ [] _ = True
    go Z _ _ = False
    go (S fuel) (cur :: work) seen =
      if elem cur seen then go fuel work seen
      else case lookupNode cur caller.nodes of
        Nothing => go fuel work (cur :: seen)
        Just nd =>
          if not (isTrackedLayoutTy nd.ty layouts) || isImmortalVal nd
            then go fuel work (cur :: seen)
          else case (nd.op, nd.arg, nd.src) of
            (OpParam, ArgParamSlot slot _, _) =>
              if nd.home == caller.root && paramAllowsBorrow fns table caller.fnName slot
                then go fuel work (cur :: seen)
                else False
            (OpField, _, s :: _) => go fuel (s :: work) (cur :: seen)
            (OpGuard, _, s :: _) => go fuel (s :: work) (cur :: seen)
            (OpWhere, _, [_, t, f]) => go fuel (t :: f :: work) (cur :: seen)
            _ => False

-- Single monotone step of the greatest fixpoint

allSlotsMatch : UOpId -> (Nat -> Bool) -> Nat -> List UOpId -> Bool
allSlotsMatch _ _ _ [] = True
allSlotsMatch pId ok idx (s :: ss) =
  (if s == pId then ok idx else True) && allSlotsMatch pId ok (S idx) ss

useAllowsBorrow : List FnGraph -> List (String, List Bool) -> FnGraph -> UOpId -> Bool -> UOpNode -> Bool
useAllowsBorrow fns table fg pId destructured nd =
  case nd.op of
    OpField      => True
    OpTag        => True
    OpLoad       => True
    OpArrayIndex => True
    OpArrayView  => True
    OpStrConcat  => True
    OpIsUnique   => True
    OpGuard      => True
    OpReturn     => destructured
    OpStrWrite   => case nd.src of
                      (b :: _) => b /= pId
                      []       => True
    OpMemoForce  => case nd.arg of
                      ArgMemoForce MemoShared _ => True
                      _                         => False
    OpExtCall    =>
      case nd.arg of
        ArgExtSym sid nm =>
          case resolveBuiltinSym sid nm of
            Nothing => False
            Just bs =>
              let sym = builtinExtSym bs
              in allSlotsMatch pId (\k => case listAt k sym.params of
                                            Just (_, Borrow) => True
                                            _                => False) 0 nd.src
        _ => False
    OpCall       =>
      case nd.arg of
        ArgCall _ calleeNm =>
          allSlotsMatch pId (\k => paramAllowsBorrow fns table calleeNm k) 0 nd.src
        _ => False
    OpTailCall   =>
      case nd.arg of
        ArgCall _ calleeNm =>
          allSlotsMatch pId (\k => paramAllowsBorrow fns table calleeNm k) 0 nd.src
        _ => False
    OpJump       =>
      case nd.arg of
        ArgJump targetR => jumpOrLoopOk targetR
        _ => False
    OpLoop       =>
      case nd.arg of
        ArgRegion targetR => jumpOrLoopOk targetR
        _ => False
    _            => False
  where
    jumpOrLoopOk : RegionId -> Bool
    jumpOrLoopOk targetR =
      case lookupRegion targetR fg.regions of
        Nothing => False
        Just trn =>
          allSlotsMatch pId (\k => case listAt k trn.params of
                                     Just tpId => case lookupNode tpId fg.nodes of
                                       Just tp => case tp.arg of
                                         ArgParamSlot _ Borrow => True
                                         _                     => False
                                       Nothing => False
                                     Nothing => False) 0 nd.src

stepTailCalls : List FnGraph -> LayoutTable -> List (String, List Bool) -> List (String, List Bool)
stepTailCalls fns layouts table0 = foldl checkFn table0 fns
  where
    checkArgs : FnGraph -> String -> Nat -> List UOpId -> List (String, List Bool) -> List (String, List Bool)
    checkArgs _ _ _ [] tbl = tbl
    checkArgs caller calleeNm idx (argId :: rest) tbl =
      let tbl1 = if not (isBorrowedInCaller fns layouts tbl caller argId)
                   then clearBorrowSlot calleeNm idx tbl
                   else tbl
      in checkArgs caller calleeNm (S idx) rest tbl1

    checkFn : List (String, List Bool) -> FnGraph -> List (String, List Bool)
    checkFn tbl caller =
      foldl (\t, nd => case (nd.op, nd.arg) of
                         (OpTailCall, ArgCall _ calleeNm) => checkArgs caller calleeNm 0 nd.src t
                         _ => t) tbl caller.nodes

stepUses : List FnGraph -> List (String, List Bool) -> List (String, List Bool)
stepUses fns table0 = foldl checkFn table0 fns
  where
    checkParams : FnGraph -> Nat -> List UOpId -> List (String, List Bool) -> List (String, List Bool)
    checkParams _ _ [] tbl = tbl
    checkParams fg pi (pId :: ps) tbl =
      let curCan = case lookupBorrowRow fg.fnName tbl of
                     Just r  => fromMaybe False (listAt pi r)
                     Nothing => False
          tbl1 = if curCan
                   then let destructured = isDestructuredInFn fg pId
                            bad = any (\nd => elem pId nd.src && not (useAllowsBorrow fns tbl fg pId destructured nd)) fg.nodes
                        in if bad then clearBorrowSlot fg.fnName pi tbl else tbl
                   else tbl
      in checkParams fg (S pi) ps tbl1

    checkFn : List (String, List Bool) -> FnGraph -> List (String, List Bool)
    checkFn tbl fg =
      case lookupRegion fg.root fg.regions of
        Nothing   => tbl
        Just root => checkParams fg 0 root.params tbl

fixpointBorrow : Nat -> List FnGraph -> LayoutTable -> List (String, List Bool) -> List (String, List Bool)
fixpointBorrow Z _ _ tbl = tbl
fixpointBorrow (S k) fns layouts tbl =
  let tbl1 = stepTailCalls fns layouts tbl
      tbl2 = stepUses fns tbl1
  in if tbl2 == tbl then tbl else fixpointBorrow k fns layouts tbl2

-- Initial candidate table (optimistic top of the greatest-fixpoint lattice)

initBorrowRow : LayoutTable -> FnGraph -> (String, List Bool)
initBorrowRow layouts fg =
  case lookupRegion fg.root fg.regions of
    Nothing   => (fg.fnName, map (\_ => False) fg.params)
    Just root => (fg.fnName, go fg.params root.params)
  where
    go : List (Ty, OwnershipMode) -> List UOpId -> List Bool
    go [] _ = []
    go (_ :: ps) [] = False :: go ps []
    go ((ty, mode) :: ps) (pId :: pids) =
      let okBase = mode == Owned && isTrackedLayoutTy ty layouts && not (isStrictlyLinearTy ty)
          okFbip = case ty of
                     TSum sid => not (isDestructuredInFn fg pId && hasReusableConForSum fg sid layouts)
                     _        => True
      in (okBase && okFbip) :: go ps pids

-- Apply surviving borrow candidates to `FnGraph.params` and root `OpParam` nodes

applyBorrowFn : List Bool -> FnGraph -> (FnGraph, Nat)
applyBorrowFn row fg =
  let (params', cnt) = updateParams row fg.params
      nodes' = case lookupRegion fg.root fg.regions of
                 Nothing   => fg.nodes
                 Just root => updateRootParamNodes 0 row root.params fg.nodes
  in ({ params := params', nodes := nodes' } fg, cnt)
  where
    updateParams : List Bool -> List (Ty, OwnershipMode) -> (List (Ty, OwnershipMode), Nat)
    updateParams _ [] = ([], 0)
    updateParams [] ps = (ps, 0)
    updateParams (b :: bs) ((t, m) :: ps) =
      let (rest, c) = updateParams bs ps
      in if b then ((t, Borrow) :: rest, S c) else ((t, m) :: rest, c)

    setParamBorrow : UOpId -> Nat -> List UOpNode -> List UOpNode
    setParamBorrow _ _ [] = []
    setParamBorrow pid slot (n :: ns) =
      if n.nodeId == pid
        then { arg := ArgParamSlot slot Borrow } n :: ns
        else n :: setParamBorrow pid slot ns

    updateRootParamNodes : Nat -> List Bool -> List UOpId -> List UOpNode -> List UOpNode
    updateRootParamNodes _ [] _ ns = ns
    updateRootParamNodes _ _ [] ns = ns
    updateRootParamNodes slot (b :: bs) (pid :: pids) ns =
      let ns1 = if b then setParamBorrow pid slot ns else ns
      in updateRootParamNodes (S slot) bs pids ns1

totalParamCount : List FnGraph -> Nat
totalParamCount [] = 0
totalParamCount (fg :: rest) = length fg.params + totalParamCount rest

||| Run interprocedural borrow inference on a module, returning the rewritten
||| module and the exact number of parameters promoted from `Owned` to `Borrow`.
public export
runBorrowInference : UIRModule -> LayoutTable -> (UIRModule, Nat)
runBorrowInference mod layouts =
  let initTbl = map (initBorrowRow layouts) mod.fns
      bound   = S (totalParamCount mod.fns)
      finalTbl = fixpointBorrow bound mod.fns layouts initTbl
      (fns', count) = applyAll finalTbl mod.fns
  in ({ fns := fns' } mod, count)
  where
    applyAll : List (String, List Bool) -> List FnGraph -> (List FnGraph, Nat)
    applyAll _ [] = ([], 0)
    applyAll tbl (fg :: rest) =
      let row = fromMaybe [] (lookupBorrowRow fg.fnName tbl)
          (fg1, c1) = applyBorrowFn row fg
          (rs1, c2) = applyAll tbl rest
      in (fg1 :: rs1, c1 + c2)
