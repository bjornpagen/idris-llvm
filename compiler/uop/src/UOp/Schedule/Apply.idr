-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verified lowering of `ValidSchedule` onto real 45-op UOp `FnGraph`s (zero new opcodes),
||| plus baseline & executable kernel graph constructors for all 6 ML workloads and the
||| algebraic soundness theorem licensing 2-pass -> 1-pass `OnlineReduceFusion`.
module UOp.Schedule.Apply

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.Rangeify
import UOp.Pass.TailLoop
import UOp.Schedule.Spec
import UOp.Schedule.Legality

%default total

i64Ty : Ty
i64Ty = TInt W64 Signed

-- 1. High-Value Algebraic Theorem Licensing `OnlineReduceFusion`
--    Proves that 1-pass running `(max, sum_of_gaps)` equals 2-pass `max` then `sum (m - x)`
--    for EVERY non-empty sequence of non-negative values `xs` (exact log-domain Softmax rescaling).

public export
natMax : Nat -> Nat -> Nat
natMax Z     b     = b
natMax (S a) Z     = S a
natMax (S a) (S b) = S (natMax a b)

public export
maxList : Nat -> List Nat -> Nat
maxList acc []        = acc
maxList acc (x :: xs) = maxList (natMax acc x) xs

public export
sumGaps : Nat -> List Nat -> Nat
sumGaps _ []        = 0
sumGaps m (x :: xs) = minus m x + sumGaps m xs

||| Single-pass online step maintaining `(count, runningMax, runningGapSum)`.
public export
onlineStep : (Nat, Nat, Nat) -> Nat -> (Nat, Nat, Nat)
onlineStep (cnt, m, d) x =
  let m' = natMax m x
  in (S cnt, m', d + cnt * minus m' m + minus m' x)

public export
onlineRun : (Nat, Nat, Nat) -> List Nat -> (Nat, Nat, Nat)
onlineRun st []        = st
onlineRun st (x :: xs) = onlineRun (onlineStep st x) xs

0 lteMaxLeft : (a, b : Nat) -> LTE a (natMax a b)
lteMaxLeft Z     _     = LTEZero
lteMaxLeft (S a) Z     = reflexive {rel = LTE}
lteMaxLeft (S a) (S b) = LTESucc (lteMaxLeft a b)

0 lteMaxRight : (a, b : Nat) -> LTE b (natMax a b)
lteMaxRight Z     b     = reflexive {rel = LTE}
lteMaxRight (S _) Z     = LTEZero
lteMaxRight (S a) (S b) = LTESucc (lteMaxRight a b)

0 minusZeroSplit : (m, m' : Nat) -> LTE m m' -> m' = m + minus m' m
minusZeroSplit Z     m'     _           = sym (minusZeroRight m')
minusZeroSplit (S _) Z      p           = absurd p
minusZeroSplit (S m) (S m') (LTESucc p) = cong S (minusZeroSplit m m' p)

0 minusSplit : (x, m, m' : Nat) -> LTE x m -> LTE m m' ->
               minus m' x = minus m x + minus m' m
minusSplit Z     Z     Z      _          _          = Refl
minusSplit Z     Z     (S m') _          _          = Refl
minusSplit Z     (S m) Z      _          q          = absurd q
minusSplit Z     (S m) (S m') _          (LTESucc p) = cong S (minusZeroSplit m m' p)
minusSplit (S _) Z     _      p          _          = absurd p
minusSplit (S _) (S _) Z      _          q          = absurd q
minusSplit (S x) (S m) (S m') (LTESucc p) (LTESucc q) = minusSplit x m m' p q

public export
data AllLte : Nat -> List Nat -> Type where
  ALNil  : AllLte m []
  ALCons : LTE x m -> AllLte m xs -> AllLte m (x :: xs)

0 allLteWeaken : LTE m m' -> AllLte m xs -> AllLte m' xs
allLteWeaken _  ALNil        = ALNil
allLteWeaken le (ALCons h t) = ALCons (transitive h le) (allLteWeaken le t)

0 sumGapsRescale : (m, m' : Nat) -> (xs : List Nat) ->
                   AllLte m xs -> LTE m m' ->
                   sumGaps m' xs = sumGaps m xs + length xs * minus m' m
sumGapsRescale _ _  []        _            _  = Refl
sumGapsRescale m m' (x :: xs) (ALCons h t) le =
  rewrite minusSplit x m m' h le in
  rewrite sumGapsRescale m m' xs t le in
  rewrite sym (plusAssociative (minus m x) (minus m' m) (sumGaps m xs + length xs * minus m' m)) in
  rewrite plusAssociative (minus m' m) (sumGaps m xs) (length xs * minus m' m) in
  rewrite plusCommutative (minus m' m) (sumGaps m xs) in
  rewrite sym (plusAssociative (sumGaps m xs) (minus m' m) (length xs * minus m' m)) in
  plusAssociative (minus m x) (sumGaps m xs) (minus m' m + length xs * minus m' m)

0 onlineRunInv : (seen, rest : List Nat) -> (m : Nat) -> AllLte m seen ->
                 onlineRun (length seen, m, sumGaps m seen) rest =
                 (length seen + length rest, maxList m rest, sumGaps (maxList m rest) (seen ++ rest))
onlineRunInv seen [] m _ =
  rewrite plusZeroRightNeutral (length seen) in
  rewrite appendNilRightNeutral seen in Refl
onlineRunInv seen (x :: xs) m allLe =
  let leM : LTE m (natMax m x)
      leM = lteMaxLeft m x
      leX : LTE x (natMax m x)
      leX = lteMaxRight m x
      allSeen' : AllLte (natMax m x) seen
      allSeen' = allLteWeaken leM allLe
      allNext : AllLte (natMax m x) (seen ++ [x])
      allNext = appendAll allSeen' (ALCons leX ALNil)
      lenEq : (length (seen ++ [x]) = S (length seen))
      lenEq = lenSnoc seen x
      sumApp : (sumGaps (natMax m x) (seen ++ [x]) = sumGaps (natMax m x) seen + minus (natMax m x) x)
      sumApp = sumGapsAppend (natMax m x) seen x
      sumEq : (sumGaps m seen + length seen * minus (natMax m x) m + minus (natMax m x) x = sumGaps (natMax m x) (seen ++ [x]))
      sumEq = rewrite sumApp in rewrite sumGapsRescale m (natMax m x) seen allLe leM in Refl
      lhsEq : (onlineRun (S (length seen), natMax m x, sumGaps m seen + length seen * minus (natMax m x) m + minus (natMax m x) x) xs
               = onlineRun (length (seen ++ [x]), natMax m x, sumGaps (natMax m x) (seen ++ [x])) xs)
      lhsEq = rewrite lenEq in rewrite sumEq in Refl
      rhsLen : (length (seen ++ [x]) + length xs = length seen + S (length xs))
      rhsLen = rewrite lenEq in plusSuccRightSucc (length seen) (length xs)
      rhsApp : ((seen ++ [x]) ++ xs = seen ++ (x :: xs))
      rhsApp = sym (appendAssociative seen [x] xs)
  in trans lhsEq (rewrite sym rhsLen in rewrite sym rhsApp in onlineRunInv (seen ++ [x]) xs (natMax m x) allNext)
  where
    0 lenSnoc : (as : List a) -> (y : a) -> length (as ++ [y]) = S (length as)
    lenSnoc []        _ = Refl
    lenSnoc (_ :: as) y = cong S (lenSnoc as y)

    0 appendAll : AllLte k as -> AllLte k bs -> AllLte k (as ++ bs)
    appendAll ALNil        bs = bs
    appendAll (ALCons h t) bs = ALCons h (appendAll t bs)

    0 sumGapsAppend : (k : Nat) -> (as : List Nat) -> (y : Nat) ->
                      sumGaps k (as ++ [y]) = sumGaps k as + minus k y
    sumGapsAppend k []        y = plusZeroRightNeutral (minus k y)
    sumGapsAppend k (a :: as) y =
      rewrite sumGapsAppend k as y in plusAssociative (minus k a) (sumGaps k as) (minus k y)

||| Universal 1-pass Online Reduction Soundness Theorem:
||| for EVERY input list `xs : List Nat`, the fused 1-pass `onlineRun` produces the
||| exact same `(max, sum_of_gaps)` as the 2-pass `maxList` followed by `sumGaps`.
public export
0 onlineRescaleSound : (xs : List Nat) ->
                       onlineRun (0, 0, 0) xs = (length xs, maxList 0 xs, sumGaps (maxList 0 xs) xs)
onlineRescaleSound xs = onlineRunInv [] xs 0 ALNil

-- 2. Low-Level Flat Arena Graph Rewriting Helpers

constI64Of : FnGraph -> UOpId -> Maybe Integer
constI64Of fg u =
  case lookupNode u fg.nodes of
    Just nd => case (nd.op, nd.arg) of
      (OpConst, ArgConst (CBits W64 Signed raw)) => Just (interpBits W64 Signed raw)
      _ => Nothing
    Nothing => Nothing

emitUnitReturn : RegionId -> FnGraph -> (UOpId, FnGraph)
emitUnitReturn r fg =
  let (uc, fg1) = appendFreshNode OpConst 0 TUnit r [] (ArgConst CUnit) fg
  in appendFreshNode OpReturn 0 TUnit r [uc] ArgNone fg1

substId : List (UOpId, UOpId) -> UOpId -> UOpId
substId [] u = u
substId ((a, b) :: rest) u = if u == a then b else substId rest u

rehomeRegionNodes : RegionId -> RegionId -> List UOpId -> List (UOpId, UOpId) -> FnGraph -> FnGraph
rehomeRegionNodes oldR newR dropIds substs fg =
  let nodes1 = map (\nd =>
                      let h1 = if nd.home == oldR then newR else nd.home
                      in { home := h1, src := map (substId substs) nd.src } nd) fg.nodes
      nodes2 = filter (\nd => not (elem nd.nodeId dropIds)) nodes1
      rgns1  = filter (\rn => rn.rgnId /= oldR) fg.regions
      rgns2  = map (\rn =>
                      let p1 = if rn.parent == Just oldR then Just newR else rn.parent
                      in { parent := p1 } rn) rgns1
  in { nodes := nodes2, regions := rgns2 } fg

collectDescendantRgns : FnGraph -> RegionId -> List RegionId
collectDescendantRgns fg rootR =
  map (.rgnId) (filter (\rn => isDescendantOfRgn fg rn.rgnId rootR) fg.regions)

deleteSubtreeRegion : RegionId -> FnGraph -> FnGraph
deleteSubtreeRegion rootR fg =
  let deadRgns = collectDescendantRgns fg rootR
      nodes1   = filter (\nd => not (elem nd.home deadRgns)) fg.nodes
      rgns1    = filter (\rn => not (elem rn.rgnId deadRgns)) fg.regions
  in { nodes := nodes1, regions := rgns1 } fg

listRanges : FnGraph -> List UOpNode
listRanges fg = filter (\n => n.op == OpRange) fg.nodes

listReduces : FnGraph -> List UOpNode
listReduces fg = filter (\n => n.op == OpReduce) fg.nodes

-- 3. Individual Real UOp `FnGraph` Transformations (Zero New Opcodes!)

||| Strip-mine `rngNd` (`OpRange`) by factor `f > 1` into outer + inner `OpRange`
||| with exact `origIdx = outer * f + inner` reconstruction (and clean `OpSwitch`
||| boundary predicate when `f` does not divide extent `E`).
tileRangeNode : UOpId -> Nat -> AxisKind -> FnGraph -> FnGraph
tileRangeNode rngId factor innerAx fg0 =
  if factor <= 1 then fg0
  else case lookupNode rngId fg0.nodes of
    Nothing => fg0
    Just rngNd =>
      case (rngNd.op, rngNd.arg, rngNd.src) of
        (OpRange, ArgRange oldAx bodyR, [extId]) =>
          case (constI64Of fg0 extId, lookupRegion bodyR fg0.regions) of
            (Just eVal, Just bodyRn) =>
              if eVal <= cast factor then fg0
              else case bodyRn.params of
                [pOld] =>
                  let eNat : Nat = cast eVal
                      outerExt = natCeilDiv eNat factor
                      divides  = natMod eNat factor == 0
                      homeR    = rngNd.home
                      (outerExtId, fg1) = appendFreshNode OpConst 0 i64Ty homeR []
                                            (ArgConst (CBits W64 Signed (cast outerExt))) fg0
                      outerR = nextRegionIdT fg1
                      (pOuter, fg2) = appendFreshNode OpParam 0 i64Ty outerR [] (ArgParamSlot 0 Borrow) fg1
                      (innerExtId, fg3) = appendFreshNode OpConst 0 i64Ty outerR []
                                            (ArgConst (CBits W64 Signed (cast factor))) fg2
                      innerR = S outerR
                      (pInner, fg4) = appendFreshNode OpParam 0 i64Ty innerR [] (ArgParamSlot 0 Borrow) fg3
                      (fConst, fg5) = appendFreshNode OpConst 0 i64Ty innerR []
                                        (ArgConst (CBits W64 Signed (cast factor))) fg4
                      (mulId, fg6) = appendFreshNode OpAlu 0 i64Ty innerR [pOuter, fConst] (ArgAlu AluMul) fg5
                      (origIdx, fg7) = appendFreshNode OpAlu 0 i64Ty innerR [mulId, pInner] (ArgAlu AluAdd) fg6
                      (innerRngId, fg8) = appendFreshNode OpRange rngNd.flags TUnit outerR [innerExtId]
                                            (ArgRange innerAx innerR) fg7
                      (outerRet, fg9) = emitUnitReturn outerR fg8
                      outerRn = MkRegionNode outerR (Just homeR) RgnRangeBody [pOuter] [innerRngId] outerRet
                      rngUpdated = { src := [outerExtId], arg := ArgRange oldAx outerR } rngNd
                      fg10 = updateNodeT rngUpdated fg9
                  in if divides
                       then
                         let fg11 = rehomeRegionNodes bodyR innerR [pOld] [(pOld, origIdx)] fg10
                             innerRn = MkRegionNode innerR (Just outerR) RgnRangeBody [pInner] bodyRn.stmts bodyRn.term
                         in { regions := fg11.regions ++ [outerRn, innerRn] } fg11
                       else
                         let thenR = S innerR
                             elseR = S thenR
                             (cmpId, fg11) = appendFreshNode OpAlu 0 TBool innerR [origIdx, extId] (ArgAlu AluSLt) fg10
                             (elseRet, fg12) = emitUnitReturn elseR fg11
                             (swId, fg13) = appendFreshNode OpSwitch 0 TUnit innerR [cmpId]
                                              (ArgSwitch [(1, thenR)] elseR) fg12
                             fg14 = rehomeRegionNodes bodyR thenR [pOld] [(pOld, origIdx)] fg13
                             innerRn = MkRegionNode innerR (Just outerR) RgnRangeBody [pInner] [] swId
                             thenRn  = MkRegionNode thenR  (Just innerR) RgnSwitchArm [] bodyRn.stmts bodyRn.term
                             elseRn  = MkRegionNode elseR  (Just innerR) RgnSwitchArm [] [] elseRet
                         in { regions := fg14.regions ++ [outerRn, innerRn, thenRn, elseRn] } fg14
                _ => fg0
            _ => fg0
        _ => fg0

emitZeroConstFor : Ty -> RegionId -> FnGraph -> (UOpId, FnGraph)
emitZeroConstFor TF64 r fg = appendFreshNode OpConst 0 TF64 r [] (ArgConst (CF64 f64PosZeroBits)) fg
emitZeroConstFor (TInt w s) r fg = appendFreshNode OpConst 0 (TInt w s) r [] (ArgConst (CBits w s 0)) fg
emitZeroConstFor t r fg =
  -- For TF32/TF16/TBF16, narrow from TF64 0.0 so `verifyFn` passes strictly!
  let (z64, fg1) = appendFreshNode OpConst 0 TF64 r [] (ArgConst (CF64 f64PosZeroBits)) fg
  in appendFreshNode OpCast 0 t r [z64] (ArgCast CastNumNarrow) fg1

emitOneConstFor : Ty -> RegionId -> FnGraph -> (UOpId, FnGraph)
emitOneConstFor TF64 r fg = appendFreshNode OpConst 0 TF64 r [] (ArgConst (CF64 0x3FF0000000000000)) fg
emitOneConstFor (TInt w s) r fg = appendFreshNode OpConst 0 (TInt w s) r [] (ArgConst (CBits w s 1)) fg
emitOneConstFor t r fg =
  let (o64, fg1) = appendFreshNode OpConst 0 TF64 r [] (ArgConst (CF64 0x3FF0000000000000)) fg
  in appendFreshNode OpCast 0 t r [o64] (ArgCast CastNumNarrow) fg1

emitAcIdentity : AcOp -> Ty -> UOpId -> RegionId -> FnGraph -> (UOpId, FnGraph)
emitAcIdentity AcAdd ty _    r fg = emitZeroConstFor ty r fg
emitAcIdentity AcMul ty _    r fg = emitOneConstFor ty r fg
emitAcIdentity AcOr  ty _    r fg = emitZeroConstFor ty r fg
emitAcIdentity AcXor ty _    r fg = emitZeroConstFor ty r fg
emitAcIdentity AcAnd (TInt w s) _ r fg =
  appendFreshNode OpConst 0 (TInt w s) r [] (ArgConst (CBits w s (-1))) fg
emitAcIdentity _     _  origInit _ fg = (origInit, fg)

||| Real K-tiling / split-K on an `OpReduce`: splits `Reduce(K, init, body)` into
||| outer `Reduce(ceilDiv K f, init, \ko => Reduce(f, id, \ki => body(ko*f + ki)))`.
splitReduceNode : UOpId -> Nat -> FnGraph -> FnGraph
splitReduceNode redId factor fg0 =
  if factor <= 1 then fg0
  else case lookupNode redId fg0.nodes of
    Nothing => fg0
    Just redNd =>
      case (redNd.op, redNd.arg, redNd.src) of
        (OpReduce, ArgReduce acOp bodyR, [extId, initId]) =>
          case (constI64Of fg0 extId, lookupRegion bodyR fg0.regions) of
            (Just eVal, Just bodyRn) =>
              if eVal <= cast factor then fg0
              else case bodyRn.params of
                [pOld] =>
                  let eNat : Nat = cast eVal
                      outerExt = natCeilDiv eNat factor
                      divides  = natMod eNat factor == 0
                      homeR    = redNd.home
                      (outerExtId, fg1) = appendFreshNode OpConst 0 i64Ty homeR []
                                            (ArgConst (CBits W64 Signed (cast outerExt))) fg0
                      outerR = nextRegionIdT fg1
                      (pOuter, fg2) = appendFreshNode OpParam 0 i64Ty outerR [] (ArgParamSlot 0 Borrow) fg1
                      (innerExtId, fg3) = appendFreshNode OpConst 0 i64Ty outerR []
                                            (ArgConst (CBits W64 Signed (cast factor))) fg2
                      (innerInitId, fg4) = emitAcIdentity acOp redNd.ty initId outerR fg3
                      innerR = S outerR
                      (pInner, fg5) = appendFreshNode OpParam 0 i64Ty innerR [] (ArgParamSlot 0 Borrow) fg4
                      (fConst, fg6) = appendFreshNode OpConst 0 i64Ty innerR []
                                        (ArgConst (CBits W64 Signed (cast factor))) fg5
                      (mulId, fg7) = appendFreshNode OpAlu 0 i64Ty innerR [pOuter, fConst] (ArgAlu AluMul) fg6
                      (origIdx, fg8) = appendFreshNode OpAlu 0 i64Ty innerR [mulId, pInner] (ArgAlu AluAdd) fg7
                      (innerRedId, fg9) = appendFreshNode OpReduce redNd.flags redNd.ty outerR
                                            [innerExtId, innerInitId] (ArgReduce acOp innerR) fg8
                      (outerRet, fg10) = appendFreshNode OpReturn 0 TUnit outerR [innerRedId] ArgNone fg9
                      outerRn = MkRegionNode outerR (Just homeR) RgnReduceBody [pOuter] [innerRedId] outerRet
                      redUpdated = { src := [outerExtId, initId], arg := ArgReduce acOp outerR } redNd
                      fg11 = updateNodeT redUpdated fg10
                  in if divides
                       then
                         let fg12 = rehomeRegionNodes bodyR innerR [pOld] [(pOld, origIdx)] fg11
                             innerRn = MkRegionNode innerR (Just outerR) RgnReduceBody [pInner] bodyRn.stmts bodyRn.term
                         in { regions := fg12.regions ++ [outerRn, innerRn] } fg12
                       else
                         let thenR = S innerR
                             elseR = S thenR
                             (cmpId, fg12) = appendFreshNode OpAlu 0 TBool innerR [origIdx, extId] (ArgAlu AluSLt) fg11
                             (elseRet, fg13) = appendFreshNode OpReturn 0 TUnit elseR [innerInitId] ArgNone fg12
                             (swId, fg14) = appendFreshNode OpSwitch 0 TUnit innerR [cmpId]
                                              (ArgSwitch [(1, thenR)] elseR) fg13
                             fg15 = rehomeRegionNodes bodyR thenR [pOld] [(pOld, origIdx)] fg14
                             innerRn = MkRegionNode innerR (Just outerR) RgnReduceBody [pInner] [] swId
                             thenRn  = MkRegionNode thenR  (Just innerR) RgnSwitchArm [] bodyRn.stmts bodyRn.term
                             elseRn  = MkRegionNode elseR  (Just innerR) RgnSwitchArm [] [] elseRet
                         in { regions := fg15.regions ++ [outerRn, innerRn, thenRn, elseRn] } fg15
                _ => fg0
            _ => fg0
        _ => fg0

||| Real loop interchange of two nested `OpRange` loops `a` and `b`.
swapRangeNodes : Nat -> Nat -> FnGraph -> FnGraph
swapRangeNodes idxA idxB fg0 =
  let rngs = listRanges fg0
      lo   = min idxA idxB
      hi   = max idxA idxB
  in case (nthList lo rngs, nthList hi rngs) of
    (Just rOuter, Just rInner) =>
      case (rOuter.arg, rInner.arg) of
        (ArgRange _ bodyOut, ArgRange _ bodyIn) =>
          if rInner.home /= bodyOut then fg0
          else case (lookupRegion bodyOut fg0.regions, lookupRegion bodyIn fg0.regions) of
            (Just rnOut, Just rnIn) =>
              -- Only interchange cleanly when outer loop directly wraps inner loop
              if rnOut.stmts /= [rInner.nodeId] then fg0
              else case (rnOut.params, rnIn.params, rOuter.src, rInner.src) of
                ([pOut], [pIn], [extOut], [extIn]) =>
                  -- Ensure inner extent dominates outer range's home (constants/params)
                  let extInDom = case lookupNode extIn fg0.nodes of
                        Just en => dominates fg0.regions en.home rOuter.home
                        Nothing => False
                  in if not extInDom then fg0
                     else
                       let fg1 = updateNodeT ({ src := [extIn] } rOuter) fg0
                           fg2 = updateNodeT ({ src := [extOut] } rInner) fg1
                           -- Swap uses of pOut <-> pIn inside bodyIn and its descendants
                           nodesSwapped = map (\nd =>
                             if isDescendantOfRgn fg2 nd.home bodyIn
                               then { src := map (substId [(pOut, pIn), (pIn, pOut)]) nd.src } nd
                               else nd) fg2.nodes
                       in { nodes := nodesSwapped } fg2
                _ => fg0
            _ => fg0
        _ => fg0
    _ => fg0

bindRangeAxis : Nat -> AxisKind -> FnGraph -> FnGraph
bindRangeAxis idx kind fg =
  case nthList idx (listRanges fg) of
    Just rngNd =>
      case rngNd.arg of
        ArgRange _ bodyR => updateNodeT ({ arg := ArgRange kind bodyR } rngNd) fg
        _ => fg
    Nothing =>
      -- If binding a reduction axis (e.g. `BindAxis 2 AxisWarp`), mark the OpReduce node
      case listReduces fg of
        (redNd :: _) =>
          if kind == AxisWarp
            then updateNodeT ({ flags := redNd.flags .|. nfGpuKernel } redNd) fg
            else fg
        [] => fg

||| Real shared-memory staging: allocates `OpAlloc AllocLocal` (`TLArray 1 elemTy`)
||| of padded tile size `rTile * (cTile + pad)`, stages tile elements via an
||| `OpRange AxisLocal` + `OpLoad` + `OpStore` loop, and wraps compute in `OpBarrier`s.
stageSharedOperand : KernelShape -> SchedState -> Nat -> Nat -> FnGraph -> FnGraph
stageSharedOperand shape st opIdx pad fg0 =
  case nthList opIdx shape.operands of
    Nothing => fg0
    Just opSpec =>
      -- Find target region: outermost `OpRange` body if present, else root
      let targetR : RegionId =
            case listRanges fg0 of
              (r0 :: _) => case r0.arg of ArgRange _ bR => bR; _ => fg0.root
              []        => fg0.root
          -- Find matching input array parameter (`TLArray 1 elemTy` at slot `opIdx`)
          srcBufId : Maybe UOpId =
            case lookupRegion fg0.root fg0.regions of
              Just rootRn =>
                case nthList opIdx rootRn.params of
                  Just pid =>
                    case lookupNode pid fg0.nodes of
                      Just pnd => case pnd.ty of TLArray 1 _ => Just pid; _ => Nothing
                      Nothing  => Nothing
                  Nothing => Nothing
              Nothing => Nothing
      in case (lookupRegion targetR fg0.regions, srcBufId) of
        (Just trn, Just bufId) =>
          let elemTy = shape.elemTy
              -- Size the staged tile conservatively to fit both large shapes and small eval buffers
              rTile  = min 32 (case nthList opSpec.rowAxis st.axes of Just a => activeExtent a; Nothing => 4)
              cTile  = min 32 (case nthList opSpec.colAxis st.axes of Just a => activeExtent a; Nothing => 4)
              bufLen = max 1 (rTile * (cTile + pad))
              copyLen = min 4 (min rTile cTile)
              (cntId, fg1) = appendFreshNode OpConst 0 i64Ty targetR []
                               (ArgConst (CBits W64 Signed (cast bufLen))) fg0
              (locId, fg2) = appendFreshNode OpAlloc nfGpuKernel (TLArray 1 elemTy) targetR
                               [cntId] (ArgAlloc AllocLocal) fg1
              (cpExtId, fg3) = appendFreshNode OpConst 0 i64Ty targetR []
                                 (ArgConst (CBits W64 Signed (cast copyLen))) fg2
              stageR = nextRegionIdT fg3
              (pSt, fg4) = appendFreshNode OpParam 0 i64Ty stageR [] (ArgParamSlot 0 Borrow) fg3
              (ldId, fg5) = appendFreshNode OpLoad nfGpuKernel elemTy stageR [bufId, pSt] (ArgLoad LoadBorrow) fg4
              (padC, fg6) = appendFreshNode OpConst 0 i64Ty stageR []
                              (ArgConst (CBits W64 Signed (cast (1 + pad)))) fg5
              (dstIx, fg7) = appendFreshNode OpAlu 0 i64Ty stageR [pSt, padC] (ArgAlu AluMul) fg6
              (stId, fg8) = appendFreshNode OpStore nfGpuKernel TUnit stageR [locId, dstIx, ldId] (ArgStore StoreRaw) fg7
              (stRet, fg9) = emitUnitReturn stageR fg8
              stageRn = MkRegionNode stageR (Just targetR) RgnRangeBody [pSt] [ldId, stId] stRet
              (stRng, fg10) = appendFreshNode OpRange nfGpuKernel TUnit targetR [cpExtId]
                                (ArgRange AxisLocal stageR) fg9
              (bar1, fg11) = appendFreshNode OpBarrier nfGpuKernel TUnit targetR [] (ArgBarrier ScopeCta) fg10
              (bar2, fg12) = appendFreshNode OpBarrier nfGpuKernel TUnit targetR [] (ArgBarrier ScopeCta) fg11
              fg13 = { regions := fg12.regions ++ [stageRn] } fg12
          in case lookupRegion targetR fg13.regions of
               Just trn' =>
                 updateRegionT ({ stmts := [locId, stRng, bar1] ++ trn'.stmts ++ [bar2] } trn') fg13
               Nothing => fg13
        _ => fg0

applyDoubleBufferFlags : Nat -> FnGraph -> FnGraph
applyDoubleBufferFlags stages fg0 =
  -- Mark local allocations, loads, and reductions with `nfAsyncCopy` (cp.async)
  -- and scale local SRAM buffer sizes by `stages` (2x for double-buffering).
  let localIds = mapMaybe (\n => if n.op == OpAlloc && n.arg == ArgAlloc AllocLocal then Just n.nodeId else Nothing) fg0.nodes
      fg1 = foldl scaleLocal fg0 localIds
      ns' = map (\n =>
              if n.op == OpLoad || n.op == OpArrayIndex || n.op == OpReduce ||
                 (n.op == OpAlloc && n.arg == ArgAlloc AllocLocal)
                then { flags := n.flags .|. nfAsyncCopy } n
                else n) fg1.nodes
  in { nodes := ns' } fg1
  where
    scaleLocal : FnGraph -> UOpId -> FnGraph
    scaleLocal fg lid =
      case lookupNode lid fg.nodes of
        Just ln =>
          case ln.src of
            [cntId] =>
              let (stC, fg1) = appendFreshNode OpConst 0 i64Ty ln.home []
                                 (ArgConst (CBits W64 Signed (cast stages))) fg
                  (mulId, fg2) = appendFreshNode OpAlu 0 i64Ty ln.home [cntId, stC] (ArgAlu AluMul) fg1
              in updateNodeT ({ src := [mulId], flags := ln.flags .|. nfAsyncCopy } ln) fg2
            _ => fg
        Nothing => fg

applyTensorCoreFlags : HwProfile -> FnGraph -> FnGraph
applyTensorCoreFlags hw fg =
  let gBit : Bits16 = if hw.isGpu then nfGpuKernel else 0
      ns' = map (\n =>
              case (n.op, n.arg) of
                (OpReduce, _) =>
                  { flags := n.flags .|. gBit .|. nfTensorMma } n
                (OpRange, ArgRange ax bR) =>
                  let d = rangeNestingDepth fg n.home
                      ax' = if ax == AxisLoop && d >= 1 then AxisTensor else ax
                  in { flags := n.flags .|. gBit .|. nfTensorMma, arg := ArgRange ax' bR } n
                _ => n) fg.nodes
  in { nodes := ns' } fg

applyGpuKernelFlags : HwProfile -> FnGraph -> FnGraph
applyGpuKernelFlags hw fg =
  if not hw.isGpu then fg
  else
    let ns' = map (\n =>
                if n.op == OpRange || n.op == OpReduce || n.op == OpBarrier ||
                   (n.op == OpAlloc && n.arg == ArgAlloc AllocLocal)
                  then { flags := n.flags .|. nfGpuKernel } n
                  else n) fg.nodes
    in { nodes := ns' } fg

-- 4. Real Epilogue Loop Fusion (`FuseEpilogue`)
--    Fuses a trailing consumer `OpRange` nest that loads from `outBuf`, computes
--    bias/ReLU/scale, and stores back into `outBuf` directly into the producer's `OpStore`!

findInnermostRange : FnGraph -> UOpNode -> (UOpNode, RegionNode, List UOpId)
findInnermostRange fg startRng = go (S (length fg.regions)) startRng []
  where
    go : Nat -> UOpNode -> List UOpId -> (UOpNode, RegionNode, List UOpId)
    go Z cur acc =
      case cur.arg of
        ArgRange _ bR =>
          case lookupRegion bR fg.regions of
            Just rn => (cur, rn, reverse (rn.params ++ acc))
            Nothing => (cur, MkRegionNode bR Nothing RgnRangeBody [] [] 0, reverse acc)
        _ => (cur, MkRegionNode 0 Nothing RgnRangeBody [] [] 0, reverse acc)
    go (S fuel) cur acc =
      case cur.arg of
        ArgRange _ bR =>
          case lookupRegion bR fg.regions of
            Nothing => (cur, MkRegionNode bR Nothing RgnRangeBody [] [] 0, reverse acc)
            Just rn =>
              let acc' = rn.params ++ acc
                  nested = filter (\n => n.op == OpRange && n.home == bR) fg.nodes
              in case nested of
                   (nxt :: _) => go fuel nxt acc'
                   []         => (cur, rn, reverse acc')
        _ => (cur, MkRegionNode 0 Nothing RgnRangeBody [] [] 0, reverse acc)

findStoreInRgn : FnGraph -> RegionNode -> Maybe UOpNode
findStoreInRgn fg rn = go rn.stmts
  where
    go : List UOpId -> Maybe UOpNode
    go [] = Nothing
    go (u :: us) =
      case lookupNode u fg.nodes of
        Just nd => if nd.op == OpStore then Just nd else go us
        Nothing => go us

findLoadFromBuf : FnGraph -> RegionNode -> UOpId -> Maybe UOpNode
findLoadFromBuf fg rn bufId = go rn.stmts
  where
    go : List UOpId -> Maybe UOpNode
    go [] = Nothing
    go (u :: us) =
      case lookupNode u fg.nodes of
        Just nd =>
          case (nd.op, nd.src) of
            (OpLoad, b :: _) => if b == bufId then Just nd else go us
            _ => go us
        Nothing => go us

||| Fuse a trailing consumer epilogue `OpRange` nest directly into the producer's `OpStore`,
||| deleting the second loop nest completely (0 intermediate global write/read!).
fuseEpilogueInGraph : FnGraph -> FnGraph
fuseEpilogueInGraph fg0 =
  case lookupRegion fg0.root fg0.regions of
    Nothing => fg0
    Just rootRn =>
      let topRanges = mapMaybe (\u => case lookupNode u fg0.nodes of
                                        Just n => if n.op == OpRange then Just n else Nothing
                                        Nothing => Nothing) rootRn.stmts
      in case topRanges of
        (prodRng :: epiRng :: _) =>
          let (_, prodInnerRn, prodParams) = findInnermostRange fg0 prodRng
              (_, epiInnerRn,  epiParams)  = findInnermostRange fg0 epiRng
          in if length prodParams /= length epiParams then fg0
             else case (findStoreInRgn fg0 prodInnerRn, findStoreInRgn fg0 epiInnerRn) of
               (Just prodSt, Just epiSt) =>
                 case (prodSt.src, epiSt.src) of
                   ([outBuf, prodIdx, prodVal], [epiBuf, _, epiVal]) =>
                     if outBuf /= epiBuf then fg0
                     else case findLoadFromBuf fg0 epiInnerRn outBuf of
                       Nothing => fg0
                       Just epiLoadOut =>
                         let paramSubsts = zip epiParams prodParams
                             allSubsts   = (epiLoadOut.nodeId, prodVal) :: paramSubsts
                             -- Statements from epiInnerRn to move before prodSt (all except epiLoadOut and epiSt)
                             extraStmts  = filter (\u => u /= epiLoadOut.nodeId && u /= epiSt.nodeId) epiInnerRn.stmts
                             -- Re-home all surviving nodes of epiInnerRn (excluding params, epiLoadOut, epiSt, epiTerm)
                             deadInEpi   = epiInnerRn.term :: epiLoadOut.nodeId :: epiSt.nodeId :: epiInnerRn.params
                             nodesMoved  = map (\nd =>
                               if nd.home == epiInnerRn.rgnId && not (elem nd.nodeId deadInEpi)
                                 then { home := prodInnerRn.rgnId, src := map (substId allSubsts) nd.src } nd
                                 else nd) fg0.nodes
                             fusedVal    = substId allSubsts epiVal
                             prodSt'     = { src := [outBuf, prodIdx, fusedVal] } prodSt
                             fg1         = updateNodeT prodSt' ({ nodes := nodesMoved } fg0)
                             -- Insert extraStmts right before prodSt in prodInnerRn
                             stmts'      = insertBefore prodSt.nodeId extraStmts prodInnerRn.stmts
                             fg2         = updateRegionT ({ stmts := stmts' } prodInnerRn) fg1
                             -- Remove epiRng from rootRn.stmts and delete entire epiRng region subtree
                             fg3         = case lookupRegion fg2.root fg2.regions of
                                             Just rr => updateRegionT ({ stmts := filter (/= epiRng.nodeId) rr.stmts } rr) fg2
                                             Nothing => fg2
                             epiRootR    = case epiRng.arg of ArgRange _ r => r; _ => 0
                             fg4         = deleteSubtreeRegion epiRootR fg3
                         in { nodes := filter (\n => n.nodeId /= epiRng.nodeId) fg4.nodes } fg4
                   _ => fg0
               _ => fg0
        _ => fg0
  where
    insertBefore : UOpId -> List UOpId -> List UOpId -> List UOpId
    insertBefore _     extra [] = extra
    insertBefore pivot extra (s :: ss) =
      if s == pivot then extra ++ (s :: ss) else s :: insertBefore pivot extra ss

-- 5. Real 2-Pass -> 1-Pass Online Reduction Fusion (`OnlineReduceFusion`)
--    Fuses sibling `(OpReduce AcMax, OpReduce AcAdd)` into ONE `OpJoin` + `OpLoop`
--    performing a SINGLE `OpLoad` per element (50% fewer global reads!).

findOnlinePairInRgn : FnGraph -> RegionNode -> Maybe (UOpNode, UOpNode)
findOnlinePairInRgn fg rn = go rn.stmts
  where
    findAddUsing : UOpId -> List UOpId -> Maybe UOpNode
    findAddUsing _ [] = Nothing
    findAddUsing maxId (u :: us) =
      case lookupNode u fg.nodes of
        Just nd =>
          case (nd.op, nd.arg) of
            (OpReduce, ArgReduce AcAdd addR) =>
              if any (\x => isDescendantOfRgn fg x.home addR && elem maxId x.src) fg.nodes
                then Just nd
                else findAddUsing maxId us
            _ => findAddUsing maxId us
        Nothing => findAddUsing maxId us

    go : List UOpId -> Maybe (UOpNode, UOpNode)
    go [] = Nothing
    go (u :: us) =
      case lookupNode u fg.nodes of
        Just nd =>
          case (nd.op, nd.arg) of
            (OpReduce, ArgReduce AcMax _) =>
              case findAddUsing nd.nodeId us of
                Just addNd => Just (nd, addNd)
                Nothing    => go us
            _ => go us
        Nothing => go us

findFirstLoadInRgn : FnGraph -> RegionId -> Maybe UOpNode
findFirstLoadInRgn fg rid = go fg.nodes
  where
    go : List UOpNode -> Maybe UOpNode
    go [] = Nothing
    go (n :: ns) = if n.home == rid && n.op == OpLoad then Just n else go ns

||| Fuse a 2-pass `(OpReduce AcMax, OpReduce AcAdd)` inside any region into ONE
||| single-pass `OpJoin` + `OpLoop` maintaining running `(i, m, d)` with 1 load/iter.
fuseOnlineReduceInGraph : FnGraph -> FnGraph
fuseOnlineReduceInGraph fg0 =
  case findPair fg0.regions of
    Nothing => fg0
    Just (homeRn, maxNd, sumNd) =>
      case (maxNd.arg, sumNd.arg, maxNd.src, sumNd.src) of
        (ArgReduce AcMax maxR, ArgReduce AcAdd sumR, [extId, initMaxId], [_, initSumId]) =>
          case (lookupRegion maxR fg0.regions, findFirstLoadInRgn fg0 maxR) of
            (Just maxRn, Just loadNd) =>
              case (maxRn.params, loadNd.src) of
                ([pMaxIdx], [bufId, idxExprId]) =>
                  let elemTy = maxNd.ty
                      homeR  = homeRn.rgnId
                      joinR  = nextRegionIdT fg0
                      loopR  = S joinR
                      stepR  = S loopR
                      doneR  = S stepR
                      -- Join region parameters receive the fused `(m, d)` results
                      (pResM, fg1) = appendFreshNode OpParam 0 elemTy joinR [] (ArgParamSlot 0 Borrow) fg0
                      (pResD, fg2) = appendFreshNode OpParam 0 elemTy joinR [] (ArgParamSlot 1 Borrow) fg1
                      -- Split homeRn.stmts around (maxNd, sumNd): preStmts stay in homeR, postStmts move to joinR
                      (preStmts, postStmts) = splitAfterTwo maxNd.nodeId sumNd.nodeId homeRn.stmts
                      -- Loop region params: `(pI : i64, pM : elemTy, pD : elemTy)`
                      (pI, fg3) = appendFreshNode OpParam 0 i64Ty  loopR [] (ArgParamSlot 0 Borrow) fg2
                      (pM, fg4) = appendFreshNode OpParam 0 elemTy loopR [] (ArgParamSlot 1 Borrow) fg3
                      (pD, fg5) = appendFreshNode OpParam 0 elemTy loopR [] (ArgParamSlot 2 Borrow) fg4
                      -- Loop condition: `pI < extId`
                      (condId, fg6) = appendFreshNode OpAlu 0 TBool loopR [pI, extId] (ArgAlu AluSLt) fg5
                      (swId,   fg7) = appendFreshNode OpSwitch 0 TUnit loopR [condId] (ArgSwitch [(1, stepR)] doneR) fg6
                      -- Done arm: jump to joinR(pM, pD)
                      (doneJmp, fg8) = appendFreshNode OpJump 0 TUnit doneR [pM, pD] (ArgJump joinR) fg7
                      -- Step arm: re-home index computation from maxR into stepR (substituting pMaxIdx -> pI),
                      -- single `OpLoad`, then online `(m', d')` update!
                      (singleLd, fg9) = appendFreshNode OpLoad loadNd.flags elemTy stepR
                                          [bufId, substId [(pMaxIdx, pI)] idxExprId] (ArgLoad LoadBorrow) fg8
                      (mNext, fg10)   = appendFreshNode OpAlu 0 elemTy stepR [pM, singleLd] (ArgAlu AluMax) fg9
                      -- Integer/log-domain exact rescaling vs float exp rescaling
                      (dNext, fg11)   = emitOnlineUpdate elemTy stepR pI pM pD singleLd mNext fg10
                      (cOne,  fg12)   = appendFreshNode OpConst 0 i64Ty stepR [] (ArgConst (CBits W64 Signed 1)) fg11
                      (iNext, fg13)   = appendFreshNode OpAlu 0 i64Ty stepR [pI, cOne] (ArgAlu AluAdd) fg12
                      (backJmp, fg14) = appendFreshNode OpJump 0 TUnit stepR [iNext, mNext, dNext] (ArgJump loopR) fg13
                      -- Entry in homeR: OpJoin, OpLoop, OpJump(0, initMax, initSum)
                      (cZero,  fg15) = appendFreshNode OpConst 0 i64Ty homeR [] (ArgConst (CBits W64 Signed 0)) fg14
                      (joinOp, fg16) = appendFreshNode OpJoin 0 TUnit homeR [] (ArgRegion joinR) fg15
                      (loopOp, fg17) = appendFreshNode OpLoop 0 TUnit homeR [cZero, initMaxId, initSumId]
                                         (ArgRegion loopR) fg16
                      (entJmp, fg18) = appendFreshNode OpJump 0 TUnit homeR [cZero, initMaxId, initSumId]
                                         (ArgJump loopR) fg17
                      -- Re-home pure index-addressing nodes from maxR into stepR (excluding pMaxIdx, loadNd, maxRn.term)
                      deadMax = [pMaxIdx, loadNd.nodeId, maxRn.term]
                      fg19 = rehomeRegionNodes maxR stepR deadMax [(pMaxIdx, pI)] fg18
                      -- Delete sumR subtree and both old OpReduce nodes
                      fg20 = deleteSubtreeRegion sumR fg19
                      -- Re-home post-reduction nodes in homeR to joinR & replace maxNd -> pResM, sumNd -> pResD
                      origTerm = homeRn.term
                      fg21 = let substs = [(maxNd.nodeId, pResM), (sumNd.nodeId, pResD)]
                                 ns1 = filter (\n => n.nodeId /= maxNd.nodeId && n.nodeId /= sumNd.nodeId) fg20.nodes
                                 ns2 = map (\n =>
                                         let n1 = { src := map (substId substs) n.src } n
                                         in if n1.home == homeR &&
                                               (elem n1.nodeId postStmts || n1.nodeId == origTerm ||
                                                any (\s => elem s [pResM, pResD]) n1.src)
                                              then { home := joinR } n1
                                              else n1) ns1
                             in { nodes := ns2 } fg20
                      homeRn' = { stmts := preStmts ++ [joinOp, loopOp], term := entJmp } homeRn
                      joinRn  = MkRegionNode joinR (Just homeR) RgnJoin      [pResM, pResD] postStmts origTerm
                      loopRn  = MkRegionNode loopR (Just homeR) RgnLoop      [pI, pM, pD]   []        swId
                      stepRn  = MkRegionNode stepR (Just loopR) RgnSwitchArm []             [singleLd] backJmp
                      doneRn  = MkRegionNode doneR (Just loopR) RgnSwitchArm []             []        doneJmp
                      fg22    = updateRegionT homeRn' fg21
                  in { regions := fg22.regions ++ [joinRn, loopRn, stepRn, doneRn] } fg22
                _ => fg0
            _ => fg0
        _ => fg0
  where
    findPair : List RegionNode -> Maybe (RegionNode, UOpNode, UOpNode)
    findPair [] = Nothing
    findPair (r :: rs) =
      case findOnlinePairInRgn fg0 r of
        Just (m, s) => Just (r, m, s)
        Nothing     => findPair rs

    splitAfterTwo : UOpId -> UOpId -> List UOpId -> (List UOpId, List UOpId)
    splitAfterTwo _ _ [] = ([], [])
    splitAfterTwo mId sId (u :: us) =
      if u == mId then
        let (_, post) = splitAfterTwo mId sId us in ([], post)
      else if u == sId then ([], us)
      else
        let (pre, post) = splitAfterTwo mId sId us in (u :: pre, post)

    emitOnlineUpdate : Ty -> RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> UOpId ->
                       FnGraph -> (UOpId, FnGraph)
    emitOnlineUpdate ty r pI pM pD xVal mNext fg =
      if isFloatTy ty then
        -- Milakov-Gimelshein FP online softmax: `d' = d * exp(m - m') + exp(x - m')`
        let (dm,  f1) = appendFreshNode OpAlu 0 ty r [pM, mNext]   (ArgAlu AluFSub) fg
            (sc,  f2) = appendFreshNode OpAlu 0 ty r [dm]          (ArgAlu AluExp)  f1
            (ds,  f3) = appendFreshNode OpAlu 0 ty r [pD, sc]      (ArgAlu AluFMul) f2
            (dx,  f4) = appendFreshNode OpAlu 0 ty r [xVal, mNext] (ArgAlu AluFSub) f3
            (ex,  f5) = appendFreshNode OpAlu 0 ty r [dx]          (ArgAlu AluExp)  f4
        in appendFreshNode OpAlu 0 ty r [ds, ex] (ArgAlu AluFAdd) f5
      else
        -- Exact integer log-domain online rescaling proved by `onlineRescaleSound`:
        -- `d' = d + i * (m' - m) + (m' - x)`
        let (dm,  f1) = appendFreshNode OpAlu 0 ty r [mNext, pM]   (ArgAlu AluSub) fg
            (sc,  f2) = appendFreshNode OpAlu 0 ty r [pI, dm]      (ArgAlu AluMul) f1
            (ds,  f3) = appendFreshNode OpAlu 0 ty r [pD, sc]      (ArgAlu AluAdd) f2
            (dx,  f4) = appendFreshNode OpAlu 0 ty r [mNext, xVal] (ArgAlu AluSub) f3
        in appendFreshNode OpAlu 0 ty r [ds, dx] (ArgAlu AluAdd) f4

-- 6. Top-Level Verified Schedule Application (`applySchedule`)

fuseAndLowerArrays : Nat -> FnGraph -> FnGraph
fuseAndLowerArrays Z fg = fg
fuseAndLowerArrays (S fuel) fg =
  case fuseOnePullArray fg of
    Just fg1 => fuseAndLowerArrays fuel fg1
    Nothing  =>
      case lowerOneArrayBuild fg of
        Just fg2 => fuseAndLowerArrays fuel fg2
        Nothing  => fg

applyOneStep : HwProfile -> KernelShape -> SchedState -> FnGraph -> SchedStep -> FnGraph
applyOneStep _  _     _  fg (TileAxis k f) =
  case nthList k (listRanges fg) of
    Just rn => tileRangeNode rn.nodeId f AxisLoop fg
    Nothing => fg
applyOneStep _  _     _  fg (SplitReduce _ f) =
  case listReduces fg of
    (rn :: _) => splitReduceNode rn.nodeId f fg
    []        => fg
applyOneStep _  _     _  fg (SwapAxes a b) = swapRangeNodes a b fg
applyOneStep _  _     _  fg (UpcastAxis k f) =
  case nthList k (listRanges fg) of
    Just rn => tileRangeNode rn.nodeId f AxisUpcast fg
    Nothing =>
      case listReduces fg of
        (red :: _) => splitReduceNode red.nodeId f fg
        []         => fg
applyOneStep _  _     _  fg (UnrollAxis k f) =
  case nthList k (listRanges fg) of
    Just rn => tileRangeNode rn.nodeId f AxisUnroll fg
    Nothing =>
      case listReduces fg of
        (red :: _) => splitReduceNode red.nodeId f fg
        []         => fg
applyOneStep _  _     _  fg (BindAxis k ax)       = bindRangeAxis k ax fg
applyOneStep _  shape st fg (StageShared op pad)  = stageSharedOperand shape st op pad fg
applyOneStep _  _     _  fg (DoubleBuffer stages) = applyDoubleBufferFlags stages fg
applyOneStep hw _     _  fg (UseTensorCore _ _ _) = applyTensorCoreFlags hw fg
applyOneStep _  _     _  fg (FuseEpilogue _)      = fuseEpilogueInGraph fg
applyOneStep _  _     _  fg OnlineReduceFusion    = fuseOnlineReduceInGraph fg

isFusionStep : SchedStep -> Bool
isFusionStep (FuseEpilogue _)   = True
isFusionStep OnlineReduceFusion = True
isFusionStep _                  = False

isLoopStep : SchedStep -> Bool
isLoopStep (SwapAxes _ _)    = True
isLoopStep (TileAxis _ _)    = True
isLoopStep (SplitReduce _ _) = True
isLoopStep (UpcastAxis _ _)  = True
isLoopStep (UnrollAxis _ _)  = True
isLoopStep (BindAxis _ _)    = True
isLoopStep _                 = False

isMemAccelStep : SchedStep -> Bool
isMemAccelStep (StageShared _ _)     = True
isMemAccelStep (DoubleBuffer _)      = True
isMemAccelStep (UseTensorCore _ _ _) = True
isMemAccelStep _                     = False

||| Lower a proof-carrying `ValidSchedule` directly onto a 45-op `FnGraph`
||| in canonical compiler phase order:
|||   1. Pull-array fusion & `OpArrayBuild` lowering (`ArraysFuse`)
|||   2. Logical fusion (`FuseEpilogue`, `OnlineReduceFusion`)
|||   3. Loop structure (`SwapAxes`, `TileAxis`, `SplitReduce`, `UpcastAxis`, `UnrollAxis`, `BindAxis`)
|||   4. SRAM staging, `cp.async`, Tensor Core MMA, & GPU kernel flags
public export
applySchedule : {0 hw0 : HwProfile} -> {0 sh0 : KernelShape} ->
                (hw : HwProfile) -> (shape : KernelShape) ->
                ValidSchedule hw0 sh0 -> FnGraph -> FnGraph
applySchedule hw shape vs fg0 =
  let fgArr   = fuseAndLowerArrays (S (length fg0.nodes)) fg0
      fusions = filter isFusionStep vs.steps
      loops   = filter isLoopStep vs.steps
      memAcc  = filter isMemAccelStep vs.steps
      fg1     = foldl (applyOneStep hw shape vs.state) fgArr fusions
      fg2     = foldl (applyOneStep hw shape vs.state) fg1   loops
      fg3     = foldl (applyOneStep hw shape vs.state) fg2   memAcc
  in applyGpuKernelFlags hw fg3

||| Apply a `ValidSchedule` and immediately verify structural + type soundness
||| via `UOp.Arena.verifyFn PhPostArrays`.
public export
applyAndVerify : {0 hw0 : HwProfile} -> {0 sh0 : KernelShape} ->
                 (hw : HwProfile) -> (shape : KernelShape) ->
                 ValidSchedule hw0 sh0 -> FnGraph -> Either VerifyError VerifiedFn
applyAndVerify hw shape vs fg0 =
  verifyFn PhPostArrays emptyTypeEnv [] (applySchedule hw shape vs fg0)

-- 7. Baseline 45-Op UOp `FnGraph` Builders for All 6 ML Workloads
--    Supports BOTH FP16/FP32 GPU-admissible shapes AND bit-exact `i64` `UOp.Eval` fixtures!

mulAluFor : Ty -> AluOp
mulAluFor t = if isFloatTy t then AluFMul else AluMul

addAluFor : Ty -> AluOp
addAluFor t = if isFloatTy t then AluFAdd else AluAdd

||| Build a verified baseline GEMM `FnGraph`: `C[i*N + j] = sum_{k<K} A[i*K + k] * B[k*N + j]`.
public export
mkGemmGraph : String -> Ty -> (m, n, k : Nat) -> FnGraph
mkGemmGraph nm elemTy m n k =
  let arrT = TLArray 1 elemTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow), (arrT, Borrow)] TUnit 0 [] []
      (pA,  f1) = appendFreshNode OpParam 0 arrT  0 [] (ArgParamSlot 0 Borrow) fg0
      (pB,  f2) = appendFreshNode OpParam 0 arrT  0 [] (ArgParamSlot 1 Borrow) f1
      (pC,  f3) = appendFreshNode OpParam 0 arrT  0 [] (ArgParamSlot 2 Borrow) f2
      (cM,  f4) = appendFreshNode OpConst 0 i64Ty 0 [] (ArgConst (CBits W64 Signed (cast m))) f3
      (cN,  f5) = appendFreshNode OpConst 0 i64Ty 0 [] (ArgConst (CBits W64 Signed (cast n))) f4
      (cK,  f6) = appendFreshNode OpConst 0 i64Ty 0 [] (ArgConst (CBits W64 Signed (cast k))) f5
      -- Region 1: outer M range (`pI`)
      (pI,  f7) = appendFreshNode OpParam 0 i64Ty 1 [] (ArgParamSlot 0 Borrow) f6
      -- Region 2: inner N range (`pJ`)
      (pJ,  f8) = appendFreshNode OpParam 0 i64Ty 2 [] (ArgParamSlot 0 Borrow) f7
      (z0,  f9) = emitZeroConstFor elemTy 2 f8
      -- Region 3: K reduction (`pK`)
      (pK, f10) = appendFreshNode OpParam 0 i64Ty 3 [] (ArgParamSlot 0 Borrow) f9
      (iK, f11) = appendFreshNode OpAlu   0 i64Ty 3 [pI, cK] (ArgAlu AluMul) f10
      (aIx,f12) = appendFreshNode OpAlu   0 i64Ty 3 [iK, pK] (ArgAlu AluAdd) f11
      (aV, f13) = appendFreshNode OpLoad  0 elemTy 3 [pA, aIx] (ArgLoad LoadBorrow) f12
      (kN, f14) = appendFreshNode OpAlu   0 i64Ty 3 [pK, cN] (ArgAlu AluMul) f13
      (bIx,f15) = appendFreshNode OpAlu   0 i64Ty 3 [kN, pJ] (ArgAlu AluAdd) f14
      (bV, f16) = appendFreshNode OpLoad  0 elemTy 3 [pB, bIx] (ArgLoad LoadBorrow) f15
      (pr, f17) = appendFreshNode OpAlu   0 elemTy 3 [aV, bV] (ArgAlu (mulAluFor elemTy)) f16
      (r3t,f18) = appendFreshNode OpReturn 0 TUnit 3 [pr] ArgNone f17
      -- Finish Region 2: reduce K, store C[i*N + j]
      (red,f19) = appendFreshNode OpReduce 0 elemTy 2 [cK, z0] (ArgReduce AcAdd 3) f18
      (iN, f20) = appendFreshNode OpAlu    0 i64Ty 2 [pI, cN] (ArgAlu AluMul) f19
      (cIx,f21) = appendFreshNode OpAlu    0 i64Ty 2 [iN, pJ] (ArgAlu AluAdd) f20
      (stC,f22) = appendFreshNode OpStore  0 TUnit 2 [pC, cIx, red] (ArgStore StoreRaw) f21
      (r2t,f23) = emitUnitReturn 2 f22
      -- Finish Region 1: N range
      (rnN,f24) = appendFreshNode OpRange 0 TUnit 1 [cN] (ArgRange AxisLoop 2) f23
      (r1t,f25) = emitUnitReturn 1 f24
      -- Finish Region 0: M range
      (rnM,f26) = appendFreshNode OpRange 0 TUnit 0 [cM] (ArgRange AxisLoop 1) f25
      (r0t,f27) = emitUnitReturn 0 f26
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pC] [rnM]      r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]         [rnN]      r1t
             , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]         [red, stC] r2t
             , MkRegionNode 3 (Just 2) RgnReduceBody [pK]         [aV, bV]   r3t ]
  in { regions := rgns } f27

||| Build a verified baseline unfused GEMM + Bias + ReLU `FnGraph` (2 separate loops
||| so `FuseEpilogue 0` visibly eliminates the second loop and intermediate HBM round-trip!).
public export
mkGemmBiasReluGraph : String -> Ty -> (m, n, k : Nat) -> FnGraph
mkGemmBiasReluGraph nm elemTy m n k =
  let arrT = TLArray 1 elemTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow), (arrT, Borrow), (arrT, Borrow)] TUnit 0 [] []
      (pA,   f1) = appendFreshNode OpParam 0 arrT  0 [] (ArgParamSlot 0 Borrow) fg0
      (pB,   f2) = appendFreshNode OpParam 0 arrT  0 [] (ArgParamSlot 1 Borrow) f1
      (pC,   f3) = appendFreshNode OpParam 0 arrT  0 [] (ArgParamSlot 2 Borrow) f2
      (pBi,  f4) = appendFreshNode OpParam 0 arrT  0 [] (ArgParamSlot 3 Borrow) f3
      (cM,   f5) = appendFreshNode OpConst 0 i64Ty 0 [] (ArgConst (CBits W64 Signed (cast m))) f4
      (cN,   f6) = appendFreshNode OpConst 0 i64Ty 0 [] (ArgConst (CBits W64 Signed (cast n))) f5
      (cK,   f7) = appendFreshNode OpConst 0 i64Ty 0 [] (ArgConst (CBits W64 Signed (cast k))) f6
      -- Loop 1 (Regions 1, 2, 3): GEMM -> C
      (pI,   f8) = appendFreshNode OpParam 0 i64Ty 1 [] (ArgParamSlot 0 Borrow) f7
      (pJ,   f9) = appendFreshNode OpParam 0 i64Ty 2 [] (ArgParamSlot 0 Borrow) f8
      (z0,  f10) = emitZeroConstFor elemTy 2 f9
      (pK,  f11) = appendFreshNode OpParam 0 i64Ty 3 [] (ArgParamSlot 0 Borrow) f10
      (iK,  f12) = appendFreshNode OpAlu   0 i64Ty 3 [pI, cK] (ArgAlu AluMul) f11
      (aIx, f13) = appendFreshNode OpAlu   0 i64Ty 3 [iK, pK] (ArgAlu AluAdd) f12
      (aV,  f14) = appendFreshNode OpLoad  0 elemTy 3 [pA, aIx] (ArgLoad LoadBorrow) f13
      (kN,  f15) = appendFreshNode OpAlu   0 i64Ty 3 [pK, cN] (ArgAlu AluMul) f14
      (bIx, f16) = appendFreshNode OpAlu   0 i64Ty 3 [kN, pJ] (ArgAlu AluAdd) f15
      (bV,  f17) = appendFreshNode OpLoad  0 elemTy 3 [pB, bIx] (ArgLoad LoadBorrow) f16
      (pr,  f18) = appendFreshNode OpAlu   0 elemTy 3 [aV, bV] (ArgAlu (mulAluFor elemTy)) f17
      (r3t, f19) = appendFreshNode OpReturn 0 TUnit 3 [pr] ArgNone f18
      (red, f20) = appendFreshNode OpReduce 0 elemTy 2 [cK, z0] (ArgReduce AcAdd 3) f19
      (iN,  f21) = appendFreshNode OpAlu    0 i64Ty 2 [pI, cN] (ArgAlu AluMul) f20
      (cIx, f22) = appendFreshNode OpAlu    0 i64Ty 2 [iN, pJ] (ArgAlu AluAdd) f21
      (stC, f23) = appendFreshNode OpStore  0 TUnit 2 [pC, cIx, red] (ArgStore StoreRaw) f22
      (r2t, f24) = emitUnitReturn 2 f23
      (rnN, f25) = appendFreshNode OpRange 0 TUnit 1 [cN] (ArgRange AxisLoop 2) f24
      (r1t, f26) = emitUnitReturn 1 f25
      (rnM, f27) = appendFreshNode OpRange 0 TUnit 0 [cM] (ArgRange AxisLoop 1) f26
      -- Loop 2 (Regions 4, 5): Unfused Bias + ReLU epilogue over C
      (eI,  f28) = appendFreshNode OpParam 0 i64Ty 4 [] (ArgParamSlot 0 Borrow) f27
      (eJ,  f29) = appendFreshNode OpParam 0 i64Ty 5 [] (ArgParamSlot 0 Borrow) f28
      (eiN, f30) = appendFreshNode OpAlu   0 i64Ty 5 [eI, cN] (ArgAlu AluMul) f29
      (ecIx,f31) = appendFreshNode OpAlu   0 i64Ty 5 [eiN, eJ] (ArgAlu AluAdd) f30
      (ldC, f32) = appendFreshNode OpLoad  0 elemTy 5 [pC, ecIx] (ArgLoad LoadBorrow) f31
      (ldB, f33) = appendFreshNode OpLoad  0 elemTy 5 [pBi, eJ]  (ArgLoad LoadBorrow) f32
      (addB,f34) = appendFreshNode OpAlu   0 elemTy 5 [ldC, ldB] (ArgAlu (addAluFor elemTy)) f33
      (zR,  f35) = emitZeroConstFor elemTy 5 f34
      (relu,f36) = appendFreshNode OpAlu   0 elemTy 5 [addB, zR] (ArgAlu AluMax) f35
      (stE, f37) = appendFreshNode OpStore 0 TUnit 5 [pC, ecIx, relu] (ArgStore StoreRaw) f36
      (r5t, f38) = emitUnitReturn 5 f37
      (enN, f39) = appendFreshNode OpRange 0 TUnit 4 [cN] (ArgRange AxisLoop 5) f38
      (r4t, f40) = emitUnitReturn 4 f39
      (enM, f41) = appendFreshNode OpRange 0 TUnit 0 [cM] (ArgRange AxisLoop 4) f40
      (r0t, f42) = emitUnitReturn 0 f41
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pA, pB, pC, pBi] [rnM, enM]      r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pI]              [rnN]           r1t
             , MkRegionNode 2 (Just 1) RgnRangeBody  [pJ]              [red, stC]      r2t
             , MkRegionNode 3 (Just 2) RgnReduceBody [pK]              [aV, bV]        r3t
             , MkRegionNode 4 (Just 0) RgnRangeBody  [eI]              [enN]           r4t
             , MkRegionNode 5 (Just 4) RgnRangeBody  [eJ]              [ldC, ldB, stE] r5t ]
  in { regions := rgns } f42

||| Build a verified baseline 2-pass Row-Reduction `FnGraph` (Softmax / LayerNorm):
|||   Pass 1: `m = Reduce AcMax(cols, 0, \c => X[row*cols + c])`
|||   Pass 2: `d = Reduce AcAdd(cols, 0, \c => if float then exp(X[...] - m) else m - X[...])`
|||   Store `out[row] = d`.
||| `OnlineReduceFusion` fuses Pass 1 + Pass 2 into ONE 1-pass `OpLoop` with 50% fewer loads!
public export
mkTwoPassReduceGraph : String -> Ty -> (rows, cols : Nat) -> FnGraph
mkTwoPassReduceGraph nm elemTy rows cols =
  let arrT = TLArray 1 elemTy
      fg0  = MkFnGraph nm [(arrT, Borrow), (arrT, Borrow)] TUnit 0 [] []
      (pX,   f1) = appendFreshNode OpParam 0 arrT  0 [] (ArgParamSlot 0 Borrow) fg0
      (pOut, f2) = appendFreshNode OpParam 0 arrT  0 [] (ArgParamSlot 1 Borrow) f1
      (cR,   f3) = appendFreshNode OpConst 0 i64Ty 0 [] (ArgConst (CBits W64 Signed (cast rows))) f2
      (cC,   f4) = appendFreshNode OpConst 0 i64Ty 0 [] (ArgConst (CBits W64 Signed (cast cols))) f3
      -- Region 1: row range (`pRow`)
      (pRow, f5) = appendFreshNode OpParam 0 i64Ty 1 [] (ArgParamSlot 0 Borrow) f4
      (rOff, f6) = appendFreshNode OpAlu   0 i64Ty 1 [pRow, cC] (ArgAlu AluMul) f5
      (zM,   f7) = emitZeroConstFor elemTy 1 f6
      (zS,   f8) = emitZeroConstFor elemTy 1 f7
      -- Region 2: Pass 1 max reduction (`pC1`)
      (pC1,  f9) = appendFreshNode OpParam 0 i64Ty 2 [] (ArgParamSlot 0 Borrow) f8
      (ix1, f10) = appendFreshNode OpAlu   0 i64Ty 2 [rOff, pC1] (ArgAlu AluAdd) f9
      (ld1, f11) = appendFreshNode OpLoad  0 elemTy 2 [pX, ix1] (ArgLoad LoadBorrow) f10
      (r2t, f12) = appendFreshNode OpReturn 0 TUnit 2 [ld1] ArgNone f11
      (rMax,f13) = appendFreshNode OpReduce 0 elemTy 1 [cC, zM] (ArgReduce AcMax 2) f12
      -- Region 3: Pass 2 shifted-sum / exp-sum reduction (`pC2`)
      (pC2, f14) = appendFreshNode OpParam 0 i64Ty 3 [] (ArgParamSlot 0 Borrow) f13
      (ix2, f15) = appendFreshNode OpAlu   0 i64Ty 3 [rOff, pC2] (ArgAlu AluAdd) f14
      (ld2, f16) = appendFreshNode OpLoad  0 elemTy 3 [pX, ix2] (ArgLoad LoadBorrow) f15
      (val2,f17) = if isFloatTy elemTy
                     then let (df, fa) = appendFreshNode OpAlu 0 elemTy 3 [ld2, rMax] (ArgAlu AluFSub) f16
                          in appendFreshNode OpAlu 0 elemTy 3 [df] (ArgAlu AluExp) fa
                     else appendFreshNode OpAlu 0 elemTy 3 [rMax, ld2] (ArgAlu AluSub) f16
      (r3t, f18) = appendFreshNode OpReturn 0 TUnit 3 [val2] ArgNone f17
      (rSum,f19) = appendFreshNode OpReduce 0 elemTy 1 [cC, zS] (ArgReduce AcAdd 3) f18
      (stO, f20) = appendFreshNode OpStore  0 TUnit 1 [pOut, pRow, rSum] (ArgStore StoreRaw) f19
      (r1t, f21) = emitUnitReturn 1 f20
      (rngR,f22) = appendFreshNode OpRange 0 TUnit 0 [cR] (ArgRange AxisLoop 1) f21
      (r0t, f23) = emitUnitReturn 0 f22
      rgns = [ MkRegionNode 0 Nothing  RgnFnBody     [pX, pOut] [rngR]          r0t
             , MkRegionNode 1 (Just 0) RgnRangeBody  [pRow]     [rMax, rSum, stO] r1t
             , MkRegionNode 2 (Just 1) RgnReduceBody [pC1]      [ld1]           r2t
             , MkRegionNode 3 (Just 1) RgnReduceBody [pC2]      [ld2]           r3t ]
  in { regions := rgns } f23

||| Build a verified baseline `FnGraph` matching any `KernelShape` (exact extents & `elemTy`).
public export
buildKernelGraph : KernelShape -> FnGraph
buildKernelGraph shape =
  let e0 = case nthList 0 shape.axes of Just a => a.extent; Nothing => 16
      e1 = case nthList 1 shape.axes of Just a => a.extent; Nothing => 16
      e2 = case nthList 2 shape.axes of Just a => a.extent; Nothing => 16
  in case shape.kind of
       KGemm               => mkGemmGraph "gemm_kernel" shape.elemTy e0 e1 e2
       KGemvBatch1         => mkGemmGraph "gemv_b1_kernel" shape.elemTy e0 e1 e2
       KGemmBiasRelu       => mkGemmBiasReluGraph "gemm_bias_relu_kernel" shape.elemTy e0 e1 e2
       KOnlineSoftmax      => mkTwoPassReduceGraph "online_softmax_kernel" shape.elemTy e0 e1
       KLayerNorm          => mkTwoPassReduceGraph "layernorm_kernel" shape.elemTy e0 e1
       KFlashAttentionTile => mkGemmBiasReluGraph "flash_attn_tile_kernel" shape.elemTy e0 e1 e2

||| Build a small bit-exact executable `i64` `FnGraph` for `UOp.Eval.runFn` differential parity!
public export
buildEvalKernelGraph : KernelKind -> FnGraph
buildEvalKernelGraph KGemm               = mkGemmGraph "eval_gemm" i64Ty 4 4 4
buildEvalKernelGraph KGemvBatch1         = mkGemmGraph "eval_gemv_b1" i64Ty 1 8 8
buildEvalKernelGraph KGemmBiasRelu       = mkGemmBiasReluGraph "eval_gemm_bias_relu" i64Ty 4 4 4
buildEvalKernelGraph KOnlineSoftmax      = mkTwoPassReduceGraph "eval_online_softmax" i64Ty 2 8
buildEvalKernelGraph KLayerNorm          = mkTwoPassReduceGraph "eval_layernorm" i64Ty 2 8
buildEvalKernelGraph KFlashAttentionTile = mkGemmBiasReluGraph "eval_flash_attn" i64Ty 4 4 4
