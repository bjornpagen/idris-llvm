-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Static `.rodata` promotion for pure closed constant constructor cells.
|||
||| Marks closed `OpCon` cells (zero holes, non-`in_place`-promised sum, not a
||| `Reset` target, and every operand either `OpConst` or an already-static `OpCon`)
||| with `nfStaticCell` via a fuel-free monotone fixpoint.
module UOp.Pass.StaticPromote

import Data.Bits
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Borrow

%default total

||| Machine-checked invariant: OR-ing `nfStaticCell` (`1`) into any `Bits16` flag
||| word sets bit 0, ensuring `isStaticCellFlag` is unconditionally true.
public export
setStaticFlag : Bits16 -> Bits16
setStaticFlag fl = fl .|. nfStaticCell

public export
staticFlagOnZero : isStaticCellFlag (setStaticFlag 0) = True
staticFlagOnZero = Refl

||| Sum IDs directly rebuilt in place through a `Unique` parameter (destructured
||| and constructed in the same function). Static promotion excludes these sums
||| and any type covering them (`coveredPromise`), including `TLArray`.
inPlacePromisedSums : UIRModule -> List Nat
inPlacePromisedSums mod = concatMap fnPromised mod.fns
  where
    destructures : FnGraph -> UOpId -> Bool
    destructures fg pid =
      any (\nd => case (nd.op, nd.src) of
                    (OpTag,   s :: _) => s == pid
                    (OpField, s :: _) => s == pid
                    _                 => False) fg.nodes

    constructsSum : FnGraph -> Nat -> Bool
    constructsSum fg sid =
      any (\nd => case (nd.op, nd.arg) of
                    (OpCon, ArgCon csid _ 0) => csid == sid && not (isStaticCellFlag nd.flags)
                    _                        => False) fg.nodes

    fnPromised : FnGraph -> List Nat
    fnPromised fg =
      case lookupRegion fg.root fg.regions of
        Nothing   => []
        Just root =>
          mapMaybe (\((ty, mode), pid) =>
                      case (mode, ty) of
                        (Unique, TSum sid) =>
                          if destructures fg pid && constructsSum fg sid then Just sid else Nothing
                        _ => Nothing)
                   (zip fg.params root.params)

enrichInPlaceEnv : UIRModule -> TypeEnv -> TypeEnv
enrichInPlaceEnv mod tenv =
  let promised = inPlacePromisedSums mod
  in { sums := map (\sm => { hasInPlacePromise := sm.hasInPlacePromise || elem sm.sumId promised } sm) tenv.sums } tenv

collectResetTargets : List UOpNode -> List UOpId
collectResetTargets [] = []
collectResetTargets (nd :: ns) =
  case (nd.op, nd.src) of
    (OpReset, x :: _) => x :: collectResetTargets ns
    _                 => collectResetTargets ns

isStaticOperand : List UOpNode -> List UOpId -> UOpId -> Bool
isStaticOperand nodes staticIds u =
  case lookupNode u nodes of
    Nothing => False
    Just sn =>
      sn.op == OpConst ||
      (sn.op == OpCon && (isStaticCellFlag sn.flags || elem sn.nodeId staticIds))

promoteFnOnce : TypeEnv -> List UOpId -> List UOpNode -> List UOpId ->
                (List UOpNode, List UOpId, Nat)
promoteFnOnce tenv resetTargets nodes0 staticIds0 = go nodes0 staticIds0 0
  where
    go : List UOpNode -> List UOpId -> Nat -> (List UOpNode, List UOpId, Nat)
    go [] sids cnt = ([], sids, cnt)
    go (nd :: rest) sids cnt =
      let canPromote =
            case (nd.op, nd.arg) of
              (OpCon, ArgCon _ _ hmask) =>
                hmask == 0
                && not (isStaticCellFlag nd.flags)
                && not (elem nd.nodeId sids)
                && not (elem nd.nodeId resetTargets)
                && not (coveredPromise tenv nd.ty)
                && all (isStaticOperand nodes0 sids) nd.src
              _ => False
          (nd1, sids1, cnt1) =
            if canPromote
              then ({ flags := setStaticFlag nd.flags } nd, nd.nodeId :: sids, S cnt)
              else (nd, sids, cnt)
          (rest1, sids2, cnt2) = go rest sids1 cnt1
      in (nd1 :: rest1, sids2, cnt2)

promoteFnFix : Nat -> TypeEnv -> List UOpId -> FnGraph -> List UOpId -> Nat -> (FnGraph, Nat)
promoteFnFix Z _ _ fg _ totalCnt = (fg, totalCnt)
promoteFnFix (S fuel) tenv resetTargets fg staticIds totalCnt =
  let (nodes1, staticIds1, added) = promoteFnOnce tenv resetTargets fg.nodes staticIds
      fg1 = { nodes := nodes1 } fg
  in if added == 0
       then (fg1, totalCnt)
       else promoteFnFix fuel tenv resetTargets fg1 staticIds1 (totalCnt + added)

||| Promote closed constant `OpCon` cells in a single function graph.
public export
promoteStaticInFn : TypeEnv -> FnGraph -> (FnGraph, Nat)
promoteStaticInFn tenv fg =
  if isNil fg.nodes then (fg, 0)
  else
    let rts = collectResetTargets fg.nodes
        initStatic = map (.nodeId) (filter (\n => n.op == OpCon && isStaticCellFlag n.flags) fg.nodes)
    in promoteFnFix (S (length fg.nodes)) tenv rts fg initStatic 0

||| Run static `.rodata` cell promotion across every function in `mod`.
public export
runStaticPromotion : TypeEnv -> UIRModule -> (UIRModule, Nat)
runStaticPromotion tenv mod =
  let tenv' = enrichInPlaceEnv mod tenv
      (fns', cnt) = go tenv' mod.fns
  in ({ fns := fns' } mod, cnt)
  where
    go : TypeEnv -> List FnGraph -> (List FnGraph, Nat)
    go _ [] = ([], 0)
    go env (fg :: rest) =
      let (fg1, c1) = promoteStaticInFn env fg
          (rs1, c2) = go env rest
      in (fg1 :: rs1, c1 + c2)
