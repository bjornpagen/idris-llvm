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
import UOp.Pass.Layout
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

-- Cached per-module `coveredPromise` least fixpoint over `NatMap Bool`.
-- Computes the exact same fixpoint as `UOp.Types.coveredPromise` ONCE per module
-- with early termination and O(log S) lookup per `OpCon`.

mutual
  coveredByMap : NatMap Bool -> Ty -> Bool
  coveredByMap pm (TSum sid)    = fromMaybe True (nmLookup sid pm)
  coveredByMap pm (TProd xs)    = coveredListByMap pm xs
  coveredByMap pm (TArray _ a)  = coveredByMap pm a
  coveredByMap _  (TLArray _ _) = True
  coveredByMap pm (TMemo a)     = coveredByMap pm a
  coveredByMap _  _             = False

  coveredListByMap : NatMap Bool -> List Ty -> Bool
  coveredListByMap _  []        = False
  coveredListByMap pm (x :: xs) = coveredByMap pm x || coveredListByMap pm xs

computePromiseMap : TypeEnv -> NatMap Bool
computePromiseMap env =
  let init = nmFromList (map (\sm => (sm.sumId, sm.hasInPlacePromise)) env.sums)
  in iter (S (length env.sums)) init
  where
    stepSums : List SumMeta -> NatMap Bool -> NatMap Bool -> Bool -> (NatMap Bool, Bool)
    stepSums [] _ acc ch = (acc, ch)
    stepSums (sm :: rest) cur acc ch =
      if fromMaybe False (nmLookup sm.sumId cur)
        then stepSums rest cur acc ch
        else if any (coveredListByMap cur) sm.ctors
          then stepSums rest cur (nmInsert sm.sumId True acc) True
          else stepSums rest cur acc ch

    iter : Nat -> NatMap Bool -> NatMap Bool
    iter Z m = m
    iter (S k) m =
      let (m1, ch) = stepSums env.sums m m False
      in if ch then iter k m1 else m1

||| Sum IDs directly rebuilt in place through a `Unique` parameter (destructured
||| and constructed in the same function). Static promotion excludes these sums
||| and any type covering them (`coveredPromise`), including `TLArray`.
inPlacePromisedSums : UIRModule -> NatSet
inPlacePromisedSums mod = foldl collectFn nsEmpty mod.fns
  where
    hasUniqueSumParam : List (Ty, OwnershipMode) -> Bool
    hasUniqueSumParam [] = False
    hasUniqueSumParam ((TSum _, Unique) :: _) = True
    hasUniqueSumParam (_ :: rest) = hasUniqueSumParam rest

    scanFnNodes : List UOpNode -> NatSet -> NatSet -> (NatSet, NatSet)
    scanFnNodes [] destr constr = (destr, constr)
    scanFnNodes (nd :: rest) destr constr =
      case (nd.op, nd.arg, nd.src) of
        (OpTag,   _, s :: _) => scanFnNodes rest (nsInsert s destr) constr
        (OpField, _, s :: _) => scanFnNodes rest (nsInsert s destr) constr
        (OpCon, ArgCon csid _ 0, _) =>
          if not (isStaticCellFlag nd.flags)
            then scanFnNodes rest destr (nsInsert csid constr)
            else scanFnNodes rest destr constr
        _ => scanFnNodes rest destr constr

    matchParams : NatSet -> NatSet -> List (Ty, OwnershipMode) -> List UOpId -> NatSet -> NatSet
    matchParams _ _ [] _ acc = acc
    matchParams _ _ _ [] acc = acc
    matchParams destr constr ((ty, mode) :: ps) (pid :: pids) acc =
      let acc1 = case (mode, ty) of
                   (Unique, TSum sid) =>
                     if nsMember pid destr && nsMember sid constr
                       then nsInsert sid acc
                       else acc
                   _ => acc
      in matchParams destr constr ps pids acc1

    collectFn : NatSet -> FnGraph -> NatSet
    collectFn acc fg =
      if not (hasUniqueSumParam fg.params) then acc
      else case lookupRegion fg.root fg.regions of
        Nothing   => acc
        Just root =>
          let (destr, constr) = scanFnNodes fg.nodes nsEmpty nsEmpty
          in matchParams destr constr fg.params root.params acc

enrichInPlaceEnv : UIRModule -> TypeEnv -> TypeEnv
enrichInPlaceEnv mod tenv =
  let promised = inPlacePromisedSums mod
  in if nsIsEmpty promised then tenv
     else { sums := map (\sm => { hasInPlacePromise := sm.hasInPlacePromise || nsMember sm.sumId promised } sm) tenv.sums } tenv

promoteFnWithMap : NatMap Bool -> FnGraph -> (FnGraph, Nat)
promoteFnWithMap promMap fg =
  if isNil fg.nodes then (fg, 0)
  else
    let (known0, resets, cands0) = scanNodes fg.nodes nsEmpty nsEmpty []
        cands = filter (\nd => not (nsMember nd.nodeId resets)) cands0
    in if isNil cands then (fg, 0)
       else
         let (promotedSet, totalCnt) = fix (S (length cands)) cands known0 nsEmpty 0
         in if totalCnt == 0 then (fg, 0)
            else
              let nodes' = map (\nd => if nsMember nd.nodeId promotedSet
                                         then { flags := setStaticFlag nd.flags } nd
                                         else nd) fg.nodes
              in ({ nodes := nodes' } fg, totalCnt)
  where
    scanNodes : List UOpNode -> NatSet -> NatSet -> List UOpNode -> (NatSet, NatSet, List UOpNode)
    scanNodes [] known resets candsRev = (known, resets, reverse candsRev)
    scanNodes (nd :: rest) known resets candsRev =
      case nd.op of
        OpConst => scanNodes rest (nsInsert nd.nodeId known) resets candsRev
        OpReset =>
          let resets1 = case nd.src of
                          (x :: _) => nsInsert x resets
                          []       => resets
          in scanNodes rest known resets1 candsRev
        OpCon =>
          if isStaticCellFlag nd.flags
            then scanNodes rest (nsInsert nd.nodeId known) resets candsRev
            else case nd.arg of
              ArgCon _ _ 0 =>
                if not (coveredByMap promMap nd.ty)
                  then scanNodes rest known resets (nd :: candsRev)
                  else scanNodes rest known resets candsRev
              _ => scanNodes rest known resets candsRev
        _ => scanNodes rest known resets candsRev

    stepCands : List UOpNode -> NatSet -> NatSet -> List UOpNode -> Nat ->
                (List UOpNode, NatSet, NatSet, Nat)
    stepCands [] known prom remRev added = (reverse remRev, known, prom, added)
    stepCands (nd :: rest) known prom remRev added =
      if all (\s => nsMember s known) nd.src
        then stepCands rest (nsInsert nd.nodeId known) (nsInsert nd.nodeId prom) remRev (S added)
        else stepCands rest known prom (nd :: remRev) added

    fix : Nat -> List UOpNode -> NatSet -> NatSet -> Nat -> (NatSet, Nat)
    fix Z _ _ prom totalCnt = (prom, totalCnt)
    fix (S fuel) cands known prom totalCnt =
      let (rem, known1, prom1, added) = stepCands cands known prom [] 0
      in if added == 0 || isNil rem
           then (prom1, totalCnt + added)
           else fix fuel rem known1 prom1 (totalCnt + added)

||| Promote closed constant `OpCon` cells in a single function graph.
public export
promoteStaticInFn : TypeEnv -> FnGraph -> (FnGraph, Nat)
promoteStaticInFn tenv fg = promoteFnWithMap (computePromiseMap tenv) fg

||| Run static `.rodata` cell promotion across every function in `mod`.
public export
runStaticPromotion : TypeEnv -> UIRModule -> (UIRModule, Nat)
runStaticPromotion tenv mod =
  let tenv'   = enrichInPlaceEnv mod tenv
      promMap = computePromiseMap tenv'
      (fns', cnt) = go promMap mod.fns [] 0
  in ({ fns := fns' } mod, cnt)
  where
    go : NatMap Bool -> List FnGraph -> List FnGraph -> Nat -> (List FnGraph, Nat)
    go _ [] accRev totalCnt = (reverse accRev, totalCnt)
    go pm (fg :: rest) accRev totalCnt =
      let (fg1, c1) = promoteFnWithMap pm fg
      in go pm rest (fg1 :: accRev) (totalCnt + c1)
