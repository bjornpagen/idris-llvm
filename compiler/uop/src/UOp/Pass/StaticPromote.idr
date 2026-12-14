-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Static `.rodata` promotion for pure closed constant constructor cells.
|||
||| Marks closed `OpCon` cells (zero holes, non-`in_place`-promised sum, not a
||| `Reset` target, and every operand either `OpConst` or an already-static `OpCon`)
||| with `nfStaticCell` using flat `Linear.ST` bitsets and an O(N + E) Kahn worklist.
module UOp.Pass.StaticPromote

import Data.Bits
import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout
import UOp.Pass.Borrow

%hide Prelude.(>>)
%default total

||| Machine-checked invariant: OR-ing `nfStaticCell` (`1`) into any `Bits16` flag
||| word sets bit 0, ensuring `isStaticCellFlag` is unconditionally true.
public export
setStaticFlag : Bits16 -> Bits16
setStaticFlag fl = fl .|. nfStaticCell

||| A static cell is a closed constant expression. Traverse a cut's lexical
||| prefix backwards to close the needed set over its fields. The returned
||| cells run in definition order, with their literals marked in needed.
export
staticDependencies : (UOpId -> ST s (Maybe UOpNode)) -> STBitSet s -> List UOpId -> ST s (List UOpNode)
staticDependencies nodeAt needed spine = do
  cells <- newSTRef []
  forEachST (reverse spine) (\u => do
    True <- testBitST needed u | False => pure ()
    Just n <- nodeAt u | Nothing => pure ()
    whenST (n.op == OpCon && isImmortalVal n) $ do
      forEachST n.src (setBitST needed)
      modifySTRef cells (n ::))
  readSTRef cells

-- Cached per-module promise-free `STBitSet` (De Morgan dual of `coveredPromise`).
-- Bit `sid` is 1 iff `sid` is a known sum in `env.sums` with no `in_place`
-- promise and no reachable `in_place` / `TLArray` field. Unknown sums (and
-- out-of-range IDs) read `False` from `testBitST`, eliminating `Maybe Bool`.

maxSumMetaCap : List SumMeta -> Nat -> Nat
maxSumMetaCap [] acc = acc
maxSumMetaCap (sm :: rest) acc = maxSumMetaCap rest (max acc (S sm.sumId))

mutual
  tyPromFreeST : STBitSet s -> Ty -> ST s Bool
  tyPromFreeST pf (TSum sid)    = testBitST pf sid
  tyPromFreeST pf (TProd xs)    = listPromFreeST pf xs
  tyPromFreeST pf (TArray _ a)  = tyPromFreeST pf a
  tyPromFreeST _  (TLArray _ _) = pure False
  tyPromFreeST pf (TMemo a)     = tyPromFreeST pf a
  tyPromFreeST _  _             = pure True

  listPromFreeST : STBitSet s -> List Ty -> ST s Bool
  listPromFreeST _  []        = pure True
  listPromFreeST pf (x :: xs) = do
    ok <- tyPromFreeST pf x
    ifST ok (listPromFreeST pf xs) (pure False)

ctorsPromFreeST : STBitSet s -> List (List Ty) -> ST s Bool
ctorsPromFreeST _  []        = pure True
ctorsPromFreeST pf (c :: cs) = do
  ok <- listPromFreeST pf c
  ifST ok (ctorsPromFreeST pf cs) (pure False)

buildPromFreeST : TypeEnv -> List FnGraph -> ST s (STBitSet s)
buildPromFreeST env fns = do
  let sumCap = maxSumMetaCap env.sums 1
  pf <- newSTBitSet sumCap
  forEachST env.sums (\sm => unlessST sm.hasInPlacePromise (setBitST pf sm.sumId))
  -- Exclude sum IDs directly rebuilt in place through a `Unique` parameter.
  constr <- newSTBitSet sumCap
  forEachST fns (\fg =>
    whenST (hasUniqueSumParam fg.params) $
      whenJustST (lookupRegion fg.root fg.regions) (\root => do
        destr <- newSTBitSet (definitionCapacity fg)
        clearAllST constr
        forEachST fg.nodes (\nd =>
          case (nd.op, nd.arg, nd.src) of
            (OpTag,   _, s :: _) => setBitST destr s
            (OpField, _, s :: _) => setBitST destr s
            (OpCon, ArgCon csid _ 0, _) =>
              unlessST (isStaticCellFlag nd.flags) (setBitST constr csid)
            _ => pure ())
        clearMatched pf destr constr fg.params root.params))
  -- Greatest-fixpoint clearing on `pf` (monotone shrinking, <= |sums| rounds).
  chRef <- newSTRef False
  whileFuelST (S (length env.sums)) $ do
    writeSTRef chRef False
    forEachST env.sums (\sm => do
      still <- testBitST pf sm.sumId
      whenST still $ do
        ok <- ctorsPromFreeST pf sm.ctors
        unlessST ok (clearBitST pf sm.sumId >> writeSTRef chRef True))
    readSTRef chRef
  pure pf
  where
    hasUniqueSumParam : List (Ty, OwnershipMode) -> Bool
    hasUniqueSumParam [] = False
    hasUniqueSumParam ((TSum _, Unique) :: _) = True
    hasUniqueSumParam (_ :: rest) = hasUniqueSumParam rest

    clearMatched : STBitSet s -> STBitSet s -> STBitSet s ->
                   List (Ty, OwnershipMode) -> List UOpId -> ST s ()
    clearMatched _ _ _ [] _ = pure ()
    clearMatched _ _ _ _ [] = pure ()
    clearMatched pf destr constr ((ty, mode) :: ps) (pid :: pids) = do
      case (mode, ty) of
        (Unique, TSum sid) => do
          d <- testBitST destr pid
          whenST d $ do
            c <- testBitST constr sid
            whenST c (clearBitST pf sid)
        _ => pure ()
      clearMatched pf destr constr ps pids

-- O(N + E) Kahn-worklist static promotion on a single function graph
promoteFnST : STBitSet s -> FnGraph -> ST s (FnGraph, Nat)
promoteFnST pf fg =
  ifST (isNil fg.nodes) (pure (fg, 0)) $ do
    let nCap = definitionCapacity fg
    known    <- newSTBitSet nCap
    resets   <- newSTBitSet nCap
    promoted <- newSTBitSet nCap
    rawCands <- newSTVec 16
    forEachST fg.nodes (\nd =>
      case nd.op of
        OpConst => setBitST known nd.nodeId
        OpReset => case nd.src of (x :: _) => setBitST resets x; [] => pure ()
        OpCon =>
          ifST (isImmortalVal nd)
            (setBitST known nd.nodeId)
            (case nd.arg of
               ArgCon _ _ 0 => do
                 ok <- tyPromFreeST pf nd.ty
                 whenST ok (do _ <- pushSTVec rawCands nd; pure ())
               _ => pure ())
        _ => pure ())
    nRaw <- lenSTVec rawCands
    elig <- newSTVec nRaw
    forRangeST 0 nRaw (\i => do
      mNd <- readSTVec rawCands i
      whenJustST mNd (\nd => do
        isR <- testBitST resets nd.nodeId
        unlessST isR (do _ <- pushSTVec elig nd; pure ())))
    nElig <- lenSTVec elig
    ifST (nElig == 0) (pure (fg, 0)) $ do
      waiting <- newSTTable nCap
      remDeps <- newSTArray nElig (the Nat 0)
      ready   <- newSTVec nElig
      totRef  <- newSTRef (the Nat 0)
      unkRef  <- newSTRef (the Nat 0)
      let markReady : UOpNode -> ST s ()
          markReady nd = do
            already <- testBitST known nd.nodeId
            unlessST already $ do
              setBitST known nd.nodeId
              setBitST promoted nd.nodeId
              _ <- pushSTVec ready nd.nodeId
              modifySTRef totRef S
      forRangeST 0 nElig (\ci => do
        mNd <- readSTVec elig ci
        whenJustST mNd (\nd => do
          writeSTRef unkRef 0
          forEachST nd.src (\sId => do
            k <- testBitST known sId
            unlessST k $ do
              modifySTRef unkRef S
              modifyST waiting sId (\cur => Just (ci :: fromMaybe [] cur)))
          unk <- readSTRef unkRef
          ifST (unk == 0) (markReady nd) (writeSTArrayNat remDeps ci unk)))
      whileFuelST (S nElig) $ do
        mU <- popSTVec ready
        case mU of
          Nothing => pure False
          Just u => do
            mWaiters <- lookupST waiting u
            whenJustST mWaiters (\ws =>
              forEachST ws (\ci => do
                mRem <- readSTArrayNat remDeps ci
                case mRem of
                  Just (S k) => do
                    writeSTArrayNat remDeps ci k
                    whenST (k == 0) $ do
                      mCnd <- readSTVec elig ci
                      whenJustST mCnd markReady
                  _ => pure ()))
            pure True
      tot <- readSTRef totRef
      ifST (tot == 0) (pure (fg, 0)) $ do
        outNodes <- newSTVec (length fg.nodes)
        forEachST fg.nodes (\nd => do
          p <- testBitST promoted nd.nodeId
          let nd' = if p then { flags := setStaticFlag nd.flags } nd else nd
          _ <- pushSTVec outNodes nd'
          pure ())
        nodes' <- toListSTVec outNodes
        pure ({ nodes := nodes' } fg, tot)

||| Run static `.rodata` cell promotion across every function in `mod`.
public export
runStaticPromotion : TypeEnv -> UIRModule -> (UIRModule, Nat)
runStaticPromotion tenv mod =
  if isNil mod.fns then (mod, 0)
  else runST (\s => do
    pf <- buildPromFreeST {s} tenv mod.fns
    outFns <- newSTVec (length mod.fns)
    totRef <- newSTRef (the Nat 0)
    forEachST mod.fns (\fg => do
      (fg', c) <- promoteFnST pf fg
      _ <- pushSTVec outFns fg'
      modifySTRef totRef (+ c))
    fns' <- toListSTVec outFns
    tot  <- readSTRef totRef
    pure ({ fns := fns' } mod, tot))
