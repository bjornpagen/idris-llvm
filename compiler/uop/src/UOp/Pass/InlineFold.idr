-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Local constructor/field/tag folding (including `OpCon` eta-reduction) and
||| constant switch folding backed by flat O(1) `Linear.ST` tables.
module UOp.Pass.InlineFold

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- 1. Local constructor/field/tag folding & OpCon eta-reduction

checkEtaFieldsST : STTable s UOpNode -> Nat -> Nat -> List UOpId -> ST s (Maybe UOpId)
checkEtaFieldsST nm sid cid fvs = do
  okRef   <- newSTRef True
  fiRef   <- newSTRef (the Nat 0)
  baseRef <- newSTRef (the (Maybe UOpId) Nothing)
  forEachST fvs (\fv => do
    ok <- readSTRef okRef
    whenST ok (do
      fi <- readSTRef fiRef; writeSTRef fiRef (S fi)
      mf <- lookupST nm fv
      case mf of
        Just fnd =>
          case (fnd.op, fnd.arg, fnd.src) of
            (OpField, ArgField s c f, [cand]) =>
              ifST (s == sid && c == cid && f == fi) (do
                mb <- readSTRef baseRef
                case mb of
                  Nothing => writeSTRef baseRef (Just cand)
                  Just b  => unlessST (b == cand) (writeSTRef okRef False))
                (writeSTRef okRef False)
            _ => writeSTRef okRef False
        Nothing => writeSTRef okRef False))
  ok <- readSTRef okRef
  ifST ok (readSTRef baseRef) (pure Nothing)

public export
foldLocalConFieldsST : STTable s (List (List Ty)) -> FnGraph -> ST s (FnGraph, Bool)
foldLocalConFieldsST sumTbl fg0 =
  ifST (any (\nd => nd.op == OpReset || nd.op == OpReuse || nd.op == OpHole) fg0.nodes
        || not (any (\nd => nd.op == OpField || nd.op == OpTag || nd.op == OpCon) fg0.nodes))
    (pure (fg0, False))
    (do gRef    <- newSTRef fg0
        anyPRef <- newSTRef False
        let nCap = maxNodeCapI fg0.nodes
            rCap = maxRgnCapI fg0.regions
        nm      <- newSTTable nCap
        rm      <- newSTTable rCap
        subst   <- newSTTable nCap
        tConsts <- newSTTable nCap
        killed  <- newSTBitSet nCap
        erased  <- newSTBitSet nCap
        whileFuelST (S (length fg0.nodes)) (do
          g <- readSTRef gRef
          clearST nm; clearST rm; clearST subst; clearST tConsts
          clearAllST killed; clearAllST erased
          forEachST g.nodes (\nd => insertST nm nd.nodeId nd)
          forEachST g.regions (\rn => insertST rm rn.rgnId rn)
          let rLim = S (length g.regions)
              nLim = S (length g.nodes)
          progRef   <- newSTRef False
          hasSubRef <- newSTRef False
          hasErRef  <- newSTRef False
          forEachST g.nodes (\nd => do
            etaBase <- case (nd.op, nd.arg) of
              (OpCon, ArgCon sid cid 0) =>
                ifST (nd.flags /= 0 || null nd.src) (pure Nothing) (do
                  mcs <- lookupST sumTbl sid
                  case mcs >>= nthList cid of
                    Nothing => pure Nothing
                    Just ctorTys =>
                      ifST (length ctorTys /= length nd.src) (pure Nothing) (do
                        mb <- checkEtaFieldsST nm sid cid nd.src
                        case mb of
                          Nothing => pure Nothing
                          Just base => do
                            mbnd <- lookupST nm base
                            case mbnd of
                              Nothing => pure Nothing
                              Just bnd => do
                                let bHasMask = case (bnd.op, bnd.arg) of
                                                 (OpCon, ArgCon _ _ m) => m /= 0
                                                 _ => False
                                dom <- isRgnDescendantST rLim rm nd.home bnd.home
                                pure (if bnd.ty == nd.ty && dom && not bHasMask then Just base else Nothing)))
              _ => pure Nothing
            case etaBase of
              Just base => do
                insertST subst nd.nodeId base; writeSTRef hasSubRef True
                setBitST killed nd.nodeId; setBitST erased nd.nodeId; writeSTRef hasErRef True
                writeSTRef progRef True
              Nothing =>
                case (nd.op, nd.src) of
                  (OpField, [src0]) => do
                    kc <- findKnownConST rLim nm rm nd.home src0
                    case (nd.arg, kc) of
                      (ArgField asid acid afi, Just (sid, cid, flds)) =>
                        whenST (sid == asid && cid == acid) (
                          whenJustST (nthList afi flds) (\rep => do
                            insertST subst nd.nodeId rep; writeSTRef hasSubRef True
                            setBitST killed nd.nodeId; setBitST erased nd.nodeId; writeSTRef hasErRef True
                            writeSTRef progRef True))
                      _ => pure ()
                  (OpTag, [src0]) => do
                    kc <- findKnownConST rLim nm rm nd.home src0
                    whenJustST kc (\(_, cid, _) => do
                      let cNd = MkUOpNode nd.nodeId OpConst 0 (TInt W32 Unsigned) nd.home []
                                  (ArgConst (CBits W32 Unsigned (cast cid)))
                      insertST tConsts nd.nodeId cNd
                      setBitST erased nd.nodeId; writeSTRef hasErRef True
                      writeSTRef progRef True)
                  _ => pure ())
          prog <- readSTRef progRef
          ifST (not prog) (pure False) (do
            writeSTRef anyPRef True
            hasSub <- readSTRef hasSubRef
            hasEr  <- readSTRef hasErRef
            nds' <- mapListST (\nd => do
              k <- testBitST killed nd.nodeId
              ifST k (pure (MkUOpNode nd.nodeId OpConst 0 TUnit nd.home [] (ArgConst CUnit))) (do
                mc <- lookupST tConsts nd.nodeId
                case mc of
                  Just cNd => pure cNd
                  Nothing  =>
                    ifST hasSub
                      (do ss' <- mapListST (resolveSubstST nLim subst) nd.src; pure ({ src := ss' } nd))
                      (pure nd))) g.nodes
            rgs' <- ifST (not hasEr) (pure g.regions) (
                      mapListST (\rn => do
                        st' <- filterListST (\u => do e <- testBitST erased u; pure (not e)) rn.stmts
                        pure ({ stmts := st' } rn)) g.regions)
            writeSTRef gRef ({ nodes := nds', regions := rgs' } g)
            pure True))
        gOut <- readSTRef gRef; anyP <- readSTRef anyPRef
        pure (gOut, anyP))

public export
foldLocalConFields : UIRModule -> FnGraph -> FnGraph
foldLocalConFields mod fg = runST (\s => do
  sumTbl <- buildSumCtorsTblST {s} mod.sums
  (g, _) <- foldLocalConFieldsST sumTbl fg
  pure g)

-- 2. Constant switch folding

constKey : UOpNode -> Maybe Integer
constKey sc =
  case (sc.op, sc.arg) of
    (OpConst, ArgConst (CBits w s raw)) => Just (if s == Signed then toSigned w raw else raw)
    (OpConst, ArgConst (CBool b))       => Just (if b then 1 else 0)
    _ => Nothing

public export
foldConstSwitchesST : FnGraph -> ST s (FnGraph, Bool)
foldConstSwitchesST fg0 =
  ifST (not (any (\nd => nd.op == OpSwitch) fg0.nodes)) (pure (fg0, False)) (do
    gRef    <- newSTRef fg0
    anyCRef <- newSTRef False
    nm      <- newSTTable (maxNodeCapI fg0.nodes)
    rm      <- newSTTable (maxRgnCapI fg0.regions)
    whileFuelST (S (length fg0.regions)) (do
      g <- readSTRef gRef
      clearST nm; clearST rm
      forEachST g.nodes (\nd => insertST nm nd.nodeId nd)
      forEachST g.regions (\rn => insertST rm rn.rgnId rn)
      foundRef <- newSTRef (the (Maybe (RegionNode, RegionNode)) Nothing)
      forEachST g.regions (\rn => do
        f <- readSTRef foundRef
        whenST (isNothing f) (do
          mt <- lookupST nm rn.term
          whenJustST mt (\sw =>
            case (sw.op, sw.arg, sw.src) of
              (OpSwitch, ArgSwitch _ _, [scId]) => do
                msc <- lookupST nm scId
                whenJustST (msc >>= constKey) (\kv => do
                  let chosen = switchArmFor sw kv
                  whenST (chosen /= rn.rgnId) (do
                    mcr <- lookupST rm chosen
                    whenJustST mcr (\cr => whenST (null cr.params) (writeSTRef foundRef (Just (rn, cr))))))
              _ => pure ())))
      mf <- readSTRef foundRef
      case mf of
        Nothing => pure False
        Just (rn, cr) => do
          let chosen = cr.rgnId
              nds' = map (\nd =>
                       if nd.nodeId == rn.term then MkUOpNode nd.nodeId OpConst 0 TUnit rn.rgnId [] (ArgConst CUnit)
                       else if nd.home == chosen then { home := rn.rgnId } nd
                       else nd) g.nodes
              rn' = { stmts := rn.stmts ++ cr.stmts, term := cr.term } rn
              cr' = MkRegionNode chosen Nothing RgnSwitchArm [] [] 0
              rgs' = map (\r =>
                       if r.rgnId == rn.rgnId then rn'
                       else if r.rgnId == chosen then cr'
                       else if r.parent == Just chosen then { parent := Just rn.rgnId } r
                       else r) g.regions
          writeSTRef gRef ({ nodes := nds', regions := rgs' } g)
          writeSTRef anyCRef True
          pure True)
    gOut <- readSTRef gRef; anyC <- readSTRef anyCRef
    pure (gOut, anyC))

public export
foldConstSwitches : FnGraph -> (FnGraph, Bool)
foldConstSwitches fg = runST (\s => foldConstSwitchesST {s} fg)
