-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Local constructor/field/tag folding (including `OpCon` eta-reduction) and
||| constant switch folding backed by flat O(1) `Linear.ST` tables.
module UOp.Pass.InlineFold

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Pass
import UOp.Pass.STTables
import UOp.Bits
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- 1. Local constructor/field/tag folding & OpCon eta-reduction

checkEtaFieldsST : STMap UOpId s UOpNode -> Nat -> Nat -> List UOpId -> ST s (Maybe UOpId)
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
          case (fnd.instr, fnd.src) of
            (InstField s c f, [cand]) =>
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

export
knownTag : UOpNode -> Nat -> UOpNode
knownTag nd cid = (mkPureNode nd.nodeId (TInt W32 Unsigned) nd.home []
                    (InstConst (CBits W32 Unsigned (cast cid)))).node

findArgInRegions : UOpId -> List RegionNode -> Maybe Definition
findArgInRegions _ [] = Nothing
findArgInRegions u (r :: rs) = case find (\a => a.argId == u) r.args of
  Just a  => Just (Argument r.rgnId a)
  Nothing => findArgInRegions u rs

record FoldScratch (0 s : Type) where
  constructor MkFoldScratch
  subst   : STMap UOpId s UOpId
  tConsts : STMap UOpId s UOpNode
  fields  : STMap UOpId s (Slots UOpId)
  killed  : STSet UOpId s
  erased  : STSet UOpId s

newFoldScratchST : Bound Definitions -> ST s (FoldScratch s)
newFoldScratchST nCap = do
  s <- newSTTable nCap
  t <- newSTTable nCap
  f <- newSTTable nCap
  k <- newSTBitSet nCap
  e <- newSTBitSet nCap
  pure (MkFoldScratch s t f k e)

clearFoldScratchST : FoldScratch s -> ST s ()
clearFoldScratchST sc = do
  clearST sc.subst; clearST sc.tConsts; clearST sc.fields
  clearAllST sc.killed; clearAllST sc.erased

export
foldLocalConFieldsST : ConstructorRows -> (1 edit : InlineEdit FoldFields) -> ST s (FnGraph, Bool)
foldLocalConFieldsST sumTbl edit = finishInline edit (\fg0 =>
  ifST (not (anyList (\nd => nd.op == OpField || nd.op == OpTag || nd.op == OpCon) fg0.nodes))
    (pure (fg0, False))
    (do gRef       <- newSTRef fg0
        anyPRef    <- newSTRef False
        firstRef   <- newSTRef True
        scratchRef <- newSTRef (the (Maybe (FoldScratch s)) Nothing)
        let nCap = definitionCapacity fg0
            rCap = regionCapacity fg0
            getScratch : ST s (FoldScratch s)
            getScratch = do
              ms <- readSTRef scratchRef
              case ms of
                Just sc => pure sc
                Nothing => do
                  sc <- newFoldScratchST nCap
                  writeSTRef scratchRef (Just sc)
                  pure sc
        nm <- newSTTable nCap
        rm <- newSTTable rCap
        whileFuelST (S (length fg0.nodes)) (do
          g <- readSTRef gRef
          isFirst <- readSTRef firstRef
          ifST isFirst (writeSTRef firstRef False) (do
            clearST nm; clearST rm
            whenJustST !(readSTRef scratchRef) clearFoldScratchST)
          forEachST g.nodes (\nd => insertST nm nd.nodeId nd)
          forEachST g.regions (\rn => insertST rm rn.rgnId rn)
          let rLim = S (length g.regions)
              nLim = S (length g.nodes)
          progRef   <- newSTRef False
          hasSubRef <- newSTRef False
          hasErRef  <- newSTRef False
          forEachST g.nodes (\nd => do
            etaBase <- case nd.instr of
              InstCon sid cid FreshCell =>
                ifST (null nd.src) (pure Nothing) (do
                  case fieldsAt sumTbl sid cid of
                    Nothing => pure Nothing
                    Just ctorTys =>
                      ifST (length ctorTys /= length nd.src) (pure Nothing) (do
                        mb <- checkEtaFieldsST nm sid cid nd.src
                        case mb of
                          Nothing => pure Nothing
                          Just base => do
                            mbnd <- lookupST nm base
                            let def = case mbnd of
                                  Nothing => findArgInRegions base g.regions
                                  Just node => Just (Result node)
                            Just b <- pure def | Nothing => pure Nothing
                            let bHasMask = case mbnd of
                                  Just node => case node.instr of InstCon _ _ (OpenFields _ _) => True; _ => False
                                  _ => False
                            dom <- isRgnDescendantST rLim rm nd.home (defHome b)
                            pure (if defTy b == nd.ty && dom && not bHasMask then Just base else Nothing)))
              _ => pure Nothing
            case etaBase of
              Just base => do
                sc <- getScratch
                insertST sc.subst nd.nodeId base; writeSTRef hasSubRef True
                setBitST sc.killed nd.nodeId; setBitST sc.erased nd.nodeId; writeSTRef hasErRef True
                writeSTRef progRef True
              Nothing =>
                case (nd.op, nd.src) of
                  (OpField, [src0]) => do
                    kc <- findKnownConST rLim nm rm nd.home src0
                    case (nd.instr, kc) of
                      (InstField asid acid afi, Just (sid, cid, flds)) =>
                        whenST (sid == asid && cid == acid) (do
                          sc <- getScratch
                          row <- lookupST sc.fields src0 >>= \case
                            Just row => pure row
                            Nothing => do
                              let row = slotsOf flds
                              insertST sc.fields src0 row
                              pure row
                          whenJustST (slotAt afi row) (\rep => do
                            insertST sc.subst nd.nodeId rep; writeSTRef hasSubRef True
                            setBitST sc.killed nd.nodeId; setBitST sc.erased nd.nodeId; writeSTRef hasErRef True
                            writeSTRef progRef True))
                      _ => pure ()
                  (OpTag, [src0]) => do
                    kc <- findKnownConST rLim nm rm nd.home src0
                    whenJustST kc (\(_, cid, _) => do
                      sc <- getScratch
                      insertST sc.tConsts nd.nodeId (knownTag nd cid)
                      setBitST sc.erased nd.nodeId; writeSTRef hasErRef True
                      writeSTRef progRef True)
                  _ => pure ())
          prog <- readSTRef progRef
          ifST (not prog) (pure False) (do
            writeSTRef anyPRef True
            sc     <- getScratch
            hasSub <- readSTRef hasSubRef
            hasEr  <- readSTRef hasErRef
            nds' <- mapListST (\nd => do
              k <- testBitST sc.killed nd.nodeId
              ifST k (pure (mkUnitTombstoneNode nd.nodeId nd.home)) (do
                mc <- lookupST sc.tConsts nd.nodeId
                case mc of
                  Just cNd => pure cNd
                  Nothing  =>
                    ifST hasSub
                      (do ss' <- remapSrcM (resolveSubstST nLim sc.subst) nd.src; pure (withNodeSrc nd ss'))
                      (pure nd))) g.nodes
            rgs' <- ifST (not hasEr) (pure g.regions) (
                      mapListST (\rn => do
                        st' <- filterListST (\u => do e <- testBitST sc.erased u; pure (not e)) rn.stmts
                        pure (retainBindings rn st')) g.regions)
            writeSTRef gRef ({ nodes := nds', regions := rgs' } g)
            pure True))
        gOut <- readSTRef gRef; anyP <- readSTRef anyPRef
        pure (gOut, anyP)))

-- 2. Constant switch folding

export
foldConstSwitchesST : (1 edit : InlineEdit FoldSwitches) -> ST s (FnGraph, Bool)
foldConstSwitchesST edit = finishInline edit (\fg0 =>
  ifST (not (anyList (\nd => nd.op == OpSwitch) fg0.nodes)) (pure (fg0, False)) (do
    gRef    <- newSTRef fg0
    anyCRef <- newSTRef False
    nm      <- newSTTable (definitionCapacity fg0)
    rm      <- newSTTable (regionCapacity fg0)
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
            case (sw.instr, sw.src) of
              (InstSwitch arms defR, [scId]) => do
                msc <- lookupST nm scId
                whenJustST (msc >>= switchConstKey) (\kv => do
                  let chosen = dispatch kv arms defR
                  whenST (chosen /= rn.rgnId && chosen /= g.root) (do
                    mcr <- lookupST rm chosen
                    whenJustST mcr (\cr => whenST (null cr.args) (writeSTRef foundRef (Just (rn, cr))))))
              _ => pure ())))
      mf <- readSTRef foundRef
      case mf of
        Nothing => pure False
        Just (rn, cr) => do
          let chosen = cr.rgnId
              nds' = map (\nd =>
                       if nd.nodeId == rn.term then mkUnitTombstoneNode nd.nodeId rn.rgnId
                       else if nd.home == chosen then rehomeNode rn.rgnId nd
                       else nd) g.nodes
              rn'  = appendRegion rn cr
              rgs' = mapMaybe (\r =>
                       if r.rgnId == chosen then Nothing
                       else if r.rgnId == rn.rgnId then Just rn'
                       else if r.parent == Just chosen then Just ({ parent := Just rn.rgnId } r)
                       else Just r) g.regions
          writeSTRef gRef ({ nodes := nds', regions := rgs' } g)
          writeSTRef anyCRef True
          pure True)
    gOut <- readSTRef gRef; anyC <- readSTRef anyCRef
    pure (gOut, anyC)))
