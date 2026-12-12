-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Uniform-argument and product-constructor join-parameter unboxing (Rule 4)
||| plus batched ST node/param-slot edit helpers for `UOp.Pass.InlineJoin`.
module UOp.Pass.InlineJoinUnbox

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
renumberParamSlotsST : List UOpId -> ST s (STTable s Nat)
renumberParamSlotsST params = do
  tbl <- newSTTable (length params)
  idxRef <- newSTRef (the Nat 0)
  forEachST params (\pid => do i <- readSTRef idxRef; insertST tbl pid i; writeSTRef idxRef (S i))
  pure tbl

public export
applyParamSlotsST : STTable s Nat -> List UOpNode -> ST s (List UOpNode)
applyParamSlotsST slotTbl nds =
  mapListST (\nd => do
    ms <- lookupST slotTbl nd.nodeId
    pure (case ms of
            Nothing  => nd
            Just idx => case nd.instr of
                          InstParam _ m => (mkParamNode nd.nodeId nd.ty nd.home idx m).node
                          _ => nd)) nds

public export
applyBatchNodeEditsST : Nat -> STTable s UOpId -> Bool -> STBitSet s -> STTable s UOpNode ->
                        STBitSet s -> Bool -> List UOpNode -> List RegionNode ->
                        ST s (List UOpNode, List RegionNode)
applyBatchNodeEditsST nLim subst hasSub killed upds erased hasEr nds rgs = do
  nds' <- mapListST (\nd => do
    k <- testBitST killed nd.nodeId
    ifST k (pure (mkUnitTombstoneNode nd.nodeId nd.home)) (do
      mu <- lookupST upds nd.nodeId
      case mu of
        Just rep => pure rep
        Nothing  =>
          ifST hasSub
            (do ss' <- mapListST (resolveSubstST nLim subst) nd.src; pure ({ src := ss' } nd))
            (pure nd))) nds
  rgs' <- ifST (not hasEr) (pure rgs) (
            mapListST (\rn => do
              st' <- filterListST (\u => do e <- testBitST erased u; pure (not e)) rn.stmts
              pure ({ stmts := st' } rn)) rgs)
  pure (nds', rgs')

||| Rule 4a (uniform dominating argument) and Rule 4b (product-Con join unboxing).
public export
tryUnboxJoinParamST : Nat -> STTable s UOpNode -> STTable s RegionNode -> STBitSet s ->
                      RegionId -> List RegionId -> FnGraph -> ST s (Maybe FnGraph)
tryUnboxJoinParamST rLim nm rm reachBits jr jrs fg =
  ifST (length jrs < 2) (pure Nothing) (do
    mJrn <- lookupST rm jr
    case mJrn of
      Nothing  => pure Nothing
      Just jrn => do
        resRef <- newSTRef (the (Maybe FnGraph) Nothing)
        pkRef  <- newSTRef (the Nat 0)
        forEachST jrn.params (\pId => do
          done <- readSTRef resRef
          pk   <- readSTRef pkRef; writeSTRef pkRef (S pk)
          whenST (isNothing done) (do
            -- 4a: uniform dominating argument across all jumps
            sameOk <- newSTRef True
            sameV  <- newSTRef (the (Maybe UOpId) Nothing)
            forEachST jrs (\jmpR => do
              ok <- readSTRef sameOk
              whenST ok (do
                mr <- lookupST rm jmpR
                mjn <- case mr of Just r => lookupST nm r.term; Nothing => pure Nothing
                case mjn >>= (\jn => nthList pk jn.src) of
                  Nothing => writeSTRef sameOk False
                  Just v  => do
                    cur <- readSTRef sameV
                    case cur of
                      Nothing => writeSTRef sameV (Just v)
                      Just v0 => unlessST (v0 == v) (writeSTRef sameOk False)))
            ok4a <- readSTRef sameOk
            mv4a <- readSTRef sameV
            did4a <- ifST ok4a (case mv4a of
              Just sv => do
                msvNd <- lookupST nm sv
                case msvNd of
                  Just svNd => do
                    dom <- isRgnDescendantST rLim rm jr svNd.home
                    ifST dom (do
                      let newPs = removeAt pk jrn.params
                          nCap  = maxNodeCapI fg.nodes
                      slotTbl <- renumberParamSlotsST newPs
                      jmpUpds <- newSTTable nCap
                      forEachST jrs (\jmpR => do
                        mr <- lookupST rm jmpR
                        whenJustST mr (\r => do
                          mjn <- lookupST nm r.term
                          whenJustST mjn (\jn => insertST jmpUpds jn.nodeId ({ src := removeAt pk jn.src } jn))))
                      subst  <- newSTTable nCap; insertST subst pId sv
                      killed <- newSTBitSet nCap; setBitST killed pId
                      erased <- newSTBitSet nCap
                      (nds1, rgs1) <- applyBatchNodeEditsST (S (length fg.nodes)) subst True killed jmpUpds erased False fg.nodes fg.regions
                      nds2 <- applyParamSlotsST slotTbl nds1
                      writeSTRef resRef (Just ({ nodes := nds2, regions := replaceRegion ({ params := newPs } jrn) rgs1 } fg))
                      pure True) (pure False)
                  Nothing => pure False
              Nothing => pure False) (pure False)
            -- 4b: product-constructor unboxing
            unlessST did4a (do
              mpNd <- lookupST nm pId
              whenJustST mpNd (\pNd =>
                case (pNd.ty, pNd.instr) of
                  (TSum _, InstParam _ pMode) =>
                    whenST (pMode /= Unique) (do
                      cOkRef  <- newSTRef True
                      ctorRef <- newSTRef (the (Maybe (Nat, Nat, Nat)) Nothing)
                      fldsVec <- newSTVec (length jrs)
                      forEachST jrs (\jmpR => do
                        ok <- readSTRef cOkRef
                        whenST ok (do
                          mr  <- lookupST rm jmpR
                          mjn <- case mr of Just r => lookupST nm r.term; Nothing => pure Nothing
                          case mjn >>= (\jn => nthList pk jn.src) of
                            Nothing => writeSTRef cOkRef False
                            Just av => do
                              kc <- findKnownConST rLim nm rm jmpR av
                              case kc of
                                Nothing => writeSTRef cOkRef False
                                Just (s, c, fs) => do
                                  let ar = length fs
                                  cur <- readSTRef ctorRef
                                  case cur of
                                    Nothing => do writeSTRef ctorRef (Just (s, c, ar)); _ <- pushSTVec fldsVec fs; pure ()
                                    Just (s0, c0, ar0) =>
                                      ifST (s == s0 && c == c0 && ar == ar0)
                                        (do _ <- pushSTVec fldsVec fs; pure ())
                                        (writeSTRef cOkRef False)))
                      cOk   <- readSTRef cOkRef
                      mCtor <- readSTRef ctorRef
                      whenST cOk (whenJustST mCtor (\(cSid, cCid, arity) =>
                        whenST (arity > 0 && arity <= 4 && length jrn.params + arity <= 9) (do
                          jFlds <- toListSTVec fldsVec
                          uOkRef <- newSTRef True
                          fNdsV  <- newSTVec 8
                          tNdsV  <- newSTVec 4
                          forEachST fg.nodes (\nd => do
                            ok <- readSTRef uOkRef
                            whenST (ok && elem pId nd.src) (do
                              inR <- testBitST reachBits nd.home
                              whenST inR (
                                case (nd.op, nd.arg, nd.src) of
                                  (OpField, ArgField s c f, [_]) =>
                                    ifST (s == cSid && c == cCid && f < arity)
                                      (do _ <- pushSTVec fNdsV nd.nodeId; pure ())
                                      (writeSTRef uOkRef False)
                                  (OpTag, _, [_]) => do _ <- pushSTVec tNdsV nd.nodeId; pure ()
                                  _ => writeSTRef uOkRef False)))
                          uOk <- readSTRef uOkRef
                          fieldNodes <- toListSTVec fNdsV
                          tagNodes   <- toListSTVec tNdsV
                          whenST (uOk && (not (null fieldNodes) || not (null tagNodes))) (
                            case jFlds of
                              (flds0 :: _) => do
                                mFTys <- mapStrictST (\f0 => map (map (.ty)) (lookupST nm f0)) flds0
                                whenJustST mFTys (\fTys => do
                                  let baseId = maxNodeCapI fg.nodes
                                  nextRef <- newSTRef baseId
                                  newPsV  <- newSTVec arity
                                  mintV   <- newSTVec arity
                                  -- Unboxed join parameters transfer ownership from each predecessor
                                  -- jump (Owned: never fabricates Unique, and cannot be Borrow since
                                  -- a terminator jump cannot drop arm-local field allocations after jumping).
                                  forEachST fTys (\fTy => do
                                    nid <- readSTRef nextRef; writeSTRef nextRef (S nid)
                                    _ <- pushSTVec newPsV nid
                                    _ <- pushSTVec mintV (mkParamNode nid fTy jr 0 Owned).node; pure ())
                                  newPs     <- toListSTVec newPsV
                                  mintedNds <- toListSTVec mintV
                                  let nCap1 = baseId + length mintedNds
                                  subst   <- newSTTable nCap1
                                  killed  <- newSTBitSet nCap1; setBitST killed pId
                                  erased  <- newSTBitSet nCap1
                                  upds    <- newSTTable nCap1
                                  hasSubR <- newSTRef False
                                  hasErR  <- newSTRef False
                                  forEachST fieldNodes (\fid => do
                                    mfnd <- lookupST nm fid
                                    whenJustST mfnd (\fnd =>
                                      case fnd.arg of
                                        ArgField _ _ fi =>
                                          whenJustST (nthList fi newPs) (\rep => do
                                            insertST subst fid rep; setBitST killed fid; setBitST erased fid
                                            writeSTRef hasSubR True; writeSTRef hasErR True)
                                        _ => pure ()))
                                  forEachST tagNodes (\tid => do
                                    mtnd <- lookupST nm tid
                                    whenJustST mtnd (\tnd => do
                                      insertST upds tid (mkPureNode tid 0 (TInt W32 Unsigned) tnd.home []
                                                           (InstConst (CBits W32 Unsigned (cast cCid)))).node
                                      setBitST erased tid; writeSTRef hasErR True))
                                  forEachST (zip jrs jFlds) (\(jmpR, flds) => do
                                    mr <- lookupST rm jmpR
                                    whenJustST mr (\r => do
                                      mjn <- lookupST nm r.term
                                      whenJustST mjn (\jn => insertST upds jn.nodeId ({ src := spliceReplace pk flds jn.src } jn))))
                                  let allPs = spliceReplace pk newPs jrn.params
                                  slotTbl <- renumberParamSlotsST allPs
                                  hasSub <- readSTRef hasSubR; hasEr <- readSTRef hasErR
                                  (nds1, rgs1) <- applyBatchNodeEditsST (S nCap1) subst hasSub killed upds erased hasEr (fg.nodes ++ mintedNds) fg.regions
                                  nds2 <- applyParamSlotsST slotTbl nds1
                                  let rgs2 = map (\r => if r.rgnId == jr then { params := allPs } r else r) rgs1
                                  writeSTRef resRef (Just ({ nodes := nds2, regions := rgs2 } fg)))
                              [] => pure ())))))
                  _ => pure ()))))
        readSTRef resRef)
