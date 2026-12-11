-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Join simplification fixpoint (uniform-jump switch collapse, single-pred
||| join inlining, injective known-Con join threading, and unboxing via
||| `InlineJoinUnbox`) backed by flat O(1) `Linear.ST` tables.
module UOp.Pass.InlineJoin

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Pass.InlineGraph
import public UOp.Pass.InlineClone
import UOp.Pass.InlineJoinUnbox
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Rule 1: Uniform-jump switch collapse

tryCollapseUniformJumpSwitchST : STTable s UOpNode -> STTable s RegionNode ->
                                 List RegionId -> FnGraph -> ST s (Maybe FnGraph)
tryCollapseUniformJumpSwitchST nm rm rq fg = do
  resRef <- newSTRef (the (Maybe FnGraph) Nothing)
  forEachST rq (\r => do
    done <- readSTRef resRef
    whenST (isNothing done) (do
      mrn <- lookupST rm r
      whenJustST mrn (\rn => do
        msw <- lookupST nm rn.term
        whenJustST msw (\sw =>
          case (sw.op, sw.arg) of
            (OpSwitch, ArgSwitch arms defR) => do
              okRef  <- newSTRef True
              accRef <- newSTRef (the (Maybe (RegionId, List UOpId)) Nothing)
              forEachST (map Builtin.snd arms ++ [defR]) (\ar => do
                ok <- readSTRef okRef
                whenST ok (do
                  marn <- lookupST rm ar
                  case marn of
                    Nothing  => writeSTRef okRef False
                    Just arn =>
                      ifST (not (null arn.params) || not (null arn.stmts)) (writeSTRef okRef False) (do
                        mat <- lookupST nm arn.term
                        case mat of
                          Nothing => writeSTRef okRef False
                          Just at =>
                            unlessST (at.op == OpUnreachable) (
                              case (at.op, at.arg) of
                                (OpJump, ArgJump tgt) => do
                                  cur <- readSTRef accRef
                                  case cur of
                                    Nothing       => writeSTRef accRef (Just (tgt, at.src))
                                    Just (t0, a0) => unlessST (t0 == tgt && a0 == at.src) (writeSTRef okRef False)
                                _ => writeSTRef okRef False))))
              ok  <- readSTRef okRef
              acc <- readSTRef accRef
              whenST ok (whenJustST acc (\(tgt, args) => do
                let jmpNd = MkUOpNode rn.term OpJump 0 TUnit r args (ArgJump tgt)
                writeSTRef resRef (Just ({ nodes := replaceNode jmpNd fg.nodes } fg))))
            _ => pure ()))))
  readSTRef resRef

-- Rule 2: Single-predecessor join inlining

trySinglePredJoinST : Nat -> STTable s UOpNode -> STTable s RegionNode ->
                      RegionId -> Nat -> UOpId -> RegionId -> List RegionId ->
                      FnGraph -> ST s (Maybe FnGraph)
trySinglePredJoinST rLim nm rm ownerR si jStmt jr [jmpR] fg = do
  desc <- isRgnDescendantST rLim rm jmpR jr
  ifST desc (pure Nothing) (do
    mJrn   <- lookupST rm jr
    mJmprn <- lookupST rm jmpR
    mOrn   <- lookupST rm ownerR
    case (mJrn, mJmprn, mOrn) of
      (Just jrn, Just jmprn, Just _) => do
        mJmpNd <- lookupST nm jmprn.term
        case mJmpNd of
          Nothing => pure Nothing
          Just jmpNd =>
            ifST (length jmpNd.src /= length jrn.params) (pure Nothing) (do
              let nCap = maxNodeCapI fg.nodes
                  nLim = S (length fg.nodes)
              subst  <- newSTTable nCap
              killed <- newSTBitSet nCap
              setBitST killed jStmt; setBitST killed jmprn.term
              forEachST (zip jrn.params jmpNd.src) (\(p, a) => do insertST subst p a; setBitST killed p)
              let hasSub = not (null jrn.params)
              nds' <- mapListST (\nd => do
                let h' = if nd.home == jr then jmpR else nd.home
                k <- testBitST killed nd.nodeId
                ifST k (pure (MkUOpNode nd.nodeId OpConst 0 TUnit h' [] (ArgConst CUnit))) (do
                  s' <- ifST hasSub (mapListST (resolveSubstST nLim subst) nd.src) (pure nd.src)
                  pure ({ home := h', src := s' } nd))) fg.nodes
              let deadJ = MkRegionNode jr Nothing RgnJoin [] [] 0
                  rgs'  = map (\rn =>
                            if rn.rgnId == jr then deadJ
                            else
                              let rn1 = { parent := if rn.parent == Just jr then Just jmpR else rn.parent } rn
                                  rn2 = if rn1.rgnId == ownerR then { stmts := removeAt si rn1.stmts } rn1 else rn1
                              in if rn2.rgnId == jmpR then { stmts := rn2.stmts ++ jrn.stmts, term := jrn.term } rn2 else rn2) fg.regions
              pure (Just ({ nodes := nds', regions := rgs' } fg)))
      _ => pure Nothing)
trySinglePredJoinST _ _ _ _ _ _ _ _ _ = pure Nothing

-- Rule 3: Injective known-Con join threading (zero code duplication)

record JMatch where
  constructor MkJMatch
  jmpR : RegionId
  armR : RegionId
  sid  : Nat
  cid  : Nat
  flds : List UOpId

tryThreadKnownConJoinST : Nat -> Nat -> STTable s UOpNode -> STTable s RegionNode -> STBitSet s ->
                          RegionId -> Nat -> UOpId -> RegionId -> List RegionId ->
                          FnGraph -> ST s (Maybe FnGraph)
tryThreadKnownConJoinST rLim rCap nm rm reachBits ownerR si jStmt jr jrs fg =
  ifST (length jrs < 2) (pure Nothing) (do
    mJrn <- lookupST rm jr
    case mJrn of
      Nothing => pure Nothing
      Just jrn =>
        case jrn.params of
          [p0] => do
            mP0 <- lookupST nm p0; mSw <- lookupST nm jrn.term
            case (mP0, mSw) of
              (Just p0Nd, Just sw) =>
                case (p0Nd.ty, sw.op, sw.arg, sw.src) of
                  (TSum _, OpSwitch, ArgSwitch _ _, [tagId]) => do
                    mTag <- lookupST nm tagId
                    case mTag of
                      Just tagNd =>
                        ifST (tagNd.op /= OpTag || tagNd.src /= [p0]
                              || any (/= tagId) jrn.stmts
                              || any (\nd => nd.nodeId /= jrn.term && elem tagId nd.src) fg.nodes)
                          (pure Nothing)
                          (do usedArms <- newSTBitSet rCap
                              mVec     <- newSTVec (length jrs)
                              mOkRef   <- newSTRef True
                              forEachST jrs (\jmpR => do
                                ok <- readSTRef mOkRef
                                whenST ok (do
                                  desc <- isRgnDescendantST rLim rm jmpR jr
                                  ifST desc (writeSTRef mOkRef False) (do
                                    mj <- lookupST rm jmpR
                                    case mj of
                                      Nothing => writeSTRef mOkRef False
                                      Just jNodeR => do
                                        mjn <- lookupST nm jNodeR.term
                                        case mjn of
                                          Just jmpNd =>
                                            case jmpNd.src of
                                              [arg0] => do
                                                kc <- findKnownConST rLim nm rm jmpR arg0
                                                case kc of
                                                  Nothing => writeSTRef mOkRef False
                                                  Just (sid, cid, flds) => do
                                                    let armR = switchArmFor sw (cast cid)
                                                    used <- testBitST usedArms armR
                                                    ifST used (writeSTRef mOkRef False) (do
                                                      marn <- lookupST rm armR
                                                      case marn of
                                                        Just arn =>
                                                          ifST (not (null arn.params)) (writeSTRef mOkRef False) (do
                                                            setBitST usedArms armR
                                                            _ <- pushSTVec mVec (MkJMatch jmpR armR sid cid flds); pure ())
                                                        Nothing => writeSTRef mOkRef False)
                                              _ => writeSTRef mOkRef False
                                          Nothing => writeSTRef mOkRef False)))
                              mOk <- readSTRef mOkRef
                              ifST (not mOk) (pure Nothing) (do
                                matches  <- toListSTVec mVec
                                childTbl <- buildChildRgnTblST False fg.regions
                                ownerTbl <- newSTTable rCap
                                forEachST matches (\m => do
                                  subs <- collectSubtreeRegionsST rLim rCap childTbl m.armR
                                  forEachST subs (\sr => insertST ownerTbl sr m))
                                let nCap = maxNodeCapI fg.nodes
                                repTbl    <- newSTTable nCap
                                killBits  <- newSTBitSet nCap
                                eraseBits <- newSTBitSet nCap
                                fOkRef    <- newSTRef True
                                hasRep    <- newSTRef False
                                forEachST fg.nodes (\nd => do
                                  ok <- readSTRef fOkRef
                                  whenST (ok && nd.nodeId /= tagId && elem p0 nd.src) (do
                                    inR <- testBitST reachBits nd.home
                                    whenST inR (do
                                      mOwn <- lookupST ownerTbl nd.home
                                      case mOwn of
                                        Nothing => writeSTRef fOkRef False
                                        Just jm =>
                                          case (nd.op, nd.arg, nd.src) of
                                            (OpField, ArgField asid acid afi, [_]) =>
                                              ifST (asid == jm.sid && acid == jm.cid)
                                                (case nthList afi jm.flds of
                                                   Just rep => do
                                                     insertST repTbl nd.nodeId rep; setBitST killBits nd.nodeId
                                                     setBitST eraseBits nd.nodeId; writeSTRef hasRep True
                                                   Nothing  => writeSTRef fOkRef False)
                                                (writeSTRef fOkRef False)
                                            _ => writeSTRef fOkRef False)))
                                fOk <- readSTRef fOkRef
                                ifST (not fOk) (pure Nothing) (do
                                  setBitST killBits jStmt; setBitST killBits p0
                                  setBitST killBits tagId; setBitST killBits jrn.term
                                  reparentTbl <- newSTTable rCap
                                  jmpTbl      <- newSTTable rCap
                                  deadArms    <- newSTBitSet rCap
                                  forEachST matches (\m => do
                                    insertST reparentTbl m.armR m.jmpR
                                    insertST jmpTbl m.jmpR m
                                    setBitST deadArms m.armR
                                    mjr <- lookupST rm m.jmpR
                                    whenJustST mjr (\r => setBitST killBits r.term))
                                  hasSub <- readSTRef hasRep
                                  let nLim = S (length fg.nodes)
                                  nds' <- mapListST (\nd => do
                                    h' <- lookupOrST reparentTbl nd.home nd.home
                                    k  <- testBitST killBits nd.nodeId
                                    ifST k (pure (MkUOpNode nd.nodeId OpConst 0 TUnit h' [] (ArgConst CUnit))) (do
                                      s' <- ifST hasSub (mapListST (resolveSubstST nLim repTbl) nd.src) (pure nd.src)
                                      pure ({ home := h', src := s' } nd))) fg.nodes
                                  rgs' <- mapListST (\rn =>
                                    ifST (rn.rgnId == jr) (pure (MkRegionNode jr Nothing RgnJoin [] [] 0)) (do
                                      da <- testBitST deadArms rn.rgnId
                                      ifST da (pure (MkRegionNode rn.rgnId Nothing RgnSwitchArm [] [] 0)) (do
                                        p' <- case rn.parent of
                                                Nothing => pure Nothing
                                                Just p  => do pm <- lookupOrST reparentTbl p p; pure (Just pm)
                                        let rn1 = { parent := p' } rn
                                            rn2 = if rn1.rgnId == ownerR then { stmts := removeAt si rn1.stmts } rn1 else rn1
                                        mJm <- lookupST jmpTbl rn2.rgnId
                                        rn3 <- case mJm of
                                                 Nothing => pure rn2
                                                 Just m  => do
                                                   marn <- lookupST rm m.armR
                                                   pure (case marn of Just arn => { stmts := rn2.stmts ++ arn.stmts, term := arn.term } rn2; Nothing => rn2)
                                        st' <- ifST (not hasSub) (pure rn3.stmts)
                                                 (filterListST (\sv => do e <- testBitST eraseBits sv; pure (not e)) rn3.stmts)
                                        pure ({ stmts := st' } rn3)))) fg.regions
                                  pure (Just ({ nodes := nds', regions := rgs' } fg)))))
                      Nothing => pure Nothing
                  _ => pure Nothing
              _ => pure Nothing
          _ => pure Nothing)

||| Simplify joins to fixpoint: (1) uniform-jump switch collapse,
||| (2) single-predecessor join inlining, (3) injective known-constructor join
||| threading, and (4) uniform-arg & product-constructor join unboxing.
public export
simplifyJoinsST : FnGraph -> ST s (FnGraph, Nat)
simplifyJoinsST fg0 =
  ifST (any (\nd => nd.op == OpDup || nd.op == OpDrop || nd.op == OpReset
                    || nd.op == OpReuse || nd.op == OpHole) fg0.nodes
        || not (any (\nd => nd.op == OpJump || nd.op == OpJoin) fg0.nodes))
    (pure (fg0, 0))
    (do gRef   <- newSTRef fg0
        cntRef <- newSTRef (the Nat 0)
        whileFuelST (S (length fg0.regions + length fg0.nodes)) (do
          g <- readSTRef gRef
          let rLim = S (length g.regions)
              rCap = maxRgnCapI g.regions
          nm <- loadNodeTblST g.nodes
          rm <- loadRgnTblST g.regions
          rq <- collectReachableRegionsST rLim rCap nm rm g.root
          m1 <- tryCollapseUniformJumpSwitchST nm rm rq g
          case m1 of
            Just g1 => do writeSTRef gRef g1; modifySTRef cntRef S; pure True
            Nothing => do
              reachBits <- newSTBitSet rCap
              forEachST rq (setBitST reachBits)
              jMap <- newSTTable rCap
              forEachST (reverse rq) (\r => do
                mr <- lookupST rm r
                whenJustST mr (\rn => do
                  mt <- lookupST nm rn.term
                  whenJustST mt (\tn =>
                    case (tn.op, tn.arg) of
                      (OpJump, ArgJump j) => modifyST jMap j (\cur => Just (r :: fromMaybe [] cur))
                      _ => pure ())))
              stepRef <- newSTRef (the (Maybe FnGraph) Nothing)
              forEachST rq (\ownerR => do
                done <- readSTRef stepRef
                whenST (isNothing done) (do
                  morn <- lookupST rm ownerR
                  whenJustST morn (\rn => do
                    siRef <- newSTRef (the Nat 0)
                    forEachST rn.stmts (\jStmt => do
                      doneS <- readSTRef stepRef
                      si    <- readSTRef siRef; writeSTRef siRef (S si)
                      whenST (isNothing doneS) (do
                        mjnd <- lookupST nm jStmt
                        whenJustST mjnd (\jnd =>
                          case (jnd.op, jnd.arg) of
                            (OpJoin, ArgRegion jr) => do
                              jrs <- lookupOrST jMap jr []
                              m2  <- trySinglePredJoinST rLim nm rm ownerR si jStmt jr jrs g
                              case m2 of
                                Just g2 => writeSTRef stepRef (Just g2)
                                Nothing => do
                                  m3 <- tryThreadKnownConJoinST rLim rCap nm rm reachBits ownerR si jStmt jr jrs g
                                  case m3 of
                                    Just g3 => writeSTRef stepRef (Just g3)
                                    Nothing => do
                                      m4 <- tryUnboxJoinParamST rLim nm rm reachBits jr jrs g
                                      whenJustST m4 (\g4 => writeSTRef stepRef (Just g4))
                            _ => pure ()))))))
              mNext <- readSTRef stepRef
              case mNext of
                Just g2 => do writeSTRef gRef g2; modifySTRef cntRef S; pure True
                Nothing => pure False)
        gOut <- readSTRef gRef; cnt <- readSTRef cntRef
        pure (gOut, cnt))

public export
simplifyJoins : FnGraph -> (FnGraph, Nat)
simplifyJoins fg = runST (\s => simplifyJoinsST {s} fg)
