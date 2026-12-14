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
import UOp.Pass.RewritePure
import UOp.Pass.STTables
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Rule 1: Uniform-jump switch collapse

-- Distinct keys can share a body. Even a single live arm can own a pure
-- argument without scheduling any statements. A jump out of the arm
-- can move up one level only if its target and arguments are still in scope.
commonJump : STTable s UOpNode -> STTable s RegionNode -> RegionNode ->
             List (RegionId, SwitchFact) -> Maybe (RegionId, List UOpId) ->
             ST s (Maybe (RegionId, List UOpId))
commonJump _ _ _ [] found = pure found
commonJump nm rm owner ((ar, _) :: rest) found = do
  Just arm <- lookupST rm ar | Nothing => pure Nothing
  True <- pure (null arm.params && null arm.stmts) | False => pure Nothing
  Just term <- lookupST nm arm.term | Nothing => pure Nothing
  case term.instr of
    InstUnreachable True => commonJump nm rm owner rest found
    InstJump target => case found of
      Just (r, args) =>
        if target == r && term.src == args then commonJump nm rm owner rest found else pure Nothing
      Nothing => do
        Just dest <- lookupST rm target | Nothing => pure Nothing
        False <- pure (dest.parent == Just ar) | True => pure Nothing
        True <- allListST visible term.src | False => pure Nothing
        commonJump nm rm owner rest (Just (target, term.src))
    _ => pure Nothing
  where
    visible : UOpId -> ST s Bool
    visible u = do
      Just nd <- lookupST nm u | Nothing => pure False
      pure (if isIsolatedRgnKind owner.kind then nd.home == owner.rgnId else nd.home /= ar)

tryCollapseUniformJumpSwitchST : STTable s UOpNode -> STTable s RegionNode ->
                                 List RegionId -> FnGraph -> ST s (Maybe FnGraph)
tryCollapseUniformJumpSwitchST nm rm rq fg = do
  resRef <- newSTRef (the (Maybe FnGraph) Nothing)
  let cap = maxNodeCapI fg.nodes
  forEachST rq (\r => do
    Nothing <- readSTRef resRef | Just _ => pure ()
    Just rn <- lookupST rm r | Nothing => pure ()
    Just sw <- lookupST nm rn.term | Nothing => pure ()
    InstSwitch arms defR <- pure sw.instr | _ => pure ()
    Just (tgt, args) <- commonJump nm rm rn (switchEntries arms defR) Nothing | Nothing => pure ()
    -- Removing the switch also removes a use of its strict scrutinee.
    True <- readyValuesST nm cap (\_ => pure Nothing) sw.src | False => pure ()
    let jmpNd = (mkTermNode rn.term 0 TUnit r args (InstJump tgt)).node
    writeSTRef resRef (Just ({ nodes := replaceNode jmpNd fg.nodes } fg)))
  readSTRef resRef

-- Rule 2: Single-predecessor join inlining

-- A join moves to its sole predecessor. Sibling moves on disjoint
-- regions commute, so their edits share one SSA substitution walk.
record JoinMove where
  constructor MoveJoin
  owner, body, predR : RegionNode
  slot : Nat
  stmt : UOpId
  args : List UOpId

siblings : JoinMove -> Bool
siblings m = m.predR.parent == Just m.owner.rgnId && m.body.parent == Just m.owner.rgnId

data JoinStep = Searching | Moving JoinMove (List JoinMove) | Rewritten FnGraph

-- Nonlocal moves can change another candidate's ancestry. Commit them alone.
canContinue : JoinStep -> Bool
canContinue Searching = True
canContinue (Moving m _) = siblings m
canContinue (Rewritten _) = False

planMoveST : Nat -> STTable s UOpNode -> STTable s RegionNode -> STBitSet s ->
             (RegionId -> List UOpId -> ST s Bool) ->
             RegionNode -> Nat -> UOpId -> RegionId -> RegionId -> RegionId -> JoinStep -> ST s JoinStep
planMoveST rLim nm rm used ready owner si jStmt jr jmpR root step = do
  Just jrn <- lookupST rm jr | Nothing => pure step
  Just jmprn <- lookupST rm jmpR | Nothing => pure step
  usedOwner <- testBitST used owner.rgnId
  usedBody <- testBitST used jr
  usedPred <- testBitST used jmpR
  ifST (jr == root || usedOwner || usedBody || usedPred) (pure step) (do
    Just jmp <- lookupST nm jmprn.term | Nothing => pure step
    -- Substitution can defer an argument past the body's first effect
    -- or erase it completely when the corresponding parameter is unused.
    True <- ready jmpR jmp.src | False => pure step
    desc <- isRgnDescendantST rLim rm jmpR jr
    let move = MoveJoin owner jrn jmprn si jStmt jmp.src
        reserve = do setBitST used owner.rgnId; setBitST used jr; setBitST used jmpR
    ifST (desc || length jmp.src /= length jrn.params) (pure step) (case step of
      Searching => do reserve; pure (Moving move [])
      Moving first ms => ifST (siblings move) (do reserve; pure (Moving first (move :: ms))) (pure step)
      Rewritten _ => pure step))

applyMovesST : Nat -> STTable s RegionNode -> List JoinMove -> FnGraph -> ST s FnGraph
applyMovesST rCap rm moves fg = do
  let nCap = maxNodeCapI fg.nodes
      nLim = S (length fg.nodes)
      hasSub = any (\m => not (null m.body.params)) moves
  subst <- newSTTable nCap
  killed <- newSTBitSet nCap
  dest <- newSTTable rCap
  forEachST moves (\m => do
    let owner = { stmts := removeAt m.slot m.owner.stmts } m.owner
        predR = if owner.rgnId == m.predR.rgnId then owner else m.predR
    setBitST killed m.stmt; setBitST killed predR.term
    forEachST (zip m.body.params m.args) (\(p, a) => do insertST subst p a; setBitST killed p)
    insertST dest m.body.rgnId predR.rgnId
    deleteST rm m.body.rgnId
    insertST rm owner.rgnId owner
    insertST rm predR.rgnId ({ stmts := predR.stmts ++ m.body.stmts, term := m.body.term } predR))
  nds' <- mapListST (\nd => do
    h' <- lookupOrST dest nd.home nd.home
    k <- testBitST killed nd.nodeId
    ifST k (pure (mkUnitTombstoneNode nd.nodeId h')) (do
      s' <- ifST hasSub (mapListST (resolveSubstST nLim subst) nd.src) (pure nd.src)
      pure ({ home := h', src := s' } nd))) fg.nodes
  rs <- newSTVec (length fg.regions)
  forEachST fg.regions (\orig => do
    Just rn <- lookupST rm orig.rgnId | Nothing => pure ()
    parent <- case rn.parent of
      Nothing => pure Nothing
      Just p => map Just (lookupOrST dest p p)
    _ <- pushSTVec rs ({ parent := parent } rn)
    pure ())
  rgs' <- toListSTVec rs
  pure ({ nodes := nds', regions := rgs' } fg)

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
  ifST (length jrs < 2 || jr == fg.root) (pure Nothing) (do
    mJrn <- lookupST rm jr
    case mJrn of
      Nothing => pure Nothing
      Just jrn =>
        case jrn.params of
          [p0] => do
            mP0 <- lookupST nm p0; mSw <- lookupST nm jrn.term
            case (mP0, mSw) of
              (Just p0Nd, Just sw) =>
                case (p0Nd.ty, sw.instr, sw.src) of
                  (TSum _, InstSwitch arms defR, [tagId]) => do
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
                                                    let armR = lookupSwitchArm arms defR (cast cid)
                                                    used <- testBitST usedArms armR
                                                    ifST (used || armR == fg.root) (writeSTRef mOkRef False) (do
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
                                  insertST reparentTbl jr ownerR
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
                                    ifST k (pure (mkUnitTombstoneNode nd.nodeId h')) (do
                                      s' <- ifST hasSub (mapListST (resolveSubstST nLim repTbl) nd.src) (pure nd.src)
                                      pure ({ home := h', src := s' } nd))) fg.nodes
                                  rgsVec <- newSTVec (length fg.regions)
                                  forEachST fg.regions (\rn =>
                                    unlessST (rn.rgnId == jr) (do
                                      da <- testBitST deadArms rn.rgnId
                                      unlessST da (do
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
                                        _ <- pushSTVec rgsVec ({ stmts := st' } rn3); pure ())))
                                  rgs' <- toListSTVec rgsVec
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
              let nCap = maxNodeCapI g.nodes
              anchors <- newSTTable nCap
              jMap <- newSTTable rCap
              forEachST (reverse rq) (\r => do
                mr <- lookupST rm r
                whenJustST mr (\rn => do
                  forEachST rn.stmts (\u => insertST anchors u r)
                  mt <- lookupST nm rn.term
                  whenJustST mt (\tn =>
                    case (tn.op, tn.arg) of
                      (OpJump, ArgJump j) => modifyST jMap j (\cur => Just (r :: fromMaybe [] cur))
                      _ => pure ())))
              stepRef <- newSTRef Searching
              used <- newSTBitSet rCap
              let ready = \pred => readyValuesST nm nCap (\u => do
                    home <- lookupST anchors u
                    pure (if home == Just pred then Just True else Nothing))
              forEachST rq (\ownerR => do
                step <- readSTRef stepRef
                whenST (canContinue step) (do
                  Just rn <- lookupST rm ownerR | Nothing => pure ()
                  siRef <- newSTRef (the Nat 0)
                  forEachST rn.stmts (\jStmt => do
                    si <- readSTRef siRef; writeSTRef siRef (S si)
                    cur <- readSTRef stepRef
                    whenST (canContinue cur) (do
                      Just jnd <- lookupST nm jStmt | Nothing => pure ()
                      InstJoin jr <- pure jnd.instr | _ => pure ()
                      jrs <- lookupOrST jMap jr []
                      case (jrs, cur) of
                        ([jmpR], _) => do
                          next <- planMoveST rLim nm rm used ready rn si jStmt jr jmpR g.root cur
                          writeSTRef stepRef next
                        (_ :: _ :: _, Searching) => do
                          m3 <- tryThreadKnownConJoinST rLim rCap nm rm reachBits ownerR si jStmt jr jrs g
                          case m3 of
                            Just g3 => writeSTRef stepRef (Rewritten g3)
                            Nothing => do
                              m4 <- tryUnboxJoinParamST rLim nm rm reachBits jr jrs g
                              whenJustST m4 (\g4 => writeSTRef stepRef (Rewritten g4))
                        _ => pure ()))))
              case !(readSTRef stepRef) of
                Searching => pure False
                Rewritten g2 => do writeSTRef gRef g2; modifySTRef cntRef S; pure True
                Moving first ms => do
                  g2 <- applyMovesST rCap rm (first :: ms) g
                  writeSTRef gRef g2; modifySTRef cntRef (+ S (length ms)); pure True)
        gOut <- readSTRef gRef; cnt <- readSTRef cntRef
        pure (gOut, cnt))
