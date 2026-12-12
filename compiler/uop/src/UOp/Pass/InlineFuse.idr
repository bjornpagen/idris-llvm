-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Chained constructor-dispatch fusion (`buildFusedDispatch` and
||| `runFuseDispatchesST`) backed by flat O(1) `Linear.ST` tables and arrays.
module UOp.Pass.InlineFuse

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineEnv
import UOp.Pass.InlineGraph
import UOp.Pass.InlineJoin
import UOp.Pass.InlineScore
import UOp.Pass.Layout
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

mkParams : Nat -> List (Ty, OwnershipMode) -> (List UOpId, List UOpNode)
mkParams _ [] = ([], [])
mkParams idx ((t, m) :: rest) =
  let (ids, nds) = mkParams (S idx) rest
  in (idx :: ids, (mkParamNode idx t 0 idx m).node :: nds)

public export
buildFusedDispatchST : FnGraph -> FnGraph -> String -> ST s (Maybe FnGraph)
buildFusedDispatchST calA calB name = do
  rmA <- loadRgnTblST calA.regions; rmB <- loadRgnTblST calB.regions
  nmA <- loadNodeTblST calA.nodes;  nmB <- loadNodeTblST calB.nodes
  mrA <- lookupST rmA calA.root;    mrB <- lookupST rmB calB.root
  case (mrA, mrB) of
    (Just rA, Just rB) => do
      mswA <- lookupST nmA rA.term; mswB <- lookupST nmB rB.term
      case (mswA, mswB, rA.params, rB.params) of
        (Just swA, Just swB, (pA0 :: _), (_ :: _)) =>
          ifST (length rA.params /= length calA.params || length rB.params /= length calB.params) (pure Nothing) (
            case (swA.instr, swB.instr) of
              (InstSwitch armsA defA, InstSwitch armsB defB) => do
                let extraBParamSpec = drop 1 calB.params
                    outParams       = calA.params ++ extraBParamSpec
                    (pIds, pNodes)  = mkParams 0 outParams
                    pMapPairs       = zip rA.params (take (length rA.params) pIds)
                    extraBIds       = drop (length rA.params) pIds
                    tagId           = length pNodes
                case lookupAssoc pA0 pMapPairs of
                  Nothing    => pure Nothing
                  Just p0Out => do
                    let tagNd = (mkPureNode tagId 0 (TInt W32 Unsigned) 0 [p0Out] InstTag).node
                        r0    = mkRootRegion 0 pIds [tagId] 0
                        g0    = MkFnGraph name outParams calB.retTy 0 (pNodes ++ [tagNd]) [r0]
                    cache <- newSTTable (maxRgnCapI calA.regions)
                    gRef  <- newSTRef g0
                    let emitOneArm : RegionId -> ST s (Maybe RegionId)
                        emitOneArm srcArm = do
                          mc <- lookupST cache srcArm
                          case mc of
                            Just dstArm => pure (Just dstArm)
                            Nothing => do
                              mrnA <- lookupST rmA srcArm
                              case mrnA of
                                Nothing  => pure Nothing
                                Just rnA => do
                                  g <- readSTRef gRef
                                  let dstArm = maxRgnCapI g.regions
                                      newR   = mkChildRegion dstArm 0 RgnSwitchArm [] [] 0
                                      g1     = { regions := g.regions ++ [newR] } g
                                  insertST cache srcArm dstArm
                                  mtnA <- lookupST nmA rnA.term
                                  case mtnA of
                                    Nothing  => pure Nothing
                                    Just tnA =>
                                      case (tnA.instr, tnA.src) of
                                        (InstUnreachable True, _) => do
                                          let (tid, g2) = addDenseTermNode tnA.flags tnA.ty dstArm [] (InstUnreachable True) g1
                                              rn'       = { term := tid } newR
                                          writeSTRef gRef ({ regions := replaceRegion rn' g2.regions } g2)
                                          pure (Just dstArm)
                                        (InstUnreachable False, _) => pure Nothing
                                        (InstCrash cause loc, []) => do
                                          let (tid, g2) = addDenseTermNode tnA.flags tnA.ty dstArm [] (InstCrash cause loc) g1
                                              rn'       = { term := tid } newR
                                          writeSTRef gRef ({ regions := replaceRegion rn' g2.regions } g2)
                                          pure (Just dstArm)
                                        (InstReturn, [retValA]) => do
                                          mrv <- lookupST nmA retValA
                                          case mrv of
                                            Nothing => pure Nothing
                                            Just rv => do
                                              lMap <- newSTTable (maxNodeCapI calA.nodes)
                                              forEachST pMapPairs (\(k, v) => insertST lMap k v)
                                              nextRef <- newSTRef (maxNodeCapI g1.nodes)
                                              ndsVec  <- newSTVec (length rnA.stmts + length rv.src)
                                              stVec   <- newSTVec (length rnA.stmts)
                                              okRef   <- newSTRef True
                                              forEachST rnA.stmts (\sv => do
                                                ok <- readSTRef okRef
                                                whenST (ok && sv /= retValA) (do
                                                  mnd <- lookupST nmA sv
                                                  case mnd of
                                                    Nothing => writeSTRef okRef False
                                                    Just nd =>
                                                      ifST (not (null (argChildRegions nd.arg))
                                                            || (opRole nd.op /= RolePure && opRole nd.op /= RoleStmt))
                                                        (writeSTRef okRef False) (do
                                                          mNewSrc <- mapStrictST (lookupST lMap) nd.src
                                                          case mNewSrc of
                                                            Nothing => writeSTRef okRef False
                                                            Just newSrc => do
                                                              nid <- readSTRef nextRef; writeSTRef nextRef (S nid)
                                                              case rebuildNodeChecked nid nd.flags nd.ty dstArm newSrc nd.instr of
                                                                Nothing => writeSTRef okRef False
                                                                Just cNd => do
                                                                  insertST lMap sv nid
                                                                  _ <- pushSTVec ndsVec cNd
                                                                  _ <- pushSTVec stVec nid; pure ())))
                                              ok1 <- readSTRef okRef
                                              ifST (not ok1) (pure Nothing) (
                                                case matchConOrAtom rv of
                                                  Nothing         => pure Nothing
                                                  Just (sid, cid) => do
                                                    fVec <- newSTVec (length rv.src)
                                                    whenST (rv.op == OpCon) (
                                                      forEachST rv.src (\fv => do
                                                        ok <- readSTRef okRef
                                                        whenST ok (do
                                                          mf <- lookupST lMap fv
                                                          case mf of
                                                            Just y => do _ <- pushSTVec fVec y; pure ()
                                                            Nothing => do
                                                              mcf <- lookupST nmA fv
                                                              case mcf of
                                                                Just cf =>
                                                                  case cf.instr of
                                                                    InstConst cv => do
                                                                      nid <- readSTRef nextRef; writeSTRef nextRef (S nid)
                                                                      insertST lMap fv nid
                                                                      _ <- pushSTVec ndsVec (mkPureNode nid cf.flags cf.ty dstArm [] (InstConst cv)).node
                                                                      _ <- pushSTVec fVec nid; pure ()
                                                                    _ => writeSTRef okRef False
                                                                Nothing => writeSTRef okRef False)))
                                                    ok2 <- readSTRef okRef
                                                    ifST (not ok2) (pure Nothing) (do
                                                      mappedFields <- toListSTVec fVec
                                                      stIds        <- toListSTVec stVec
                                                      addedNds     <- toListSTVec ndsVec
                                                      let g4   = { nodes   := g1.nodes ++ addedNds
                                                                 , regions := replaceRegion ({ stmts := stIds } newR) g1.regions } g1
                                                          armB = lookupSwitchArm armsB defB (cast cid)
                                                      plan <- canPeelArmST calB armB 0 sid cid mappedFields False True
                                                      case plan of
                                                        Nothing     => pure Nothing
                                                        Just (MkPeelPlan fSubst _ _) => do
                                                          mG5 <- spliceSubgraphCheckedST g4 calB dstArm armB (0 :: extraBIds) fSubst False 0 False
                                                          case mG5 of
                                                            Nothing => pure Nothing
                                                            Just g5 => do
                                                              writeSTRef gRef g5
                                                              pure (Just dstArm)))
                                        _ => pure Nothing
                    armsVec <- newSTVec (length armsA)
                    allOk   <- newSTRef True
                    forEachST armsA (\(k, ar) => do
                      ok <- readSTRef allOk
                      whenST ok (do
                        mDst <- emitOneArm ar
                        case mDst of
                          Nothing  => writeSTRef allOk False
                          Just dst => do _ <- pushSTVec armsVec (k, dst); pure ()))
                    okA <- readSTRef allOk
                    ifST (not okA) (pure Nothing) (do
                      mDefOut <- emitOneArm defA
                      case mDefOut of
                        Nothing     => pure Nothing
                        Just defOut => do
                          armsOut <- toListSTVec armsVec
                          g2      <- readSTRef gRef
                          let (swId, g3) = addDenseTermNode 0 TUnit 0 [tagId] (InstSwitch armsOut defOut) g2
                              r0' = case lookupRegion 0 g3.regions of Just r => { term := swId } r; Nothing => { term := swId } r0
                          pure (Just ({ regions := replaceRegion r0' g3.regions } g3)))
              _ => pure Nothing)
        _ => pure Nothing
    _ => pure Nothing

public export
buildFusedDispatch : FnGraph -> FnGraph -> String -> Maybe FnGraph
buildFusedDispatch calA calB name = runST (\s => buildFusedDispatchST {s} calA calB name)

findSecondCallST : STTable s UOpNode -> RegionNode -> UOpId -> List UOpId -> ST s (Maybe (UOpId, UOpNode))
findSecondCallST cNM rn s1 rest = do
  foundRef <- newSTRef (the (Maybe (UOpId, UOpNode)) Nothing)
  forEachST rest (\u => do
    f <- readSTRef foundRef
    whenST (isNothing f) (do
      mnu <- lookupST cNM u
      whenJustST mnu (\nu => whenST (nu.op == OpCall && head' nu.src == Just s1) (writeSTRef foundRef (Just (u, nu))))))
  f <- readSTRef foundRef
  ifST (isJust f) (pure f) (do
    mtn <- lookupST cNM rn.term
    pure (case mtn of
            Just tn => if tn.op == OpTailCall && head' tn.src == Just s1 then Just (rn.term, tn) else Nothing
            Nothing => Nothing))

fuseInCallerST : STInlineEnv s -> Nat -> ST s ()
fuseInCallerST env callerIdx = do
  dead <- containsST env.deadTbl callerIdx
  unlessST dead (do
    mClr <- lookupST env.fnsTbl callerIdx
    whenJustST mClr (\caller =>
      whenST (any isCallNode caller.nodes) (do
        let nCap = maxNodeCapI caller.nodes
        cNM  <- loadNodeTblST caller.nodes
        uses <- newSTArray nCap (the Nat 0)
        forEachST caller.nodes (\nd => forEachST nd.src (\u => modifySTArrayNat uses u S))
        anyFRef <- newSTRef False
        rgsVec  <- newSTVec (length caller.regions)
        forEachST caller.regions (\rn => do
          keptVec <- newSTVec (length rn.stmts)
          rChRef  <- newSTRef False
          let scanList : List UOpId -> ST s ()
              scanList [] = pure ()
              scanList (s1 :: rest) = do
                mn1 <- lookupST cNM s1
                u1  <- readSTArrayNat uses s1
                fused <- case mn1 of
                  Just n1 =>
                    ifST (fromMaybe 0 u1 /= 1 || n1.op /= OpCall) (pure False) (
                      case n1.arg of
                        ArgCall _ nmA => do
                          fnByName <- readSTRef env.fnByNameRef
                          case smLookup nmA fnByName of
                            Nothing => pure False
                            Just calAIdx => do
                              dA   <- containsST env.deadTbl calAIdx
                              infA <- lookupOrST env.infoTbl calAIdx emptyInlineInfo
                              ifST (dA || not infA.isConDispatch) (pure False) (do
                                m2 <- findSecondCallST cNM rn s1 rest
                                case m2 of
                                  Nothing => pure False
                                  Just (s2, n2) =>
                                    case n2.arg of
                                      ArgCall _ nmB => do
                                        fnByName2 <- readSTRef env.fnByNameRef
                                        case smLookup nmB fnByName2 of
                                          Nothing => pure False
                                          Just calBIdx => do
                                            dB   <- containsST env.deadTbl calBIdx
                                            infB <- lookupOrST env.infoTbl calBIdx emptyInlineInfo
                                            ifST (dB || infB.switchParamIdx /= Just 0) (pure False) (do
                                              mfA <- lookupST env.fnsTbl calAIdx; mfB <- lookupST env.fnsTbl calBIdx
                                              case (mfA, mfB) of
                                                (Just fA, Just fB) =>
                                                  ifST (length fA.params /= length n1.src || length fB.params /= length n2.src) (pure False) (do
                                                    cached <- lookupFusedST env calAIdx calBIdx
                                                    mFused <- case cached of
                                                      Just res => pure (Just res)
                                                      Nothing  => do
                                                        let fNm = "__idris_fused_" ++ show calAIdx ++ "_" ++ show calBIdx
                                                        mFg <- buildFusedDispatchST fA fB fNm
                                                        case mFg of
                                                          Nothing      => pure Nothing
                                                          Just fusedFg => do
                                                            fIdx <- registerNewFnST env fusedFg
                                                            insertFusedST env calAIdx calBIdx (fIdx, fNm)
                                                            pure (Just (fIdx, fNm))
                                                    case mFused of
                                                      Nothing => pure False
                                                      Just (fIdx, fNm) => do
                                                        let newSrc = n1.src ++ drop 1 n2.src
                                                        insertST cNM s2 (retargetCall n2 fIdx fNm newSrc)
                                                        insertST cNM s1 (mkUnitTombstoneNode s1 rn.rgnId)
                                                        decCallCountST env calAIdx; decCallCountST env calBIdx
                                                        incCallCountST env fIdx
                                                        modifySTRef env.statsRef (\st => { dispatchesFused $= S } st)
                                                        writeSTRef rChRef True; writeSTRef anyFRef True
                                                        pure True)
                                                _ => pure False)
                                      _ => pure False)
                        _ => pure False)
                  Nothing => pure False
                unlessST fused (do _ <- pushSTVec keptVec s1; pure ())
                scanList rest
          scanList rn.stmts
          rCh <- readSTRef rChRef
          st' <- toListSTVec keptVec
          _ <- pushSTVec rgsVec (if rCh then { stmts := st' } rn else rn); pure ())
        anyF <- readSTRef anyFRef
        whenST anyF (do
          nds' <- mapListST (\nd => do mu <- lookupST cNM nd.nodeId; pure (fromMaybe nd mu)) caller.nodes
          rgs' <- toListSTVec rgsVec
          let clr' = { nodes := nds', regions := rgs' } caller
          insertST env.fnsTbl callerIdx clr'
          inf' <- classifyFnST clr'
          insertST env.infoTbl callerIdx inf'))))

||| Fuse chained constructor-dispatch calls (`fB (fA x)`) across the module.
public export
runFuseDispatchesST : STInlineEnv s -> ST s ()
runFuseDispatchesST env = do
  fnCnt  <- readSTRef env.fnCountRef
  hasRef <- newSTRef False
  forRangeST 0 fnCnt (\i => do
    h <- readSTRef hasRef
    unlessST h (do inf <- lookupOrST env.infoTbl i emptyInlineInfo; whenST inf.isConDispatch (writeSTRef hasRef True)))
  hasCD <- readSTRef hasRef
  whenST hasCD (do
    scanFromRef <- newSTRef (the Nat 0)
    whileFuelST 8 (do
      scanFrom <- readSTRef scanFromRef
      base     <- readSTRef env.fnCountRef
      ifST (scanFrom >= base) (pure False) (do
        forRangeST scanFrom base (fuseInCallerST env)
        after <- readSTRef env.fnCountRef
        ifST (after == base) (pure False) (do writeSTRef scanFromRef base; pure True))))
