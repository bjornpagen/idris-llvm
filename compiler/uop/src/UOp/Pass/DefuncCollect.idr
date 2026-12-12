-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Defunctionalization analysis in `Linear.ST`: Step 1 dead-capture pruning
||| and Step 2 lambda/apply/closure collection & deterministic closed-sum
||| allocation using flat O(1) `STTable`, `STBitSet`, and `STVec`.
module UOp.Pass.DefuncCollect

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.DefuncTypes
import public UOp.Pass.DefuncGraph
import UOp.Pass.Layout
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- Step 1: Dead capture pruning (in-place fixpoint in `Linear.ST`)

totalCaptureEdges : FnGraph -> Nat
totalCaptureEdges fg = go fg.nodes 0
  where
    go : List UOpNode -> Nat -> Nat
    go [] acc = acc
    go (nd :: rest) acc =
      if nd.op == OpLambda || nd.op == OpMemoDelay
        then go rest (acc + length nd.src)
        else go rest acc

targetCapRegion : UOpNode -> Maybe (Bool, RegionId)
targetCapRegion nd =
  case nd.instr of
    InstLambda _ brId    => Just (False, brId)
    InstMemoDelay _ brId => Just (True, brId)
    _                    => Nothing

public export
pruneDeadCapturesFn : FnGraph -> FnGraph
pruneDeadCapturesFn fg =
  let edges = totalCaptureEdges fg
  in if edges == 0 then fg
     else runST (\s => do
       let nCap = maxNodeCap fg.nodes
       rgnTbl    <- loadRgnTableST {s} fg.regions
       usedBits  <- newSTBitSet nCap
       deadBits  <- newSTBitSet nCap
       renumTbl  <- newSTTable nCap
       nodesRef  <- newSTRef fg.nodes
       anyChRef  <- newSTRef False
       stepNodes <- newSTVec (length fg.nodes)
       cleanOut  <- newSTVec (length fg.nodes)
       whileFuelST edges (do
         curNodes <- readSTRef nodesRef
         clearAllST usedBits
         forEachST curNodes (\nd => forEachST nd.src (setBitST usedBits))
         forEachST fg.regions (\r0 => do
           mr <- lookupST rgnTbl r0.rgnId
           whenJustST mr (\rn => setBitST usedBits rn.term))
         clearAllST deadBits
         clearST renumTbl
         clearSTVec stepNodes
         stepCh <- newSTRef False
         forEachST curNodes (\nd =>
           case (nd.src, targetCapRegion nd) of
             (_ :: _, Just (isMemo, brId)) => do
               mbr <- lookupST rgnTbl brId
               case mbr of
                 Nothing => do _ <- pushSTVec stepNodes nd; pure ()
                 Just br => do
                   let nSrc = length nd.src
                       nPar = length br.params
                   ifST (nPar < nSrc || (isMemo && minus nPar nSrc /= 0))
                     (do _ <- pushSTVec stepNodes nd; pure ())
                     (do let capOff = minus nPar nSrc
                             argPs  = takeNat capOff br.params
                             capPs  = dropNat capOff br.params
                         liveSRef <- newSTRef (the (List UOpId) [])
                         livePRef <- newSTRef (the (List UOpId) [])
                         hasDead  <- newSTRef False
                         forEachST (zipPairs nd.src capPs) (\(sv, pv) => do
                           u <- testBitST usedBits pv
                           ifST u
                             (do modifySTRef liveSRef (sv ::); modifySTRef livePRef (pv ::))
                             (do setBitST deadBits pv; writeSTRef hasDead True))
                         deadFound <- readSTRef hasDead
                         ifST (not deadFound)
                           (do _ <- pushSTVec stepNodes nd; pure ())
                           (do lsRev <- readSTRef liveSRef
                               lpRev <- readSTRef livePRef
                               let liveSrc = reverse lsRev
                                   newP    = argPs ++ reverse lpRev
                                   nd'     = pruneCaptureNode isMemo brId liveSrc nd
                               insertST rgnTbl brId (withRegionParams newP br)
                               idxRef <- newSTRef (the Nat 0)
                               forEachST newP (\pid => do
                                 ix <- readSTRef idxRef
                                 insertST renumTbl pid ix
                                 writeSTRef idxRef (S ix))
                               writeSTRef stepCh True
                               _ <- pushSTVec stepNodes nd'
                               pure ()))
             _ => do _ <- pushSTVec stepNodes nd; pure ())
         ch <- readSTRef stepCh
         ifST (not ch) (pure False) (do
           writeSTRef anyChRef True
           clearSTVec cleanOut
           sNds <- toListSTVec stepNodes
           forEachST sNds (\nd => do
             dead <- testBitST deadBits nd.nodeId
             unlessST dead (do
               mSlot <- lookupST renumTbl nd.nodeId
               let nd1 = case mSlot of
                           Nothing  => nd
                           Just idx => renumberParamSlot idx nd
               _ <- pushSTVec cleanOut nd1
               pure ()))
           finalStepNodes <- toListSTVec cleanOut
           writeSTRef nodesRef finalStepNodes
           pure True))
       didAny <- readSTRef anyChRef
       ifST (not didAny) (pure fg) (do
         finalNodes <- readSTRef nodesRef
         outRgns <- newSTVec (length fg.regions)
         forEachST fg.regions (\r0 => do
           mr <- lookupST rgnTbl r0.rgnId
           _ <- pushSTVec outRgns (fromMaybe r0 mr)
           pure ())
         finalRgns <- toListSTVec outRgns
         pure (withGraphBody finalNodes finalRgns fg)))

-- Step 2: Lambda/Apply/TClosure collection & verified closure-family contracts

fnHasLamOrApply : FnGraph -> Bool
fnHasLamOrApply fg = any (\nd => nd.op == OpLambda || nd.op == OpApply) fg.nodes

buildFnRetMap : List FnGraph -> StrMap Ty
buildFnRetMap = foldl (\acc, fg => smInsert fg.fnName fg.retTy acc) smEmpty

mutual
  markClosIdsTyST : STTable s () -> Ty -> ST s ()
  markClosIdsTyST tbl (TClosure cid) = insertST tbl cid ()
  markClosIdsTyST tbl (TProd xs)     = markClosIdsListST tbl xs
  markClosIdsTyST tbl (TArray _ a)   = markClosIdsTyST tbl a
  markClosIdsTyST tbl (TLArray _ a)  = markClosIdsTyST tbl a
  markClosIdsTyST tbl (TIORef a)     = markClosIdsTyST tbl a
  markClosIdsTyST tbl (TIOArray a)   = markClosIdsTyST tbl a
  markClosIdsTyST tbl (TMemo a)      = markClosIdsTyST tbl a
  markClosIdsTyST tbl (THolePtr a)   = markClosIdsTyST tbl a
  markClosIdsTyST tbl (TVec _ a)     = markClosIdsTyST tbl a
  markClosIdsTyST _   _              = pure ()

  markClosIdsListST : STTable s () -> List Ty -> ST s ()
  markClosIdsListST _   []        = pure ()
  markClosIdsListST tbl (t :: ts) = do markClosIdsTyST tbl t; markClosIdsListST tbl ts

lookupNodeTysST : STTable s UOpNode -> List UOpId -> ST s (Either String (List Ty))
lookupNodeTysST _ [] = pure (Right [])
lookupNodeTysST nm (u :: us) = do
  mnd <- lookupST nm u
  case mnd of
    Nothing => pure (Left ("missing operand node v" ++ show u))
    Just nd => do
      rest <- lookupNodeTysST nm us
      pure (map (nd.ty ::) rest)

parseRegionParamsST : STTable s UOpNode -> RegionId -> Nat -> List UOpId ->
                      ST s (Either String (List (Ty, OwnershipMode)))
parseRegionParamsST _ _ _ [] = pure (Right [])
parseRegionParamsST nm bodyRgn idx (pid :: rest) = do
  mpn <- lookupST nm pid
  case mpn of
    Nothing => pure (Left ("missing lambda param node v" ++ show pid ++ " in r" ++ show bodyRgn))
    Just pn =>
      case pn.instr of
        InstParam sl mode =>
          if sl == idx && pn.home == bodyRgn
            then do
              tailRes <- parseRegionParamsST nm bodyRgn (S idx) rest
              pure (map ((pn.ty, mode) ::) tailRes)
            else pure (Left ("malformed lambda param slot v" ++ show pid ++ " in r" ++ show bodyRgn))
        _ => pure (Left ("non-param node v" ++ show pid ++ " in lambda params of r" ++ show bodyRgn))

inferLambdaRetST : StrMap Ty -> Nat -> STTable s UOpNode -> STTable s RegionNode ->
                   List RegionNode -> RegionId -> ST s LambdaRetEvidence
inferLambdaRetST fnRets limit nm rm rgns bodyRgn = do
  evRef <- newSTRef LamRetDiverges
  forEachST rgns (\rn => do
    inBody <- inSameValueBodyST limit rm bodyRgn rn.rgnId
    whenST inBody (do
      mTerm <- lookupST nm rn.term
      case mTerm of
        Nothing => writeSTRef evRef (LamRetConflict ("missing terminator v" ++ show rn.term ++ " in r" ++ show rn.rgnId))
        Just term =>
          case term.instr of
            InstReturn =>
              case term.src of
                []   => modifySTRef evRef (\ev => mergeLambdaRet ev TUnit)
                [rv] => do
                  mrv <- lookupST nm rv
                  case mrv of
                    Just rvNd => modifySTRef evRef (\ev => mergeLambdaRet ev rvNd.ty)
                    Nothing   => writeSTRef evRef (LamRetConflict ("missing return operand v" ++ show rv))
                _ => writeSTRef evRef (LamRetConflict ("return v" ++ show term.nodeId ++ " has >1 operand"))
            InstTailCall _ nmS =>
              case smLookup nmS fnRets of
                Just rt => modifySTRef evRef (\ev => mergeLambdaRet ev rt)
                Nothing => writeSTRef evRef (LamRetConflict ("lambda tail-calls unknown callee @" ++ nmS))
            _ => pure ()))
  readSTRef evRef

recordFamConflictST : STTable s ClosFamily -> STTable s () -> Nat -> String -> ST s ()
recordFamConflictST famTbl closIdTbl cid msg = do
  insertST closIdTbl cid ()
  mfam <- lookupST famTbl cid
  let fam0 = fromMaybe (defaultFamily cid) mfam
  insertST famTbl cid ({ contract := recordFamilyConflict fam0.contract msg } fam0)

validateLambdaSiteST : StrMap Ty -> Nat -> STTable s UOpNode -> STTable s RegionNode ->
                       List RegionNode -> UOpNode -> Nat -> RegionId ->
                       ST s (Either String (List (Ty, OwnershipMode), List (Ty, OwnershipMode), Maybe Ty))
validateLambdaSiteST fnRets rLim nm rm rgns nd cid bodyRgn =
  ifST (nd.ty /= TClosure cid)
    (pure (Left ("lambda v" ++ show nd.nodeId ++ " result type " ++ show nd.ty ++ " /= TClosure " ++ show cid))) $ do
    Just br <- lookupST rm bodyRgn
      | Nothing => pure (Left ("lambda v" ++ show nd.nodeId ++ " missing body region r" ++ show bodyRgn))
    ifST (br.kind /= RgnLambda)
      (pure (Left ("lambda v" ++ show nd.nodeId ++ " body r" ++ show bodyRgn ++ " is not RgnLambda"))) $ do
      let nSrc = length nd.src
          nPar = length br.params
      ifST (nPar < nSrc)
        (pure (Left ("lambda v" ++ show nd.nodeId ++ " has " ++ show nSrc ++ " captures > " ++ show nPar ++ " body params"))) $ do
        eParams <- parseRegionParamsST nm bodyRgn 0 br.params
        eCapSrc <- lookupNodeTysST nm nd.src
        case (eParams, eCapSrc) of
          (Left err, _) => pure (Left err)
          (_, Left err) => pure (Left err)
          (Right allPs, Right srcCapTys) => do
            let nArgs = minus nPar nSrc
                argPs = takeNat nArgs allPs
                capPs = dropNat nArgs allPs
            ifST (srcCapTys /= map Builtin.fst capPs)
              (pure (Left ("lambda v" ++ show nd.nodeId ++ " capture types " ++ show srcCapTys
                        ++ " /= body capture params " ++ show (map Builtin.fst capPs)))) $ do
              retEv <- inferLambdaRetST fnRets (S rLim) nm rm rgns bodyRgn
              pure $ case retEv of
                LamRetConflict err => Left err
                LamRetAgreed rt    => Right (argPs, capPs, Just rt)
                LamRetDiverges     => Right (argPs, capPs, Nothing)

public export
collectPlan : UIRModule -> (DefuncPlan, List (Nat, List (List Ty)), Nat)
collectPlan mod = runST (\s => do
  let origCnt = length mod.fns
      fnRets  = buildFnRetMap mod.fns
  lamsVec      <- newSTVec {s} 16
  famTbl       <- newSTTable 16
  famCntTbl    <- newSTTable 16
  closIdTbl    <- newSTTable 16
  hasAppRef    <- newSTRef False
  extraErrsRef <- newSTRef (the (List (Nat, String)) [])
  fnIdxRef     <- newSTRef (the Nat 0)
  forEachST mod.sums (\(_, cs) => forEachST cs (markClosIdsListST closIdTbl))
  forEachST mod.fns (\fg => do
    fnIdx <- readSTRef fnIdxRef
    writeSTRef fnIdxRef (S fnIdx)
    markClosIdsTyST closIdTbl fg.retTy
    forEachST fg.params (\(t, _) => markClosIdsTyST closIdTbl t)
    forEachST fg.nodes (\nd => markClosIdsTyST closIdTbl nd.ty)
    whenST (fnHasLamOrApply fg) (do
      nm <- loadNodeTableST fg.nodes
      rm <- loadRgnTableST fg.regions
      let rLim = length fg.regions
      forEachST fg.nodes (\nd =>
        case nd.instr of
          InstLambda cid bodyRgn => do
            res <- validateLambdaSiteST fnRets rLim nm rm fg.regions nd cid bodyRgn
            case res of
              Left err => recordFamConflictST famTbl closIdTbl cid err
              Right (argPs, capPs, mRet) => do
                dep <- regionDepthST rLim rm bodyRgn
                mc  <- lookupST famCntTbl cid
                let curCtorId = fromMaybe 0 mc
                    site = MkLambdaSite fnIdx cid dep curCtorId 0 nd.nodeId bodyRgn
                             ("__idris_lam_" ++ show fnIdx ++ "_" ++ show nd.nodeId)
                             argPs capPs
                    capHasUniq = any (\(_, m) => m == Unique) capPs
                lamIdx <- pushSTVec lamsVec site
                insertST famCntTbl cid (S curCtorId)
                insertST closIdTbl cid ()
                mfam <- lookupST famTbl cid
                let fam0 = fromMaybe (defaultFamily cid) mfam
                    fam' = { contract         := observeLambdaContract fam0.contract argPs mRet
                           , hasUniqueCapture := fam0.hasUniqueCapture || capHasUniq
                           , lambdaIndices    := lamIdx :: fam0.lambdaIndices
                           } fam0
                insertST famTbl cid fam'
          InstApply => do
            writeSTRef hasAppRef True
            case nd.src of
              [] => modifySTRef extraErrsRef ((0, "apply v" ++ show nd.nodeId ++ " in @" ++ fg.fnName ++ " has no closure operand") ::)
              (closU :: argUs) => do
                mcn <- lookupST nm closU
                case mcn of
                  Nothing => modifySTRef extraErrsRef ((0, "apply v" ++ show nd.nodeId ++ " references missing closure v" ++ show closU) ::)
                  Just cn =>
                    case cn.ty of
                      TClosure cid => do
                        eArgTys <- lookupNodeTysST nm argUs
                        case eArgTys of
                          Left err => recordFamConflictST famTbl closIdTbl cid err
                          Right aTys => do
                            insertST closIdTbl cid ()
                            mfam <- lookupST famTbl cid
                            let fam0 = fromMaybe (defaultFamily cid) mfam
                                fam' = { contract := observeApplyContract fam0.contract aTys nd.ty } fam0
                            insertST famTbl cid fam'
                      other => modifySTRef extraErrsRef ((0, "apply v" ++ show nd.nodeId ++ " closure operand has non-closure type " ++ show other) ::)
          _ => pure ())))
  allLams     <- toListSTVec lamsVec
  sortedPairs <- toListST closIdTbl
  extraErrs   <- map reverse (readSTRef extraErrsRef)
  let sortedIds = map Builtin.fst sortedPairs
  hasApp <- readSTRef hasAppRef
  ifST (isNil allLams && not hasApp && isNil sortedIds && isNil extraErrs)
    (pure (MkDefuncPlan origCnt False [] [] [] [] [], [], 0))
    (do let nextSum0 = foldl (\acc, (sid, _) => if acc <= sid then S sid else acc) 0 mod.sums
        nextSidRef <- newSTRef nextSum0
        c2sTbl     <- newSTTable (length sortedIds)
        c2sVec     <- newSTVec (length sortedIds)
        famsVec    <- newSTVec (length sortedIds)
        forEachST sortedIds (\cid => do
          sid <- readSTRef nextSidRef
          writeSTRef nextSidRef (S sid)
          insertST c2sTbl cid sid
          _ <- pushSTVec c2sVec (cid, sid)
          mfam <- lookupST famTbl cid
          let fam0 = fromMaybe (defaultFamily cid) mfam
              fam1 = { sumId := sid, lambdaIndices := reverse fam0.lambdaIndices } fam0
          _ <- pushSTVec famsVec fam1
          pure ())
        closToSum <- toListSTVec c2sVec
        famsList  <- toListSTVec famsVec
        sumsVec   <- newSTVec (length famsList)
        forEachST famsList (\fam => do
          ctors <- mapListST (\idx => do
            ms <- readSTVec lamsVec idx
            case ms of
              Just st => rewriteClosureTyListST c2sTbl (map Builtin.fst st.capParams)
              Nothing => pure []) fam.lambdaIndices
          _ <- pushSTVec sumsVec (fam.sumId, ctors)
          pure ())
        newSums <- toListSTVec sumsVec
        let plan = MkDefuncPlan origCnt hasApp allLams famsList sortedIds closToSum extraErrs
        pure (plan, newSums, length newSums)))
