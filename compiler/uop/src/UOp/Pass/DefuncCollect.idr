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
import UOp.Bits
import UOp.ExtSym
import UOp.Module
import UOp.Op
import public UOp.Pass.DefuncTypes
import public UOp.Pass.DefuncGraph
import UOp.Pass.Layout
import UOp.Typed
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
  case (nd.op, nd.arg) of
    (OpLambda, ArgLambda _ brId)       => Just (False, brId)
    (OpMemoDelay, ArgMemoDelay _ brId) => Just (True, brId)
    _                                  => Nothing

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
                                   instr   = if isMemo && isNil liveSrc then InstMemoDelay True brId else nd.instr
                                   nd'     = { src := liveSrc, instr := instr } nd
                               insertST rgnTbl brId ({ params := newP } br)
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
                           Just idx => case nd.instr of
                                         InstParam _ m => { instr := InstParam idx m } nd
                                         _ => nd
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
         pure ({ nodes := finalNodes, regions := finalRgns } fg)))

-- Step 2: Lambda/Apply/TClosure collection & deterministic closure sum allocation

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
  markClosIdsTyST _   _              = pure ()

  markClosIdsListST : STTable s () -> List Ty -> ST s ()
  markClosIdsListST _   []        = pure ()
  markClosIdsListST tbl (t :: ts) = do markClosIdsTyST tbl t; markClosIdsListST tbl ts

nodeTyOrUnitST : STTable s UOpNode -> UOpId -> ST s Ty
nodeTyOrUnitST nm u = do
  mnd <- lookupST nm u
  pure (case mnd of Just nd => nd.ty; Nothing => TUnit)

inferLambdaRetTyST : StrMap Ty -> Nat -> STTable s UOpNode -> STTable s RegionNode ->
                     List RegionNode -> RegionId -> ST s (Maybe Ty)
inferLambdaRetTyST fnRets limit nm rm rgns bodyRgn = do
  foundRef <- newSTRef (the (Maybe Ty) Nothing)
  fbRef    <- newSTRef (the (Maybe Ty) Nothing)
  forEachST rgns (\rn => do
    done <- readSTRef foundRef
    whenST (isNothing done) (do
      inBody <- inSameValueBodyST limit rm bodyRgn rn.rgnId
      whenST inBody (do
        mTerm <- lookupST nm rn.term
        whenJustST mTerm (\term =>
          case term.op of
            OpReturn =>
              case term.src of
                [rv] => do
                  mrv <- lookupST nm rv
                  writeSTRef foundRef (Just (case mrv of Just rvNd => rvNd.ty; Nothing => TUnit))
                _ => writeSTRef foundRef (Just TUnit)
            OpTailCall => do
              fb <- readSTRef fbRef
              whenST (isNothing fb) (
                case term.arg of
                  ArgCall _ nmS => writeSTRef fbRef (smLookup nmS fnRets)
                  _ => pure ())
            _ => pure ()))))
  found <- readSTRef foundRef
  ifST (isJust found) (pure found) (readSTRef fbRef)

public export
collectPlan : UIRModule -> (DefuncPlan, List (Nat, List (List Ty)), Nat)
collectPlan mod = runST (\s => do
  let origCnt = length mod.fns
      fnRets  = buildFnRetMap mod.fns
  lamsVec   <- newSTVec {s} 16
  famTbl    <- newSTTable 16
  famCntTbl <- newSTTable 16
  closIdTbl <- newSTTable 16
  hasAppRef <- newSTRef False
  fnIdxRef  <- newSTRef (the Nat 0)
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
        case (nd.op, nd.arg) of
          (OpLambda, ArgLambda cid bodyRgn) => do
            mbr <- lookupST rm bodyRgn
            whenJustST mbr (\br => do
              dep    <- regionDepthST rLim rm bodyRgn
              let nSrc  = length nd.src
                  nPar  = length br.params
                  nArgs = if nPar >= nSrc then minus nPar nSrc else 0
              argTys <- mapListST (nodeTyOrUnitST nm) (takeNat nArgs br.params)
              capTys <- mapListST (nodeTyOrUnitST nm) nd.src
              retInf <- inferLambdaRetTyST fnRets (S rLim) nm rm fg.regions bodyRgn
              mc     <- lookupST famCntTbl cid
              let curCtorId = fromMaybe 0 mc
              let site = MkLambdaSite fnIdx cid dep curCtorId 0 nd.nodeId bodyRgn
                           ("__idris_lam_" ++ show fnIdx ++ "_" ++ show nd.nodeId)
                           argTys capTys retInf
              lamIdx <- pushSTVec lamsVec site
              insertST famCntTbl cid (S curCtorId)
              insertST closIdTbl cid ()
              mfam <- lookupST famTbl cid
              let fam0 = fromMaybe (defaultFamily cid) mfam
                  fam' = { argTys        := case fam0.argTys of Just ts => Just ts; Nothing => Just argTys
                         , retTy         := case fam0.retTy of Just rt => Just rt; Nothing => retInf
                         , lambdaIndices := lamIdx :: fam0.lambdaIndices
                         } fam0
              insertST famTbl cid fam')
          (OpApply, _) => do
            writeSTRef hasAppRef True
            case nd.src of
              [] => pure ()
              (closU :: argUs) => do
                mcn <- lookupST nm closU
                whenJustST mcn (\cn =>
                  case cn.ty of
                    TClosure cid => do
                      aTys <- mapListST (nodeTyOrUnitST nm) argUs
                      insertST closIdTbl cid ()
                      mfam <- lookupST famTbl cid
                      let fam0 = fromMaybe (defaultFamily cid) mfam
                          fam' = { argTys := case fam0.argTys of Just ts => Just ts; Nothing => Just aTys
                                 , retTy  := case fam0.retTy of Just rt => Just rt; Nothing => Just nd.ty
                                 } fam0
                      insertST famTbl cid fam'
                    _ => pure ())
          _ => pure ())))
  allLams     <- toListSTVec lamsVec
  sortedPairs <- toListST closIdTbl
  let sortedIds = map Builtin.fst sortedPairs
  hasApp <- readSTRef hasAppRef
  ifST (isNil allLams && not hasApp && isNil sortedIds)
    (pure (MkDefuncPlan origCnt False [] [] [] [], [], 0))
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
              Just st => rewriteClosureTyListST c2sTbl st.capTys
              Nothing => pure []) fam.lambdaIndices
          _ <- pushSTVec sumsVec (fam.sumId, ctors)
          pure ())
        newSums <- toListSTVec sumsVec
        let plan = MkDefuncPlan origCnt hasApp allLams famsList sortedIds closToSum
        pure (plan, newSums, length newSums)))
