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
import UOp.Pass.STTables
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

targetCapRegion : UOpNode -> Maybe RegionId
targetCapRegion nd =
  case nd.instr of
    InstLambda _ brId    => Just brId
    InstMemoDelay _ brId => Just brId
    _                    => Nothing

public export
pruneDeadCapturesFn : FnGraph -> FnGraph
pruneDeadCapturesFn fg =
  let edges = totalCaptureEdges fg
  in if edges == 0 then fg
     else runST (\s => do
       rgnTbl <- loadRgnTableST {s} fg.regions
       used <- newSTBitSet (definitionCapacity fg)
       nodes <- newSTRef fg.nodes
       changed <- newSTRef False
       -- Each changing iteration removes at least one capture edge.
       whileFuelST edges (do
         cur <- readSTRef nodes
         clearAllST used
         forEachST cur (\nd => forEachST nd.src (setBitST used))
         step <- newSTRef False
         next <- mapListST (\nd => do
           Just body <- pure (targetCapRegion nd) | Nothing => pure nd
           Just br <- lookupST rgnTbl body | Nothing => pure nd
           let nSrc = length nd.src
               nPar = length br.args
           ifST (nSrc == 0 || nPar < nSrc || (nd.op == OpMemoDelay && nPar /= nSrc)) (pure nd) $ do
             let (args, captures) = splitAtN (minus nPar nSrc) br.args
             live <- filterListST (\(_, a) => testBitST used a.argId) (zipPairs nd.src captures)
             ifST (length live == nSrc) (pure nd) $ do
               insertST rgnTbl body ({ args := args ++ map Builtin.snd live } br)
               writeSTRef step True
               pure (pruneCaptureNode (map Builtin.fst live) nd)) cur
         didChange <- readSTRef step
         whenST didChange (do writeSTRef changed True; writeSTRef nodes next)
         pure didChange)
       didAny <- readSTRef changed
       ifST (not didAny) (pure fg) (do
         finalNodes <- readSTRef nodes
         finalRgns <- mapListST (\r => map (fromMaybe r) (lookupST rgnTbl r.rgnId)) fg.regions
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

lookupNodeTysST : STTable s Definition -> List UOpId -> ST s (Either String (List Ty))
lookupNodeTysST _ [] = pure (Right [])
lookupNodeTysST nm (u :: us) = do
  mnd <- lookupST nm u
  case mnd of
    Nothing => pure (Left ("missing operand node v" ++ show u))
    Just nd => do
      rest <- lookupNodeTysST nm us
      pure (map (defTy nd ::) rest)

inferLambdaRetST : StrMap Ty -> Nat -> STTable s Definition -> STTable s RegionNode ->
                   List RegionNode -> RegionId -> ST s LambdaRetEvidence
inferLambdaRetST fnRets limit nm rm rgns bodyRgn = do
  evRef <- newSTRef LamRetDiverges
  forEachST rgns (\rn => do
    inBody <- inSameValueBodyST limit rm bodyRgn rn.rgnId
    whenST inBody (do
      mTerm <- lookupST nm rn.term
      case mTerm of
        Just (Result term) =>
          case term.instr of
            InstReturn =>
              case term.src of
                []   => modifySTRef evRef (\ev => mergeLambdaRet ev TUnit)
                [rv] => do
                  mrv <- lookupST nm rv
                  case mrv of
                    Just rvNd => modifySTRef evRef (\ev => mergeLambdaRet ev (defTy rvNd))
                    Nothing   => writeSTRef evRef (LamRetConflict ("missing return operand v" ++ show rv))
                _ => writeSTRef evRef (LamRetConflict ("return v" ++ show term.nodeId ++ " has >1 operand"))
            InstTailCall _ nmS =>
              case smLookup nmS fnRets of
                Just rt => modifySTRef evRef (\ev => mergeLambdaRet ev rt)
                Nothing => writeSTRef evRef (LamRetConflict ("lambda tail-calls unknown callee @" ++ nmS))
            _ => pure ()
        _ => writeSTRef evRef (LamRetConflict ("missing terminator v" ++ show rn.term ++ " in r" ++ show rn.rgnId))))
  readSTRef evRef

recordFamConflictST : STTable s ClosFamily -> STTable s () -> Nat -> String -> ST s ()
recordFamConflictST famTbl closIdTbl cid msg = do
  insertST closIdTbl cid ()
  mfam <- lookupST famTbl cid
  let fam0 = fromMaybe (defaultFamily cid) mfam
  insertST famTbl cid ({ contract := recordFamilyConflict fam0.contract msg } fam0)

validateLambdaSiteST : StrMap Ty -> Nat -> STTable s Definition -> STTable s RegionNode ->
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
          nPar = length br.args
      ifST (nPar < nSrc)
        (pure (Left ("lambda v" ++ show nd.nodeId ++ " has " ++ show nSrc ++ " captures > " ++ show nPar ++ " body params"))) $ do
        Right srcCapTys <- lookupNodeTysST nm nd.src | Left err => pure (Left err)
        let (argPs, capPs) = splitAtN (minus nPar nSrc) (map argSpec br.args)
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
    forEachST fg.regions (\r => forEachST r.args (markClosIdsTyST closIdTbl . argTy))
    forEachST fg.nodes (\nd => markClosIdsTyST closIdTbl nd.ty)
    whenST (fnHasLamOrApply fg) (do
      nm <- definitionTableST fg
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
                             capPs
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
                    case defTy cn of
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
