-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure, total closure defunctionalization lowering (`PhPreDefunc -> PhPostDefunc`)
||| backed by rank-2 `Linear.ST` flat O(1) tables, bitsets, and growable vectors.
|||
||| Coordinates dead-capture pruning, closure-family collection, deepest-first
||| lambda lifting (`DefuncLift`), dispatcher synthesis, `OpApply` -> `OpCall`
||| rewriting, global `TClosure` -> `TSum` rewriting, and tail-call promotion.
module UOp.Pass.Defunc

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.DefuncCollect
import UOp.Pass.DefuncLift
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- Steps 5–7: Apply rewrite, TClosure -> TSum rewrite, tail-call promotion

rewriteAppliesInFnST : STTable s ClosFamily -> FnGraph -> ST s (FnGraph, List UOpId, Nat)
rewriteAppliesInFnST famsTbl fg =
  ifST (not (any (\nd => nd.op == OpApply) fg.nodes)) (pure (fg, [], 0)) (do
    nm <- loadNodeTableST fg.nodes
    outNodes <- newSTVec (length fg.nodes)
    dispIds  <- newSTVec 8
    cntRef   <- newSTRef (the Nat 0)
    forEachST fg.nodes (\nd =>
      case (nd.op, nd.src) of
        (OpApply, closU :: _) => do
          mcn <- lookupST nm closU
          case mcn of
            Just cn =>
              case cn.ty of
                TClosure cid => do
                  mfam <- lookupST famsTbl cid
                  case mfam of
                    Just fam => do
                      _ <- pushSTVec outNodes ({ op := OpCall, arg := ArgCall fam.dispatchFnIdx fam.dispatchName } nd)
                      _ <- pushSTVec dispIds nd.nodeId
                      modifySTRef cntRef S
                    Nothing => do _ <- pushSTVec outNodes nd; pure ()
                _ => do _ <- pushSTVec outNodes nd; pure ()
            Nothing => do _ <- pushSTVec outNodes nd; pure ()
        _ => do _ <- pushSTVec outNodes nd; pure ())
    nds' <- toListSTVec outNodes; dIds <- toListSTVec dispIds; cnt <- readSTRef cntRef
    pure ({ nodes := nds' } fg, dIds, cnt))

rewriteFnTypesST : STTable s Nat -> FnGraph -> ST s FnGraph
rewriteFnTypesST c2s fg = do
  ret' <- rewriteClosureTyST c2s fg.retTy
  ps'  <- mapListST (\(t, m) => do t' <- rewriteClosureTyST c2s t; pure (t', m)) fg.params
  nds' <- mapListST (\nd => do t' <- rewriteClosureTyST c2s nd.ty; pure ({ ty := t' } nd)) fg.nodes
  pure ({ retTy := ret', params := ps', nodes := nds' } fg)

lastOpt : List a -> Maybe a
lastOpt []        = Nothing
lastOpt [x]       = Just x
lastOpt (_ :: xs) = lastOpt xs

initSafe : List a -> List a
initSafe []        = []
initSafe [_]       = []
initSafe (x :: xs) = x :: initSafe xs

promoteTailAppliesFnST : STTable s FnGraph -> List UOpId -> FnGraph -> ST s FnGraph
promoteTailAppliesFnST allFnsTbl dispIds fg =
  ifST (isNil dispIds) (pure fg) (do
    let nCap = maxNodeCap fg.nodes
        rLim = S (length fg.regions)
    dispBits <- newSTBitSet nCap
    forEachST dispIds (setBitST dispBits)
    nm <- loadNodeTableST fg.nodes
    rm <- loadRgnTableST fg.regions
    uses <- newSTArray nCap (the Nat 0)
    forEachST fg.nodes (\nd => forEachST nd.src (\u => modifySTArrayNat uses u S))
    upds    <- newSTTable nCap
    rmBits  <- newSTBitSet nCap
    rmRgn   <- newSTBitSet (maxRgnCap fg.regions)
    rgnsOut <- newSTVec (length fg.regions)
    promRef <- newSTRef False
    forEachST fg.regions (\rn => do
      retR <- isFnReturningRegionST rLim fg.root rm rn.rgnId
      ifST (not retR) (do _ <- pushSTVec rgnsOut rn; pure ()) (do
        mTerm <- lookupST nm rn.term
        case (lastOpt rn.stmts, mTerm) of
          (Just cid, Just term) => do
            isD  <- testBitST dispBits cid
            uCnt <- readSTArrayNat uses cid
            ifST (term.op == OpReturn && term.src == [cid] && isD && fromMaybe 0 uCnt == 1)
              (do mcnd <- lookupST nm cid
                  case mcnd of
                    Just cnd =>
                      case (cnd.op, cnd.arg) of
                        (OpCall, ArgCall dispIdx _) => do
                          mDisp <- lookupST allFnsTbl dispIdx
                          case mDisp of
                            Just disp =>
                              ifST (disp.retTy == fg.retTy && length cnd.src == length disp.params)
                                (do insertST upds term.nodeId ({ op := OpTailCall, ty := TUnit, src := cnd.src, arg := cnd.arg } term)
                                    setBitST rmBits cid
                                    writeSTRef promRef True
                                    _ <- pushSTVec rgnsOut ({ stmts := initSafe rn.stmts } rn); pure ())
                                (do _ <- pushSTVec rgnsOut rn; pure ())
                            Nothing => do _ <- pushSTVec rgnsOut rn; pure ()
                        _ => do _ <- pushSTVec rgnsOut rn; pure ()
                    Nothing => do _ <- pushSTVec rgnsOut rn; pure ())
              (do _ <- pushSTVec rgnsOut rn; pure ())
          _ => do _ <- pushSTVec rgnsOut rn; pure ()))
    prom <- readSTRef promRef
    ifST (not prom) (pure fg) (do
      nds' <- mapListST (\nd => do mu <- lookupST upds nd.nodeId; pure (fromMaybe nd mu)) fg.nodes
      rgs' <- toListSTVec rgnsOut
      compactFnGraphST ({ nodes := nds', regions := rgs' } fg) rmBits rmRgn))

-- Main entrypoints

||| Defunctionalize every closure (`OpLambda`, `OpApply`, `TClosure`) in `mod`,
||| returning the transformed `PhPostDefunc` module alongside exact pass metrics.
public export
defunctionalizeModuleWithStats : UIRModule -> (UIRModule, DefuncStats)
defunctionalizeModuleWithStats mod0 =
  let prunedFns = map pruneDeadCapturesFn mod0.fns
      mod1 = { fns := prunedFns } mod0
      (plan, newSums, sumsCreated) = collectPlan mod1
  in if isNil plan.allLambdas && not plan.hasAnyApply && isNil plan.families
       then (mod1, emptyDefuncStats)
       else runST (\s => do
         let sumsWithClos = mod1.sums ++ newSums
         origTbl <- newSTTable {s} plan.origFnCount
         idxRef  <- newSTRef (the Nat 0)
         forEachST mod1.fns (\fg => do
           i <- readSTRef idxRef; writeSTRef idxRef (S i)
           ost <- mkOrigST fg; insertST origTbl i ost)
         lamsTbl <- newSTTable (length plan.allLambdas)
         lIdxRef <- newSTRef (the Nat 0)
         forEachST plan.allLambdas (\ls => do
           i <- readSTRef lIdxRef; writeSTRef lIdxRef (S i); insertST lamsTbl i ls)
         famsTbl <- newSTTable (length plan.families)
         forEachST plan.families (\f => insertST famsTbl f.closId f)
         rMap <- newSTTable 32; nMap <- newSTTable 64
         stk <- newSTVec 32; subRVec <- newSTVec 32; subNVec <- newSTVec 64
         liftedVec <- newSTVec (length plan.allLambdas)
         nextFnRef <- newSTRef plan.origFnCount
         lamCntRef <- newSTRef (the Nat 0)
         forEachST (sortLiftOrder plan.allLambdas) (\siteIdx => do
           nIdx <- readSTRef nextFnRef
           mlfn <- liftOneLambdaST nIdx origTbl lamsTbl famsTbl rMap nMap stk subRVec subNVec siteIdx
           whenJustST mlfn (\lfn => do
             writeSTRef nextFnRef (S nIdx); modifySTRef lamCntRef S
             _ <- pushSTVec liftedVec lfn; pure ()))
         origOutVec <- newSTVec plan.origFnCount
         forRangeST 0 plan.origFnCount (\i => do
           mOst <- lookupST origTbl i
           whenJustST mOst (\ost => do fg' <- finalizeOrigST ost; _ <- pushSTVec origOutVec fg'; pure ()))
         compOrigs <- toListSTVec origOutVec
         liftedFns <- toListSTVec liftedVec
         let fnsAfterLift = compOrigs ++ liftedFns
         dispVec    <- newSTVec (length plan.sortedClosIds)
         dispIdxRef <- newSTRef (length fnsAfterLift)
         dispCntRef <- newSTRef (the Nat 0)
         forEachST plan.sortedClosIds (\cid => do
           mfam <- lookupST famsTbl cid
           whenJustST mfam (\fam => do
             di <- readSTRef dispIdxRef; writeSTRef dispIdxRef (S di)
             disp <- buildDispatcherST fam lamsTbl
             insertST famsTbl cid ({ dispatchFnIdx := di } fam)
             _ <- pushSTVec dispVec disp; modifySTRef dispCntRef S))
         dispFns <- toListSTVec dispVec
         let fnsWithDisp = fnsAfterLift ++ dispFns
         appliedVec <- newSTVec (length fnsWithDisp)
         dispIdsVec <- newSTVec (length fnsWithDisp)
         appCntRef  <- newSTRef (the Nat 0)
         forEachST fnsWithDisp (\fg => do
           (fg1, dIds, c1) <- rewriteAppliesInFnST famsTbl fg
           _ <- pushSTVec appliedVec fg1; _ <- pushSTVec dispIdsVec dIds
           modifySTRef appCntRef (+ c1))
         fnsApplied <- toListSTVec appliedVec
         dispLists  <- toListSTVec dispIdsVec
         c2sTbl <- newSTTable (length plan.closToSum)
         forEachST plan.closToSum (\(cid, sid) => insertST c2sTbl cid sid)
         fnsTyped  <- mapListST (rewriteFnTypesST c2sTbl) fnsApplied
         sumsTyped <- mapListST (\(sid, cs) => do
           cs' <- mapListST (rewriteClosureTyListST c2sTbl) cs; pure (sid, cs')) sumsWithClos
         allFnsTbl <- newSTTable (length fnsTyped)
         fIdxRef <- newSTRef (the Nat 0)
         forEachST fnsTyped (\fg => do
           i <- readSTRef fIdxRef; writeSTRef fIdxRef (S i); insertST allFnsTbl i fg)
         fnsPromoted <- mapListST (\(fg, ds) => promoteTailAppliesFnST allFnsTbl ds fg) (zipPairs fnsTyped dispLists)
         lamCnt <- readSTRef lamCntRef; appCnt <- readSTRef appCntRef; dispCnt <- readSTRef dispCntRef
         pure (MkUIRModule mod1.entryName sumsTyped fnsPromoted,
               MkDefuncStats lamCnt appCnt sumsCreated dispCnt))

||| Pure closure defunctionalization pass (`PhPreDefunc -> PhPostDefunc`).
public export
defunctionalizeModule : UIRModule -> UIRModule
defunctionalizeModule m = Builtin.fst (defunctionalizeModuleWithStats m)
