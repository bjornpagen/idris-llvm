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
import UOp.Contract
import UOp.ExtSym
import UOp.Op
import public UOp.Pass.DefuncCollect
import UOp.Pass.DefuncLift
import UOp.Pass.InlineGraph
import UOp.Pass.Ordered
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- Steps 5–7: Apply rewrite, TClosure -> TSum rewrite, tail-call promotion

rewriteAppliesInFnST : STTable s ResolvedFamily -> FnGraph -> ST s (FnGraph, List UOpId, Nat)
rewriteAppliesInFnST famsTbl fg =
  ifST (not (any (\nd => nd.op == OpApply) fg.nodes)) (pure (fg, [], 0)) (do
    nm <- loadNodeTableST fg.nodes
    outNodes <- newSTVec (length fg.nodes)
    dispIds  <- newSTVec 8
    cntRef   <- newSTRef (the Nat 0)
    forEachST fg.nodes (\nd =>
      case (nd.instr, nd.src) of
        (InstApply, closU :: _) => do
          mcn <- lookupST nm closU
          case mcn of
            Just cn =>
              case cn.ty of
                TClosure cid => do
                  mfam <- lookupST famsTbl cid
                  case mfam of
                    Just fam => do
                      _ <- pushSTVec outNodes (rewriteApplyToCall fam.dispatchFnIdx fam.dispatchName nd)
                      _ <- pushSTVec dispIds nd.nodeId
                      modifySTRef cntRef S
                    Nothing => do _ <- pushSTVec outNodes nd; pure ()
                _ => do _ <- pushSTVec outNodes nd; pure ()
            Nothing => do _ <- pushSTVec outNodes nd; pure ()
        _ => do _ <- pushSTVec outNodes nd; pure ())
    nds' <- toListSTVec outNodes; dIds <- toListSTVec dispIds; cnt <- readSTRef cntRef
    pure (withGraphNodes nds' fg, dIds, cnt))

rewriteFnTypesST : STTable s Nat -> FnGraph -> ST s FnGraph
rewriteFnTypesST c2s fg = do
  ret' <- rewriteClosureTyST c2s fg.retTy
  ps'  <- mapListST (\(t, m) => do t' <- rewriteClosureTyST c2s t; pure (t', m)) fg.params
  nds' <- mapListST (\nd => do t' <- rewriteClosureTyST c2s nd.ty; pure (withNodeTy t' nd)) fg.nodes
  pure (withGraphNodesAndSig ps' ret' nds' fg)

lastOpt : List a -> Maybe a
lastOpt []        = Nothing
lastOpt [x]       = Just x
lastOpt (_ :: xs) = lastOpt xs

initSafe : List a -> List a
initSafe []        = []
initSafe [_]       = []
initSafe (x :: xs) = x :: initSafe xs

promoteTailAppliesFnST : STTable s FnGraph -> List UOpId -> FnGraph -> ST s (Either String FnGraph)
promoteTailAppliesFnST allFnsTbl dispIds fg =
  ifST (isNil dispIds) (pure (Right fg)) (do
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
                      case cnd.instr of
                        InstCall dispIdx dispName => do
                          mDisp <- lookupST allFnsTbl dispIdx
                          case mDisp of
                            Just disp =>
                              ifST (disp.retTy == fg.retTy && length cnd.src == length disp.params)
                                (do insertST upds term.nodeId (promoteReturnToTailCall dispIdx dispName cnd.src term)
                                    setBitST rmBits cid
                                    writeSTRef promRef True
                                    _ <- pushSTVec rgnsOut (withRegionStmts (initSafe rn.stmts) rn); pure ())
                                (do _ <- pushSTVec rgnsOut rn; pure ())
                            Nothing => do _ <- pushSTVec rgnsOut rn; pure ()
                        _ => do _ <- pushSTVec rgnsOut rn; pure ()
                    Nothing => do _ <- pushSTVec rgnsOut rn; pure ())
              (do _ <- pushSTVec rgnsOut rn; pure ())
          _ => do _ <- pushSTVec rgnsOut rn; pure ()))
    prom <- readSTRef promRef
    ifST (not prom) (pure (Right fg)) (do
      nds' <- mapListST (\nd => do mu <- lookupST upds nd.nodeId; pure (fromMaybe nd mu)) fg.nodes
      rgs' <- toListSTVec rgnsOut
      compactFnGraphCheckedST (withGraphBody nds' rgs' fg) rmBits rmRgn))

-- Main entrypoints

||| Defunctionalize every closure (`OpLambda`, `OpApply`, `TClosure`) in `mod`,
||| rejecting any closure-family contract conflict or stale remapped handle with
||| structured diagnostics instead of guessing from the first observation.
public export
defunctionalizeModuleChecked : UIRModule -> Either (List (Nat, String)) (UIRModule, DefuncStats)
defunctionalizeModuleChecked mod0 =
  let prunedFns = map pruneDeadCapturesFn mod0.fns
      mod1 = { fns := prunedFns } mod0
      (plan, newSums, sumsCreated) = collectPlan mod1
  in case validateDefuncPlan plan of
       Left errs => Left errs
       Right resolvedFams =>
         if isNil plan.allLambdas && not plan.hasAnyApply && isNil resolvedFams
           then Right (mod1, emptyDefuncStats)
           else runST (\s => do
             let sumsWithClos = mod1.sums ++ newSums
             errsRef <- newSTRef {s} (the (List (Nat, String)) [])
             -- Only source graphs that supply a lifted lambda need mutable indices.
             origins <- newSTBitSet plan.origFnCount
             lamsTbl <- newSTTable (length plan.allLambdas)
             idxRef <- newSTRef (the Nat 0)
             forEachST plan.allLambdas (\ls => do
               i <- readSTRef idxRef; writeSTRef idxRef (S i)
               setBitST origins ls.fnIdx
               insertST lamsTbl i ls)
             origTbl <- newSTTable plan.origFnCount
             writeSTRef idxRef 0
             forEachST mod1.fns (\fg => do
               i <- readSTRef idxRef; writeSTRef idxRef (S i)
               needed <- testBitST origins i
               whenST needed (do ost <- mkOrigST fg; insertST origTbl i ost))
             famsTbl <- newSTTable (length resolvedFams)
             forEachST resolvedFams (\f => insertST famsTbl f.closId f)
             rMap <- newSTTable 32; nMap <- newSTTable 64
             stk <- newSTVec 32; subRVec <- newSTVec 32; subNVec <- newSTVec 64
             liftedVec <- newSTVec (length plan.allLambdas)
             nextFnRef <- newSTRef plan.origFnCount
             lamCntRef <- newSTRef (the Nat 0)
             forEachST (sortLiftOrder plan.allLambdas) (\siteIdx => do
               nIdx <- readSTRef nextFnRef
               res <- liftOneLambdaST nIdx origTbl lamsTbl famsTbl rMap nMap stk subRVec subNVec siteIdx
               case res of
                 Left err => modifySTRef errsRef ((siteIdx, err) ::)
                 Right lfn => do
                   writeSTRef nextFnRef (S nIdx); modifySTRef lamCntRef S
                   _ <- pushSTVec liftedVec lfn; pure ())
             origOutVec <- newSTVec plan.origFnCount
             writeSTRef idxRef 0
             forEachST mod1.fns (\fg => do
               i <- readSTRef idxRef; writeSTRef idxRef (S i)
               mOst <- lookupST origTbl i
               res <- case mOst of
                        Nothing  => pure (Right fg)
                        Just ost => finalizeOrigST ost
               case res of
                 Left err  => modifySTRef errsRef ((i, err) ::)
                 Right fg' => do _ <- pushSTVec origOutVec fg'; pure ())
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
             promVec <- newSTVec (length fnsTyped)
             let typed = MkUIRModule mod1.entryName sumsTyped fnsTyped
             splits <- newSplits typed resolvedFams lamsTbl
             writeSTRef fIdxRef 0
             forEachST (zipPairs fnsTyped dispLists) (\(fg, ds) => do
               i <- readSTRef fIdxRef; writeSTRef fIdxRef (S i)
               res <- promoteTailAppliesFnST allFnsTbl ds fg
               case res of
                 Left err  => modifySTRef errsRef ((i, err) ::)
                 Right fg' => do body <- splitCalls splits typed allFnsTbl fg'
                                 _ <- pushSTVec promVec body; pure ())
             errs <- map reverse (readSTRef errsRef)
             case errs of
               (_ :: _) => pure (Left errs)
               [] => do
                 fnsPromoted <- toListSTVec promVec
                 lamCnt <- readSTRef lamCntRef; appCnt <- readSTRef appCntRef; dispCnt <- readSTRef dispCntRef
                 (output, n) <- finishSplits splits ({ fns := fnsPromoted } typed)
                 pure (Right (output, MkDefuncStats lamCnt appCnt (sumsCreated + n) (dispCnt + n))))
