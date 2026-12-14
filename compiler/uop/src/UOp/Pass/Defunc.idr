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
import UOp.Pass.Ordered
import UOp.Pass.STTables
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

-- Apply sites inspect the original parameter types, then rewrite the
-- instruction and its result together. Unaffected bodies keep their storage.
rewriteBody : STTable s ResolvedFamily -> FnGraph -> ST s (Maybe (FnGraph, List UOpId))
rewriteBody families fg =
  ifST (allClosed Functions fg) (pure (Just (fg, []))) $ do
    let env = Dispatch families
    Just ret <- closeType env fg.retTy | _ => pure Nothing
    Just rs <- closeRegions env fg.regions | _ => pure Nothing
    let apps = any (\n => n.op == OpApply) fg.nodes
    defs <- ifST apps (definitionTableST fg) (newSTTable 0)
    ids <- newSTVec 4
    Just nodes <- mapStrictST (\nd => do
      Just ty <- closeType env nd.ty | _ => pure Nothing
      let body = withNodeTy ty nd
      case nd.instr of
        InstApply => do
          let u :: _ = nd.src | _ => pure Nothing
          Just d <- lookupST defs u | _ => pure Nothing
          let TClosure cid = defTy d | _ => pure Nothing
          Just fam <- lookupST families cid | _ => pure Nothing
          _ <- pushSTVec ids nd.nodeId
          pure (Just (rewriteApplyToCall fam.dispatchFnIdx fam.dispatchName body))
        _ => pure (Just body)) fg.nodes | _ => pure Nothing
    used <- toListSTVec ids
    pure (Just (MkFnGraph fg.fnName ret fg.root nodes rs, used))

lastOpt : List a -> Maybe a
lastOpt []        = Nothing
lastOpt [x]       = Just x
lastOpt (_ :: xs) = lastOpt xs

promoteTailAppliesFnST : STTable s FnGraph -> List UOpId -> FnGraph -> ST s (Either String FnGraph)
promoteTailAppliesFnST allFnsTbl dispIds fg =
  ifST (isNil dispIds) (pure (Right fg)) (do
    let nCap = definitionCapacity fg
        rLim = S (length fg.regions)
    dispBits <- newSTBitSet nCap
    forEachST dispIds (setBitST dispBits)
    nm <- loadNodeTblST fg.nodes
    rm <- loadRgnTblST fg.regions
    uses <- newSTArray nCap (the Nat 0)
    forEachST fg.nodes (\nd => forEachST nd.src (\u => modifySTArrayNat uses u S))
    upds    <- newSTTable nCap
    rmBits  <- newSTBitSet nCap
    rmRgn   <- newSTBitSet (regionCapacity fg)
    promRef <- newSTRef False
    forEachST fg.regions (\rn => do
      Just cid <- pure (lastOpt rn.stmts) | Nothing => pure ()
      True <- testBitST dispBits cid | False => pure ()
      Just 1 <- readSTArrayNat uses cid | _ => pure ()
      retR <- isFnReturningRegionST rLim fg.root rm rn.rgnId
      whenST retR (do
        Just term <- lookupST nm rn.term | Nothing => pure ()
        Just call <- lookupST nm cid | Nothing => pure ()
        InstCall idx name <- pure call.instr | _ => pure ()
        Just disp <- lookupST allFnsTbl idx | Nothing => pure ()
        whenST (term.op == OpReturn && term.src == [cid] &&
                disp.retTy == fg.retTy && length call.src == length disp.params) (do
          insertST upds term.nodeId (promoteReturnToTailCall idx name call.src term)
          setBitST rmBits cid
          writeSTRef promRef True)))
    prom <- readSTRef promRef
    ifST (not prom) (pure (Right fg)) (do
      nds' <- mapListST (\nd => do mu <- lookupST upds nd.nodeId; pure (fromMaybe nd mu)) fg.nodes
      compactFnGraphCheckedST (withGraphNodes nds' fg) rmBits rmRgn (\_ => pure False)))

-- Main entrypoints

||| Defunctionalize every closure (`OpLambda`, `OpApply`, `TClosure`) in `mod`,
||| rejecting any closure-family contract conflict or stale remapped handle with
||| structured diagnostics instead of guessing from the first observation.
public export
defunctionalizeModuleChecked : UIRModule -> Either (List (Nat, String)) (UIRModule, DefuncStats)
defunctionalizeModuleChecked mod0 =
  let prunedFns = map pruneDeadCapturesFn mod0.fns
      mod1 = { fns := prunedFns } mod0
      plan = collectPlan mod1
  in case validateDefuncPlan plan of
       Left errs => Left errs
       Right resolvedFams =>
         if isNil resolvedFams
           then Right (mod1, emptyDefuncStats)
           else runST (\s => do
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
             forEachST (sortLiftOrder plan.allLambdas) (\siteIdx => do
               nIdx <- readSTRef nextFnRef
               res <- liftOneLambdaST nIdx origTbl lamsTbl famsTbl rMap nMap stk subRVec subNVec siteIdx
               case res of
                 Left err => modifySTRef errsRef ((siteIdx, err) ::)
                 Right lfn => do
                   writeSTRef nextFnRef (S nIdx)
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
             -- Use each family's actual sites for both the environment
             -- layout and the dispatcher. A missing site is never nullary.
             Just groups <- mapStrictST (\fam => do
               Just sites <- mapStrictST (lookupST lamsTbl) fam.lambdaIndices | _ => pure Nothing
               body <- buildDispatcherST fam sites
               pure (Just ((fam.sumId, map (map fst . capParams) sites), body))) resolvedFams
               | _ => pure (Left [(0, "incomplete closure family")])
             let (newSums, dispFns) = unzip groups
             Just sumsTyped <- mapStrictST (closeSum (Dispatch famsTbl)) (mod1.sums ++ newSums)
               | _ => pure (Left [(0, "unbound family in constructor signature")])
             Just bodies <- mapStrictST (rewriteBody famsTbl) (fnsAfterLift ++ dispFns)
               | _ => pure (Left [(0, "unbound closure or application")])
             let fnsTyped = map fst bodies
             allFnsTbl <- newSTTable (length fnsTyped)
             fIdxRef <- newSTRef (the Nat 0)
             forEachST fnsTyped (\fg => do
               i <- readSTRef fIdxRef; writeSTRef fIdxRef (S i); insertST allFnsTbl i fg)
             promVec <- newSTVec (length fnsTyped)
             let typed = MkUIRModule mod1.entryName sumsTyped fnsTyped
             splits <- newSplits typed resolvedFams lamsTbl
             writeSTRef fIdxRef 0
             forEachST bodies (\(fg, ds) => do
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
                 let lamCnt = length liftedFns
                     appCnt = foldl (\totalSoFar, (_,ds) => totalSoFar + length ds) 0 bodies
                     made = length groups
                 (output, n) <- finishSplits splits ({ fns := fnsPromoted } typed)
                 pure (Right (output, MkDefuncStats lamCnt appCnt (made + n) (made + n))))
