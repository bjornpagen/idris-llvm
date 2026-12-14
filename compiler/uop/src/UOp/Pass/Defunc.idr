-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure, total closure defunctionalization lowering (`PhPreDefunc -> PhPostDefunc`)
||| backed by rank-2 `Linear.ST` flat O(1) tables, bitsets, and growable vectors.
|||
||| Coordinates dead-capture pruning, closure-family collection, deepest-first
||| lambda lifting (`DefuncLift`), dispatcher synthesis and type closing.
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

-- Applications are direct calls before lifting. The same downstream
-- pass decides tail position for these and all other direct calls.
rewriteBody : STTable s ResolvedFamily -> FnGraph -> ST s (Maybe FnGraph)
rewriteBody families fg =
  ifST (allClosed Functions fg) (pure (Just fg)) $ do
    let env = Dispatch families
    Just ret <- closeType env fg.retTy | _ => pure Nothing
    Just rs <- closeRegions env fg.regions | _ => pure Nothing
    Just nodes <- mapStrictST (\nd => do
      Just ty <- closeType env nd.ty | _ => pure Nothing
      pure (Just (withNodeTyAndSrc ty nd (sameSrc nd.src)))) fg.nodes | _ => pure Nothing
    pure (Just (MkFnGraph fg.fnName ret fg.root nodes rs))

-- Main entrypoints

||| Defunctionalize every closure (`OpLambda`, `OpApply`, `TClosure`) in `mod`,
||| rejecting any closure-family contract conflict or stale remapped handle with
||| structured diagnostics instead of guessing from the first observation.
public export
defunctionalizeModuleChecked : UIRModule -> Either (List (Nat, String)) (UIRModule, DefuncStats)
defunctionalizeModuleChecked mod0 =
  let plan = collectPlan mod0
      mod1 = { fns := plan.originals } mod0
      origFnCount = length plan.originals
  in case validateDefuncPlan plan of
       Left errs => Left errs
       Right resolvedFams =>
         if isNil resolvedFams
           then Right (mod1, emptyDefuncStats)
           else runST (\s => do
             errsRef <- newSTRef {s} (the (List (Nat, String)) [])
             -- Only source graphs that supply a lifted lambda need mutable indices.
             origins <- newSTBitSet origFnCount
             let sites = concatMap (.sites) resolvedFams
             forEachST sites (\ls => setBitST origins ls.fnIdx)
             idxRef <- newSTRef (the Nat 0)
             origTbl <- newSTTable origFnCount
             forEachST mod1.fns (\fg => do
               i <- readSTRef idxRef; writeSTRef idxRef (S i)
               needed <- testBitST origins i
               whenST needed (do ost <- mkOrigST fg; insertST origTbl i ost))
             famsTbl <- newSTTable (length resolvedFams)
             forEachST resolvedFams (\f => insertST famsTbl f.closId f)
             rMap <- newSTTable 32; nMap <- newSTTable 64
             stk <- newSTVec 32; subRVec <- newSTVec 32; subNVec <- newSTVec 64
             liftedVec <- newSTVec (length sites)
             forEachST (sortBy compareSites sites) (\site => do
               res <- liftOneLambdaST origTbl famsTbl rMap nMap stk subRVec subNVec site
               case res of
                 Left err => modifySTRef errsRef ((site.closId, err) ::)
                 Right lfn => do _ <- pushSTVec liftedVec lfn; pure ())
             origOutVec <- newSTVec origFnCount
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
             groups <- mapListST (\fam => do
               body <- buildDispatcherST fam
               pure ((fam.sumId, map (map fst . capParams) fam.sites), body)) resolvedFams
             let (newSums, dispFns) = unzip groups
             Just sumsTyped <- mapStrictST (closeSum (Dispatch famsTbl)) (mod1.sums ++ newSums)
               | _ => pure (Left [(0, "unbound family in constructor signature")])
             Just fnsTyped <- mapStrictST (rewriteBody famsTbl) (fnsAfterLift ++ dispFns)
               | _ => pure (Left [(0, "unbound closure or application")])
             let typed = MkUIRModule mod1.entryName sumsTyped fnsTyped
             splits <- newSplits typed resolvedFams
             specialized <- case splits of
               Nothing => pure typed.fns
               Just _ => mapListST (splitCalls splits typed) typed.fns
             errs <- map reverse (readSTRef errsRef)
             case errs of
               (_ :: _) => pure (Left errs)
               [] => do
                 let lamCnt = length liftedFns
                     made = length groups
                 (output, n) <- finishSplits splits ({ fns := specialized } typed)
                 pure (Right (output, MkDefuncStats lamCnt plan.applications (made + n) (made + n))))
