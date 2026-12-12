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
import UOp.Pass.InlineGraph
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
                      _ <- pushSTVec outNodes ({ instr := InstCall fam.dispatchFnIdx fam.dispatchName } nd)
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
                      case cnd.instr of
                        InstCall dispIdx dispName => do
                          mDisp <- lookupST allFnsTbl dispIdx
                          case mDisp of
                            Just disp =>
                              ifST (disp.retTy == fg.retTy && length cnd.src == length disp.params)
                                (do insertST upds term.nodeId ({ instr := InstTailCall dispIdx dispName, ty := TUnit, src := cnd.src } term)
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

-- A wrapper can disappear only when its entire use chain has a scalar
-- representation. A single stored or externally visible occurrence rules it out.
scalarWrapper : (Nat, List (List Ty)) -> Maybe (Nat, Ty)
scalarWrapper (sid, [[t]]) = case t of
  TBool    => Just (sid, t)
  TChar    => Just (sid, t)
  TInt _ _ => Just (sid, t)
  TF64     => Just (sid, t)
  _        => Nothing
scalarWrapper _ = Nothing

mutual
  checkWrapperTyST : STTable s Ty -> Bool -> Ty -> ST s ()
  checkWrapperTyST tbl direct (TSum sid) = unlessST direct (deleteST tbl sid)
  checkWrapperTyST tbl _ (TProd ts) = excludeStoredST tbl ts
  checkWrapperTyST tbl _ (TArray _ t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (TLArray _ t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (TIORef t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (TIOArray t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (TMemo t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (THolePtr t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (TVec _ t) = checkWrapperTyST tbl False t
  checkWrapperTyST _ _ _ = pure ()

  excludeStoredST : STTable s Ty -> List Ty -> ST s ()
  excludeStoredST _ [] = pure ()
  excludeStoredST tbl (t :: ts) = checkWrapperTyST tbl False t >> excludeStoredST tbl ts

-- Calls transport a wrapper in either direction. Only construction and the
-- matching projection introduce or inspect it. Other operations retain the box.
checkWrapperUsesST : STTable s Ty -> String -> FnGraph -> ST s ()
checkWrapperUsesST tbl entry fg = do
  let internal = fg.fnName /= entry && fg.fnName /= "idris_main"
  checkWrapperTyST tbl internal fg.retTy
  forEachST fg.params (\(t, m) => checkWrapperTyST tbl (internal && m == Owned) t)
  nodes <- loadNodeTableST fg.nodes
  forEachST fg.nodes (\nd => do
    let (produces, consumes) = case (nd.flags, nd.instr, nd.src) of
          (0, InstParam _ Owned, []) => (nd.home == fg.root, False)
          (0, InstCall _ _, _)       => (True, True)
          (0, InstTailCall _ _, _)   => (False, True)
          (0, InstReturn, [_])       => (False, True)
          (0, InstCon _ 0 0, [_])    => (True, False)
          (0, InstField _ 0 0, [_])  => (False, True)
          _                          => (False, False)
    checkWrapperTyST tbl produces nd.ty
    unlessST consumes (forEachST nd.src (\u => do
      Just src <- lookupST nodes u | Nothing => pure ()
      case src.ty of TSum sid => deleteST tbl sid; _ => pure ())))

scalarTyST : STTable s Ty -> Ty -> ST s Ty
scalarTyST tbl t@(TSum sid) = map (fromMaybe t) (lookupST tbl sid)
scalarTyST _ t = pure t

unboxFnST : STTable s Ty -> FnGraph -> ST s FnGraph
unboxFnST tbl fg = do
  ret <- scalarTyST tbl fg.retTy
  ps <- mapListST (\(t, m) => do t' <- scalarTyST tbl t; pure (t', m)) fg.params
  let typed = { retTy := ret, params := ps } fg
  uses <- anyListST (\nd => case nd.ty of TSum sid => containsST tbl sid; _ => pure False) fg.nodes
  ifST (not uses) (pure typed) (do
    let cap = maxNodeCap fg.nodes
    subst <- newSTTable cap
    removed <- newSTBitSet cap
    let alias : Nat -> UOpId -> UOpId -> ST s ()
        alias sid u x = do
          selected <- containsST tbl sid
          whenST selected (insertST subst u x >> setBitST removed u)
    forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
      (InstCon sid 0 0, [x])   => alias sid nd.nodeId x
      (InstField sid 0 0, [x]) => alias sid nd.nodeId x
      _ => pure ())
    empty <- isEmptyST removed
    nds <- mapListST (\nd => do
      ty <- scalarTyST tbl nd.ty
      ss <- ifST empty (pure nd.src) (mapListST (resolveSubstST cap subst) nd.src)
      pure ({ ty := ty, src := ss } nd)) fg.nodes
    let out = { nodes := nds } typed
    ifST empty (pure out) (do
      keepRegions <- newSTBitSet (maxRgnCap fg.regions)
      compactFnGraphST out removed keepRegions))

||| Replace private single-scalar wrappers across all callees and their callers.
||| Only the constructor and projection vanish. The scalar producer stays in
||| its original statement order, including when it can crash or diverge.
public export
unboxScalarWrappers : UIRModule -> UIRModule
unboxScalarWrappers mod = case mapMaybe scalarWrapper mod.sums of
  [] => mod
  candidates => runST (\s => do
    tbl <- newSTTable {s} (length candidates)
    forEachST candidates (\(sid, t) => insertST tbl sid t)
    forEachST mod.sums (\(_, cs) => forEachST cs (excludeStoredST tbl))
    forEachST mod.fns (checkWrapperUsesST tbl mod.entryName)
    active <- anyListST (\(sid, _) => containsST tbl sid) candidates
    ifST (not active) (pure mod) (do
      fns <- mapListST (unboxFnST tbl) mod.fns
      pure ({ fns := fns } mod)))
