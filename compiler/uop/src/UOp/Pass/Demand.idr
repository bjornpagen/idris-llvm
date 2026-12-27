-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Whole-program call observations and acyclic single-constructor newtype unboxing.
module UOp.Pass.Demand

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.DefuncGraph
import UOp.Pass.Layout
import UOp.Pass.Rewrite
import UOp.Pass.StaticPromote
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.Props
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record CallScope (0 s : Type) where
  constructor Indexed
  nodes : STMap UOpId s UOpNode
  uses : STIdTable UOpId s Nat

export indexScope : FnGraph -> ST s (CallScope s)
indexScope f = pure (Indexed !(loadNodeTblST f.nodes) !(countNodeUsesTableST (definitionCapacity f) f.nodes))

export visitCalls : CallScope s -> FnGraph -> (UOpNode -> List UOpId -> ST s ()) -> ST s ()
visitCalls scope f act = forEachST f.regions (\r => scan (r.term :: reverse r.stmts))
  where
    scan : List UOpId -> ST s ()
    scan [] = pure ()
    scan (u :: rest) = whenJustST !(lookupST scope.nodes u) (\n => whenST (isCallNode n) (act n rest)) >> scan rest

export singleProducer : CallScope s -> UOpNode -> UOpId -> ST s (Maybe (UOpNode, FnId))
singleProducer scope site u = do
  Just first <- lookupST scope.nodes u | Nothing => pure Nothing
  InstCall fn <- pure first.instr | _ => pure Nothing
  Just 1 <- readIdTable scope.uses u | _ => pure Nothing
  pure (if first.home == site.home then Just (first, fn) else Nothing)

public export
record CallEdits (0 s : Type) where
  constructor Revisions
  changes : STMap UOpId s UOpNode
  removed : STSet UOpId s
  changed : STRef s Bool

export callEdits : FnGraph -> ST s (CallEdits s)
callEdits f = let cap = definitionCapacity f in pure (Revisions !(newSTTable cap) !(newSTBitSet cap) !(newSTRef False))

export replaceCall : CallEdits s -> UOpNode -> ST s ()
replaceCall edits n = insertST edits.changes n.nodeId n >> writeSTRef edits.changed True

export editedCalls : CallEdits s -> FnGraph -> ST s (Maybe FnGraph)
editedCalls edits f = do
  True <- readSTRef edits.changed | False => pure Nothing
  let keep = \u => map not (testBitST edits.removed u)
  ns <- foldListST (\acc, n => ifST !(keep n.nodeId) (pure (!(lookupNatMapOr edits.changes n.nodeId n) :: acc)) (pure acc)) [] f.nodes
  rs <- mapListST (\r => map (retainBindings r) (filterListST keep r.stmts)) f.regions
  pure (Just ({ nodes := reverse ns, regions := rs } f))

record Uses where
  constructor Seen
  outside : Nat
  fixed, observesReturn : Bool

callUses : UIRModule -> FnFacts Uses
export data Demands : Type where
  Observed : (m : UIRModule) -> (rows : FnFacts Uses) -> (0 exact : rows = callUses m) -> Demands
export demandProgram : Demands -> UIRModule
demandProgram (Observed m _ _) = m
usesOf : Demands -> FnId -> Uses
usesOf (Observed _ uses _) = factAt uses
export externalCalls : Demands -> FnId -> Nat; externalCalls d fn = (usesOf d fn).outside
export privateBoundary : Demands -> FnId -> Bool; privateBoundary d fn = not (usesOf d fn).fixed
export canInferBorrow : Demands -> FnId -> Bool; canInferBorrow = privateBoundary
export canStripParams : Demands -> FnId -> Bool; canStripParams d fn = privateBoundary d fn && externalCalls d fn /= 0
export uniqueSumArg : BlockArg -> Bool; uniqueSumArg = isJust . uniqueSumId
export hasUniqueSumParam : FnGraph -> Bool; hasUniqueSumParam g = let root = promisedSum g in any (any (isJust . root) . (.args)) g.regions
export soleConsumer : Demands -> FnId -> Bool; soleConsumer d fn = let u = usesOf d fn in u.outside == 1 && not (u.fixed || u.observesReturn)

callUses m = runST (\s => do
  uses <- newSTIdTable {s} m.nextFn (Seen 0 False False)
  forEachST (forget m.roots) (\fn => modifyIdTable uses fn { fixed := True, observesReturn := True })
  forEachST m.fns (\f => forEachST f.nodes (\n => case n.instr of
    InstCall fn => modifyIdTable uses fn (if fn == f.fnId then { observesReturn := True } else { outside $= S })
    InstTailCall fn => unlessST (fn == f.fnId) (modifyIdTable uses fn { outside $= S, observesReturn := True })
    _ => pure ()))
  rows <- mapListST (\f => map (f.fnId,) (readIdTable uses f.fnId)) m.fns
  pure (factsFrom (Seen 0 True True) m.nextFn (mapMaybe (\(fn, row) => map (fn,) row) rows)))

export observeCalls : UIRModule -> Demands
observeCalls m = Observed m (callUses m) Refl

export data DemandPlan : (0 imports : RustRegistry) -> Type where
  Measured : (p : Program PhPostDefunc imports) -> (d : Demands) ->
             (0 exact : demandProgram d = programModule p) -> DemandPlan imports
export plannedProgram : DemandPlan imports -> Program PhPostDefunc imports; plannedProgram (Measured p _ _) = p
export plannedDemands : DemandPlan imports -> Demands; plannedDemands (Measured _ d _) = d
export 0 plannedGraph : (r : DemandPlan imports) -> demandProgram (plannedDemands r) = programModule (plannedProgram r)
plannedGraph (Measured _ _ exact) = exact

export data PromotedCalls : (0 imports : RustRegistry) -> Type where
  FromPromotion : (d : Demands) -> (0 ok : LinkedProof PhPostArrays imports (demandProgram d)) -> PromotedCalls imports
export afterPromotion : Promotion imports input -> PromotedCalls imports
afterPromotion p = FromPromotion (observeCalls p.promoted) (promotionOk p)
export originalCalls : PromotedCalls imports -> Demands; originalCalls (FromPromotion d _) = d
export 0 promotedGraph : (p : Promotion imports input) -> demandProgram (originalCalls (afterPromotion p)) = p.promoted
promotedGraph _ = Refl

export immutableValuesST : UIRModule -> ST s (Ty -> Bool)
immutableValuesST m = do
  let reuseDeps = \sm => inspectSum (FirstOrder SharedCall) (\sid, ids => Just (sid :: ids)) sm []
  good <- filterListST !(closedSumsST reuseDeps (moduleTypeEnv m) []) (map fst m.sums)
  let keys = ranks id good
  pure (\t => isJust (inspectTy (FirstOrder SharedCall) (\sid, _ => () <$ lookupKey sid keys) t ()))

export safeBuiltin : BuiltinSym -> Bool
safeBuiltin b = canEliminate (builtinExtSym b).effects && elem b
  [ SymBigAdd, SymBigSub, SymBigMul, SymBigNeg, SymBigAnd, SymBigOr, SymBigXor, SymBigCmp
  , SymBigPred, SymNatFromBig, SymBigFromIntS, SymBigFromIntU, SymBigToInt, SymBigToDouble
  , SymBigFromStr, SymSmallWord, SymStrLength, SymStrBytesLength, SymStrScalarBytes, SymStrCmp
  , SymStrConcat, SymStrReverse, SymStrToInt, SymStrToDouble ]

record WrapperInfo where { constructor MkWrapperInfo; keepIdx : Nat; targetTy : Ty }
Wrappers : Type
Wrappers = SM.SortedMap Nat WrapperInfo

zeroConstOf : SM.SortedMap Nat () -> Ty -> Maybe ConstVal
zeroConstOf _ TUnit = Just CUnit
zeroConstOf zSums (TSum zsid) = if isJust (SM.lookup zsid zSums) then Just (CAtom zsid 0) else Nothing
zeroConstOf _ _ = Nothing

newtypeCandidate : SM.SortedMap Nat () -> (Nat, List (List Ty)) -> Maybe (Nat, WrapperInfo)
newtypeCandidate zSums (sid, [fs]) = findSole 0 fs
  where
    findSole : Nat -> List Ty -> Maybe (Nat, WrapperInfo)
    findSole _ [] = Nothing
    findSole i (t :: rest) = if isJust (zeroConstOf zSums t) then findSole (S i) rest else
      toMaybe (slotElementOk RetainSlot t && all (isJust . zeroConstOf zSums) rest) (sid, MkWrapperInfo i t)
newtypeCandidate _ _ = Nothing

mutual
  rewriteTy : Wrappers -> Ty -> Ty
  rewriteTy tbl t@(TSum sid) = maybe t (.targetTy) (SM.lookup sid tbl)
  rewriteTy tbl (TProd ts) = TProd (rewriteTyList tbl ts)
  rewriteTy tbl (TArray r t) = TArray r (rewriteTy tbl t)
  rewriteTy tbl (TLArray r t) = TLArray r (rewriteTy tbl t)
  rewriteTy tbl (TIORef t) = TIORef (rewriteTy tbl t)
  rewriteTy tbl (TIOArray t) = TIOArray (rewriteTy tbl t)
  rewriteTy tbl (TMemo t) = TMemo (rewriteTy tbl t)
  rewriteTy tbl (THolePtr t) = THolePtr (rewriteTy tbl t)
  rewriteTy tbl (TVec n t) = TVec n (rewriteTy tbl t)
  rewriteTy _ t = t
  rewriteTyList : Wrappers -> List Ty -> List Ty
  rewriteTyList _ [] = []
  rewriteTyList tbl (t :: ts) = rewriteTy tbl t :: rewriteTyList tbl ts

wrapperSafe : Instruction -> Bool
wrapperSafe (InstCon _ _ FreshCell) = True
wrapperSafe (InstAlloc AllocIORef) = True
wrapperSafe (InstAlloc AllocBuffer) = True
wrapperSafe (InstAlloc AllocBuilder) = True
wrapperSafe ins = elem (instructionOp ins)
  [ OpField, OpTag, OpWhere, OpCall, OpTailCall, OpReturn, OpJump
  , OpArrayBuild, OpArrayIndex, OpArrayView, OpArrayUpdate, OpLoad, OpStore, OpExchange, OpMemoDelay, OpMemoForce ]

unboxFnST : SM.SortedMap Nat () -> Wrappers -> FnGraph -> ST s (Either VerifyError FnGraph)
unboxFnST zSums tbl fg = do
  let selected = \sid => isJust (SM.lookup sid tbl)
      touches = \t => isNothing (inspectTy (Undeclared (const True)) (\sid, _ => toMaybe (not (selected sid)) ()) t ())
  if not (touches fg.retTy || any (any (touches . argTy) . (.args)) fg.regions || any (touches . (.ty)) fg.nodes) then pure (Right fg) else do
    let cap = definitionCapacity fg
        typed = { retTy := rewriteTy tbl fg.retTy, regions := map (\r => { args $= map (\a => { argTy $= rewriteTy tbl } a) } r) fg.regions } fg
    defs <- definitionTableST fg; subst <- newSTTable cap; removed <- newSTBitSet cap; unsched <- newSTBitSet cap; constRepl <- newSTTable cap
    let alias = \u, x => insertST subst u x >> setBitST removed u
    forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
      (InstCon sid 0 FreshCell, srcs) => whenJustST (SM.lookup sid tbl >>= (\i => nthList i.keepIdx srcs)) (alias nd.nodeId)
      (InstField sid 0 fidx, [x]) => whenJustST (SM.lookup sid tbl) (\info => if fidx == info.keepIdx then alias nd.nodeId x
        else whenJustST (zeroConstOf zSums nd.ty) (\cv => setBitST unsched nd.nodeId >> insertST constRepl nd.nodeId cv))
      (InstTag, [p]) => whenJustST !(lookupST defs p) (\d => case defTy d of
        TSum sid => whenST (selected sid) (setBitST unsched nd.nodeId >> insertST constRepl nd.nodeId (CBits W32 Unsigned 0)); _ => pure ())
      _ => pure ())
    emptyRm <- isEmptyST removed
    emptyUn <- isEmptyST unsched
    vis <- newSTBitSet cap
    let alive = map not . testBitST removed
        resolveSrc : (xs : List UOpId) -> ST s (Either VerifyError (Remap xs))
        resolveSrc [] = pure (Right (sameSrc []))
        resolveSrc (x :: xs) = do
          Just rx <- resolveSubstCapST cap subst vis alive x | Nothing => pure (Left (ErrMissingNode x))
          Right (Remapped rxs same) <- resolveSrc xs | Left err => pure (Left err)
          pure (Right (Remapped (rx :: rxs) (cong S same)))
    eNds <- mapCheckedST (\nd => case !(lookupST constRepl nd.nodeId) of
      Just cv => pure (Right (mkPureNode nd.nodeId (constTy cv) nd.home [] (InstConst cv)).node)
      Nothing =>
        if emptyRm
          then pure (Right (withNodeTyAndSrc (rewriteTy tbl nd.ty) nd (sameSrc nd.src)))
          else map (map (withNodeTyAndSrc (rewriteTy tbl nd.ty) nd)) (resolveSrc nd.src)) fg.nodes
    case eNds of
      Left err => pure (Left (ErrInFunction fg.fnName err))
      Right nds =>
        let out = { nodes := nds } typed
        in if emptyRm && emptyUn then pure (Right out)
           else compactFnGraphCheckedST out removed !(newSTBitSet (regionCapacity fg)) (testBitST unsched)

export
discoverDemands : (0 src : SourceGraph hw registry) -> (imports : RustRegistry) ->
                  {auto 0 same : registry = imports} -> (FnId -> String) -> (p : Program PhPostDefunc imports) ->
                  (0 linked : LinkedProof PhPostDefunc imports (programModule p)) ->
                  Either VerifyError (Change {a=DemandPlan imports} src Nothing Nothing PhPostDefunc PhPostDefunc
                    (programModule p) (\r => programModule (plannedProgram r)))
discoverDemands src imports _ p0 linked =
  let m0 = programModule p0
      d0 = observeCalls m0
      idle = Right (Pass.Revised (Measured p0 d0 Refl) (unchanged linked))
      zSums = SM.fromList (mapMaybe (\(sid, cs) => case cs of [[]] => Just (sid, ()); _ => Nothing) m0.sums)
  in case mapMaybe (newtypeCandidate zSums) m0.sums of
    [] => idle
    candidates => runST (\s => do
      tbl <- newSTRef {s} (SM.fromList candidates); pinnedRef <- newSTRef (the (List Nat) [])
      forEachST m0.fns (\fg => do
        unlessST (canInferBorrow d0 fg.fnId) (modifySTRef pinnedRef (collectSumIds fg.retTy (collectSumIdsList (map fst fg.params) []) ++))
        forPromisedSumsST fg (\sid => modifySTRef tbl (SM.delete sid))
        defs <- definitionTableST fg
        let dropSum = \t => case t of TSum sid => modifySTRef tbl (SM.delete sid); _ => pure ()
            dropSrc = forEachST' (\u => whenJustST !(lookupST defs u) (dropSum . defTy))
            pinAll = \xs => unlessST (null xs) (modifySTRef pinnedRef (xs ++))
        forEachST fg.nodes (\nd => case nd.instr of
          InstExtCall _ => pinAll (collectSumIds nd.ty []) >> forEachST nd.src (\u => whenJustST !(lookupST defs u) (\d => pinAll (collectSumIds (defTy d) [])))
          InstAlloc AllocCaf => forEachST (collectSumIds nd.ty []) (\sid => modifySTRef tbl (SM.delete sid)) >> dropSrc nd.src
          ins => unlessST (wrapperSafe ins) (dropSum nd.ty >> dropSrc nd.src)))
      seeds <- readSTRef pinnedRef
      unlessST (null seeds) $ do
        rows <- fromListSTVec m0.sums
        let slots = ranks fst m0.sums
            nSums = length m0.sums
            toSlots = \xs => filter (< nSums) (mapMaybe (flip lookupKey slots) xs)
        _ <- visitOnceCheckedST nSums (toSlots seeds) (\i => case !(readSTVec rows i) of
          Nothing => pure []
          Just (sid, cs) => do
            modifySTRef tbl (SM.delete sid)
            pure (toSlots (concatMap (\fs => collectSumIdsList fs []) cs)))
        pure ()
      raw <- readSTRef tbl
      (arr, adj, comps) <- orderedSumsST (SM.toList raw) (\info => collectSumIds info.targetTy [])
      active <- foldListST (\act, comp => do
        [i] <- pure comp | _ => pure act
        False <- elem i <$> readIdTableOr adj i [] | True => pure act
        Just (sid, info) <- readSTVec arr i | Nothing => pure act
        let target = rewriteTy act info.targetTy
        pure (if not (elem sid (collectSumIds target [])) && target /= TUnit && slotElementOk RetainSlot target
              then SM.insert sid ({ targetTy := target } info) act else act)) SM.empty comps
      if null active then pure idle else do
        let sums' = mapMaybe (\(sid, cs) => if isJust (SM.lookup sid active) then Nothing else Just (sid, map (rewriteTyList active) cs)) m0.sums
        fns' <- mapCheckedST (unboxFnST zSums active) m0.fns
        pure (fns' >>= \fs => map (\p => Pass.Revised (Measured p (observeCalls p.mod) Refl))
                (openProgram PhPostDefunc imports ({ sums := sums', fns := fs } m0))))
  where
    forEachST' : (a -> ST s ()) -> List a -> ST s ()
    forEachST' f xs = forEachST xs f
