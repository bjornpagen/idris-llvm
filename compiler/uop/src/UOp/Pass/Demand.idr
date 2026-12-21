-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Whole-program call observations, acyclic newtype unboxing, and sound
||| dominated / first-demand pure-call reuse backed by UOp effect facts.
module UOp.Pass.Demand

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Contract
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncGraph
import UOp.Pass.DefuncTypes
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.Rewrite
import UOp.Pass.StaticPromote
import UOp.Pass.TailLoop
import UOp.Props
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

public export
record CallScope (0 s : Type) where
  constructor Indexed
  nodes : STTable s UOpNode
  uses : STIdTable s Nat

export indexScope : FnGraph -> ST s (CallScope s)
indexScope f = pure (Indexed !(loadNodeTblST f.nodes) !(countNodeUsesTableST (definitionCapacity f) f.nodes))
export visitCalls : CallScope s -> FnGraph -> (UOpNode -> List UOpId -> ST s ()) -> ST s ()
visitCalls scope f act = forEachST f.regions (\r => scan (r.term :: reverse r.stmts))
  where
    scan : List UOpId -> ST s ()
    scan [] = pure ()
    scan (u :: rest) = whenJustST !(lookupST scope.nodes u) (\n => whenST (isCallNode n) (act n rest)) >> scan rest
export singleProducer : CallScope s -> UOpNode -> UOpId -> ST s (Maybe (UOpNode, String))
singleProducer scope site u = do
  Just first <- lookupST scope.nodes u | Nothing => pure Nothing
  InstCall name <- pure first.instr | _ => pure Nothing
  1 <- readIdTableOr scope.uses u 0 | _ => pure Nothing
  pure (if first.home == site.home then Just (first, name) else Nothing)
public export
record CallEdits (0 s : Type) where
  constructor Revisions
  changes : STTable s UOpNode
  removed : STBitSet s
  changed : STRef s Bool
export callEdits : FnGraph -> ST s (CallEdits s)
callEdits f = let cap = definitionCapacity f in pure (Revisions !(newSTTable cap) !(newSTBitSet cap) !(newSTRef False))
export replaceCall : CallEdits s -> UOpNode -> ST s ()
replaceCall edits n = insertST edits.changes n.nodeId n >> writeSTRef edits.changed True
export editedCalls : CallEdits s -> FnGraph -> ST s (Maybe FnGraph)
editedCalls edits f = do
  True <- readSTRef edits.changed | False => pure Nothing
  let keep = \u => map not (testBitST edits.removed u)
  ns <- foldListST (\acc, n => ifST !(keep n.nodeId) (pure (!(lookupOrST edits.changes n.nodeId n) :: acc)) (pure acc)) [] f.nodes
  rs <- mapListST (\r => map (retainBindings r) (filterListST keep r.stmts)) f.regions
  pure (Just ({ nodes := reverse ns, regions := rs } f))

data Boundary = PrivateCall | FixedABI
record Uses where
  constructor Seen
  outside : Nat
  boundary : Boundary
  observesReturn : Bool

export data Demands = Observed UIRModule (StrMap Uses)
export demandProgram : Demands -> UIRModule
demandProgram (Observed m _) = m
export externalCalls : Demands -> String -> Nat
externalCalls (Observed _ uses) name = maybe 0 (.outside) (smLookup name uses)
export privateBoundary : Demands -> String -> Bool
privateBoundary (Observed _ uses) name = case smLookup name uses of Just (Seen _ FixedABI _) => False; _ => True
export canInferBorrow : Demands -> String -> Bool
canInferBorrow = privateBoundary
export canStripParams : Demands -> String -> Bool
canStripParams (Observed _ uses) name = case smLookup name uses of Just (Seen (S _) PrivateCall _) => True; _ => False
export uniqueSumArg : BlockArg -> Bool
uniqueSumArg (MkBlockArg _ (TSum _) Unique) = True
uniqueSumArg _ = False
export hasUniqueSumParam : FnGraph -> Bool
hasUniqueSumParam g = not (isUniqueIdentityFn g) && any (any uniqueSumArg . (.args)) g.regions
export soleConsumer : Demands -> String -> Bool
soleConsumer (Observed _ uses) name = case smLookup name uses of Just (Seen 1 PrivateCall False) => True; _ => False
public export exposedRoot : String -> FnGraph -> Bool
exposedRoot entry f = f.fnName == entry || f.fnName == "idris_main" || isLibraryRoot f.fnName || isGpuKernelFn f

export observeCalls : UIRModule -> Demands
observeCalls m =
  let (found, uses) = foldl visit (False, smEmpty) m.fns
  in Observed m (if found then uses else foldl (\acc, f => pin f.fnName acc) uses m.fns)
  where
    combineUses : Uses -> Uses -> Uses
    combineUses a b = Seen (a.outside + b.outside) (case a.boundary of PrivateCall => b.boundary; FixedABI => FixedABI) (a.observesReturn || b.observesReturn)
    use : String -> Uses -> StrMap Uses -> StrMap Uses
    use name a acc = smInsertWith combineUses name a acc
    pin : String -> StrMap Uses -> StrMap Uses
    pin name = use name (Seen 0 FixedABI True)
    recordUse : String -> StrMap Uses -> UOpNode -> StrMap Uses
    recordUse owner acc n = case n.instr of
      InstCall name => use name (if owner == name then Seen 0 PrivateCall True else Seen 1 PrivateCall False) acc
      InstTailCall name => if owner == name then acc else use name (Seen 1 PrivateCall True) acc
      InstExtCall target => pin (externalName target) acc
      _ => acc
    visit : (Bool, StrMap Uses) -> FnGraph -> (Bool, StrMap Uses)
    visit (found, acc) f =
      let fixed = if exposedRoot m.entryName f then pin f.fnName acc else acc
      in (found || (m.entryName /= "" && f.fnName == m.entryName), foldl (recordUse f.fnName) fixed f.nodes)

-- Acyclic single-constructor newtype unboxing.
record WrapperInfo where
  constructor MkWrapperInfo
  keepIdx : Nat
  targetTy : Ty
  fields : List Ty

Wrappers : Type
Wrappers = SM.SortedMap Nat WrapperInfo
zeroConstOf : SM.SortedMap Nat () -> Ty -> Maybe ConstVal
zeroConstOf _ TUnit = Just CUnit
zeroConstOf zSums (TSum zsid) = if isJust (SM.lookup zsid zSums) then Just (CAtom zsid 0) else Nothing
zeroConstOf _ _ = Nothing
newtypeCandidate : SM.SortedMap Nat () -> (Nat, List (List Ty)) -> Maybe (Nat, WrapperInfo)
newtypeCandidate zSums (sid, [fs]) = findSole 0 fs Nothing
  where
    findSole : Nat -> List Ty -> Maybe (Nat, Ty) -> Maybe (Nat, WrapperInfo)
    findSole _ [] (Just (ki, t)) = if t /= TUnit && slotElementOk RetainSlot t then Just (sid, MkWrapperInfo ki t fs) else Nothing
    findSole _ [] Nothing = Nothing
    findSole i (t :: rest) found = maybe (maybe (findSole (S i) rest (Just (i, t))) (const Nothing) found) (const (findSole (S i) rest found)) (zeroConstOf zSums t)
newtypeCandidate _ _ = Nothing
collectSumIds : Ty -> List Nat -> List Nat
collectSumIds t acc = fromMaybe acc (inspectTy (Undeclared (const True)) (\s, xs => Just (s :: xs)) t acc)
collectSumIdsList : List Ty -> List Nat -> List Nat
collectSumIdsList ts acc = fromMaybe acc (inspectFields (Undeclared (const True)) (\s, xs => Just (s :: xs)) ts acc)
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

pinReachableSumsST : List (Nat, List (List Ty)) -> List Nat -> STRef s Wrappers -> ST s ()
pinReachableSumsST sums seeds tbl = unlessST (null seeds) $ do
  let sumMap = SM.fromList sums
  wl <- newVisitWorklist (max 1 (foldl (\m, (sid, _) => max m (S sid)) 0 sums))
  pushAllWorklist wl seeds
  drainVisitOnce wl (\sid => modifySTRef tbl (SM.delete sid) >>
    whenJustST (SM.lookup sid sumMap) (\cs => forEachST cs (\fs => pushAllWorklist wl (collectSumIdsList fs []))))

wrapperSafe : Instruction -> Bool
wrapperSafe (InstCon _ _ FreshCell) = True
wrapperSafe (InstAlloc AllocIORef) = True
wrapperSafe (InstAlloc AllocBuffer) = True
wrapperSafe (InstAlloc AllocBuilder) = True
wrapperSafe ins = elem (instructionOp ins)
  [ OpField, OpTag, OpWhere, OpCall, OpTailCall, OpReturn, OpJump
  , OpArrayBuild, OpArrayIndex, OpArrayView, OpArrayUpdate, OpLoad, OpStore, OpExchange, OpMemoDelay, OpMemoForce ]

checkWrapperUsesST : STRef s Wrappers -> STRef s (List Nat) -> Demands -> FnGraph -> ST s ()
checkWrapperUsesST tbl pinnedRef demands fg = do
  unlessST (canInferBorrow demands fg.fnName) $
    modifySTRef pinnedRef (collectSumIds fg.retTy (collectSumIdsList (map fst fg.params) []) ++)
  unlessST (isUniqueIdentityFn fg) $ forEachST fg.regions (\r => forEachST r.args (\a =>
    whenST (a.argMode == Unique) $ case a.argTy of TSum sid => modifySTRef tbl (SM.delete sid); _ => pure ()))
  defs <- definitionTableST fg
  let dropSum = \t => case t of TSum sid => modifySTRef tbl (SM.delete sid); _ => pure ()
      dropSrc = \xs => forEachST xs (\u => whenJustST !(lookupST defs u) (dropSum . defTy))
      pinAll = \xs => unlessST (null xs) (modifySTRef pinnedRef (xs ++))
  forEachST fg.nodes (\nd => case nd.instr of
    InstExtCall _ => pinAll (collectSumIds nd.ty []) >>
      forEachST nd.src (\u => whenJustST !(lookupST defs u) (\d => pinAll (collectSumIds (defTy d) [])))
    InstAlloc AllocCaf => forEachST (collectSumIds nd.ty []) (\sid => modifySTRef tbl (SM.delete sid)) >> dropSrc nd.src
    ins => unlessST (wrapperSafe ins) (dropSum nd.ty >> dropSrc nd.src))

resolveWrappersST : Wrappers -> ST s Wrappers
resolveWrappersST raw = do
  let entries = SM.toList raw; n = length entries
  ifST (n == 0) (pure SM.empty) $ do
    let sidToIdx = fst (foldl (\(m, k), (s, _) => (SM.insert s k m, S k)) (SM.empty, 0) entries)
    arr <- newSTVec n; forEachST entries (\e => do _ <- pushSTVec arr e; pure ())
    adj <- newSTIdTable n (the (List Nat) [])
    forRangeST 0 n (\i => whenJustST !(readSTVec arr i) (\(_, info) =>
      writeIdTable adj i (mapMaybe (\s => SM.lookup s sidToIdx) (collectSumIds info.targetTy []))))
    comps <- strongComponentsST adj; activeRef <- newSTRef (the Wrappers SM.empty)
    forEachST comps (\comp => case comp of
      [i] => unlessST (elem i !(readIdTableOr adj i [])) $ whenJustST !(readSTVec arr i) (\(sid, info) => do
        active <- readSTRef activeRef; let target = rewriteTy active info.targetTy
        whenST (not (elem sid (collectSumIds target [])) && target /= TUnit && slotElementOk RetainSlot target) $
          writeSTRef activeRef (SM.insert sid ({ targetTy := target } info) active))
      _ => pure ())
    readSTRef activeRef

unboxFnST : SM.SortedMap Nat () -> Wrappers -> FnGraph -> ST s (Either String FnGraph)
unboxFnST zSums tbl fg = do
  let selected = \sid => isJust (SM.lookup sid tbl); hasAnySum = \t => any selected (collectSumIds t [])
      touches = hasAnySum fg.retTy || any (any (hasAnySum . argTy) . (.args)) fg.regions
             || any (\nd => hasAnySum nd.ty || case nd.instr of
                  InstCon sid 0 FreshCell => selected sid; InstField sid 0 _ => selected sid; InstTag => True; _ => False) fg.nodes
  ifST (not touches) (pure (Right fg)) $ do
    let cap = definitionCapacity fg
        typed = { retTy := rewriteTy tbl fg.retTy, regions := map (\r => { args $= map (\a => { argTy $= rewriteTy tbl } a) } r) fg.regions } fg
    defs <- definitionTableST fg; subst <- newSTTable cap; removed <- newSTBitSet cap; unsched <- newSTBitSet cap; constRepl <- newSTTable cap
    let alias = \u, x => insertST subst u x >> setBitST removed u
    forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
      (InstCon sid 0 FreshCell, srcs) => whenJustST (SM.lookup sid tbl >>= (\i => nthList i.keepIdx srcs)) (alias nd.nodeId)
      (InstField sid 0 fidx, [x]) => whenJustST (SM.lookup sid tbl) (\info => ifST (fidx == info.keepIdx) (alias nd.nodeId x)
        (whenJustST (nthList fidx info.fields >>= zeroConstOf zSums) (\cv => setBitST unsched nd.nodeId >> insertST constRepl nd.nodeId cv)))
      (InstTag, [p]) => whenJustST !(lookupST defs p) (\d => case defTy d of
        TSum sid => whenST (selected sid) (setBitST unsched nd.nodeId >> insertST constRepl nd.nodeId (CBits W32 Unsigned 0)); _ => pure ())
      _ => pure ())
    emptyRm <- isEmptyST removed; emptyUn <- isEmptyST unsched
    nds <- mapListST (\nd => case !(lookupST constRepl nd.nodeId) of
      Just cv => pure (mkPureNode nd.nodeId (constTy cv) nd.home [] (InstConst cv)).node
      Nothing => map (withNodeTyAndSrc (rewriteTy tbl nd.ty) nd) (ifST emptyRm (pure (sameSrc nd.src)) (remapSrcM (resolveSubstST cap subst) nd.src))) fg.nodes
    let out = { nodes := nds } typed
    ifST (emptyRm && emptyUn) (pure (Right out)) $ compactFnGraphCheckedST out removed !(newSTBitSet (regionCapacity fg)) (testBitST unsched)

-- Sound pure-value reuse: total, non-crashing, no IO/exit/wait/mutable/drop/Unique.
reusableValTy : (Nat -> Bool) -> Ty -> Bool
reusableValTy ok (TVec _ t) = reusableValTy ok t
reusableValTy ok (TProd ts) = fields ts
  where
    fields : List Ty -> Bool
    fields [] = True
    fields (t :: rest) = reusableValTy ok t && fields rest
reusableValTy ok (TSum sid) = ok sid
reusableValTy _ TBig = True
reusableValTy _ TStr = True
reusableValTy _ t = not (isManagedTy t) && not (isStrictlyLinearTy t)

reuseDeps : SumMeta -> Maybe (List Nat)
reuseDeps sm = let fs = concat sm.ctors in
  if all (reusableValTy (const True)) fs then Just (collectSumIdsList fs []) else Nothing
safeBuiltin : BuiltinSym -> Bool
safeBuiltin b = canEliminate (builtinExtSym b).effects && elem b
  [ SymBigAdd, SymBigSub, SymBigMul, SymBigNeg, SymBigAnd, SymBigOr, SymBigXor, SymBigCmp
  , SymBigPred, SymNatFromBig, SymBigFromIntS, SymBigFromIntU, SymBigToInt, SymBigToDouble
  , SymBigFromStr, SymSmallWord, SymStrLength, SymStrBytesLength, SymStrScalarBytes, SymStrCmp
  , SymStrConcat, SymStrReverse, SymStrToInt, SymStrToDouble ]
isPureImmInstr : Instruction -> Bool
isPureImmInstr (InstCon _ _ FreshCell) = True
isPureImmInstr ins@(InstAlu _) = canEliminate (localEffects ins)
isPureImmInstr ins@(InstCast _) = canEliminate (localEffects ins)
isPureImmInstr (InstExtCall (BuiltinCall bs)) = safeBuiltin bs
isPureImmInstr ins = elem (instructionOp ins) [OpField, OpConst, OpSwitch, OpJump, OpTag, OpWhere, OpReturn]
isDemandBarrier : Instruction -> Bool
isDemandBarrier InstDup = False
isDemandBarrier InstIsUnique = False
isDemandBarrier ins = not (isPureImmInstr ins)
rgnDescends : Nat -> SM.SortedMap RegionId RegionNode -> RegionId -> RegionId -> Bool
rgnDescends Z _ cur anc = cur == anc
rgnDescends (S k) rMap cur anc = cur == anc || maybe False (\rn =>
  not (isIsolatedKind rn.kind) && maybe False (\p => rgnDescends k rMap p anc) rn.parent) (SM.lookup cur rMap)

strictlyDecreases : FnGraph -> Bool
strictlyDecreases fg = maybe False checkRoot (fastRootRegion fg)
  where
    stepped : SM.SortedMap UOpId UOpNode -> Nat -> (UOpNode -> Maybe UOpId) -> UOpId -> UOpId -> Bool
    stepped _ Z _ _ _ = False
    stepped nm (S k) step tgt u = maybe False (\p => p == tgt || stepped nm k step tgt p) (SM.lookup u nm >>= step)
    checkRoot : RegionNode -> Bool
    checkRoot root =
      let nMap = SM.fromList (map (\n => (n.nodeId, n)) fg.nodes)
          rMap = SM.fromList (map (\r => (r.rgnId, r)) fg.regions)
          nLim = S (length fg.nodes); rLim = S (length fg.regions)
          selfCalls = filter (\n => maybe False ((== fg.fnName) . (.callee)) (directCall n)) fg.nodes
          fieldStep = \n => case (n.instr, n.src) of (InstField _ _ _, [p]) => Just p; _ => Nothing
          predStep = \n => case (n.instr, n.src) of (InstExtCall (BuiltinCall SymBigPred), [p]) => Just p; _ => Nothing
          isZBig = \u => maybe False (\n => n.instr == InstConst (CBig 0)) (SM.lookup u nMap)
          isZInt = \u => maybe False (\n => case n.instr of InstConst (CBits _ _ 0) => True; _ => False) (SM.lookup u nMap)
          cmpZ = \tgt, u => maybe False (\n => n.instr == InstExtCall (BuiltinCall SymBigCmp) && case n.src of
            [a, b] => (a == tgt && isZBig b) || (b == tgt && isZBig a); _ => False) (SM.lookup u nMap)
          nzArmOf = \tgt, r => SM.lookup r.term nMap >>= (\tn => case (tn.instr, tn.src) of
            (InstSwitch arms defR, [sc]) => SM.lookup sc nMap >>= (\sn =>
              let pair = \a, b => (cmpZ tgt a && isZInt b) || (cmpZ tgt b && isZInt a)
              in case (sn.instr, sn.src) of
                (InstAlu AluEq, [a, b]) => if pair a b && dispatch 1 arms defR /= dispatch 0 arms defR then Just (dispatch 0 arms defR) else Nothing
                (InstAlu AluNe, [a, b]) => if pair a b && dispatch 1 arms defR /= dispatch 0 arms defR then Just (dispatch 1 arms defR) else Nothing
                _ => Nothing)
            _ => Nothing)
          okArg = \k, a => case a.argTy of
            TSum _ => all (\c => maybe False (stepped nMap nLim fieldStep a.argId) (nthList k c.src)) selfCalls
            TBig => case mapMaybe (nzArmOf a.argId) fg.regions of
              nz :: _ => all (\c => rgnDescends rLim rMap c.home nz && maybe False (stepped nMap nLim predStep a.argId) (nthList k c.src)) selfCalls
              [] => False
            _ => False
      in not (null selfCalls) && any (uncurry okArg) (zip [0 .. length root.args] root.args)

export indexFnsST : Nat -> List FnGraph -> ST s (STTable s FnGraph, StrMap Nat)
indexFnsST n fs = do
  tbl <- newSTTable n
  (_, names) <- foldListST (\(i, acc), f => insertST tbl i f >> pure (S i, smInsert f.fnName i acc)) (0, smEmpty) fs
  pure (tbl, names)

-- Count every call occurrence, including tail calls inside nested regions.
export targetsST : StrMap Nat -> List UOpNode -> (Nat -> ST s ()) -> ST s ()
targetsST names ns visit = forEachST ns (\n => whenJustST (directCall n >>= (\ct => smLookup ct.callee names)) visit)

reusableFns : UIRModule -> (Ty -> Bool) -> StrMap Bool
reusableFns m safe = runST (\s => do
  let n = length m.fns
  ifST (n == 0) (pure smEmpty) $ do
    (arr, fnIdx) <- indexFnsST {s} n m.fns
    adj <- newSTIdTable n (the (List Nat) [])
    forRangeST 0 n (\i => whenJustST !(lookupST arr i) (\fg => targetsST fnIdx fg.nodes (\j => modifyIdTable adj i (j ::))))
    comps <- strongComponentsST adj; outRef <- newSTRef (the (StrMap Bool) smEmpty)
    forEachST comps (\comp => case comp of
      [i] => whenJustST !(lookupST arr i) (\fg => do
        let selfRec = elem i !(readIdTableOr adj i [])
            sigOk = not (isGpuKernelFn fg) && acyclicTransfers fg && safe fg.retTy
                 && all (all (\a => a.argMode /= Unique && safe a.argTy) . (.args)) fg.regions
                 && (not selfRec || strictlyDecreases fg)
        whenST sigOk $ do
          proven <- readSTRef outRef
          let okCallee = \nm => nm == fg.fnName || isJust (smLookup nm proven)
              nonTriv = any (\nd => isCallNode nd || nd.op == OpSwitch) fg.nodes
          whenST (all (\nd => case nd.instr of
            InstCall nm => okCallee nm; InstTailCall nm => okCallee nm; ins => isPureImmInstr ins) fg.nodes) $
            writeSTRef outRef (smInsert fg.fnName nonTriv proven))
      _ => pure ())
    readSTRef outRef)

reuseDominatedFnST : StrMap Bool -> FnGraph -> ST s (Either String FnGraph)
reuseDominatedFnST reusable fg = do
  let isReuseCall = \n => case n.instr of InstCall nm => isJust (smLookup nm reusable); _ => False
  ifST (isGpuKernelFn fg || length (filter isReuseCall fg.nodes) < 2) (pure (Right fg)) $ do
    let cap = definitionCapacity fg; rLim = S (length fg.regions)
    nTbl <- loadNodeTblST fg.nodes; rTbl <- loadRgnTblST fg.regions; subst <- newSTTable cap; removed <- newSTBitSet cap
    let argKey : UOpId -> ST s (Either UOpId ConstVal)
        argKey u = do
          ru <- resolveSubstST cap subst u
          pure $ case !(lookupST nTbl ru) of Just nd => (case nd.instr of InstConst cv => Right cv; _ => Left ru); Nothing => Left ru
        noBarrierSub : Nat -> RegionId -> ST s Bool
        noBarrierSub Z _ = pure False
        noBarrierSub (S k) rid = case !(lookupST rTbl rid) of
          Nothing => pure False
          Just rn => do
            sOk <- allListST (\u => pure $ maybe False (\nd => isReuseCall nd || not (isDemandBarrier nd.instr)) !(lookupST nTbl u)) rn.stmts
            dOk <- ifST sOk (allListST (noBarrierSub k) (map snd rn.decls)) (pure False)
            ifST (not dOk) (pure False) $ case !(lookupST nTbl rn.term) of
              Just tn => case tn.instr of InstSwitch arms defR => allListST (noBarrierSub k) (defR :: map snd arms); ins => pure (not (isDemandBarrier ins))
              Nothing => pure False
        walk : Nat -> RegionId -> List ((String, List (Either UOpId ConstVal), Ty), UOpId) -> ST s ()
        walk Z _ _ = pure ()
        walk (S k) rid avail0 = whenJustST !(lookupST rTbl rid) (\rn => case orderedSpine rn of
          Left _ => pure ()
          Right items => do
            (avEnd, declsRev) <- foldListST (\(av, ds), it => case it of
              Declare c => pure (av, c :: ds)
              Execute u => case !(lookupST nTbl u) of
                Nothing => pure (av, ds)
                Just nd => case nd.instr of
                  InstCall nm => ifST (isJust (smLookup nm reusable)) (do
                    ks <- mapListST argKey nd.src; let key = (nm, ks, nd.ty)
                    case lookup key av of
                      Just prev => insertST subst u prev >> setBitST removed u >> pure (av, ds)
                      Nothing => pure ((key, u) :: av, ds)) (pure ([], ds))
                  ins => forEachST (childRegionsOfNode nd) (\c => walk k c []) >> pure (if isDemandBarrier ins then [] else av, ds))
              (if isIsolatedKind rn.kind then [] else avail0, []) items
            let decls = reverse declsRev
            whenJustST !(lookupST nTbl rn.term) (\tn => case tn.instr of
              InstSwitch arms defR => do
                let targets = defR :: map snd arms
                forEachST targets (\t => walk k t avEnd)
                pureArms <- allListST (noBarrierSub k) targets
                forEachST decls (\c => whenJustST !(lookupST rTbl c) (\crn => walk k c (if crn.kind == RgnJoin && pureArms then avEnd else [])))
              InstJump j => forEachST decls (\c => whenJustST !(lookupST rTbl c) (\crn => walk k c (if crn.kind == RgnJoin && c == j then avEnd else [])))
              _ => forEachST decls (\c => walk k c [])))
    walk rLim fg.root []
    ifST !(isEmptyST removed) (pure (Right fg)) $ do
      nds <- mapListST (\nd => map (withNodeSrc nd) (remapSrcM (resolveSubstST cap subst) nd.src)) fg.nodes
      compactFnGraphCheckedST ({ nodes := nds } fg) removed !(newSTBitSet (regionCapacity fg)) (\_ => pure False)

shareSelfRecST : (Ty -> Bool) -> StrMap Bool -> StrMap () -> FnGraph -> ST s (Either String (FnGraph, Maybe FnGraph))
shareSelfRecST safe reusable occupied fg = do
  let wName = fg.fnName ++ "__d"; isSelf = \n => maybe False ((== fg.fnName) . (.callee)) (directCall n); selfCalls = filter isSelf fg.nodes
      cleanFn = not (isGpuKernelFn fg) && not (isSuffixOf "__d" fg.fnName) && isNothing (smLookup wName occupied)
             && not (hasUniqueSumParam fg) && acyclicTransfers fg && not (null selfCalls)
             && all (\n => case n.instr of
                  InstCall nm => nm == fg.fnName || isJust (smLookup nm reusable)
                  InstTailCall nm => nm == fg.fnName || isJust (smLookup nm reusable)
                  ins => not (isDemandBarrier ins)) fg.nodes
  ifST (not cleanFn) (pure (Right (fg, Nothing))) $ case fastRootRegion fg of
    Nothing => pure (Right (fg, Nothing))
    Just root => ifST (any (\a => a.argMode == Unique || isStrictlyLinearTy a.argTy) root.args) (pure (Right (fg, Nothing))) $ do
      let nMap = SM.fromList (map (\n => (n.nodeId, n)) fg.nodes); rMap = SM.fromList (map (\r => (r.rgnId, r)) fg.regions)
          rLim = S (length fg.regions); nLim = S (length fg.nodes)
          invIds = mapMaybe (\(k, a) => if all (\sc => nthList k sc.src == Just a.argId) selfCalls then Just a.argId else Nothing) (zip [0 .. length root.args] root.args)
          invOp : Nat -> UOpId -> Bool
          invOp Z u = elem u invIds
          invOp (S k) u = elem u invIds || maybe False (\n => isPureImmInstr n.instr && not (elem n.op [OpSwitch, OpJump, OpReturn, OpField]) && all (invOp k) n.src) (SM.lookup u nMap)
          domSelf = \c, sc => (sc.home == c.home && maybe False (\r => maybe False (\ci =>
            sc.nodeId == r.term || maybe False (> ci) (findStmtIdx sc.nodeId r.stmts)) (findStmtIdx c.nodeId r.stmts)) (SM.lookup c.home rMap))
            || (sc.home /= c.home && rgnDescends rLim rMap sc.home c.home)
          jumpersTo = \jid => filter (\n => case n.instr of InstJump j => j == jid; _ => False) fg.nodes
          joinTarget = \c => SM.lookup c.home rMap >>= (\cr => SM.lookup cr.term nMap >>= (\tn => case tn.instr of
            InstJump jid => SM.lookup jid rMap >>= (\jr => jr.parent >>= (\jp =>
              if jr.kind == RgnJoin && null jr.decls && length (jumpersTo jid) >= 2 && rgnDescends rLim rMap c.home jp
                 && all (\n => n.home /= jid || (null (childRegionsOfNode n) && n.op /= OpSwitch)) fg.nodes && any (\sc => sc.home == jid) selfCalls
                then Just (jr, tn.src) else Nothing))
            _ => Nothing))
          pick = \nd => case nd.instr of
            InstCall nm => if nm /= fg.fnName && smLookup nm reusable == Just True && safe nd.ty
                              && all (invOp nLim) nd.src && maybe False (\r => elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) (SM.lookup nd.home rMap)
              then if any (domSelf nd) selfCalls then Just (nd, Nothing) else map (MkPair nd . Just) (joinTarget nd) else Nothing
            _ => Nothing
      case head' (mapMaybe pick fg.nodes) of
        Nothing => pure (Right (fg, Nothing))
        Just (c, mJoin) => do
          let cap = definitionCapacity fg; retarget = \v, nd => if isSelf nd then retargetCall nd wName (nd.src ++ [v]) else nd
              wNodes = map (\nd => let n1 = retarget cap nd in withNodeSrc n1 (remapSrc (\u => if u == c.nodeId then cap else u) n1.src)) fg.nodes
              wRgns = map (\r => if r.rgnId == fg.root then { args $= (++ [MkBlockArg cap c.ty Owned]) } r else r) fg.regions
          wRm <- newSTBitSet (S cap); setBitST wRm c.nodeId
          Right worker <- compactFnGraphCheckedST (MkFnGraph wName fg.retTy fg.root wNodes wRgns) wRm !(newSTBitSet (regionCapacity fg)) (\_ => pure False) | Left err => pure (Left err)
          case mJoin of
            Nothing => pure (Right ({ nodes $= map (\nd => if isSelf nd && domSelf c nd then retarget c.nodeId nd else nd) } fg, Just worker))
            Just (jr, jArgs) => do
              let jNodes = filter (\n => n.home == jr.rgnId) fg.nodes
                  (idMap, _) = foldl (\(m, nxt), nd => (SM.insert nd.nodeId nxt m, S nxt)) (SM.fromList (zip (map argId jr.args) jArgs), cap) jNodes
                  sub = \u => fromMaybe u (SM.lookup u idMap)
                  cloned = map (\nd => let nd' = relabelNode (sub nd.nodeId) c.home nd (remapSrc sub nd.src) in if isSelf nd then retargetCall nd' wName (nd'.src ++ [c.nodeId]) else nd') jNodes
                  fgRgns = map (\r => if r.rgnId == c.home then { stmts $= (++ map sub jr.stmts), term := sub jr.term } r else r) fg.regions
              rmE <- newSTBitSet (S (cap + length jNodes)); setBitST rmE (maybe 0 (.term) (SM.lookup c.home rMap))
              Right fg1 <- compactFnGraphCheckedST ({ nodes := fg.nodes ++ cloned, regions := fgRgns } fg) rmE !(newSTBitSet (regionCapacity fg)) (\_ => pure False) | Left err => pure (Left err)
              pure (Right (fg1, Just worker))

export discoverDemandsWith : Bool -> UIRModule -> Either String Demands
discoverDemandsWith doReuse m0 = do
  m1 <- if not doReuse then Right m0 else runST (\s => do
    eligible <- closedSumsST {s} reuseDeps (moduleTypeEnv m0) []
    good <- filterListST eligible (map fst m0.sums)
    let keys = ranks id good; safe = reusableValTy (\sid => isJust (lookupKey sid keys))
    let reusable@(SMT _ _ _ _ _ _) = reusableFns m0 safe | SME => pure (Right m0)
    do
      Right fns1 <- mapCheckedST (reuseDominatedFnST reusable) m0.fns | Left err => pure (Left err)
      let occ0 = foldl (\acc, f => smInsert f.fnName () acc) smEmpty fns1
      Right (fns2, extra, _) <- foldListST (\st, fg => case st of
        Left err => pure (Left err)
        Right (acc, extras, occ) => do
          Right (fg', mw) <- shareSelfRecST safe reusable occ fg | Left err => pure (Left err)
          pure (Right (fg' :: acc, maybe extras (:: extras) mw, maybe occ (\w => smInsert w.fnName () occ) mw))) (Right ([], [], occ0)) fns1 | Left err => pure (Left err)
      pure (Right ({ fns := reverse fns2 ++ reverse extra } m0)))
  let d = observeCalls m1
      zSums = SM.fromList (mapMaybe (\(sid, cs) => case cs of [[]] => Just (sid, ()); _ => Nothing) m1.sums)
  case mapMaybe (newtypeCandidate zSums) m1.sums of
    [] => Right d
    candidates => runST (\s => do
      tbl <- newSTRef {s} (SM.fromList candidates); pinnedRef <- newSTRef (the (List Nat) [])
      forEachST m1.fns (checkWrapperUsesST tbl pinnedRef d)
      pinReachableSumsST m1.sums !(readSTRef pinnedRef) tbl; active <- resolveWrappersST !(readSTRef tbl)
      ifST (null active) (pure (Right d)) $ do
        let sums' = mapMaybe (\(sid, cs) => if isJust (SM.lookup sid active) then Nothing else Just (sid, map (rewriteTyList active) cs)) m1.sums
        Right fns' <- mapCheckedST (unboxFnST zSums active) m1.fns | Left err => pure (Left err)
        pure (Right (observeCalls ({ sums := sums', fns := fns' } m1))))

export discoverDemands : UIRModule -> Either String Demands
discoverDemands = discoverDemandsWith True
