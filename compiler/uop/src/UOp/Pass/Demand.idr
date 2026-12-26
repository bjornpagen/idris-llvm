-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Whole-program call observations, acyclic newtype unboxing, and sound
||| dominated / first-demand pure-call reuse backed by UOp effect facts.
module UOp.Pass.Demand

import Data.Maybe
import Data.Nat
import Data.So
import Data.SortedMap as SM
import Data.String
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Contract
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncGraph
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
export singleProducer : CallScope s -> UOpNode -> UOpId -> ST s (Maybe (UOpNode, String))
singleProducer scope site u = do
  Just first <- lookupST scope.nodes u | Nothing => pure Nothing
  InstCall name <- pure first.instr | _ => pure Nothing
  Just 1 <- readIdTable scope.uses u | _ => pure Nothing
  pure (if first.home == site.home then Just (first, name) else Nothing)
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
  ns <- foldListST (\acc, n => ifST !(keep n.nodeId) (pure (!(lookupOrST edits.changes n.nodeId n) :: acc)) (pure acc)) [] f.nodes
  rs <- mapListST (\r => map (retainBindings r) (filterListST keep r.stmts)) f.regions
  pure (Just ({ nodes := reverse ns, regions := rs } f))

record Uses where
  constructor Seen
  outside : Nat
  defined, fixed, observesReturn : Bool

export data Demands = Observed UIRModule (StrMap Uses)
export demandProgram : Demands -> UIRModule
demandProgram (Observed m _) = m
export externalCalls : Demands -> String -> Nat
externalCalls (Observed _ uses) name = maybe 0 (.outside) (smLookup name uses)
export privateBoundary : Demands -> String -> Bool
privateBoundary (Observed _ uses) name = case smLookup name uses of Just (Seen _ True False _) => True; _ => False
export canInferBorrow : Demands -> String -> Bool
canInferBorrow = privateBoundary
export canStripParams : Demands -> String -> Bool
canStripParams (Observed _ uses) name = case smLookup name uses of Just (Seen (S _) True False _) => True; _ => False
export uniqueSumArg : BlockArg -> Bool
uniqueSumArg (MkBlockArg _ (TSum _) Unique) = True
uniqueSumArg _ = False
export hasUniqueSumParam : FnGraph -> Bool
hasUniqueSumParam g = not (isUniqueIdentityFn g) && any (any uniqueSumArg . (.args)) g.regions
export soleConsumer : Demands -> String -> Bool
soleConsumer (Observed _ uses) name = case smLookup name uses of Just (Seen 1 True False False) => True; _ => False
export symbolAvailable : Demands -> String -> Bool
symbolAvailable (Observed m uses) name = name /= "" && name /= m.entryName && name /= "idris_main" && not (isLibraryRoot name) && isNothing (smLookup name uses)
public export exposedRoot : String -> FnGraph -> Bool
exposedRoot entry f = f.fnName == entry || f.fnName == "idris_main" || isLibraryRoot f.fnName || isGpuKernelFn f

export observeCalls : UIRModule -> Demands
observeCalls m =
  let (found, _, _, uses) = foldl visit (False, the Bits64 0, the Bits64 0, smEmpty) m.fns
  in Observed m (if found then uses else foldl (\acc, f => pin True f.fnName acc) uses m.fns)
  where
    combineUses : Uses -> Uses -> Uses
    combineUses a b = Seen (a.outside + b.outside) (a.defined || b.defined) (a.fixed || b.fixed) (a.observesReturn || b.observesReturn)
    pin : Bool -> String -> StrMap Uses -> StrMap Uses
    pin def name = smInsertWith combineUses name (Seen 0 def True True)
    recordUse : String -> (Bool, Bits64, Bits64, StrMap Uses) -> UOpNode -> (Bool, Bits64, Bits64, StrMap Uses)
    recordUse owner (g, lo, hi, acc) n = case n.instr of
      InstCall name => (g, lo, hi, smInsertWith combineUses name (if owner == name then Seen 0 False False True else Seen 1 False False False) acc)
      InstTailCall name => (g, lo, hi, if owner == name then acc else smInsertWith combineUses name (Seen 1 False False True) acc)
      InstExtCall (BuiltinCall bs) => let c = symCode bs in
        if c < 64 then let b = prim__shl_Bits64 1 (cast c) in if prim__and_Bits64 lo b /= 0 then (g, lo, hi, acc) else (g, prim__or_Bits64 lo b, hi, pin False (symName bs) acc)
        else if c < 128 then let b = prim__shl_Bits64 1 (cast (c - 64)) in if prim__and_Bits64 hi b /= 0 then (g, lo, hi, acc) else (g, lo, prim__or_Bits64 hi b, pin False (symName bs) acc)
        else (g, lo, hi, pin False (symName bs) acc)
      InstExtCall target => (g, lo, hi, pin False (externalName target) acc)
      InstRange AxisGlobal _ => (True, lo, hi, acc)
      _ => (g, lo, hi, acc)
    visit : (Bool, Bits64, Bits64, StrMap Uses) -> FnGraph -> (Bool, Bits64, Bits64, StrMap Uses)
    visit (found, lo, hi, acc) f =
      let (gpu, lo1, hi1, acc1) = foldl (recordUse f.fnName) (False, lo, hi, acc) f.nodes
          exp = f.fnName == m.entryName || f.fnName == "idris_main" || isLibraryRoot f.fnName || gpu
      in (found || (m.entryName /= "" && f.fnName == m.entryName), lo1, hi1, smInsertWith combineUses f.fnName (Seen 0 True exp exp) acc1)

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
checkWrapperUsesST tbl pinnedRef d fg = do
  unlessST (canInferBorrow d fg.fnName) $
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

unboxFnST : SM.SortedMap Nat () -> Wrappers -> FnGraph -> ST s (Either VerifyError FnGraph)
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
      Nothing => map (withNodeTyAndSrc (rewriteTy tbl nd.ty) nd) (ifST emptyRm (pure (sameSrc nd.src)) (remapSrcM (resolveSubstST cap.size subst) nd.src))) fg.nodes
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
reusableValTy _ t = t == TBig || t == TStr || (not (isManagedTy t) && not (isStrictlyLinearTy t))

reuseDeps : SumMeta -> Maybe (List Nat)
reuseDeps sm = let fs = concat sm.ctors in if all (reusableValTy (const True)) fs then Just (collectSumIdsList fs []) else Nothing
safeBuiltin : BuiltinSym -> Bool
safeBuiltin b = canEliminate (builtinExtSym b).effects && elem b
  [ SymBigAdd, SymBigSub, SymBigMul, SymBigNeg, SymBigAnd, SymBigOr, SymBigXor, SymBigCmp
  , SymBigPred, SymNatFromBig, SymBigFromIntS, SymBigFromIntU, SymBigToInt, SymBigToDouble
  , SymBigFromStr, SymSmallWord, SymStrLength, SymStrBytesLength, SymStrScalarBytes, SymStrCmp
  , SymStrConcat, SymStrReverse, SymStrToInt, SymStrToDouble ]
isPureImmInstr : Instruction -> Bool
isPureImmInstr (InstCon _ _ FreshCell) = True
isPureImmInstr (InstExtCall (BuiltinCall bs)) = safeBuiltin bs
isPureImmInstr ins = elem (instructionOp ins) [OpField, OpConst, OpSwitch, OpJump, OpTag, OpWhere, OpReturn]
  || ((case ins of InstAlu _ => True; InstCast _ => True; _ => False) && canEliminate (localEffects ins))
isDemandBarrier : Instruction -> Bool
isDemandBarrier ins = ins /= InstDup && ins /= InstIsUnique && not (isPureImmInstr ins)
rgnDescends : Nat -> SM.SortedMap RegionId RegionNode -> RegionId -> RegionId -> Bool
rgnDescends k rMap cur anc = cur == anc || case k of Z => False; S j => maybe False (\rn => not (isIsolatedKind rn.kind) && maybe False (\p => rgnDescends j rMap p anc) rn.parent) (SM.lookup cur rMap)

strictlyDecreases : FnGraph -> Bool
strictlyDecreases fg = maybe False checkRoot (fastRootRegion fg)
  where
    stepped : SM.SortedMap UOpId UOpNode -> Nat -> (UOpNode -> Maybe UOpId) -> UOpId -> UOpId -> Bool
    stepped nm k step tgt u = case k of Z => False; S j => maybe False (\p => p == tgt || stepped nm j step tgt p) (SM.lookup u nm >>= step)
    checkRoot : RegionNode -> Bool
    checkRoot root =
      let nMap = SM.fromList (map (\n => (n.nodeId, n)) fg.nodes); rMap = SM.fromList (map (\r => (r.rgnId, r)) fg.regions)
          nLim = S (length fg.nodes); rLim = S (length fg.regions)
          selfCalls = filter (\n => maybe False ((== fg.fnName) . (.callee)) (directCall n)) fg.nodes
          isZBig = \u => maybe False (\n => n.instr == InstConst (CBig 0)) (SM.lookup u nMap)
          isZInt = \u => maybe False (\n => case n.instr of InstConst (CBits _ _ 0) => True; _ => False) (SM.lookup u nMap)
          cmpZ = \tgt, u => maybe False (\n => n.instr == InstExtCall (BuiltinCall SymBigCmp) && case n.src of
            [a, b] => (a == tgt && isZBig b) || (b == tgt && isZBig a); _ => False) (SM.lookup u nMap)
          nzArmOf = \tgt, r => SM.lookup r.term nMap >>= (\tn => case (tn.instr, tn.src) of
            (InstSwitch arms defR, [sc]) => SM.lookup sc nMap >>= (\sn =>
              let pair = \a, b => (cmpZ tgt a && isZInt b) || (cmpZ tgt b && isZInt a)
              in case (sn.instr, sn.src) of
                (InstAlu op, [a, b]) => if (op == AluEq || op == AluNe) && pair a b && dispatch 1 arms defR /= dispatch 0 arms defR then Just (dispatch (if op == AluEq then 0 else 1) arms defR) else Nothing
                _ => Nothing)
            _ => Nothing)
          okArg = \k, a => case a.argTy of
            TSum _ => all (\c => maybe False (stepped nMap nLim (\n => case (n.instr, n.src) of (InstField _ _ _, [p]) => Just p; _ => Nothing) a.argId) (nthList k c.src)) selfCalls
            TBig => maybe False (\nz => all (\c => rgnDescends rLim rMap c.home nz && maybe False (stepped nMap nLim (\n => case (n.instr, n.src) of (InstExtCall (BuiltinCall SymBigPred), [p]) => Just p; _ => Nothing) a.argId) (nthList k c.src)) selfCalls) (head' (mapMaybe (nzArmOf a.argId) fg.regions))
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

-- Inventory- and bounds-indexed peer slot; erased proof compiles to a bare Nat.
record FnSlot (0 fs : List FnGraph) (0 n : Nat) where
  constructor MkFnSlot
  slot : Nat
  0 inBounds : LT slot n
data CallEdge : (0 fs : List FnGraph) -> (0 n : Nat) -> Type where
  MissingCall, SelfCall : CallEdge fs n
  PeerCall : FnSlot fs n -> CallEdge fs n
data FnStatus = FnUnsafe | FnTrivial | FnReusable
data WorkerName = NameTaken | NameFresh String
record FnSummary (0 fs : List FnGraph) (0 n : Nat) where
  constructor MkFnSummary
  peers : List (FnSlot fs n)
  directCalls : List (UOpId, FnSlot fs n)
  hasSelf, hasNonPure, hasBar, nonTriv : Bool
slotOf : {0 fs : List FnGraph} -> (n : Nat) -> Nat -> Maybe (FnSlot fs n)
slotOf n i = case choose (i < n) of Left lt => Just (MkFnSlot i (ltOpReflectsLT i n lt)); Right _ => Nothing
indexInventoryST : (n : Nat) -> (fs : List FnGraph) -> (0 _ : length fs = n) -> ST s (STArray s n FnGraph, StrMap (FnSlot fs n), List (FnSlot fs n))
indexInventoryST n fs lenEq = newSTArray n (MkFnGraph "" TUnit rootId [] []) >>= (\arr => go arr 0 fs lenEq smEmpty []) where
  go : STArray s n FnGraph -> (i : Nat) -> (xs : List FnGraph) -> (0 ok : i + length xs = n) -> StrMap (FnSlot fs n) -> List (FnSlot fs n) -> ST s (STArray s n FnGraph, StrMap (FnSlot fs n), List (FnSlot fs n))
  go a _ [] _ m sl = pure (a, m, reverse sl)
  go a i (f :: xs) eq m sl = let 0 nxt = trans (plusSuccRightSucc i (length xs)) eq in let s = MkFnSlot i (replace {p = LTE (S i)} nxt (lteAddRight (S i))) in
    writeSTArray a s.slot {ok = s.inBounds} f >> go a (S i) xs nxt (smInsert f.fnName s m) (s :: sl)

reuseDominatedFnST : STArray s n FnStatus -> FnSummary fs n -> FnGraph -> ST s (Either VerifyError (FnGraph, Maybe (STSet UOpId s)))
reuseDominatedFnST status sm fg = do
  safeCalls@(_ :: _ :: _) <- ifST (case sm.directCalls of _ :: _ :: _ => True; _ => False) (filterListST (\(_, d) => map (\case FnUnsafe => False; _ => True) (readSTArray status d.slot {ok = d.inBounds})) sm.directCalls) (pure []) | _ => pure (Right (fg, Nothing))
  let cap = definitionCapacity fg; rLim = S (length fg.regions)
  nTbl <- loadNodeTblST fg.nodes; rTbl <- loadRgnTblST fg.regions; subst <- newSTTable cap; removed <- newSTBitSet cap; reuseCallee <- newSTTable cap
  forEachST safeCalls (\(u, d) => insertST reuseCallee u d)
  let argKey : UOpId -> ST s (Either UOpId ConstVal)
      argKey u = resolveSubstST cap.size subst u >>= (\ru => pure $ maybe (Left ru) (\nd => case nd.instr of InstConst cv => Right cv; _ => Left ru) !(lookupST nTbl ru))
      noBarrierSub : Nat -> RegionId -> ST s Bool
      noBarrierSub Z _ = pure False
      noBarrierSub (S k) rid = maybe (pure False) (\rn =>
        ifST !(allListST (\u => maybe (pure False) (\nd => case nd.instr of InstCall _ => containsST reuseCallee u; ins => pure (not (isDemandBarrier ins))) !(lookupST nTbl u)) rn.stmts)
          (ifST !(allListST (noBarrierSub k) (map snd rn.decls))
            (maybe (pure False) (\tn => case tn.instr of InstSwitch arms defR => allListST (noBarrierSub k) (defR :: map snd arms); ins => pure (not (isDemandBarrier ins))) !(lookupST nTbl rn.term))
            (pure False)) (pure False)) !(lookupST rTbl rid)
      walk : Nat -> RegionId -> List ((Nat, List (Either UOpId ConstVal), Ty), UOpId) -> ST s ()
      walk Z _ _ = pure ()
      walk (S k) rid avail0 = whenJustST !(lookupST rTbl rid) (\rn => do
        Right items <- pure (orderedSpine rn) | Left _ => pure ()
        (avEnd, declsRev) <- foldListST (\(av, ds), it => case it of
          Declare c => pure (av, c :: ds)
          Execute u => maybe (pure (av, ds)) (\nd => case nd.instr of
            InstCall _ => maybe (pure ([], ds)) (\callee : FnSlot fs n => do
              ks <- mapListST argKey nd.src; let key = (callee.slot, ks, nd.ty)
              case lookup key av of
                Just prev => insertST subst u prev >> setBitST removed u >> pure (av, ds)
                Nothing => pure ((key, u) :: av, ds)) !(lookupST reuseCallee u)
            ins => forEachST (childRegionsOfNode nd) (\c => walk k c []) >> pure (if isDemandBarrier ins then [] else av, ds)) !(lookupST nTbl u))
          (if isIsolatedKind rn.kind then [] else avail0, []) items
        let decls = reverse declsRev
        passJoin <- maybe (pure (const False)) (\tn => case tn.instr of
          InstSwitch arms defR => let targets = defR :: map snd arms in
            forEachST targets (\t => walk k t avEnd) >> map const (ifST (null decls || null avEnd) (pure False) (allListST (noBarrierSub k) targets))
          InstJump j => pure (== j)
          _ => pure (const False)) !(lookupST nTbl rn.term)
        forEachST decls (\c => whenJustST !(lookupST rTbl c) (\crn => walk k c (if crn.kind == RgnJoin && passJoin c then avEnd else []))))
  walk rLim fg.root []
  ifST !(isEmptyST removed) (pure (Right (fg, Nothing))) $ do
    nds <- mapListST (\nd => map (withNodeSrc nd) (remapSrcM (resolveSubstST cap.size subst) nd.src)) fg.nodes
    map (map (\fg1 => (fg1, Just removed))) (compactFnGraphCheckedST ({ nodes := nds } fg) removed !(newSTBitSet (regionCapacity fg)) (\_ => pure False))

shareSelfRecST : (Ty -> Bool) -> STArray s n FnStatus -> (String -> WorkerName) -> FnSlot fs n -> FnSummary fs n -> FnGraph -> Maybe (STSet UOpId s) -> ST s (Either VerifyError (FnGraph, Maybe FnGraph))
shareSelfRecST safe status checkName self sm fg mRemoved = do
  let skip = pureST {s} (the (Either VerifyError (FnGraph, Maybe FnGraph)) (Right (fg, Nothing)))
  Just root <- pure (if sm.hasSelf && not sm.hasBar && not (isSuffixOf "__d" fg.fnName) && not (hasUniqueSumParam fg) && acyclicTransfers fg
    then fastRootRegion fg >>= (\r => if any (\a => a.argMode == Unique || isStrictlyLinearTy a.argTy) r.args then Nothing else Just r) else Nothing) | Nothing => skip
  (True, True) <- foldListST (\(ok, r), d => map (\case FnUnsafe => (False, r); FnTrivial => (ok, r); FnReusable => (ok, True)) (readSTArray status d.slot {ok = d.inBounds})) (True, False) sm.peers | _ => skip
  callReus <- foldListST (\acc, (u, d) => ifST !(maybe (pure False) (\rm => testBitST rm u) mRemoved) (pure acc)
    (map (\s => (case s of FnReusable => d.slot /= self.slot; _ => False) :: acc) (readSTArray status d.slot {ok = d.inBounds}))) [] sm.directCalls
  let isSelf = \n => maybe False ((== fg.fnName) . (.callee)) (directCall n); selfCalls = filter isSelf fg.nodes
      nMap = SM.fromList (map (\n => (n.nodeId, n)) fg.nodes); rMap = SM.fromList (map (\r => (r.rgnId, r)) fg.regions)
      rLim = S (length fg.regions); nLim = S (length fg.nodes)
      invIds = mapMaybe (\(k, a) => if all (\sc => nthList k sc.src == Just a.argId) selfCalls then Just a.argId else Nothing) (zip [0 .. length root.args] root.args)
      invOp : Nat -> UOpId -> Bool
      invOp k u = elem u invIds || case k of Z => False; S j => maybe False (\n => isPureImmInstr n.instr && not (elem n.op [OpSwitch, OpJump, OpReturn, OpField]) && all (invOp j) n.src) (SM.lookup u nMap)
      domSelf = \c, sc => (sc.home == c.home && maybe False (\r => maybe False (\ci =>
        sc.nodeId == r.term || maybe False (> ci) (findStmtIdx sc.nodeId r.stmts)) (findStmtIdx c.nodeId r.stmts)) (SM.lookup c.home rMap))
        || (sc.home /= c.home && rgnDescends rLim rMap sc.home c.home)
      joinTarget = \c => SM.lookup c.home rMap >>= (\cr => SM.lookup cr.term nMap >>= (\tn => case tn.instr of
        InstJump jid => SM.lookup jid rMap >>= (\jr => jr.parent >>= (\jp =>
          if jr.kind == RgnJoin && null jr.decls && length (filter (\n => n.instr == InstJump jid) fg.nodes) >= 2 && rgnDescends rLim rMap c.home jp
             && all (\n => n.home /= jid || (null (childRegionsOfNode n) && n.op /= OpSwitch)) fg.nodes && any (\sc => sc.home == jid) selfCalls
            then Just (jr, tn.src) else Nothing))
        _ => Nothing))
      pick : List UOpNode -> List Bool -> Maybe (UOpNode, Maybe (RegionNode, List UOpId))
      pick (nd :: ns) (ok :: cs) = case nd.instr of
        InstCall _ => if ok && safe nd.ty && all (invOp nLim) nd.src && maybe False (\r => elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) (SM.lookup nd.home rMap)
          then (if any (domSelf nd) selfCalls then Just (nd, Nothing) else map (MkPair nd . Just) (joinTarget nd)) <|> pick ns cs else pick ns cs
        _ => pick ns (ok :: cs)
      pick _ _ = Nothing
  Just (c, mJoin) <- pure (pick fg.nodes callReus) | Nothing => skip
  NameFresh wName <- pure (checkName (fg.fnName ++ "__d")) | NameTaken => skip
  let (extra, wCap) = allot (definitionCapacity fg); retarget = \v, nd => if isSelf nd then retargetCall nd wName (nd.src ++ [v]) else nd
      wNodes = map (\nd => let n1 = retarget extra nd in withNodeSrc n1 (remapSrc (\u => if u == c.nodeId then extra else u) n1.src)) fg.nodes
      wRgns = map (\r => if r.rgnId == fg.root then { args $= (++ [MkBlockArg extra c.ty Owned]) } r else r) fg.regions
  wRm <- newSTBitSet wCap; setBitST wRm c.nodeId
  Right worker <- compactFnGraphCheckedST (MkFnGraph wName fg.retTy fg.root wNodes wRgns) wRm !(newSTBitSet (regionCapacity fg)) (\_ => pure False) | Left err => pure (Left err)
  case mJoin of
    Nothing => pure (Right ({ nodes $= map (\nd => if isSelf nd && domSelf c nd then retarget c.nodeId nd else nd) } fg, Just worker))
    Just (jr, jArgs) => do
      let jNodes = filter (\n => n.home == jr.rgnId) fg.nodes
          (idMap, end) = foldl (\(m, nxt), nd => let (u, rest) = allot nxt in (SM.insert nd.nodeId u m, rest)) (SM.fromList (zip (map argId jr.args) jArgs), definitionCapacity fg) jNodes
          sub = \u => fromMaybe u (SM.lookup u idMap)
          cloned = map (\nd => let nd' = relabelNode (sub nd.nodeId) c.home nd (remapSrc sub nd.src) in if isSelf nd then retargetCall nd' wName (nd'.src ++ [c.nodeId]) else nd') jNodes
          fgRgns = map (\r => if r.rgnId == c.home then { stmts $= (++ map sub jr.stmts), term := sub jr.term } r else r) fg.regions
      Just home <- pure (SM.lookup c.home rMap) | Nothing => pure (Left (ErrMissingRegion c.home))
      rmE <- newSTBitSet end; setBitST rmE home.term
      map (map (\fg1 => (fg1, Just worker))) (compactFnGraphCheckedST ({ nodes := fg.nodes ++ cloned, regions := fgRgns } fg) rmE !(newSTBitSet (regionCapacity fg)) (\_ => pure False))

runDemand : UIRModule -> Either VerifyError Demands
runDemand m0 with (length m0.fns) proof lenEq
  _ | n = do
    m1 <- if n == 0 then Right m0 else runST (\s => do
      let noSm = MkFnSummary {fs = m0.fns, n} [] [] False False False False
      (arr, fnIdx, slots) <- indexInventoryST {s} n m0.fns lenEq
      adj <- newSTIdTable n (the (List Nat) []); seenPeer <- newSTArray n (the Nat 0); sums <- newSTArray n noSm
      forEachST slots (\self => do
        fg <- readSTArray arr self.slot {ok = self.inBounds}
        (gpu, sm) <- foldListST (\(g, sm), nd => case directCall nd of
          Just ct => let add = \d : FnSlot m0.fns n => case ct.kind of DirectCall => ((nd.nodeId, d) ::); TailCall => id in
            case (if ct.callee == fg.fnName then SelfCall else maybe MissingCall PeerCall (smLookup ct.callee fnIdx)) of
              MissingCall => pure (g, { nonTriv := True, hasNonPure := True, hasBar := True } sm)
              SelfCall => pure (g, { nonTriv := True, hasSelf := True, directCalls $= add self } sm)
              PeerCall d => let s1 = { nonTriv := True, directCalls $= add d } sm in
                ifST (!(readSTArray seenPeer d.slot {ok = d.inBounds}) == S self.slot) (pure (g, s1)) (writeSTArray seenPeer d.slot {ok = d.inBounds} (S self.slot) >> pure (g, { peers $= (d ::) } s1))
          Nothing => pure (g || (case nd.instr of InstRange AxisGlobal _ => True; _ => False),
            { nonTriv $= (|| instructionOp nd.instr == OpSwitch), hasNonPure $= (|| not (isPureImmInstr nd.instr)), hasBar $= (|| isDemandBarrier nd.instr) } sm)) (False, noSm) fg.nodes
        writeIdTable adj self.slot (map (.slot) sm.peers); writeSTArray sums self.slot {ok = self.inBounds} ({ directCalls := if gpu then [] else sm.directCalls } sm))
      good <- filterListST !(closedSumsST reuseDeps (moduleTypeEnv m0) []) (map fst m0.sums)
      let keys = ranks id good; safe = reusableValTy (\sid => isJust (lookupKey sid keys))
      comps <- strongComponentsST adj; status <- newSTArray n FnUnsafe; anySafe <- newSTRef False; anyReus <- newSTRef False
      forEachST comps (\comp => case comp of
        [i] => whenJustST (slotOf {fs = m0.fns} n i) (\self => do
          fg <- readSTArray arr self.slot {ok = self.inBounds}; sm <- readSTArray sums self.slot {ok = self.inBounds}
          whenST (not sm.hasNonPure && safe fg.retTy && all (all (\a => a.argMode /= Unique && safe a.argTy) . (.args)) fg.regions && acyclicTransfers fg) $
            whenST (!(allListST (\d => map (\case FnUnsafe => False; _ => True) (readSTArray status d.slot {ok = d.inBounds})) sm.peers) && (not sm.hasSelf || strictlyDecreases fg))
              (writeSTArray status self.slot {ok = self.inBounds} (if sm.nonTriv then FnReusable else FnTrivial) >> writeSTRef anySafe True >> whenST sm.nonTriv (writeSTRef anyReus True)))
        _ => pure ())
      ifST (not !(readSTRef anySafe)) (pure (Right m0)) $ do
        hasReus <- readSTRef anyReus
        let checkName = \ws, nm => if nm /= "" && nm /= m0.entryName && nm /= "idris_main" && not (isLibraryRoot nm) && isNothing (smLookup nm fnIdx) && isNothing (smLookup nm ws) then NameFresh nm else NameTaken
        res <- foldListST (\st, self => case st of
          Left err => pure (Left err)
          Right (acc, extra, ws) => do
            fg <- readSTArray arr self.slot {ok = self.inBounds}; sm <- readSTArray sums self.slot {ok = self.inBounds}
            Right (fg1, mRm) <- reuseDominatedFnST status sm fg | Left err => pure (Left err)
            Right (fg2, mw) <- ifST (sm.hasSelf && hasReus) (shareSelfRecST safe status (checkName ws) self sm fg1 mRm) (pure (Right (fg1, Nothing))) | Left err => pure (Left err)
            pure (Right (fg2 :: acc, maybe extra (:: extra) mw, maybe ws (\w => smInsert w.fnName () ws) mw))) (Right (the (List FnGraph) [], the (List FnGraph) [], the (StrMap ()) smEmpty)) slots
        pure (map (\(acc, extra, _) => { fns := reverse acc ++ reverse extra } m0) res))
    let d@(Observed _ uses) = observeCalls m1
        zSums = SM.fromList (mapMaybe (\(sid, cs) => case cs of [[]] => Just (sid, ()); _ => Nothing) m1.sums)
    case mapMaybe (newtypeCandidate zSums) m1.sums of
      [] => Right d
      candidates => runST (\s => do
        tbl <- newSTRef {s} (SM.fromList candidates); pinnedRef <- newSTRef (the (List Nat) [])
        forEachST m1.fns (checkWrapperUsesST tbl pinnedRef d)
        pinReachableSumsST m1.sums !(readSTRef pinnedRef) tbl; active <- resolveWrappersST !(readSTRef tbl)
        ifST (null active) (pure (Right d)) $ do
          let sums' = mapMaybe (\(sid, cs) => if isJust (SM.lookup sid active) then Nothing else Just (sid, map (rewriteTyList active) cs)) m1.sums
          map (map (\fns' => Observed ({ sums := sums', fns := fns' } m1) uses)) (mapCheckedST (unboxFnST zSums active) m1.fns))

export
data WorkerInputs : {0 reg : RustRegistry} -> (0 base : VerifiedModule PhPostDefunc reg) -> Type where
  DerivedInputs : (demands : Demands) -> (0 derived : runDemand base.mod = Right demands) -> WorkerInputs base
export workerDemands : WorkerInputs base -> Demands
workerDemands (DerivedInputs d _) = d
export discoverDemands : (base : VerifiedModule PhPostDefunc reg) -> Either VerifyError (WorkerInputs base)
discoverDemands base with (runDemand base.mod) proof ok
  _ | Left err = Left err
  _ | Right d = Right (DerivedInputs d ok)
