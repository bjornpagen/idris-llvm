-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Whole-program call observations, acyclic newtype unboxing, and sound
||| dominated / first-demand pure-call reuse backed by UOp effect facts.
module UOp.Pass.Demand

import Data.Either
import Data.Maybe
import Data.Nat
import Data.SortedMap as SM
import Data.List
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
  ns <- foldListST (\acc, n => ifST !(keep n.nodeId) (pure (!(lookupOrST edits.changes n.nodeId n) :: acc)) (pure acc)) [] f.nodes
  rs <- mapListST (\r => map (retainBindings r) (filterListST keep r.stmts)) f.regions
  pure (Just ({ nodes := reverse ns, regions := rs } f))

record Uses where
  constructor Seen
  outside : Nat
  fixed, observesReturn : Bool

-- Rows belong to the graph they counted, even across an ABI-only change.
callUses : UIRModule -> FnFacts Uses
export data Demands : Type where
  Observed : (m : UIRModule) -> (rows : FnFacts Uses) -> (0 exact : rows = callUses m) -> Demands
export demandProgram : Demands -> UIRModule
demandProgram (Observed m _ _) = m
usesOf : Demands -> FnId -> Uses
usesOf (Observed _ uses _) = factAt uses
export externalCalls : Demands -> FnId -> Nat
externalCalls d fn = (usesOf d fn).outside
export privateBoundary : Demands -> FnId -> Bool
privateBoundary d fn = not (usesOf d fn).fixed
export canInferBorrow : Demands -> FnId -> Bool
canInferBorrow = privateBoundary
export canStripParams : Demands -> FnId -> Bool
canStripParams d fn = privateBoundary d fn && externalCalls d fn /= 0
export uniqueSumArg : BlockArg -> Bool
uniqueSumArg = isJust . uniqueSumId
export hasUniqueSumParam : FnGraph -> Bool
hasUniqueSumParam g = let root = promisedSum g in any (any (isJust . root) . (.args)) g.regions
export soleConsumer : Demands -> FnId -> Bool
soleConsumer d fn = let uses = usesOf d fn in uses.outside == 1 && not (uses.fixed || uses.observesReturn)

callUses m = runST (\s => do
  uses <- newSTIdTable {s} m.nextFn (Seen 0 False False)
  forEachST m.fns (\f => do
    whenST (exposedRoot m.entry f) (modifyIdTable uses f.fnId { fixed := True, observesReturn := True })
    forEachST f.nodes (\n => case n.instr of
      InstCall fn => modifyIdTable uses fn (if fn == f.fnId then { observesReturn := True } else { outside $= S })
      InstTailCall fn => unlessST (fn == f.fnId) (modifyIdTable uses fn { outside $= S, observesReturn := True })
      _ => pure ()))
  rows <- mapListST (\f => map (f.fnId,) (readIdTable uses f.fnId)) m.fns
  pure (factsFrom (Seen 0 True True) m.nextFn (mapMaybe (\(fn, row) => map (fn,) row) rows)))

-- Inspecting a graph grants neither a promotion nor a program revision.
export observeCalls : UIRModule -> Demands
observeCalls m = Observed m (callUses m) Refl

export data DemandPlan : (0 imports : RustRegistry) -> Type where
  Measured : (p : Program PhPostDefunc imports) -> (d : Demands) ->
             (0 exact : demandProgram d = programModule p) -> DemandPlan imports
export plannedProgram : DemandPlan imports -> Program PhPostDefunc imports
plannedProgram (Measured p _ _) = p
export plannedDemands : DemandPlan imports -> Demands
plannedDemands (Measured _ d _) = d
export
0 plannedGraph : (r : DemandPlan imports) -> demandProgram (plannedDemands r) = programModule (plannedProgram r)
plannedGraph (Measured _ _ exact) = exact

measure : Program PhPostDefunc imports -> DemandPlan imports
measure p = Measured p (observeCalls (programModule p)) Refl

export
data PromotedCalls : (0 imports : RustRegistry) -> Type where
  FromPromotion : (d : Demands) -> (0 ok : LinkedProof PhPostArrays imports (demandProgram d)) -> PromotedCalls imports

export afterPromotion : Promotion imports input -> PromotedCalls imports
afterPromotion p = FromPromotion (observeCalls p.promoted) (promotionOk p)
export originalCalls : PromotedCalls imports -> Demands
originalCalls (FromPromotion d _) = d
export
0 promotedGraph : (p : Promotion imports input) -> demandProgram (originalCalls (afterPromotion p)) = p.promoted
promotedGraph p = Refl

-- Acyclic single-constructor newtype unboxing.
record WrapperInfo where
  constructor MkWrapperInfo
  keepIdx : Nat
  targetTy : Ty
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

pinReachableSumsST : List (Nat, List (List Ty)) -> List Nat -> STRef s Wrappers -> ST s ()
pinReachableSumsST sums seeds tbl = unlessST (null seeds) $ do
  rows <- fromListSTVec sums
  wl <- newVisitWorklist (length sums)
  let slots = ranks fst sums
      visit = \xs => pushAllWorklist wl (mapMaybe (flip lookupKey slots) xs)
  visit seeds
  drainVisitOnce wl (\i => whenJustST !(readSTVec rows i) (\(sid, cs) =>
    modifySTRef tbl (SM.delete sid) >> forEachST cs (\fs => visit (collectSumIdsList fs []))))

wrapperSafe : Instruction -> Bool
wrapperSafe (InstCon _ _ FreshCell) = True
wrapperSafe (InstAlloc AllocIORef) = True
wrapperSafe (InstAlloc AllocBuffer) = True
wrapperSafe (InstAlloc AllocBuilder) = True
wrapperSafe ins = elem (instructionOp ins)
  [ OpField, OpTag, OpWhere, OpCall, OpTailCall, OpReturn, OpJump
  , OpArrayBuild, OpArrayIndex, OpArrayView, OpArrayUpdate, OpLoad, OpStore, OpExchange, OpMemoDelay, OpMemoForce ]

checkWrapperUsesST : STRef s Wrappers -> STRef s (List Nat) -> DemandPlan imports -> ST s ()
checkWrapperUsesST tbl pinnedRef plan = let d = plannedDemands plan in forEachST (demandProgram d).fns $ \fg => do
  unlessST (canInferBorrow d fg.fnId) $
    modifySTRef pinnedRef (collectSumIds fg.retTy (collectSumIdsList (map fst fg.params) []) ++)
  forPromisedSumsST fg (\sid => modifySTRef tbl (SM.delete sid))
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
  (arr, adj, comps) <- orderedSumsST (SM.toList raw) (\info => collectSumIds info.targetTy [])
  foldListST (\active, comp => do
    [i] <- pure comp | _ => pure active
    False <- elem i <$> readIdTableOr adj i [] | True => pure active
    Just (sid, info) <- readSTVec arr i | Nothing => pure active
    let target = rewriteTy active info.targetTy
    pure (if not (elem sid (collectSumIds target [])) && target /= TUnit && slotElementOk RetainSlot target
          then SM.insert sid ({ targetTy := target } info) active else active)) SM.empty comps

unboxFnST : SM.SortedMap Nat () -> Wrappers -> FnGraph -> ST s (Either VerifyError FnGraph)
unboxFnST zSums tbl fg = do
  -- A tag or projection has a typed source among the body's definitions.
  -- Field results already have the exact type at their declared ordinal.
  let selected = \sid => isJust (SM.lookup sid tbl)
      touches = \t => isNothing (inspectTy (Undeclared (const True)) (\sid, _ => toMaybe (not (selected sid)) ()) t ())
  ifST (not (touches fg.retTy || any (any (touches . argTy) . (.args)) fg.regions || any (touches . (.ty)) fg.nodes)) (pure (Right fg)) $ do
    let cap = definitionCapacity fg
        typed = { retTy := rewriteTy tbl fg.retTy, regions := map (\r => { args $= map (\a => { argTy $= rewriteTy tbl } a) } r) fg.regions } fg
    defs <- definitionTableST fg; subst <- newSTTable cap; removed <- newSTBitSet cap; unsched <- newSTBitSet cap; constRepl <- newSTTable cap
    let alias = \u, x => insertST subst u x >> setBitST removed u
    forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
      (InstCon sid 0 FreshCell, srcs) => whenJustST (SM.lookup sid tbl >>= (\i => nthList i.keepIdx srcs)) (alias nd.nodeId)
      (InstField sid 0 fidx, [x]) => whenJustST (SM.lookup sid tbl) (\info => ifST (fidx == info.keepIdx) (alias nd.nodeId x)
        (whenJustST (zeroConstOf zSums nd.ty) (\cv => setBitST unsched nd.nodeId >> insertST constRepl nd.nodeId cv)))
      (InstTag, [p]) => whenJustST !(lookupST defs p) (\d => case defTy d of
        TSum sid => whenST (selected sid) (setBitST unsched nd.nodeId >> insertST constRepl nd.nodeId (CBits W32 Unsigned 0)); _ => pure ())
      _ => pure ())
    emptyRm <- isEmptyST removed; emptyUn <- isEmptyST unsched
    nds <- mapListST (\nd => case !(lookupST constRepl nd.nodeId) of
      Just cv => pure (mkPureNode nd.nodeId (constTy cv) nd.home [] (InstConst cv)).node
      Nothing => map (withNodeTyAndSrc (rewriteTy tbl nd.ty) nd) (ifST emptyRm (pure (sameSrc nd.src)) (remapSrcM (resolveSubstST cap.size subst) nd.src))) fg.nodes
    let out = { nodes := nds } typed
    ifST (emptyRm && emptyUn) (pure (Right out)) $ compactFnGraphCheckedST out removed !(newSTBitSet (regionCapacity fg)) (testBitST unsched)

export
immutableValuesST : UIRModule -> ST s (Ty -> Bool)
immutableValuesST m = do
  let reuseDeps = \sm => inspectSum (FirstOrder SharedCall) (\sid, ids => Just (sid :: ids)) sm []
  good <- filterListST !(closedSumsST reuseDeps (moduleTypeEnv m) []) (map fst m.sums)
  let keys = ranks id good
  pure (\t => isJust (inspectTy (FirstOrder SharedCall) (\sid, _ => () <$ lookupKey sid keys) t ()))

export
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
withinScope : Nat -> SM.SortedMap RegionId RegionNode -> (RegionNode -> Bool) -> RegionId -> Bool
withinScope Z _ _ _ = False
withinScope (S k) rows hit cur = case SM.lookup cur rows of
  Nothing => False
  Just r => hit r || (not (isIsolatedKind r.kind) && maybe False (withinScope k rows hit) r.parent)

strictlyDecreases : FnGraph -> Bool
strictlyDecreases fg = maybe False checkRoot (fastRootRegion fg)
  where
    stepped : SM.SortedMap UOpId UOpNode -> Nat -> (UOpNode -> Maybe UOpId) -> UOpId -> UOpId -> Bool
    stepped nm k step tgt u = case k of Z => False; S j => maybe False (\p => p == tgt || stepped nm j step tgt p) (SM.lookup u nm >>= step)
    checkRoot : RegionNode -> Bool
    checkRoot root =
      let nMap = SM.fromList (map (\n => (n.nodeId, n)) fg.nodes); rMap = SM.fromList (map (\r => (r.rgnId, r)) fg.regions)
          nLim = S (length fg.nodes); rLim = S (length fg.regions)
          selfCalls = filter (\n => maybe False ((== fg.fnId) . (.callee)) (directCall n)) fg.nodes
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
            TBig => maybe False (\nz => all (\c => withinScope rLim rMap ((== nz) . (.rgnId)) c.home && maybe False (stepped nMap nLim (\n => case (n.instr, n.src) of (InstExtCall (BuiltinCall SymBigPred), [p]) => Just p; _ => Nothing) a.argId) (nthList k c.src)) selfCalls) (head' (mapMaybe (nzArmOf a.argId) fg.regions))
            _ => False
      in not (null selfCalls) && any (uncurry okArg) (zip [0 .. length root.args] root.args)

data FnStatus = FnUnsafe | FnTrivial | FnReusable
record FnSummary where
  constructor MkFnSummary
  peers : List FnId
  directCalls : List (UOpId, FnId)
  hasSelf, hasNonPure, nonTriv : Bool
Statuses : Type -> Type
Statuses s = STIdTable FnId s FnStatus
statusOf : Statuses s -> FnId -> ST s FnStatus
statusOf status fn = fromMaybe FnUnsafe <$> readIdTable status fn
isSafe : Statuses s -> FnId -> ST s Bool
isSafe status fn = map (\case FnUnsafe => False; FnTrivial => True; FnReusable => True) (statusOf status fn)

-- The first reusable call identifies a run of available values. A
-- barrier ends it and no later call can have the same definition id.
-- In a linked monomorphic program the callee fixes the result type.
Available : Type
Available = (UOpId, SM.SortedMap (FnId, List (Either UOpId ConstVal)) UOpId)

reuseDominatedFnST : Statuses s -> FnSummary -> FnGraph -> ST s (Either VerifyError (Maybe FnGraph))
reuseDominatedFnST status sm fg = do
  safeCalls@(_ :: _ :: _) <- ifST (case sm.directCalls of _ :: _ :: _ => True; _ => False) (filterListST (isSafe status . snd) sm.directCalls) (pure []) | _ => pure (Right Nothing)
  let cap = definitionCapacity fg; rLim = S (length fg.regions)
  joins <- newSTTable {a = Available} (regionCapacity fg)
  nTbl <- loadNodeTblST fg.nodes; rTbl <- loadRgnTblST fg.regions; subst <- newSTTable cap; removed <- newSTBitSet cap; reusable <- newSTBitSet cap
  forEachST safeCalls (setBitST reusable . fst)
  let argKey : UOpId -> ST s (Either UOpId ConstVal)
      argKey u = resolveSubstST cap.size subst u >>= (\ru => pure $ maybe (Left ru) (\nd => case nd.instr of InstConst cv => Right cv; _ => Left ru) !(lookupST nTbl ru))
      walk : Nat -> RegionId -> Maybe Available -> ST s ()
      walk Z _ _ = pure ()
      walk (S k) rid avail0 = whenJustST !(lookupST rTbl rid) (\rn => do
        Right items <- pure (orderedSpine rn) | Left _ => pure ()
        (avEnd, declsRev) <- foldListST (\(av, ds), it => case it of
          Declare c => whenJustST av (insertST joins c) >> pure (av, c :: ds)
          Execute u => maybe (pure (av, ds)) (\nd => case nd.instr of
            InstCall fn => ifST (not !(testBitST reusable u)) (pure (Nothing, ds)) $ do
              ks <- mapListST argKey nd.src
              let (first, values) = fromMaybe (u, SM.empty) av
              case SM.lookup (fn, ks) values of
                Just prev => insertST subst u prev >> setBitST removed u >> pure (av, ds)
                Nothing => pure (Just (first, SM.insert (fn, ks) u values), ds)
            ins => forEachST (childRegionsOfNode nd) (\c => walk k c Nothing) >> pure (if isPureImmInstr ins then av else Nothing, ds)) !(lookupST nTbl u))
          (if isIsolatedKind rn.kind then Nothing else avail0, []) items
        -- Each jump can only withdraw the declaration's own prefix.
        -- A sibling may jump only to an earlier declaration, so visit
        -- later siblings first. Loops never inherit a previous run.
        whenJustST !(lookupST nTbl rn.term) $ \tn => case tn.instr of
          InstSwitch arms d => forEachST (switchTargets arms d) (\t => walk k t avEnd)
          InstJump j => whenJustST !(lookupST joins j) $ \(first, _) =>
            unlessST (map fst avEnd == Just first) (deleteST joins j)
          _ => pure ()
        forEachST declsRev (\c => whenJustST !(lookupST rTbl c) (\crn =>
          walk k c !(ifST (crn.kind == RgnJoin) (lookupST joins c) (pure Nothing)))))
  walk rLim fg.root Nothing
  ifST !(isEmptyST removed) (pure (Right Nothing)) $ do
    nds <- mapListST (\nd => map (withNodeSrc nd) (remapSrcM (resolveSubstST cap.size subst) nd.src)) fg.nodes
    map (map Just) (compactFnGraphCheckedST ({ nodes := nds } fg) removed !(newSTBitSet (regionCapacity fg)) (\_ => pure False))

shareSelfRecST : (Ty -> Bool) -> Statuses s -> (FnId -> String) -> STRef s (Bound Functions) -> STVec s FnGraph -> FnSummary -> FnGraph ->
                 ST s (Either VerifyError (Maybe FnGraph))
shareSelfRecST safe status nameFor next workers sm fg = do
  let skip = pureST {s} (the (Either VerifyError (Maybe FnGraph)) (Right Nothing))
  Just root <- pure (if not sm.hasNonPure && not (hasUniqueSumParam fg) && acyclicTransfers fg
    then fastRootRegion fg >>= (\r => if any (\a => a.argMode == Unique || isStrictlyLinearTy a.argTy) r.args then Nothing else Just r) else Nothing) | Nothing => skip
  True <- allListST (isSafe status) sm.peers | False => skip
  invariant <- newSTTable (definitionCapacity fg)
  let isSelf = \n => maybe False ((== fg.fnId) . (.callee)) (directCall n); selfCalls = filter isSelf fg.nodes
      nMap = SM.fromList (map (\n => (n.nodeId, n)) fg.nodes); rMap = SM.fromList (map (\r => (r.rgnId, r)) fg.regions)
      rLim = S (length fg.regions); nLim = S (length fg.nodes)
      -- One decision per definition, including failed demands. Re-entering
      -- a pending definition cannot justify sharing a recursive value.
      invOp : Nat -> UOpId -> ST s Bool
      invOp Z _ = pure False
      invOp (S j) u = do
        Nothing <- lookupST invariant u | Just ok => pure ok
        insertST invariant u False
        Just n <- pure (SM.lookup u nMap) | Nothing => pure False
        True <- pure (isPureImmInstr n.instr && not (elem n.op [OpSwitch, OpJump, OpReturn, OpField])) | False => pure False
        True <- allListST (invOp j) n.src | False => pure False
        insertST invariant u True >> pure True
      -- An arm inherits the exit. A label inherits only the statements
      -- before its declaration, even if the jump occurs after the call.
      domSelf : UOpNode -> UOpNode -> Bool
      domSelf c sc = fromMaybe False $ do
        r <- SM.lookup c.home rMap
        i <- findStmtIdx c.nodeId r.stmts
        let sees : RegionNode -> Bool
            sees b = b.parent == Just c.home && (b.kind == RgnSwitchArm ||
              any (\(pos, j) => j == b.rgnId && i < pos) r.decls)
        pure (if sc.home == c.home then sc.nodeId == r.term || maybe False (> i) (findStmtIdx sc.nodeId r.stmts)
              else withinScope rLim rMap sees sc.home)
      joinTarget = \c => SM.lookup c.home rMap >>= (\cr => SM.lookup cr.term nMap >>= (\tn => case tn.instr of
        InstJump jid => SM.lookup jid rMap >>= (\jr => jr.parent >>= (\jp =>
          if jr.kind == RgnJoin && null jr.decls && count (\n => n.instr == InstJump jid) fg.nodes >= 2 && withinScope rLim rMap ((== jp) . (.rgnId)) c.home
             && all (\n => n.home /= jid || (null (childRegionsOfNode n) && n.op /= OpSwitch)) fg.nodes && any (\sc => sc.home == jid) selfCalls
            then Just (jr, tn.src) else Nothing))
        _ => Nothing))
      -- Compaction may renumber calls. Consult the actual callee of the
      -- surviving occurrence, never a parallel mask in pre-edit order.
      pick : List UOpNode -> ST s (Maybe (UOpNode, Maybe (RegionNode, List UOpId)))
      pick [] = pure Nothing
      pick (nd :: ns) = do
        InstCall d <- pure nd.instr | _ => pick ns
        FnReusable <- statusOf status d | _ => pick ns
        True <- pure (d /= fg.fnId && safe nd.ty && maybe False (\r => elem r.kind [RgnFnBody, RgnSwitchArm, RgnJoin]) (SM.lookup nd.home rMap)) | False => pick ns
        True <- allListST (invOp nLim) nd.src | False => pick ns
        if any (domSelf nd) selfCalls then pure (Just (nd, Nothing)) else
          maybe (pick ns) (\j => pure (Just (nd, Just j))) (joinTarget nd)
  forEachST root.args (\a => insertST invariant a.argId True)
  forEachST selfCalls (\sc => forEachST (zip root.args sc.src) (\(a,u) =>
    whenST (u /= a.argId) (insertST invariant a.argId False)))
  Just (c, mJoin) <- pick fg.nodes | Nothing => skip
  writer <- allotST next
  let (extra, wCap) = allot (definitionCapacity fg); retarget = \v, nd => if isSelf nd then retargetCall nd writer (nd.src ++ [v]) else nd
      wNodes = map (\nd => let n1 = retarget extra nd in withNodeSrc n1 (remapSrc (\u => if u == c.nodeId then extra else u) n1.src)) fg.nodes
      wRgns = map (\r => if r.rgnId == fg.root then { args $= (++ [MkBlockArg extra c.ty Owned]) } r else r) fg.regions
  wRm <- newSTBitSet wCap; setBitST wRm c.nodeId
  Right worker <- compactFnGraphCheckedST (MkFnGraph writer (nameFor writer) fg.retTy fg.root wNodes wRgns) wRm !(newSTBitSet (regionCapacity fg)) (\_ => pure False) | Left err => pure (Left err)
  _ <- pushSTVec workers worker
  case mJoin of
    Nothing => pure (Right (Just ({ nodes $= map (\nd => if isSelf nd && domSelf c nd then retarget c.nodeId nd else nd) } fg)))
    Just (jr, jArgs) => do
      let jNodes = filter (\n => n.home == jr.rgnId) fg.nodes
          (idMap, end) = foldl (\(m, nxt), nd => let (u, rest) = allot nxt in (SM.insert nd.nodeId u m, rest)) (SM.fromList (zip (map argId jr.args) jArgs), definitionCapacity fg) jNodes
          sub = \u => fromMaybe u (SM.lookup u idMap)
          cloned = map (\nd => let nd' = relabelNode (sub nd.nodeId) c.home nd (remapSrc sub nd.src) in if isSelf nd then retargetCall nd' writer (nd'.src ++ [c.nodeId]) else nd') jNodes
          fgRgns = map (\r => if r.rgnId == c.home then { stmts $= (++ map sub jr.stmts), term := sub jr.term } r else r) fg.regions
      Just home <- pure (SM.lookup c.home rMap) | Nothing => pure (Left (ErrMissingRegion c.home))
      rmE <- newSTBitSet end; setBitST rmE home.term
      map (map Just) (compactFnGraphCheckedST ({ nodes := fg.nodes ++ cloned, regions := fgRgns } fg) rmE !(newSTBitSet (regionCapacity fg)) (\_ => pure False))

export
discoverDemands : (0 src : SourceGraph hw registry) -> (imports : RustRegistry) ->
                  {auto 0 same : registry = imports} -> (FnId -> String) -> (p : Program PhPostDefunc imports) ->
                  (0 linked : LinkedProof PhPostDefunc imports (programModule p)) ->
                  Either VerifyError (Change src Nothing PhPostDefunc PhPostDefunc (programModule p)
                    (\(r : DemandPlan imports) => programModule (plannedProgram r)))
discoverDemands src imports nameFor p0 _ = do
    let m0 = programModule p0
        idle : (p : Program PhPostDefunc imports) -> Change src Nothing PhPostDefunc PhPostDefunc (programModule p)
                 (\(r : DemandPlan imports) => programModule (plannedProgram r))
        idle p = Pass.Revised (measure p) unchanged
    retained@(Pass.Revised result sharing) <- runST (\s => do
      let noSm = MkFnSummary [] [] False False False
      adj <- newSTIdTable {s} m0.nextFn (the (List FnId) []); lastCaller <- newSTIdTable m0.nextFn (the (Maybe FnId) Nothing); sums <- newSTIdTable m0.nextFn noSm
      forEachST m0.fns (\fg => do
        let self = fg.fnId
        sm <- foldListST (\sm, nd => case directCall nd of
          Just ct =>
            let s0 = { nonTriv := True, directCalls $= case ct.kind of DirectCall => ((nd.nodeId, ct.callee) ::); TailCall => id } sm
            in if ct.callee == self then pure ({ hasSelf := True } s0) else do
              known <- readIdTable lastCaller ct.callee
              ifST (known == Just (Just self)) (pure s0)
                (writeIdTable lastCaller ct.callee (Just self) >> pure ({ peers $= (ct.callee ::) } s0))
          Nothing => pure
            ({ nonTriv $= (|| instructionOp nd.instr == OpSwitch), hasNonPure $= (|| not (isPureImmInstr nd.instr)) } sm)) noSm fg.nodes
        writeIdTable adj self sm.peers; writeIdTable sums self (if isGpuKernelFn fg then { directCalls := [] } sm else sm))
      safe <- immutableValuesST m0
      comps <- idComponentsST adj; status <- newSTIdTable m0.nextFn FnUnsafe; anySafe <- newSTRef False; anyReus <- newSTRef False
      bodies <- indexFnsST m0
      forEachST comps (\comp => case comp of
        [self] => whenJustST !(lookupST bodies self) (\fg => whenJustST !(readIdTable sums self) (\sm =>
          whenST (not sm.hasNonPure && safe fg.retTy && all (all (\a => a.argMode /= Unique && safe a.argTy) . (.args)) fg.regions && acyclicTransfers fg) $
            whenST (!(allListST (isSafe status) sm.peers) && (not sm.hasSelf || strictlyDecreases fg))
              (writeIdTable status self (if sm.nonTriv then FnReusable else FnTrivial) >> writeSTRef anySafe True >> whenST sm.nonTriv (writeSTRef anyReus True))))
        _ => pure ())
      ifST (not !(readSTRef anySafe)) (pure (Right (idle p0))) $ do
        hasReus <- readSTRef anyReus
        next <- newSTRef m0.nextFn; workers <- newSTVec 4
        Right rows <- mapCheckedST (\f => do
          let fg = f.graph
          sm <- fromMaybe noSm <$> readIdTable sums fg.fnId
          Right edit <- reuseDominatedFnST status sm fg | Left err => pure (Left err)
          Right worker <- ifST (sm.hasSelf && hasReus && not (null sm.directCalls))
            (shareSelfRecST safe status nameFor next workers sm (fromMaybe fg edit)) (pure (Right Nothing))
            | Left err => pure (Left err)
          pure (Right (maybe (Left f) Right (worker <|> edit)))) p0.bodies | Left err => pure (Left err)
        -- Only a retained body keeps its checks. No edits means the exact input.
        ifST (all isLeft rows) (pure (Right (idle p0))) $ do
          extra <- toListSTVec workers; end <- readSTRef next
          pure (Right (Pass.Revised (measure (withBodies p0 end (map (either id fresh) rows ++ map fresh extra))))))
    let m1 = demandProgram (plannedDemands result)
        0 counted : Revision src Nothing PhPostDefunc PhPostDefunc m0 (demandProgram (plannedDemands result))
        counted = rewrite plannedGraph result in sharing
        zSums = SM.fromList (mapMaybe (\(sid, cs) => case cs of [[]] => Just (sid, ()); _ => Nothing) m1.sums)
    case mapMaybe (newtypeCandidate zSums) m1.sums of
      [] => Right retained
      candidates => runST (\s => do
        tbl <- newSTRef {s} (SM.fromList candidates); pinnedRef <- newSTRef (the (List Nat) [])
        checkWrapperUsesST tbl pinnedRef result
        pinReachableSumsST m1.sums !(readSTRef pinnedRef) tbl; active <- resolveWrappersST !(readSTRef tbl)
        ifST (null active) (pure (Right retained)) $ do
          let sums' = mapMaybe (\(sid, cs) => if isJust (SM.lookup sid active) then Nothing else Just (sid, map (rewriteTyList active) cs)) m1.sums
          fns' <- mapCheckedST (unboxFnST zSums active) m1.fns
          pure (fns' >>= \fs => map (\p => Pass.Revised (measure p) (compose counted))
                  (openProgram PhPostDefunc imports ({ sums := sums', fns := fs } m1))))
