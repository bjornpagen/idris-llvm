-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A single representation choice across the declarations, workers and callers of one world.
module UOp.Pass.Carrier

import Data.DPair
import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncGraph
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.TailLoop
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

-- Propagate rejected fields back to their containers once, including
-- across cycles. Only promotion also seeds the Unique ABI boundaries.
export closedSumsST : (SumMeta -> Maybe (List Nat)) -> TypeEnv -> List FnGraph -> ST s (Nat -> ST s Bool)
closedSumsST dependencies env fns = do
  let cap = length env.sums
      keys = ranks (.sumId) env.sums
  outer <- newSTNatMap cap
  blockedSeeds <- newSTVec 16
  let forbid : Nat -> ST s ()
      forbid i = ignore (pushSTVec blockedSeeds i)
      register : Nat -> SumMeta -> ST s Nat
      register i sm = do
        case dependencies sm of
          Nothing => forbid i
          Just deps => forEachST deps $ \sid => case lookupKey sid keys of
            Nothing => forbid i
            Just j => consNatMap outer j i
        pure (S i)
  _ <- foldListST register 0 env.sums
  forEachST fns $ \f => forPromisedSumsST f (\sid => whenJustST (lookupKey sid keys) forbid)
  seeds <- toListSTVec blockedSeeds
  res <- visitOnceCheckedST cap seeds (\i => lookupNatMapOr outer i [])
  pure $ case res of
    Left _ => \_ => pure False
    Right denied => \sid => maybe (pure False) (\i => map not (memberVisited denied i)) (lookupKey sid keys)

record Uses where
  constructor Seen
  outside : Nat
  fixed, observesReturn : Bool

callUses : UIRModule -> FnFacts Uses

export
data Demands : Type where
  Observed : (m : UIRModule) -> (rows : FnFacts Uses) -> (0 exact : rows = callUses m) -> Demands
export demandProgram : Demands -> UIRModule
demandProgram (Observed m _ _) = m
usesOf : Demands -> FnId -> Uses
usesOf (Observed _ uses _) = factAt uses
export externalCalls : Demands -> FnId -> Nat; externalCalls d fn = (usesOf d fn).outside
export privateBoundary : Demands -> FnId -> Bool; privateBoundary d fn = not (usesOf d fn).fixed
export canInferBorrow : Demands -> FnId -> Bool; canInferBorrow = privateBoundary
export canStripParams : Demands -> FnId -> Bool; canStripParams d fn = privateBoundary d fn && externalCalls d fn /= 0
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

export
0 callsGraph : (m : UIRModule) -> demandProgram (observeCalls m) = m
callsGraph _ = Refl

zeroConstOf : SM.SortedMap Nat () -> Ty -> Maybe ConstVal
zeroConstOf _ TUnit = Just CUnit
zeroConstOf zSums (TSum zsid) = if isJust (SM.lookup zsid zSums) then Just (CAtom zsid 0) else Nothing
zeroConstOf _ _ = Nothing

-- A retained field is the only field whose value cannot be reconstructed.
-- A candidate never loses its original position as nested sums are resolved.
data Payload : (0 zeros : SM.SortedMap Nat ()) -> List Ty -> Nat -> Ty -> Type where
  TakeField : (0 live : isJust (zeroConstOf zs t) = False) ->
              (0 legal : slotElementOk RetainSlot t = True) ->
              (0 rest : all (Data.Maybe.isJust . zeroConstOf zs) ts = True) ->
              Payload zs (t :: ts) 0 t
  SkipField : (0 erased : isJust (zeroConstOf zs t) = True) ->
              Payload zs ts i u -> Payload zs (t :: ts) (S i) u

0 selectedField : Payload zs ts i t -> listNth i ts = Just t
selectedField (TakeField _ _ _) = Refl
selectedField (SkipField _ more) = selectedField more

0 payloadLegal : Payload zs ts i t -> slotElementOk RetainSlot t = True
payloadLegal (TakeField _ legal _) = legal
payloadLegal (SkipField _ more) = payloadLegal more

record Choice (0 zs : SM.SortedMap Nat ()) (0 ts : List Ty) where
  constructor Pick
  index : Nat
  ty : Ty
  0 position : Payload zs ts index ty

findSole : (zs : SM.SortedMap Nat ()) -> (ts : List Ty) -> Maybe (Choice zs ts)
findSole _ [] = Nothing
findSole zs (t :: ts) = case decideBool (isJust (zeroConstOf zs t)) of
  IsTrue erased => do
    Pick i u more <- findSole zs ts
    pure (Pick (S i) u (SkipField erased more))
  IsFalse live => case decideBool (slotElementOk RetainSlot t) of
    IsFalse _ => Nothing
    IsTrue legal => case decideBool (all (Data.Maybe.isJust . zeroConstOf zs) ts) of
      IsTrue rest => Just (Pick 0 t (TakeField live legal rest))
      IsFalse _ => Nothing

record WrapperInfo (0 zs : SM.SortedMap Nat ()) where
  constructor MkWrapperInfo
  0 fields : List Ty
  0 original : Ty
  keepIdx : Nat
  targetTy : Ty
  0 payload : Payload zs fields keepIdx original
  0 projection : listNth keepIdx fields = Just original
  0 legalTarget : slotElementOk RetainSlot targetTy = True

Wrappers : (0 zs : SM.SortedMap Nat ()) -> Type
Wrappers zs = SM.SortedMap Nat (WrapperInfo zs)

newtypeCandidate : (zs : SM.SortedMap Nat ()) -> (Nat, List (List Ty)) -> Maybe (Nat, WrapperInfo zs)
newtypeCandidate zs (sid, [fs]) = do
  Pick i t site <- findSole zs fs
  pure (sid, MkWrapperInfo fs t i t site (selectedField site) (payloadLegal site))
newtypeCandidate _ _ = Nothing

mutual
  rewriteTy : Wrappers zs -> Ty -> Ty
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
  rewriteTyList : Wrappers zs -> List Ty -> List Ty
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

unboxFnST : (zSums : SM.SortedMap Nat ()) -> Wrappers zSums -> FnGraph -> ST s (Either VerifyError FnGraph)
unboxFnST zSums tbl fg = do
  let selected = \sid => isJust (SM.lookup sid tbl)
      touches = \t => isNothing (inspectTy (Undeclared (const True)) (\sid, _ => toMaybe (not (selected sid)) ()) t ())
  if not (touches fg.retTy || any (any (touches . argTy) . (.args)) fg.regions || any (touches . (.ty)) fg.nodes) then pure (Right fg) else do
    let cap = definitionCapacity fg
        typed = { retTy := rewriteTy tbl fg.retTy, regions := map (\r => { args $= map (\a => { argTy $= rewriteTy tbl } a) } r) fg.regions } fg
    defs <- definitionTableST fg; subst <- newSTTable cap; removed <- newSTBitSet cap; unsched <- newSTBitSet cap; constRepl <- newSTTable cap
    badRef <- newSTRef (the (Maybe VerifyError) Nothing)
    let alias = \u, x => insertST subst u x >> setBitST removed u
    forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
      (InstCon sid 0 FreshCell, srcs) => whenJustST (SM.lookup sid tbl >>= (\i => listNth i.keepIdx srcs)) (alias nd.nodeId)
      (InstField sid 0 fidx, [x]) => whenJustST (SM.lookup sid tbl) (\info => if fidx == info.keepIdx then alias nd.nodeId x
        else case zeroConstOf zSums nd.ty of
          Just cv => setBitST unsched nd.nodeId >> insertST constRepl nd.nodeId cv
          Nothing => writeSTRef badRef (Just (ErrOpenType (TSum sid))))
      (InstTag, [p]) => whenJustST !(lookupST defs p) (\d => case defTy d of
        TSum sid => whenST (selected sid) (setBitST unsched nd.nodeId >> insertST constRepl nd.nodeId (CBits W32 Unsigned 0)); _ => pure ())
      _ => pure ())
    Nothing <- readSTRef badRef | Just err => pure (Left (ErrInFunction fg.fnName err))
    emptyRm <- isEmptyST removed
    emptyUn <- isEmptyST unsched
    mVis <- ifST emptyRm (pure Nothing) (map Just (newSTBitSet cap))
    let alive = map not . testBitST removed
    eNds <- mapCheckedST (\nd => case !(lookupST constRepl nd.nodeId) of
      Just cv => pure (Right (mkPureNode nd.nodeId (constTy cv) nd.home [] (InstConst cv)).node)
      Nothing => case mVis of
        Nothing => pure (Right (withNodeTyAndSrc (rewriteTy tbl nd.ty) nd (sameSrc nd.src)))
        Just vis => map (map (withNodeTyAndSrc (rewriteTy tbl nd.ty) nd)) (map (mapFst ErrMissingNode) (resolveRemapCapST cap subst vis alive nd.src))) fg.nodes
    case eNds of
      Left err => pure (Left (ErrInFunction fg.fnName err))
      Right nds =>
        let out = { nodes := nds } typed
        in if emptyRm && emptyUn then pure (Right out)
           else compactFnGraphCheckedST out removed !(newSTBitSet (regionCapacity fg)) (testBitST unsched)

-- The only output is the image of the table calculated from these calls.
-- Roots, function supply and closure declarations cannot be supplied by a client.
unpack : Demands -> Either VerifyError (Maybe (List (Nat, List (List Ty)), List FnGraph))
unpack d0 =
  let m0 = demandProgram d0 in
  let zSums = SM.fromList (mapMaybe (\(sid, cs) => case cs of [[]] => Just (sid, ()); _ => Nothing) m0.sums)
  in case mapMaybe (newtypeCandidate zSums) m0.sums of
    [] => Right Nothing
    candidates => runST (\s => do
      tbl <- newSTRef {s} (SM.fromList candidates); pinnedRef <- newSTRef (the (List Nat) [])
      forEachST m0.fns (\fg => do
        unlessST (canInferBorrow d0 fg.fnId) (modifySTRef pinnedRef (collectSumIds fg.retTy (collectSumIdsList (map fst fg.params) []) ++))
        forPromisedSumsST fg (\sid => modifySTRef tbl (SM.delete sid))
        defs <- definitionTableST fg
        let dropSum = \t => case t of TSum sid => modifySTRef tbl (SM.delete sid); _ => pure ()
            dropSrc = \xs => forEachST xs (\u => whenJustST !(lookupST defs u) (dropSum . defTy))
            pinAll = \xs => unlessST (null xs) (modifySTRef pinnedRef (xs ++))
        forEachST fg.nodes (\nd => case nd.instr of
          InstExtCall _ => pinAll (collectSumIds nd.ty []) >> forEachST nd.src (\u => whenJustST !(lookupST defs u) (\d => pinAll (collectSumIds (defTy d) [])))
          InstAlloc AllocCaf => forEachST (collectSumIds nd.ty []) (\sid => modifySTRef tbl (SM.delete sid)) >> dropSrc nd.src
          ins => unlessST (wrapperSafe ins) (dropSum nd.ty >> dropSrc nd.src)))
      seeds <- readSTRef pinnedRef
      Right () <- ifST (null seeds) (pure (Right ())) (do
        rows <- fromListSTVec m0.sums
        let slots = ranks fst m0.sums
            nSums = length m0.sums
            toSlots = \xs => filter (< nSums) (mapMaybe (flip lookupKey slots) xs)
        Right _ <- visitOnceCheckedST nSums (toSlots seeds) (\i => case !(readSTVec rows i) of
          Nothing => pure []
          Just (sid, cs) => do
            modifySTRef tbl (SM.delete sid)
            pure (toSlots (concatMap (\fs => collectSumIdsList fs []) cs)))
          | Left i => pure (Left (ErrOpenType (TSum i)))
        pure (Right ())) | Left err => pure (Left err)
      raw <- readSTRef tbl
      (_, arr, adj, _, comps) <- orderedSumsST (SM.toList raw) (\info => collectSumIds info.targetTy [])
      active <- foldListST (\act, comp => do
        [i] <- pure comp | _ => pure act
        False <- elem i <$> readIdTableOr adj i [] | True => pure act
        Just (sid, info) <- readSTVec arr i | Nothing => pure act
        let target = rewriteTy act info.targetTy
        pure $ case decideBool (slotElementOk RetainSlot target) of
          IsFalse _ => act
          IsTrue ok => if elem sid (collectSumIds target []) || target == TUnit then act
            else SM.insert sid ({ targetTy := target, legalTarget := ok } info) act) SM.empty comps
      if null active then pure (Right Nothing) else do
        let sums' = mapMaybe (\(sid, cs) => if isJust (SM.lookup sid active) then Nothing else Just (sid, map (rewriteTyList active) cs)) m0.sums
        Right fs <- mapCheckedST (unboxFnST zSums active) m0.fns | Left err => pure (Left err)
        pure (Right (Just (sums', fs))))

image : UIRModule -> List (Nat, List (List Ty)) -> List FnGraph -> UIRModule
image m ss fs = MkUIRModule m.roots m.nextFn ss m.closures fs

export
data CarrierStep : UIRModule -> UIRModule -> Type where
  Exposed : {0 ss : List (Nat, List (List Ty))} -> {0 fs : List FnGraph} ->
            (0 d : Demands) -> (0 selected : unpack d = Right (Just (ss, fs))) ->
            CarrierStep (demandProgram d) (image (demandProgram d) ss fs)

export
0 carrierRoots : CarrierStep x y -> y.roots = x.roots
carrierRoots (Exposed _ _) = Refl

export
exposeCarriers : (d : Demands) ->
  Either VerifyError (Maybe (Subset UIRModule (CarrierStep (demandProgram d))))
exposeCarriers d with (unpack d) proof selected
  _ | Left err = Left err
  _ | Right Nothing = Right Nothing
  _ | Right (Just (sums, fs)) = Right (Just (Element (image (demandProgram d) sums fs) (Exposed {ss=sums} {fs} d selected)))

export
data PromotedCalls : (0 imports : RustRegistry) -> Type where
  FromPromotion : (d : Demands) -> (0 ok : LinkedProof PhPostArrays imports (demandProgram d)) -> PromotedCalls imports
export promotedCalls : (d : Demands) -> (0 ok : LinkedProof PhPostArrays imports (demandProgram d)) -> PromotedCalls imports
promotedCalls = FromPromotion
export originalCalls : PromotedCalls imports -> Demands; originalCalls (FromPromotion d _) = d
export
0 promotedCallsOk : (c : PromotedCalls imports) -> LinkedProof PhPostArrays imports (demandProgram (originalCalls c))
promotedCallsOk (FromPromotion _ ok) = ok

export
0 promotedInput : (d : Demands) -> (0 ok : LinkedProof PhPostArrays imports (demandProgram d)) ->
                  demandProgram (originalCalls (promotedCalls d ok)) = demandProgram d
promotedInput _ _ = Refl
