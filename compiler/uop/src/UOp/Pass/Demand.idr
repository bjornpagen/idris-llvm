-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Whole-program observations shared by specialization and return routing.
module UOp.Pass.Demand

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Bits
import UOp.Contract
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncGraph
import UOp.Pass.DefuncTypes
import UOp.Pass.InlineGraph
import UOp.Pass.Layout
import UOp.Pass.STTables
import UOp.Pass.TailLoop
import UOp.Typed
import UOp.Types

%hide Prelude.(>>)
%default total

-- Local transformations work from one body at a time. Counts include
-- repeated operands of a single instruction and uses in nested regions.
public export
record CallScope (0 s : Type) where
  constructor Indexed
  nodes : STTable s UOpNode
  uses : STIdTable s Nat

export
indexScope : FnGraph -> ST s (CallScope s)
indexScope f = do
  ns <- loadNodeTblST f.nodes
  counts <- countNodeUsesTableST (definitionCapacity f) f.nodes
  pure (Indexed ns counts)

-- The spine supplies the exact predecessor. No intervening statement
-- may be crossed, including a call whose result is unused.
export
visitCalls : CallScope s -> FnGraph -> (UOpNode -> List UOpId -> ST s ()) -> ST s ()
visitCalls scope f act = forEachST f.regions (\r => scan (r.term :: reverse r.stmts))
  where
    scan : List UOpId -> ST s ()
    scan [] = pure ()
    scan (u :: rest) = do
      Just n <- lookupST scope.nodes u | Nothing => scan rest
      whenST (isCallNode n) (act n rest)
      scan rest

export
singleProducer : CallScope s -> UOpNode -> UOpId -> ST s (Maybe (UOpNode, String))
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

export
callEdits : FnGraph -> ST s (CallEdits s)
callEdits f = do
  let cap = definitionCapacity f
  pure (Revisions !(newSTTable cap) !(newSTBitSet cap) !(newSTRef False))

export
replaceCall : CallEdits s -> UOpNode -> ST s ()
replaceCall edits n = do
  insertST edits.changes n.nodeId n
  writeSTRef edits.changed True

export
editedCalls : CallEdits s -> FnGraph -> ST s (Maybe FnGraph)
editedCalls edits f = do
  True <- readSTRef edits.changed | False => pure Nothing
  let keep = \u => map not (testBitST edits.removed u)
  ns <- foldListST (\acc, n => do
    True <- keep n.nodeId | False => pure acc
    pure (!(lookupOrST edits.changes n.nodeId n) :: acc)) [] f.nodes
  rs <- mapListST (\r => map (retainBindings r) (filterListST keep r.stmts)) f.regions
  pure (Just ({ nodes := reverse ns, regions := rs } f))

-- The compiler calls a retained leaf through a known signature. Its
-- parameters must survive even when unused, but their ownership can
-- still be inferred from all callers. An outside ABI fixes both.
data Boundary = PrivateCall | Retained | FixedABI

combine : Boundary -> Boundary -> Boundary
combine FixedABI _ = FixedABI
combine _ FixedABI = FixedABI
combine PrivateCall b = b
combine Retained _ = Retained

-- Self tail edges preserve the boundary. A regular recursive call observes
-- its own result, and a tail caller requires the original return convention.
record Uses where
  constructor Seen
  outside : Nat
  boundary : Boundary
  observesReturn : Bool

export
data Demands = Observed UIRModule (StrMap Uses)

export
demandProgram : Demands -> UIRModule
demandProgram (Observed m _) = m

export
externalCalls : Demands -> String -> Nat
externalCalls (Observed _ uses) name = maybe 0 (.outside) (smLookup name uses)

export
privateBoundary : Demands -> String -> Bool
privateBoundary (Observed _ uses) name = case smLookup name uses of
  Just (Seen _ PrivateCall _) => True
  Nothing => True
  _ => False

export
canInferBorrow : Demands -> String -> Bool
canInferBorrow (Observed _ uses) name = case smLookup name uses of
  Just (Seen _ FixedABI _) => False
  _ => True

||| Only a private signature with known callers can shed formal parameters.
export
canStripParams : Demands -> String -> Bool
canStripParams (Observed _ uses) name = case smLookup name uses of
  Just (Seen (S _) PrivateCall _) => True
  _ => False

-- A reset of a Unique sum seeds both retention and the in-place proof.
export
uniqueSumArg : BlockArg -> Bool
uniqueSumArg (MkBlockArg _ (TSum _) Unique) = True
uniqueSumArg _ = False

export
hasUniqueSumParam : FnGraph -> Bool
hasUniqueSumParam g = not (isUniqueIdentityFn g) && any (any uniqueSumArg . (.args)) g.regions

export
soleConsumer : Demands -> String -> Bool
soleConsumer (Observed _ uses) name = case smLookup name uses of
  Just (Seen 1 PrivateCall False) => True
  _ => False

public export
placementCandidate : FnGraph -> Bool
placementCandidate f = isAtRoot f.fnName || isBatchRoot f.fnName

public export
exposedRoot : String -> FnGraph -> Bool
exposedRoot entry f = f.fnName == entry || f.fnName == "idris_main" || isLibraryRoot f.fnName ||
                      placementCandidate f || isGpuKernelFn f

-- Every decision uses names, never node ids that compaction could renumber.
-- Recompute after topology changes. A retained interface can never become
-- private merely because its last visible caller disappeared.
export
observeCalls : UIRModule -> Demands
observeCalls m =
  let (found, uses) = foldl visit (False, smEmpty) m.fns
  -- Without a named entry the module does not delimit its public interface.
  in Observed m (if found then uses else foldl (\acc, f => pin f.fnName acc) uses m.fns)
  where
    combineUses : Uses -> Uses -> Uses
    combineUses a b = Seen (a.outside + b.outside) (combine a.boundary b.boundary)
                           (a.observesReturn || b.observesReturn)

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
      let scheduled = placementCandidate f
          isRoot = scheduled || f.fnName == m.entryName || f.fnName == "idris_main"
                   || isLibraryRoot f.fnName || isGpuKernelFn f
          next = if isRoot then pin f.fnName acc else acc
          -- A closed dispatcher's call is explicit. Only after inference
          -- and leaf verification can it become a placement.
          fixed = if scheduled then foldl pinDispatch next f.nodes else next
      in (found || (m.entryName /= "" && f.fnName == m.entryName), foldl (recordUse f.fnName) fixed f.nodes)
      where
        pinDispatch : StrMap Uses -> UOpNode -> StrMap Uses
        pinDispatch acc nd = case nd.instr of
          InstCall name => use name (Seen 0 Retained True) acc
          InstTailCall name => use name (Seen 0 Retained True) acc
          _ => acc

-- A single-constructor, single-field sum with a non-unit, non-strictly-linear
-- payload can be unwrapped directly to its payload type everywhere (including
record WrapperInfo where
  constructor MkWrapperInfo
  keepIdx : Nat
  targetTy : Ty
  fields : List Ty

zeroConstOf : SM.SortedMap Nat () -> Ty -> Maybe ConstVal
zeroConstOf _ TUnit = Just CUnit
zeroConstOf zSums (TSum zsid) = if isJust (SM.lookup zsid zSums) then Just (CAtom zsid 0) else Nothing
zeroConstOf _ _ = Nothing

-- A single-constructor sum with exactly one non-zero payload field (plus any
-- number of `TUnit` or nullary-singleton fields) is isomorphic to its payload
-- field everywhere in UOp, provided it is acyclic and never crosses an
-- external ABI or uniqueness boundary.
newtypeCandidate : SM.SortedMap Nat () -> (Nat, List (List Ty)) -> Maybe (Nat, WrapperInfo)
newtypeCandidate zSums (sid, [fs]) = findSole 0 fs Nothing
  where
    findSole : Nat -> List Ty -> Maybe (Nat, Ty) -> Maybe (Nat, WrapperInfo)
    findSole _ [] (Just (ki, t)) =
      if t /= TUnit && slotElementOk RetainSlot t
        then Just (sid, MkWrapperInfo ki t fs)
        else Nothing
    findSole _ [] Nothing = Nothing
    findSole i (t :: rest) found =
      case zeroConstOf zSums t of
        Just _ => findSole (S i) rest found
        Nothing => case found of
          Nothing => findSole (S i) rest (Just (i, t))
          Just _ => Nothing
newtypeCandidate _ _ = Nothing

Wrappers : Type
Wrappers = SM.SortedMap Nat WrapperInfo

mutual
  collectSumIds : Ty -> List Nat -> List Nat
  collectSumIds (TSum sid) acc = sid :: acc
  collectSumIds (TProd ts) acc = collectSumIdsList ts acc
  collectSumIds (TArray _ t) acc = collectSumIds t acc
  collectSumIds (TLArray _ t) acc = collectSumIds t acc
  collectSumIds (TIORef t) acc = collectSumIds t acc
  collectSumIds (TIOArray t) acc = collectSumIds t acc
  collectSumIds (TMemo t) acc = collectSumIds t acc
  collectSumIds (THolePtr t) acc = collectSumIds t acc
  collectSumIds (TVec _ t) acc = collectSumIds t acc
  collectSumIds _ acc = acc

  collectSumIdsList : List Ty -> List Nat -> List Nat
  collectSumIdsList [] acc = acc
  collectSumIdsList (t :: ts) acc = collectSumIds t (collectSumIdsList ts acc)

mutual
  occursInTy : Nat -> Ty -> Bool
  occursInTy target (TSum sid) = sid == target
  occursInTy target (TProd ts) = occursInTyList target ts
  occursInTy target (TArray _ t) = occursInTy target t
  occursInTy target (TLArray _ t) = occursInTy target t
  occursInTy target (TIORef t) = occursInTy target t
  occursInTy target (TIOArray t) = occursInTy target t
  occursInTy target (TMemo t) = occursInTy target t
  occursInTy target (THolePtr t) = occursInTy target t
  occursInTy target (TVec _ t) = occursInTy target t
  occursInTy _ _ = False

  occursInTyList : Nat -> List Ty -> Bool
  occursInTyList _ [] = False
  occursInTyList target (t :: ts) = occursInTy target t || occursInTyList target ts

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

-- Pin every sum reachable from an external ABI signature or foreign/runtime call
-- so unwrapping never alters an externally observed layout.
pinReachableSumsST : List (Nat, List (List Ty)) -> List Nat -> STRef s Wrappers -> ST s ()
pinReachableSumsST sums seeds tbl =
  unlessST (null seeds) $ do
    let maxSid = foldl (\m, (sid, _) => max m (S sid)) 0 sums
        sumMap = SM.fromList sums
    wl <- newVisitWorklist (max 1 maxSid)
    pushAllWorklist wl seeds
    drainVisitOnce wl (\sid => do
      modifySTRef tbl (SM.delete sid)
      whenJustST (SM.lookup sid sumMap) (\cs =>
        forEachST cs (\fs => pushAllWorklist wl (collectSumIdsList fs []))))

checkWrapperUsesST : STRef s Wrappers -> STRef s (List Nat) -> Demands -> FnGraph -> ST s ()
checkWrapperUsesST tbl pinnedRef demands fg = do
  let internal = canInferBorrow demands fg.fnName
  unlessST internal $ do
    let sigIds = collectSumIds fg.retTy (collectSumIdsList (map fst fg.params) [])
    modifySTRef pinnedRef (sigIds ++)
  unlessST (isUniqueIdentityFn fg) $
    forEachST fg.regions (\r => forEachST r.args (\a =>
      whenST (a.argMode == Unique) $ case a.argTy of
        TSum sid => modifySTRef tbl (SM.delete sid)
        _ => pure ()))
  defs <- definitionTableST fg
  let dropSum : Ty -> ST s ()
      dropSum (TSum sid) = modifySTRef tbl (SM.delete sid)
      dropSum _ = pure ()
      dropSrcSums : List UOpId -> ST s ()
      dropSrcSums = forEachST' (\u => whenJustST !(lookupST defs u) (\d => dropSum (defTy d)))
      pinAll : List Nat -> ST s ()
      pinAll xs = unlessST (null xs) (modifySTRef pinnedRef (xs ++))
  forEachST fg.nodes (\nd => case nd.instr of
    InstExtCall _ => do
      pinAll (collectSumIds nd.ty [])
      forEachST nd.src (\u => whenJustST !(lookupST defs u) (\d => pinAll (collectSumIds (defTy d) [])))
    InstAlloc AllocCaf => do
      forEachST (collectSumIds nd.ty []) (\sid => modifySTRef tbl (SM.delete sid))
      dropSrcSums nd.src
    InstCon _ _ FreshCell => pure ()
    InstField _ _ _ => pure ()
    InstTag => pure ()
    InstWhere => pure ()
    InstCall _ => pure ()
    InstTailCall _ => pure ()
    InstReturn => pure ()
    InstJump _ => pure ()
    InstArrayBuild _ _ => pure ()
    InstArrayIndex => pure ()
    InstArrayView _ => pure ()
    InstArrayUpdate _ => pure ()
    InstAlloc AllocIORef => pure ()
    InstAlloc AllocBuffer => pure ()
    InstAlloc AllocBuilder => pure ()
    InstLoad => pure ()
    InstStore => pure ()
    InstExchange _ _ => pure ()
    InstMemoDelay _ _ => pure ()
    InstMemoForce _ => pure ()
    _ => do
      dropSum nd.ty
      dropSrcSums nd.src)
  where
    forEachST' : (a -> ST s ()) -> List a -> ST s ()
    forEachST' f xs = forEachST xs f

-- Resolve candidate newtype chains in topological (callee-first) order via
-- Tarjan SCCs so cycles are rejected and every surviving mapping points to a
-- final type free of unwrapped sums.
resolveWrappersST : Wrappers -> ST s Wrappers
resolveWrappersST raw = do
  let entries = SM.toList raw
      n = length entries
  ifST (n == 0) (pure SM.empty) $ do
    let sidToIdx = buildIdx 0 entries SM.empty
    arr <- newSTVec n
    forEachST entries (\e => do _ <- pushSTVec arr e; pure ())
    adj <- newSTIdTable n (the (List Nat) [])
    forRangeST 0 n (\i => do
      Just (_, info) <- readSTVec arr i | Nothing => pure ()
      let deps = mapMaybe (\s => SM.lookup s sidToIdx) (collectSumIds info.targetTy [])
      writeIdTable adj i deps)
    comps <- strongComponentsST adj
    activeRef <- newSTRef (the Wrappers SM.empty)
    forEachST comps (\comp => case comp of
      [i] => do
        deps <- readIdTableOr adj i []
        unlessST (elem i deps) $ do
          Just (sid, info) <- readSTVec arr i | Nothing => pure ()
          active <- readSTRef activeRef
          let target = rewriteTy active info.targetTy
          whenST (not (occursInTy sid target) && target /= TUnit && slotElementOk RetainSlot target) $
            writeSTRef activeRef (SM.insert sid ({ targetTy := target } info) active)
      _ => pure ())
    readSTRef activeRef
  where
    buildIdx : Nat -> List (Nat, WrapperInfo) -> SM.SortedMap Nat Nat -> SM.SortedMap Nat Nat
    buildIdx _ [] acc = acc
    buildIdx k ((s, _) :: rest) acc = buildIdx (S k) rest (SM.insert s k acc)

listAt : Nat -> List a -> Maybe a
listAt _ [] = Nothing
listAt Z (x :: _) = Just x
listAt (S k) (_ :: xs) = listAt k xs

unboxFnST : SM.SortedMap Nat () -> Wrappers -> FnGraph -> ST s (Either String FnGraph)
unboxFnST zSums tbl fg = do
  let selected = \sid => isJust (SM.lookup sid tbl)
      rewrittenRet = rewriteTy tbl fg.retTy
      rewrittenRgns = map (\r => { args $= map (\a => { argTy $= rewriteTy tbl } a) } r) fg.regions
      typed = { retTy := rewrittenRet, regions := rewrittenRgns } fg
      hasAnySum : Ty -> Bool
      hasAnySum t = any selected (collectSumIds t [])
      touches = hasAnySum fg.retTy
             || any (\r => any (hasAnySum . argTy) r.args) fg.regions
             || any (\nd => hasAnySum nd.ty || case nd.instr of
                  InstCon sid 0 FreshCell => selected sid
                  InstField sid 0 _ => selected sid
                  InstTag => True
                  _ => False) fg.nodes
  ifST (not touches) (pure (Right fg)) (do
    let cap = definitionCapacity fg
    defs <- definitionTableST fg
    subst <- newSTTable cap
    removed <- newSTBitSet cap
    unsched <- newSTBitSet cap
    constRepl <- newSTTable cap
    let alias : UOpId -> UOpId -> ST s ()
        alias u x = insertST subst u x >> setBitST removed u
    forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
      (InstCon sid 0 FreshCell, srcs) =>
        whenJustST (SM.lookup sid tbl) (\info =>
          whenJustST (listAt info.keepIdx srcs) (\x => alias nd.nodeId x))
      (InstField sid 0 fidx, [x]) =>
        whenJustST (SM.lookup sid tbl) (\info =>
          ifST (fidx == info.keepIdx)
            (alias nd.nodeId x)
            (whenJustST (listAt fidx info.fields >>= zeroConstOf zSums) (\cv =>
              setBitST unsched nd.nodeId >> insertST constRepl nd.nodeId cv)))
      (InstTag, [p]) => whenJustST !(lookupST defs p) (\d => case defTy d of
        TSum sid => whenST (selected sid) $
          setBitST unsched nd.nodeId >> insertST constRepl nd.nodeId (CBits W32 Unsigned 0)
        _ => pure ())
      _ => pure ())
    emptyRm <- isEmptyST removed
    emptyUn <- isEmptyST unsched
    nds <- mapListST (\nd => do
      mConst <- lookupST constRepl nd.nodeId
      case mConst of
        Just cv => pure (mkPureNode nd.nodeId (constTy cv) nd.home [] (InstConst cv)).node
        Nothing => do
          ss <- ifST emptyRm (pure (sameSrc nd.src)) (remapSrcM (resolveSubstST cap subst) nd.src)
          pure (withNodeTyAndSrc (rewriteTy tbl nd.ty) nd ss)) fg.nodes
    let out = { nodes := nds } typed
    ifST (emptyRm && emptyUn) (pure (Right out)) (do
      keepRegions <- newSTBitSet (regionCapacity fg)
      compactFnGraphCheckedST out removed keepRegions (testBitST unsched)))

||| Discover both use multiplicity and the required observations before
||| stripping a box. Aliasing projections cannot add or remove call edges.
export
discoverDemands : UIRModule -> Either String Demands
discoverDemands m =
  let d = observeCalls m
      zSums = SM.fromList (mapMaybe (\(sid, cs) => case cs of [[]] => Just (sid, ()); _ => Nothing) m.sums)
  in case mapMaybe (newtypeCandidate zSums) m.sums of
    [] => Right d
    candidates => runST (\s => do
      tbl <- newSTRef {s} (SM.fromList candidates)
      pinnedRef <- newSTRef (the (List Nat) [])
      forEachST m.fns (checkWrapperUsesST tbl pinnedRef d)
      seeds <- readSTRef pinnedRef
      pinReachableSumsST m.sums seeds tbl
      surviving <- readSTRef tbl
      active <- resolveWrappersST surviving
      ifST (null active) (pure (Right d)) $ do
        let sums' = mapMaybe (\(sid, cs) =>
              if isJust (SM.lookup sid active) then Nothing
              else Just (sid, map (rewriteTyList active) cs)) m.sums
        go zSums active sums' d [] m.fns)
  where
    go : SM.SortedMap Nat () -> Wrappers -> List (Nat, List (List Ty)) -> Demands -> List FnGraph -> List FnGraph -> ST s (Either String Demands)
    go _ _ sums' (Observed mod uses) acc [] =
      pure (Right (Observed ({ sums := sums', fns := reverse acc } mod) uses))
    go zSums tbl sums' d acc (fg :: rest) = do
      Right fg' <- unboxFnST zSums tbl fg | Left err => pure (Left err)
      go zSums tbl sums' d (fg' :: acc) rest
