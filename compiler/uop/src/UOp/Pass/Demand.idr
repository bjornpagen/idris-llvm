-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Whole-program observations shared by specialization and return routing.
module UOp.Pass.Demand

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.Contract
import UOp.ExtSym
import UOp.Op
import UOp.Pass.DefuncGraph
import UOp.Pass.DefuncTypes
import UOp.Pass.InlineGraph
import UOp.Pass.STTables
import UOp.Pass.TailLoop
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
data Demands = Observed UIRModule (SM.SortedMap String Uses)

export
demandProgram : Demands -> UIRModule
demandProgram (Observed m _) = m

export
externalCalls : Demands -> String -> Nat
externalCalls (Observed _ uses) name = maybe 0 (.outside) (SM.lookup name uses)

export
privateBoundary : Demands -> String -> Bool
privateBoundary (Observed _ uses) name = case SM.lookup name uses of
  Just (Seen _ PrivateCall _) => True
  Nothing => True
  _ => False

export
canInferBorrow : Demands -> String -> Bool
canInferBorrow (Observed _ uses) name = case SM.lookup name uses of
  Just (Seen _ FixedABI _) => False
  _ => True

||| Only a private signature with known callers can shed formal parameters.
export
canStripParams : Demands -> String -> Bool
canStripParams (Observed _ uses) name = case SM.lookup name uses of
  Just (Seen (S _) PrivateCall _) => True
  _ => False

-- A reset of a Unique sum seeds both retention and the in-place proof.
export
uniqueSumArg : BlockArg -> Bool
uniqueSumArg (MkBlockArg _ (TSum _) Unique) = True
uniqueSumArg _ = False

export
hasUniqueSumParam : FnGraph -> Bool
hasUniqueSumParam g = any (any uniqueSumArg . (.args)) g.regions

export
soleConsumer : Demands -> String -> Bool
soleConsumer (Observed _ uses) name = case SM.lookup name uses of
  Just (Seen 1 PrivateCall False) => True
  _ => False

public export
exposedRoot : String -> FnGraph -> Bool
exposedRoot entry f = f.fnName == entry || f.fnName == "idris_main" || isLibraryRoot f.fnName ||
                      isAtRoot f.fnName || isGpuKernelFn f

-- Preserve the predicate call until its operand flow can be checked.
-- A traversal may still have a separate terminal switch before closure
-- lowering. Its signature alone never authorizes worker execution.
export
searchCandidate : FnGraph -> Bool
searchCandidate f = case f.retTy of
  TBig => case f.params of
    [(TBig, _), (TSum _, _)] => step
    [_, (TBig, _), (TSum _, _)] => step
    [_, (TBig, _), (TBig, _), (TSum _, _)] => step
    _ => False
  _ => False
  where
    step : Bool
    step = case fastRootRegion f of
      Just root => case root.stmts of
        [_] => any (\n => (n.op == OpCall || n.op == OpApply) && n.ty == TBool) f.nodes &&
               any (\n => n.op == OpTailCall) f.nodes
        _ => False
      _ => False

-- Preserve a single recursion through the two fields of a cons. Other
-- recursion, including accumulators, remains available for contraction.
export
mapCandidate : FnGraph -> Bool
mapCandidate f = case f.retTy of
  TSum _ => case f.params of
    [(TSum _, _)] => builds
    [_, (TSum _, _)] => builds
    _ => False
  _ => False
  where
    self : UOpNode -> Bool
    self n = case n.instr of
      InstCall name => name == f.fnName
      _ => False

    builds : Bool
    builds = case f.regions of
      [_,_,_] => any self f.nodes && any (\r => case r.stmts of
                  [_,_,_,_,_] => True
                  _ => False) f.regions
      _ => False

export
placementCandidate : FnGraph -> Bool
placementCandidate f = isAtRoot f.fnName || searchCandidate f || mapCandidate f

-- Every decision uses names, never node ids that compaction could renumber.
-- Recompute after topology changes. A retained interface can never become
-- private merely because its last visible caller disappeared.
export
observeCalls : UIRModule -> Demands
observeCalls m =
  let (found, uses) = foldl visit (False, SM.empty) m.fns
  -- Without a named entry the module does not delimit its public interface.
  in Observed m (if found then uses else foldl (\acc, f => pin f.fnName acc) uses m.fns)
  where
    use : String -> Uses -> SM.SortedMap String Uses -> SM.SortedMap String Uses
    use name a acc =
      let b = fromMaybe (Seen 0 PrivateCall False) (SM.lookup name acc)
      in SM.insert name (Seen (a.outside + b.outside) (combine a.boundary b.boundary)
                         (a.observesReturn || b.observesReturn)) acc

    pin : String -> SM.SortedMap String Uses -> SM.SortedMap String Uses
    pin name = use name (Seen 0 FixedABI True)

    recordUse : String -> SM.SortedMap String Uses -> UOpNode -> SM.SortedMap String Uses
    recordUse owner acc n = case n.instr of
      InstCall name => use name (if owner == name then Seen 0 PrivateCall True else Seen 1 PrivateCall False) acc
      InstTailCall name => if owner == name then acc else use name (Seen 1 PrivateCall True) acc
      InstExtCall target => pin (externalName target) acc
      _ => acc

    visit : (Bool, SM.SortedMap String Uses) -> FnGraph -> (Bool, SM.SortedMap String Uses)
    visit (found, acc) f =
      let scheduled = placementCandidate f
          next = if exposedRoot m.entryName f then pin f.fnName acc
                 else if scheduled then use f.fnName (Seen 0 Retained True) acc else acc
          -- A closed dispatcher's call is explicit. Only after inference
          -- and leaf verification can it become a placement.
          fixed = if scheduled then foldl pinDispatch next f.nodes else next
      in (found || (m.entryName /= "" && f.fnName == m.entryName), foldl (recordUse f.fnName) fixed f.nodes)
      where
        pinDispatch : SM.SortedMap String Uses -> UOpNode -> SM.SortedMap String Uses
        pinDispatch acc nd = case nd.instr of
          InstCall name => if f.retTy == TBig && nd.ty /= TBool then acc
                             else use name (Seen 0 Retained True) acc
          InstTailCall name => use name (Seen 0 Retained True) acc
          _ => acc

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

-- Only candidates occupy storage. Analysis can remove entries, and
-- rewriting reads the same final selection for every signature and use.
Wrappers : Type
Wrappers = SM.SortedMap Nat Ty

mutual
  checkWrapperTyST : STRef s Wrappers -> Bool -> Ty -> ST s ()
  checkWrapperTyST tbl direct (TSum sid) = unlessST direct (modifySTRef tbl (SM.delete sid))
  checkWrapperTyST tbl _ (TProd ts) = excludeStoredST tbl ts
  checkWrapperTyST tbl _ (TArray _ t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (TLArray _ t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (TIORef t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (TIOArray t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (TMemo t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (THolePtr t) = checkWrapperTyST tbl False t
  checkWrapperTyST tbl _ (TVec _ t) = checkWrapperTyST tbl False t
  checkWrapperTyST _ _ _ = pure ()

  excludeStoredST : STRef s Wrappers -> List Ty -> ST s ()
  excludeStoredST _ [] = pure ()
  excludeStoredST tbl (t :: ts) = checkWrapperTyST tbl False t >> excludeStoredST tbl ts

-- Calls transport a wrapper in either direction. Only construction and the
-- matching projection introduce or inspect it. Other operations retain the box.
checkWrapperUsesST : STRef s Wrappers -> Demands -> FnGraph -> ST s ()
checkWrapperUsesST tbl demands fg = do
  let internal = privateBoundary demands fg.fnName
  checkWrapperTyST tbl internal fg.retTy
  forEachST fg.regions (\r => forEachST r.args (\a =>
    checkWrapperTyST tbl (internal && r.rgnId == fg.root && a.argMode == Owned) a.argTy))
  defs <- definitionTableST fg
  forEachST fg.nodes (\nd => do
    let (produces, consumes) = case (nd.instr, nd.src) of
          (InstCall _, _)       => (True, True)
          (InstTailCall _, _)   => (False, True)
          (InstReturn, [_])       => (False, True)
          (InstCon _ 0 FreshCell, [_])    => (True, False)
          (InstField _ 0 0, [_])  => (False, True)
          _                          => (False, False)
    checkWrapperTyST tbl produces nd.ty
    unlessST consumes (forEachST nd.src (\u => do
      Just src <- lookupST defs u | Nothing => pure ()
      case defTy src of TSum sid => modifySTRef tbl (SM.delete sid); _ => pure ())))

scalarTy : Wrappers -> Ty -> Ty
scalarTy tbl t@(TSum sid) = fromMaybe t (SM.lookup sid tbl)
scalarTy _ t = t

unboxFnST : Wrappers -> FnGraph -> ST s (Either String FnGraph)
unboxFnST tbl fg = do
  let selected = \sid => isJust (SM.lookup sid tbl)
      narrow : RegionNode -> RegionNode
      narrow r = if r.rgnId /= fg.root then r
                   else { args $= map (\a => { argTy $= scalarTy tbl } a) } r
      typed = { retTy $= scalarTy tbl, regions $= map narrow } fg
      uses = any (\nd => case (nd.instr, nd.ty) of
        (InstField sid 0 0, _) => selected sid
        (_, TSum sid) => selected sid
        _ => False) fg.nodes
  ifST (not uses) (pure (Right typed)) (do
    let cap = definitionCapacity fg
    subst <- newSTTable cap
    removed <- newSTBitSet cap
    let alias : Nat -> UOpId -> UOpId -> ST s ()
        alias sid u x = whenST (selected sid) (insertST subst u x >> setBitST removed u)
    forEachST fg.nodes (\nd => case (nd.instr, nd.src) of
      (InstCon sid 0 FreshCell, [x])   => alias sid nd.nodeId x
      (InstField sid 0 0, [x]) => alias sid nd.nodeId x
      _ => pure ())
    empty <- isEmptyST removed
    nds <- mapListST (\nd => do
      ss <- ifST empty (pure (sameSrc nd.src)) (remapSrcM (resolveSubstST cap subst) nd.src)
      pure (withNodeTyAndSrc (scalarTy tbl nd.ty) nd ss)) fg.nodes
    let out = { nodes := nds } typed
    ifST empty (pure (Right out)) (do
      keepRegions <- newSTBitSet (regionCapacity fg)
      compactFnGraphCheckedST out removed keepRegions (const (pure False))))

||| Discover both use multiplicity and the required observations before
||| stripping a box. Aliasing projections cannot add or remove call edges.
export
discoverDemands : UIRModule -> Either String Demands
discoverDemands m =
  let d = observeCalls m in
  case mapMaybe scalarWrapper m.sums of
    [] => Right d
    candidates => runST (\s => do
      tbl <- newSTRef {s} (SM.fromList candidates)
      forEachST m.sums (\(_, cs) => forEachST cs (excludeStoredST tbl))
      forEachST m.fns (checkWrapperUsesST tbl d)
      active <- readSTRef tbl
      ifST (null active) (pure (Right d)) (go active d [] m.fns))
  where
    go : Wrappers -> Demands -> List FnGraph -> List FnGraph -> ST s (Either String Demands)
    go _ (Observed mod uses) acc [] = pure (Right (Observed ({ fns := reverse acc } mod) uses))
    go tbl d acc (fg :: rest) = do
      Right fg' <- unboxFnST tbl fg | Left err => pure (Left err)
      go tbl d (fg' :: acc) rest
