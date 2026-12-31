-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Resolve table slots, prove inline order and build exact release groups.
module UOp.Pass.Layout.Plan

import Array
import Concurrent.Parallel
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Data.SortedSet as SS
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Literal
import UOp.Op
import UOp.Pass.Layout.Representation
import UOp.Pass.STTables
import UOp.Types

%default total

splitSumDeps : KeyIndex Nat -> List Nat -> (List Nat, Maybe Nat)
splitSumDeps _ [] = ([], Nothing)
splitSumDeps slots (sid :: rest) =
  let (resolved, miss) = splitSumDeps slots rest
  in case lookupKey sid slots of
       Just j  => (j :: resolved, miss)
       Nothing => (resolved, Just sid)

export
orderedSumsST : List (Nat, a) -> (a -> List Nat) ->
                ST s (KeyIndex Nat, STVec s (Nat, a), STIdTable Nat s (List Nat), STIdTable Nat s (Maybe Nat), List (List Nat))
orderedSumsST entries deps = do
  let n = length entries
      slots = ranks fst entries
  arr <- newSTVec n
  adj <- newSTIdTable n (the (List Nat) [])
  miss <- newSTIdTable n (the (Maybe Nat) Nothing)
  forEachST entries (\e => do
    i <- pushSTVec arr e
    let (resolved, firstMiss) = splitSumDeps slots (deps (snd e))
    writeIdTable adj i resolved
    writeIdTable miss i firstMiss)
  pure (slots, arr, adj, miss, !(strongComponentsST adj))

export collectSumIds : Ty -> List Nat -> List Nat
collectSumIds t acc = fromMaybe acc (inspectTy (Undeclared (const True)) (\s, xs => Just (s :: xs)) t acc)

export collectSumIdsList : List Ty -> List Nat -> List Nat
collectSumIdsList ts acc = fromMaybe acc (inspectFields (Undeclared (const True)) (\s, xs => Just (s :: xs)) ts acc)

public export
data LayoutPlanError
  = MissingSumId Nat Nat          -- (referencingSumId, missingTargetSumId)
  | CyclicByValueSum (List1 Nat)  -- illegal by-value inline cycle
  | IncompletePlan Nat Nat        -- (expectedSumCount, observedSlotOrIndex)

public export
Eq LayoutPlanError where
  MissingSumId a b == MissingSumId c d = a == c && b == d
  CyclicByValueSum xs == CyclicByValueSum ys = forget xs == forget ys
  IncompletePlan a b == IncompletePlan c d = a == c && b == d
  _ == _ = False

public export
record SumGraphEntry (0 tbl : LayoutTable) where
  constructor MkSumGraphEntry
  sumId            : Nat
  slot             : Fin tbl.sumCount
  inlineRank       : Nat                           -- strict: child.inlineRank < parent.inlineRank on every byValueFields edge
  byValueFields    : List (Fin tbl.sumCount)       -- sums reached by inline code, including container elements
  helperReach      : List (Fin tbl.sumCount)       -- deduplicated heap-cell sum helpers reached when releasing a value of this sum
  mutReach         : List (Fin tbl.sumCount)       -- subset of helperReach reached through TIORef/TIOArray
  helperEdges      : List (Fin tbl.sumCount)       -- deduplicated managed-slot direct helper call edges (heap-cell sums only)

export
data LayoutPlan : (0 tbl : LayoutTable) -> Type where
  EmptyPlan : {0 tbl : LayoutTable} -> (0 empty : Fin tbl.sumCount -> Void) -> LayoutPlan tbl
  MkLayoutPlan : {0 tbl : LayoutTable} ->
                 (entries : Vector tbl.sumCount (SumGraphEntry tbl)) ->
                 (leafFirst : List (Fin tbl.sumCount)) ->
                 (releaseSccs : List (List (Fin tbl.sumCount))) ->
                 (0 completeSlots : (i : Fin tbl.sumCount) -> Elem i leafFirst) ->
                 (0 strictInline : (i : Fin tbl.sumCount) ->
                    All (\c => LT (index1 entries c).inlineRank (index1 entries i).inlineRank)
                        (index1 entries i).byValueFields) ->
                 LayoutPlan tbl

-- A nullable payload and the elements of an array or reference are released
-- inline. Only an actual sum cell ends descent at a runtime helper boundary.
inlineFieldTys : SumRepr -> List Ty
inlineFieldTys (NullablePtr _ _ (PPDirect _ _ t)) = [t]
inlineFieldTys (ScalarBits _ (SDBitPacked ps _))  = map (\(_, t, _, _) => t) ps
inlineFieldTys (InlineUnion _ ps _)               = map snd ps
inlineFieldTys _                                  = []

-- Only inline payloads propagate mutable reach. Helper adjacency needs
-- every target once, regardless of whether an intervening cell is mutable.
data Reach = InlineReach | MutableReach | DirectEdges

underMutable : Reach -> Reach
underMutable DirectEdges = DirectEdges
underMutable _ = MutableReach

dedupNats : List Nat -> List Nat
dedupNats = go SS.empty
  where
    go : SS.SortedSet Nat -> List Nat -> List Nat
    go _ [] = []
    go seen (x :: xs) = if SS.contains x seen then go seen xs else x :: go (SS.insert x seen) xs

resolveTarget : (tbl : LayoutTable) -> Nat -> Nat -> Either LayoutPlanError (Fin tbl.sumCount)
resolveTarget tbl owner target = case sumSlotFin target tbl of
  Just fi => Right fi
  Nothing => Left (MissingSumId owner target)

resolveSlot : (tbl : LayoutTable) -> Nat -> Either LayoutPlanError (Fin tbl.sumCount)
resolveSlot tbl i = case checkIndex tbl.sumCount i of
  Just fi => Right fi
  Nothing => Left (IncompletePlan tbl.sumCount i)

export
0 finLT : {0 lim : Nat} -> (f : Fin lim) -> LT (finToNat f) lim
finLT FZ     = LTESucc LTEZero
finLT (FS x) = LTESucc (finLT x)

0 slotAt : (i : Fin n) -> (k : Nat) -> (p : LT k n) ->
           finToNat i = k -> i = natToFinLT k {prf = p}
slotAt FZ Z (LTESucc _) Refl = Refl
slotAt (FS i) (S k) (LTESucc p) eq = cong FS (slotAt i k p (injective eq))

-- The accumulator already contains [k, n) in order. Prepend its
-- predecessor once instead of shifting every slot on each step.
slotEnumeration : (n : Nat) -> Subset (List (Fin n)) (\xs => (i : Fin n) -> Elem i xs)
slotEnumeration n = go n reflexive [] (\i, ge => void (LTImpliesNotGTE (finLT i) ge))
  where
    go : (k : Nat) -> (0 fits : LTE k n) -> (xs : List (Fin n)) ->
         (0 covers : (i : Fin n) -> LTE k (finToNat i) -> Elem i xs) ->
         Subset (List (Fin n)) (\ys => (i : Fin n) -> Elem i ys)
    go Z _ xs covers = Element xs (\i => covers i LTEZero)
    go (S k) fits xs covers =
      go k (lteSuccLeft fits) (natToFinLT k {prf = fits} :: xs) extend
      where
        0 extend : (i : Fin n) -> LTE k (finToNat i) -> Elem i (natToFinLT k {prf = fits} :: xs)
        extend i ge = case isLTE (S k) (finToNat i) of
          Yes gt => There (covers i gt)
          No ngt => rewrite slotAt i k fits (antisymmetric (notLTImpliesGTE ngt) ge) in Here

checkStrict : {0 tbl : LayoutTable} -> (rows : Vector tbl.sumCount (SumGraphEntry tbl)) ->
              (ss : List (Fin tbl.sumCount)) ->
              Either LayoutPlanError
                (Subset () (\_ =>
                  All (\i => All (\c => LT (index1 rows c).inlineRank (index1 rows i).inlineRank)
                                 (index1 rows i).byValueFields) ss))
checkStrict _ [] = Right (Element () [])
checkStrict rows (i :: is) = do
  Element () row <- checkChildren (index1 rows i).byValueFields
  Element () rest <- checkStrict rows is
  Right (Element () (row :: rest))
  where
    checkChildren : (cs : List (Fin tbl.sumCount)) ->
                    Either LayoutPlanError
                      (Subset () (\_ =>
                        All (\c => LT (index1 rows c).inlineRank (index1 rows i).inlineRank) cs))
    checkChildren [] = Right (Element () [])
    checkChildren (c :: cs) = case decLTE (S (index1 rows c).inlineRank) (index1 rows i).inlineRank of
      EYes lt => case checkChildren cs of
        Left e => Left e
        Right (Element () rest) => Right (Element () (lt :: rest))
      ENo _   => Left (CyclicByValueSum ((index1 rows i).sumId ::: [(index1 rows c).sumId]))

data SlotWitness : {0 lim : Nat} -> (0 xs : List (Fin lim)) -> Type where
  MkSlotWitness : (slot : Fin lim) -> (0 here : Elem slot xs) -> SlotWitness xs

verifyInv : {0 lim : Nat} -> {0 xs : List (Fin lim)} ->
            Vector lim (Maybe (SlotWitness xs)) -> (ss : List (Fin lim)) -> Nat ->
            (Nat, Either (Fin lim) (Subset () (\_ => All (\i => Elem i xs) ss)))
verifyInv _ [] comps = (comps, Right (Element () []))
verifyInv inv (i :: is) comps = case index1 inv i of
  Nothing => (S comps, Left i)
  Just (MkSlotWitness j prf) => case decNat (finToNat j) (finToNat i) of
    No _ => (S comps, Left i)
    Yes eq =>
      let 0 same = homoPointwiseIsEqual (finToNatEqualityAsPointwise j i eq)
          (tot, restE) = verifyInv inv is (S comps)
      in (tot, case restE of
                 Left m => Left m
                 Right (Element () rest) => Right (Element () (rewrite sym same in prf :: rest)))

markSlotST : {0 lim : Nat} -> STBitSet s -> STVec s (Fin lim) -> Fin lim -> ST s ()
markSlotST bs touch t = do
  let idx = finToNat t
  already <- testBitST bs idx
  unlessST already $ do
    setBitST bs idx
    ignore (pushSTVec touch t)

drainTouchedST : {0 lim : Nat} -> STBitSet s -> STVec s (Fin lim) -> ST s (List (Fin lim))
drainTouchedST bs touch = do
  xs <- toListSTVec touch
  forEachST xs (clearBitST bs . finToNat)
  clearSTVec touch
  pure $ case xs of
    []  => []
    [x] => [x]
    _   => sortBy (\a, b => compare (finToNat a) (finToNat b)) xs

export
buildLayoutPlan : (tbl : LayoutTable) -> Either LayoutPlanError (LayoutPlan tbl)
buildLayoutPlan tbl with (slotEnumeration tbl.sumCount)
  _ | Element [] covers = Right (EmptyPlan (\i => absurd (covers i)))
  _ | Element (s0 :: rest) coversSlot = do
      -- Validate the children of boxed cells too, without turning recursive
      -- helper calls into inline edges.
      raw <- traverse (\fi => do
        let si = index1 tbl.bySlot fi
            resolve = resolveTarget tbl si.sumId
        bv <- case inlineFieldTys si.repr of
          [] => do
            () <- traverse_ (\cl => traverse_ resolve (reverse (collectSumIdsList (map (.ty) (ctorFields cl)) []))) si.ctors
            Right []
          ts => traverse resolve (dedupNats (reverse (collectSumIdsList ts [])))
        if elem fi bv then Left (CyclicByValueSum (si.sumId ::: []))
          else Right (fi, bv)) (s0 :: rest)
      let inlineSccs = runST (\s => do
            bvAdj <- newSTIdTable {s} tbl.sumCount (the (List Nat) [])
            forEachST raw (\(fi, bv) => writeIdTable bvAdj (finToNat fi) (map finToNat bv))
            strongComponentsST bvAdj)
      ordered <- checkInlineSccs [] inlineSccs
      let leafFirst = reverse ordered
          (dupFound, rankArr, invVec) : (Bool, Vector tbl.sumCount Nat, Vector tbl.sumCount (Maybe (SlotWitness leafFirst))) = runST (\s => do
            a <- newSTArray {s} tbl.sumCount (the Nat 0)
            inv <- newSTArray {s} tbl.sumCount (the (Maybe (SlotWitness leafFirst)) Nothing)
            dupRef <- newSTRef False
            let indexLeaf : (ys : List (Fin tbl.sumCount)) ->
                            (0 lift : {x : Fin tbl.sumCount} -> Elem x ys -> Elem x leafFirst) ->
                            Nat -> ST s ()
                indexLeaf [] _ _ = pure ()
                indexLeaf (fi :: rest) lift r = do
                  existing <- readSTArray inv (finToNat fi) {ok = finLT fi}
                  case existing of
                    Just _  => writeSTRef dupRef True
                    Nothing => do
                      writeSTArray inv (finToNat fi) {ok = finLT fi} (Just (MkSlotWitness fi (lift Here)))
                      writeSTArray a (finToNat fi) {ok = finLT fi} r
                  indexLeaf rest (\p => lift (There p)) (S r)
            indexLeaf leafFirst id 0
            pure (!(readSTRef dupRef), !(freezeSTArray a), !(freezeSTArray inv)))
          (coverComps, covRes) = verifyInv invVec (s0 :: rest) 0
      case (dupFound, covRes) of
        (True, _) => Left (IncompletePlan tbl.sumCount coverComps)
        (False, Left missing) => Left (IncompletePlan tbl.sumCount (finToNat missing))
        (False, Right (Element () covOk)) => do
          let (entries, relSccsRaw) : (Vector tbl.sumCount (SumGraphEntry tbl), List (List Nat)) = runST (\s => do
                hrArr <- newSTArray {s} tbl.sumCount (the (List (Fin tbl.sumCount)) [])
                mrArr <- newSTArray {s} tbl.sumCount (the (List (Fin tbl.sumCount)) [])
                rows <- newSTArray {s} tbl.sumCount (MkSumGraphEntry 0 s0 0 [] [] [] [])
                rlAdj <- newSTIdTable {s} tbl.sumCount (the (List Nat) [])
                rBS <- newSTBitSet {s} tbl.sumCount
                mBS <- newSTBitSet {s} tbl.sumCount
                rTouch <- newSTVec {s} (min tbl.sumCount 32)
                mTouch <- newSTVec {s} (min tbl.sumCount 32)
                let rcOf = \sid => map (.needsRC) (findSum sid tbl)
                    collectTy : Reach -> Ty -> ST s ()
                    collectTyList : Reach -> List Ty -> ST s ()
                    collectTy reach (TSum sid) = whenJustST (sumPosition sid tbl) (\(Element sl ok) => do
                      hrs <- readSTArray hrArr sl {ok}
                      case reach of
                        DirectEdges => forEachST hrs (markSlotST rBS rTouch)
                        MutableReach => forEachST hrs (\t => markSlotST rBS rTouch t >> markSlotST mBS mTouch t)
                        InlineReach => do
                          forEachST hrs (markSlotST rBS rTouch)
                          mrs <- readSTArray mrArr sl {ok}
                          forEachST mrs (markSlotST mBS mTouch))
                    collectTy reach (TProd es)     = collectTyList reach es
                    collectTy reach (TVec _ el)    = collectTy reach el
                    collectTy reach (TArray _ el)  = collectTy reach el
                    collectTy reach (TLArray _ el) = collectTy reach el
                    collectTy reach (TIORef el)    = collectTy (underMutable reach) el
                    collectTy reach (TIOArray el)  = collectTy (underMutable reach) el
                    collectTy _     _              = pure ()
                    collectTyList _ [] = pure ()
                    collectTyList reach (t :: ts) = collectTy reach t >> collectTyList reach ts
                -- A scalar-only cell is freed inline. Only cells with managed
                -- fields own helpers, including when reached through a container.
                forEachST leafFirst (\fi => do
                  let si = index1 tbl.bySlot fi
                  whenST si.needsRC $
                    ifST si.releasesFields (markSlotST rBS rTouch fi) $
                      collectTyList InlineReach (inlineFieldTys si.repr)
                  hrs <- drainTouchedST rBS rTouch
                  mrs <- drainTouchedST mBS mTouch
                  writeSTArray hrArr (finToNat fi) {ok = finLT fi} hrs
                  writeSTArray mrArr (finToNat fi) {ok = finLT fi} mrs)
                -- Emit each row as soon as its managed edges are known.
                forEachST raw (\(fi, bv) => do
                  let si = index1 tbl.bySlot fi
                  whenST si.releasesFields $
                    forEachST si.ctors (\cl =>
                      forEachST (ctorFields cl) (\sl =>
                        whenST (managedSlotWith rcOf sl) (collectTy DirectEdges sl.ty)))
                  hes <- drainTouchedST rBS rTouch
                  hrs <- readSTArray hrArr (finToNat fi) {ok = finLT fi}
                  mrs <- readSTArray mrArr (finToNat fi) {ok = finLT fi}
                  writeSTArray rows (finToNat fi) {ok = finLT fi}
                    (MkSumGraphEntry si.sumId fi (index1 rankArr fi) bv hrs mrs hes)
                  writeIdTable rlAdj (finToNat fi) (map finToNat hes))
                pure (!(freezeSTArray rows), !(strongComponentsST rlAdj)))
          releaseSccs <- traverse (traverse (resolveSlot tbl)) relSccsRaw
          Element () strictOk <- checkStrict entries (s0 :: rest)
          Right (MkLayoutPlan entries leafFirst releaseSccs
                   (\i => indexAll (coversSlot i) covOk)
                   (\i => indexAll (coversSlot i) strictOk))
  where
    checkInlineSccs : List (Fin tbl.sumCount) -> List (List Nat) -> Either LayoutPlanError (List (Fin tbl.sumCount))
    checkInlineSccs acc [] = Right acc
    checkInlineSccs acc ([] :: rest) = checkInlineSccs acc rest
    checkInlineSccs acc ([i] :: rest) = do
      fi <- resolveSlot tbl i
      checkInlineSccs (fi :: acc) rest
    checkInlineSccs _ ((i :: j :: more) :: _) =
      let toSid = \m => maybe m (\fi => (index1 tbl.bySlot fi).sumId) (checkIndex tbl.sumCount m)
      in Left (CyclicByValueSum (toSid i ::: map toSid (j :: more)))

export
layoutPlanEntry : LayoutPlan tbl -> Fin tbl.sumCount -> SumGraphEntry tbl
layoutPlanEntry (EmptyPlan empty) i = void (empty i)
layoutPlanEntry (MkLayoutPlan entries _ _ _ _) i = index1 entries i

export
layoutPlanLookup : (tbl : LayoutTable) -> LayoutPlan tbl -> Nat -> Maybe (SumGraphEntry tbl)
layoutPlanLookup tbl plan sid = do
  fi <- sumSlotFin sid tbl
  Just (layoutPlanEntry plan fi)

export
layoutPlanEvalOrder : LayoutPlan tbl -> List (Fin tbl.sumCount)
layoutPlanEvalOrder (EmptyPlan _) = []
layoutPlanEvalOrder (MkLayoutPlan _ leafFirst _ _ _) = leafFirst

export
layoutPlanReleaseSccs : LayoutPlan tbl -> List (List (Fin tbl.sumCount))
layoutPlanReleaseSccs (EmptyPlan _) = []
layoutPlanReleaseSccs (MkLayoutPlan _ _ rs _ _) = rs

mutual
  ||| Admission-boundary closed-type check against a `LayoutTable`.
  public export
  checkClosedTy : LayoutTable -> Ty -> Either VerifyError ()
  checkClosedTy tbl (TSum sid) =
    maybe (Left (ErrOpenType (TSum sid))) (const (Right ())) (findSum sid tbl)
  checkClosedTy tbl (TVec _ el)    = checkClosedTy tbl el
  checkClosedTy tbl (TProd es)     = checkClosedTyList tbl es
  checkClosedTy tbl (TArray _ el)  = checkClosedTy tbl el
  checkClosedTy tbl (TLArray _ el) = checkClosedTy tbl el
  checkClosedTy tbl (TIOArray el)  = checkClosedTy tbl el
  checkClosedTy tbl (TIORef el)    = checkClosedTy tbl el
  checkClosedTy tbl (THolePtr el)  = checkClosedTy tbl el
  checkClosedTy _   _              = Right ()

  checkClosedTyList : LayoutTable -> List Ty -> Either VerifyError ()
  checkClosedTyList _ [] = Right ()
  checkClosedTyList tbl (t :: ts) = checkClosedTy tbl t >> checkClosedTyList tbl ts

||| Verify that every type in `fg` (return, params, region PHIs, node results,
||| frame reads, and `CAtom` / `InstCon` / `InstReuse` / `InstField` / `TakeFields`
||| sum IDs) is closed in `tbl`.
public export
checkFnClosedTys : LayoutTable -> FnGraph -> Either VerifyError ()
checkFnClosedTys tbl fg = do
  checkClosedTy tbl fg.retTy
  checkClosedTyList tbl (map fst fg.params)
  traverse_ (\rn => checkClosedTyList tbl (map (.argTy) rn.args)) fg.regions
  traverse_ checkNode fg.nodes
  where
    checkNode : UOpNode -> Either VerifyError ()
    checkNode nd = do
      checkClosedTy tbl nd.ty
      case nd.instr of
        InstConst (CAtom sid _)      => checkClosedTy tbl (TSum sid)
        InstCon sid _ _              => checkClosedTy tbl (TSum sid)
        InstReuse sid _ _            => checkClosedTy tbl (TSum sid)
        InstField sid _ _            => checkClosedTy tbl (TSum sid)
        InstReset (TakeFields sid _) => checkClosedTy tbl (TSum sid)
        _                            => Right ()
