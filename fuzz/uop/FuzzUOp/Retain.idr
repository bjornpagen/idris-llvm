-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A copy retains, and a drop releases, every cell that a value owns.
module FuzzUOp.Retain

import Array
import Data.List
import Data.List1
import Data.Maybe
import Data.SortedMap
import FuzzUOp.Model
import Test.Search
import UOp.Arena
import UOp.Emit.LLVM.RcFast
import UOp.Emit.LLVM.Release
import UOp.Emit.LLVM.Types
import UOp.Id
import UOp.Pass.Layout
import UOp.TargetProofs
import UOp.Types

%default total

Sums : Type
Sums = List (Nat, List (List Ty))

pointer, leaf : (n : Nat) -> Gen Ty
pointer Z     = pure TStr
pointer (S n) = genOneOf [pure TStr, TSum . finToNat <$> genFin (S n)]
leaf n = genOneOf [pointer n, pure TBig, pure i64Ty, pure TBool, pure (TVec 4 TF32)]

genSum : (n : Nat) -> Gen (Nat, List (List Ty))
genSum n = (n,) <$> genOneOf
  [ (\a => [[], [a]]) <$> pointer n
  , (\a, b => [[], [a, b]]) <$> leaf n <*> leaf n
  , (\a, b => [[a, b]]) <$> leaf n <*> leaf n
  , (\a => [[a], [a]]) <$> pointer n
  , (\a, b => [[a], [b]]) <$> pointer n <*> pointer n
  , (\a => [[], [a, TSum n]]) <$> leaf n ]

nested : Nat -> (n : Nat) -> Gen Ty
nested Z     n = leaf n
nested (S k) n = (\a, inner, wide => TProd (if wide then [a, inner] else [inner])) <$> leaf n <*> nested k n <*> genBool

genCase : Gen (Sums, Ty)
genCase = do
  n <- pickNatRange 0 6
  sums <- traverse genSum (take n [0 .. 5])
  deep <- nested (n + 2) n
  pure (sums, TProd (deep :: map (TSum . fst) sums))

record BuiltTable where
  constructor MkBuiltTable
  lays  : LayoutTable
  order : SumOrder lays
  phys  : PhysSumTable order

buildTable : Sums -> Either String BuiltTable
buildTable sums = do
  let (f0, next) = allot (the (Bound Functions) emptyBound)
      lays = computeLayouts (MkUIRModule (f0 ::: []) next sums [] []) targetAppleM6
  plan <- either (Left . show) Right (buildLayoutPlan lays)
  let order = buildSumOrder lays plan
  phys <- either (Left . show) Right (buildPhysSumTable lays order)
  Right (MkBuiltTable lays order phys)

slotIds : (bt : BuiltTable) -> List (Fin bt.lays.sumCount) -> List Nat
slotIds bt slots = sort (map (\fi => (index1 bt.lays.bySlot fi).sumId) slots)

releasesOf : BuiltTable -> Ty -> Either String (List Nat)
releasesOf bt ty = either (Left . show) (Right . slotIds bt) (releaseTargetSlotsExact bt.order ty)

owners : (same : Ty -> Ty -> Bool) -> LayoutTable -> Ty -> List (Maybe Nat)
owners same lays = ofTy (foldl (\seen, si => insert si.sumId (ofSum seen si) seen) empty lays.sums)
  where
    mutual
      ofTy : SortedMap Nat (List (Maybe Nat)) -> Ty -> List (Maybe Nat)
      ofTy seen (TProd ts)  = concatMap (ofTy seen) ts
      ofTy seen (TSum sid)  = fromMaybe [Just sid] (lookup sid seen)
      ofTy _ ty             = if isTrackedLayoutTy ty lays then [Nothing] else []

    ofSum : SortedMap Nat (List (Maybe Nat)) -> SumLayoutInfo -> List (Maybe Nat)
    ofSum seen si = case si.repr of
      NullablePtr _ _ (PPDirect _ _ ty)              => ofTy seen ty
      InlineUnion (UTEither True) [(_, a), (_, b)] _ => if same a b then ofTy seen a else ofTy seen a ++ ofTy seen b
      InlineUnion _ slots _                          => concatMap (ofTy seen . snd) slots
      repr                                           => if sumHasHeapCell repr then [Just si.sumId] else []

released : List (Maybe Nat) -> List Nat
released = sort . catMaybes

forms : LayoutTable -> List (Fin 6)
forms lays = if null lays.sums then [0] else mapMaybe (form . (.repr)) lays.sums
  where
    form : SumRepr -> Maybe (Fin 6)
    form (NullablePtr _ _ (PPDirect _ _ _))            = Just 1
    form (InlineUnion UTNone _ _)                      = Just 2
    form (InlineUnion (UTOption _ _) _ _)              = Just 3
    form (InlineUnion (UTEither _) [(_, a), (_, b)] _) = Just (if a == b then 4 else 5)
    form _                                             = Nothing

checkOwners : (Sums, Ty) -> Either String (List (Situation (Fin 6)))
checkOwners (sums, ty) = do
  bt <- buildTable sums
  let owned = owners (==) bt.lays ty
  btMore <- buildTable (sums ++ map (\sid => (sid, [[i64Ty, TStr]])) [6 .. 20])
  let same : (Show a, Eq a) => String -> a -> a -> Either String ()
      same what want got = unless (want == got) (Left (what ++ ": want " ++ show want ++ ", got " ++ show got))
      retainsOf = \t => either (Left . show) Right (countDupRetains t.order t.phys ty)
      releaseSetOf = \t => either (Left . show) (Right . nub . slotIds t) (releaseTargetSlotsOf t.order ty)
      llvmTyOf = \t => either (Left . show) (Right . fst) (resolvePhysTy t.phys ty)
  same "retains" (length owned) !(retainsOf bt)
  same "releases" (released owned) !(releasesOf bt ty)
  same "release set" (nub (released owned)) !(releaseSetOf bt)
  same "retains beside unrelated sums" (length owned) !(retainsOf btMore)
  same "releases beside unrelated sums" (released owned) !(releasesOf btMore ty)
  same "LLVM type beside unrelated sums" !(llvmTyOf btMore) !(llvmTyOf bt)
  same "open resolvePhysTy" (Left (ErrOpenType (TSum 99))) (fst <$> resolvePhysTy bt.phys (TSum 99))
  same "open countDupRetains" (Left (ErrOpenType (TSum 99))) (countDupRetains bt.order bt.phys (TSum 99))
  same "open releaseTargetSlotsExact" (Left (ErrOpenType (TSum 99))) (releaseTargetSlotsExact bt.order (TSum 99))
  pure (map Single (nub (forms bt.lays)))

export
retainProperty : NamedProperty
retainProperty =
  let wrongMerge = \name, why, merged => MkKill name why $ \(sums, ty) => do
        bt <- buildTable sums
        got <- merged bt ty
        if got == released (owners (==) bt.lays ty) then Right () else Left "caught"
  in named "uop-owned-cells" $ explore $ MkExploreSpec (Plain genCase) (map Single (allFiniteList (Fin 6)))
       checkOwners show []
       [ wrongMerge "merged-fields" "Release two fields of one type once" (\bt, ty => nub <$> releasesOf bt ty)
       , wrongMerge "merged-alternatives" "Release only the first of two alternatives" (\bt, ty => Right (released (owners (\_, _ => True) bt.lays ty))) ]
       (MkBudget 60 60 (Just 300) (Bounded 200))
