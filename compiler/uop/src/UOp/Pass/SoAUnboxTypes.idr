-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Flat scalar product representation, mechanized projection/column-alignment
||| soundness proofs, structurally total product classifier, and statistics for
||| `UOp.Pass.SoAUnbox`.
module UOp.Pass.SoAUnboxTypes

import Data.List
import Data.Maybe
import Data.Nat
import UOp.Arena
import UOp.Bits
import UOp.Types

%default total

-- 1. Flat Scalar Product Representation (`FlatTree`, `SoAColumn`, Projection)

||| Unboxed numeric/boolean scalar types eligible for contiguous SIMD/GPU SoA columns.
public export
data SoAScalarTy : Ty -> Type where
  SoABool    : SoAScalarTy TBool
  SoAInt     : (w : Width) -> (s : Signedness) -> SoAScalarTy (TInt w s)
  SoAF64     : SoAScalarTy TF64
  SoAF32     : SoAScalarTy TF32
  SoAF16     : SoAScalarTy TF16
  SoABF16    : SoAScalarTy TBF16
  SoAF8E4M3  : SoAScalarTy TF8E4M3
  SoAF8E5M2  : SoAScalarTy TF8E5M2
  SoAPacked4 : (k : Packed4Kind) -> SoAScalarTy (TPacked4 k)

public export
decideSoAScalarTy : (t : Ty) -> Maybe (SoAScalarTy t)
decideSoAScalarTy TBool         = Just SoABool
decideSoAScalarTy (TInt w s)    = Just (SoAInt w s)
decideSoAScalarTy TF64          = Just SoAF64
decideSoAScalarTy TF32          = Just SoAF32
decideSoAScalarTy TF16          = Just SoAF16
decideSoAScalarTy TBF16         = Just SoABF16
decideSoAScalarTy TF8E4M3       = Just SoAF8E4M3
decideSoAScalarTy TF8E5M2       = Just SoAF8E5M2
decideSoAScalarTy (TPacked4 k)  = Just (SoAPacked4 k)
decideSoAScalarTy _             = Nothing

public export
isSoAScalarTy : Ty -> Bool
isSoAScalarTy t = isJust (decideSoAScalarTy t)

||| Descriptor for one flattened leaf scalar column carrying an erased scalar witness.
public export
record SoAColumn where
  constructor MkSoAColumn
  colIdx     : Nat
  fieldPath  : List Nat
  scalarTy   : Ty
  0 scalarOk : isSoAScalarTy scalarTy = True

public export
Eq SoAColumn where
  a == b = a.colIdx == b.colIdx && a.fieldPath == b.fieldPath && a.scalarTy == b.scalarTy

public export
Show SoAColumn where
  show c = "col#" ++ show c.colIdx ++ "@" ++ show c.fieldPath ++ ":" ++ show c.scalarTy

||| Parsed tree of a flat single-constructor scalar product (possibly nested).
public export
data FlatTree : Type where
  FTLeaf : (ty : Ty) -> (0 ok : isSoAScalarTy ty = True) -> FlatTree
  FTSum  : (sumId : Nat) -> (fields : List FlatTree) -> FlatTree
  FTProd : (fields : List FlatTree) -> FlatTree

mutual
  public export
  leafCount : FlatTree -> Nat
  leafCount (FTLeaf _ _) = 1
  leafCount (FTSum _ fs) = sumLeafCounts fs
  leafCount (FTProd fs)  = sumLeafCounts fs

  public export
  sumLeafCounts : List FlatTree -> Nat
  sumLeafCounts []        = 0
  sumLeafCounts (t :: ts) = leafCount t + sumLeafCounts ts

mutual
  public export
  flatTreeTy : FlatTree -> Ty
  flatTreeTy (FTLeaf t _)  = t
  flatTreeTy (FTSum sid _) = TSum sid
  flatTreeTy (FTProd fs)   = TProd (flatTreeListTys fs)

  flatTreeListTys : List FlatTree -> List Ty
  flatTreeListTys []        = []
  flatTreeListTys (t :: ts) = flatTreeTy t :: flatTreeListTys ts

public export
prependFieldIdx : Nat -> SoAColumn -> SoAColumn
prependFieldIdx fidx (MkSoAColumn ci path ty ok) = MkSoAColumn ci (fidx :: path) ty ok

||| Transparent structural map so `flattenTreeAt` reduces definitionally in proofs.
public export
mapPrependField : Nat -> List SoAColumn -> List SoAColumn
mapPrependField _    []        = []
mapPrependField fidx (c :: cs) = prependFieldIdx fidx c :: mapPrependField fidx cs

mutual
  ||| Flatten a `FlatTree` into contiguous leaf scalar columns starting at `base`.
  public export
  flattenTreeAt : (base : Nat) -> FlatTree -> List SoAColumn
  flattenTreeAt base (FTLeaf ty ok) = [MkSoAColumn base [] ty ok]
  flattenTreeAt base (FTSum _ fs)   = flattenListAt base 0 fs
  flattenTreeAt base (FTProd fs)    = flattenListAt base 0 fs

  public export
  flattenListAt : (base : Nat) -> (fidx : Nat) -> List FlatTree -> List SoAColumn
  flattenListAt _    _    []        = []
  flattenListAt base fidx (t :: ts) =
    mapPrependField fidx (flattenTreeAt base t) ++ flattenListAt (base + leafCount t) (S fidx) ts

||| Result of projecting a field path within a `FlatTree` starting at column offset `base`.
public export
data FlatProjResult : Type where
  ProjLeaf : (colIdx : Nat) -> (scalarTy : Ty) -> (0 scalarOk : isSoAScalarTy scalarTy = True) -> FlatProjResult
  ProjSub  : (baseCol : Nat) -> (subTree : FlatTree) -> FlatProjResult

public export
stepFieldList : (base : Nat) -> (fidx : Nat) -> List FlatTree -> Maybe (Nat, FlatTree)
stepFieldList _    _     []        = Nothing
stepFieldList base Z     (t :: _)  = Just (base, t)
stepFieldList base (S k) (t :: ts) = stepFieldList (base + leafCount t) k ts

||| Project a full (possibly multi-level) field path through a `FlatTree`.
public export
projectFieldPath : (base : Nat) -> (path : List Nat) -> FlatTree -> Maybe FlatProjResult
projectFieldPath base []        (FTLeaf t ok) = Just (ProjLeaf base t ok)
projectFieldPath base []        ft            = Just (ProjSub base ft)
projectFieldPath _    (_ :: _)  (FTLeaf _ _)  = Nothing
projectFieldPath base (f :: fs) (FTSum _ ts)  =
  case stepFieldList base f ts of Nothing => Nothing; Just (b', sub) => projectFieldPath b' fs sub
projectFieldPath base (f :: fs) (FTProd ts)   =
  case stepFieldList base f ts of Nothing => Nothing; Just (b', sub) => projectFieldPath b' fs sub

||| Project a single `OpField` index `fidx` from `ft` at column offset `base`.
public export
stepFlatField : (base : Nat) -> (fidx : Nat) -> FlatTree -> Maybe FlatProjResult
stepFlatField base fidx ft = projectFieldPath base [fidx] ft

-- HQ 07:23 UTC: Indexed typed field paths, finite suffix table, and exact zip
||| Proof-carrying path from a `FlatTree` root to a specific scalar leaf type.
public export
data FieldPath : (0 tree : FlatTree) -> (0 leafTy : Ty) -> Type where
  HereLeaf : {0 ty : Ty} -> (0 ok : isSoAScalarTy ty = True) -> FieldPath (FTLeaf ty ok) ty
  StepSum  : (sid : Nat) -> (fidx : Nat) -> {0 off : Nat} -> (sub : FlatTree) -> {0 rest : List FlatTree} ->
             (0 hit : stepFieldList 0 fidx rest = Just (off, sub)) ->
             FieldPath sub leafTy -> FieldPath (FTSum sid rest) leafTy
  StepProd : (fidx : Nat) -> {0 off : Nat} -> {0 sub : FlatTree} -> {0 rest : List FlatTree} ->
             (0 hit : stepFieldList 0 fidx rest = Just (off, sub)) ->
             FieldPath sub leafTy -> FieldPath (FTProd rest) leafTy

||| Parse a raw `List Nat` path against `ft`, producing an indexed `FieldPath` or rejecting invalid/non-leaf paths.
public export
checkFieldPath : (ft : FlatTree) -> (path : List Nat) -> Maybe (ty : Ty ** FieldPath ft ty)
checkFieldPath (FTLeaf ty ok) [] = Just (ty ** HereLeaf ok)
checkFieldPath (FTLeaf _ _) (_ :: _) = Nothing
checkFieldPath (FTSum _ _) [] = Nothing
checkFieldPath (FTProd _) [] = Nothing
checkFieldPath (FTSum sid ts) (f :: fs) with (stepFieldList 0 f ts) proof hit
  _ | Nothing = Nothing
  _ | Just (_, sub) = map (\(ty ** p) => (ty ** StepSum sid f sub hit p)) (checkFieldPath sub fs)
checkFieldPath (FTProd ts) (f :: fs) with (stepFieldList 0 f ts) proof hit
  _ | Nothing = Nothing
  _ | Just (_, sub) = map (\(ty ** p) => (ty ** StepProd f hit p)) (checkFieldPath sub fs)

||| Extract `(sumId, fieldIdx, resultTy)` steps for `InstField` emission.
||| Fails closed (`Nothing`) if any step traverses a non-sum `FTProd`.
public export
fieldPathSumSteps : {0 t : FlatTree} -> {0 ty : Ty} -> FieldPath t ty -> Maybe (List (Nat, Nat, Ty))
fieldPathSumSteps (HereLeaf _) = Just []
fieldPathSumSteps (StepProd _ _ _) = Nothing
fieldPathSumSteps (StepSum sid fidx sub _ rest) =
  map (MkPair sid (MkPair fidx (flatTreeTy sub)) ::) (fieldPathSumSteps rest)

||| Finite distinct list of all suffixes of `col.fieldPath` across `ft`.
public export
pathSuffixes : List Nat -> List (List Nat)
pathSuffixes [] = [[]]
pathSuffixes xs@(_ :: rest) = xs :: pathSuffixes rest

public export
treePathSuffixes : FlatTree -> List (List Nat)
treePathSuffixes ft = nub (concatMap (pathSuffixes . (.fieldPath)) (flattenTreeAt 0 ft))

public export
findSuffixIdx : List (List Nat) -> List Nat -> Maybe Nat
findSuffixIdx xs q = go 0 xs
  where
    go : Nat -> List (List Nat) -> Maybe Nat
    go _ [] = Nothing
    go i (y :: ys) = if y == q then Just i else go (S i) ys

||| Length-checked zip that fails closed (`Nothing`) instead of silently dropping elements.
public export
zipExact : List a -> List b -> Maybe (List (a, b))
zipExact [] [] = Just []
zipExact (x :: xs) (y :: ys) = map ((x, y) ::) (zipExact xs ys)
zipExact _ _ = Nothing

-- 2. Representation Invariants (downstream erased proofs live in UOp.Proofs.Pass.SoAUnboxTypes)

public export
0 lenAppend : (xs, ys : List a) -> length (xs ++ ys) = length xs + length ys
lenAppend []        _  = Refl
lenAppend (_ :: xs) ys = cong S (lenAppend xs ys)

public export
0 lenMapPrepend : (fidx : Nat) -> (xs : List SoAColumn) -> length (mapPrependField fidx xs) = length xs
lenMapPrepend _    []        = Refl
lenMapPrepend fidx (_ :: xs) = cong S (lenMapPrepend fidx xs)

mutual
  ||| Flattening any `FlatTree` emits exactly `leafCount ft` scalar columns.
  public export
  0 flattenTreeLengthEq : (base : Nat) -> (ft : FlatTree) -> length (flattenTreeAt base ft) = leafCount ft
  flattenTreeLengthEq _    (FTLeaf _ _) = Refl
  flattenTreeLengthEq base (FTSum _ fs) = flattenListLengthEq base 0 fs
  flattenTreeLengthEq base (FTProd fs)  = flattenListLengthEq base 0 fs

  public export
  0 flattenListLengthEq : (base, fidx : Nat) -> (fs : List FlatTree) -> length (flattenListAt base fidx fs) = sumLeafCounts fs
  flattenListLengthEq _    _    []        = Refl
  flattenListLengthEq base fidx (t :: ts) =
    let l1 = lenAppend (mapPrependField fidx (flattenTreeAt base t)) (flattenListAt (base + leafCount t) (S fidx) ts)
        l2 = trans (lenMapPrepend fidx (flattenTreeAt base t)) (flattenTreeLengthEq base t)
        l3 = flattenListLengthEq (base + leafCount t) (S fidx) ts
    in trans l1 (cong2 (+) l2 l3)

-- 3. FlatProduct Classifier and Statistics

||| Verified flat single-constructor scalar product with K >= 2 leaf scalar columns.
public export
record FlatProduct where
  constructor MkFlatProduct
  rootTy : Ty; tree : FlatTree; columns : List SoAColumn
  0 colCountOk : length columns = leafCount tree
  0 atLeastTwo : LTE 2 (leafCount tree)

public export
0 soaColumnCountPreserved : (fp : FlatProduct) -> length fp.columns = leafCount fp.tree
soaColumnCountPreserved fp = fp.colCountOk

mutual
  parseFlatTree : List (Nat, List (List Ty)) -> List (Nat, List (List Ty)) -> List Nat -> Ty -> Maybe FlatTree
  parseFlatTree allSums rem vis ty with (isSoAScalarTy ty) proof eq
    _ | True  = Just (FTLeaf ty eq)
    _ | False = case ty of
      TSum sid => if elem sid vis then Nothing else case rem of
        [] => Nothing
        _ :: rest => case Data.List.lookup sid allSums of
          Just [fields@(_ :: _)] => map (FTSum sid) (parseFlatTreeList allSums rest (sid :: vis) fields)
          _ => Nothing
      TProd fields@(_ :: _) => map FTProd (parseFlatTreeList allSums rem vis fields)
      _ => Nothing

  parseFlatTreeList : List (Nat, List (List Ty)) -> List (Nat, List (List Ty)) -> List Nat -> List Ty -> Maybe (List FlatTree)
  parseFlatTreeList _ _ _ [] = Just []
  parseFlatTreeList allSums rem vis (t :: ts) = do
    ft <- parseFlatTree allSums rem vis t
    fts <- parseFlatTreeList allSums rem vis ts
    Just (ft :: fts)

||| Classify `ty` against `sums` as a flat single-constructor scalar product (K >= 2).
public export
classifyFlatProduct : List (Nat, List (List Ty)) -> Ty -> Maybe FlatProduct
classifyFlatProduct sums ty = case ty of TSum _ => build ty; TProd _ => build ty; _ => Nothing
  where
    buildWithCount : Ty -> (ft : FlatTree) -> Maybe FlatProduct
    buildWithCount rt ft with (leafCount ft) proof eq
      _ | Z       = Nothing
      _ | S Z     = Nothing
      _ | S (S _) =
        let 0 ge2 : LTE 2 (leafCount ft)
            ge2 = rewrite eq in LTESucc (LTESucc LTEZero)
        in Just (MkFlatProduct rt ft (flattenTreeAt 0 ft) (flattenTreeLengthEq 0 ft) ge2)
    build : Ty -> Maybe FlatProduct
    build rootT = parseFlatTree sums sums [] rootT >>= buildWithCount rootT

public export
record SoAStats where
  constructor MkSoAStats
  arraysUnboxed, columnsEmitted, fieldLoadsRewritten, dropsRewritten, candidatesDeclined : Nat

public export
Eq SoAStats where
  a == b = [a.arraysUnboxed, a.columnsEmitted, a.fieldLoadsRewritten, a.dropsRewritten, a.candidatesDeclined]
        == [b.arraysUnboxed, b.columnsEmitted, b.fieldLoadsRewritten, b.dropsRewritten, b.candidatesDeclined]

public export
Show SoAStats where
  show s = "SoAStats{unboxed=" ++ show s.arraysUnboxed ++ ", cols=" ++ show s.columnsEmitted
        ++ ", fieldLoads=" ++ show s.fieldLoadsRewritten ++ ", drops=" ++ show s.dropsRewritten
        ++ ", declined=" ++ show s.candidatesDeclined ++ "}"

public export zeroSoAStats : SoAStats; zeroSoAStats = MkSoAStats 0 0 0 0 0
public export addSoAStats : SoAStats -> SoAStats -> SoAStats
addSoAStats a b = MkSoAStats (a.arraysUnboxed + b.arraysUnboxed) (a.columnsEmitted + b.columnsEmitted)
  (a.fieldLoadsRewritten + b.fieldLoadsRewritten) (a.dropsRewritten + b.dropsRewritten)
  (a.candidatesDeclined + b.candidatesDeclined)
