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
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

-- 1. Flat Scalar Product Representation (`FlatTree`, `SoAColumn`, Projection)

||| Unboxed numeric/boolean scalar types eligible for contiguous SIMD/GPU SoA columns.
public export
isSoAScalarTy : Ty -> Bool
isSoAScalarTy TBool      = True
isSoAScalarTy (TInt _ _) = True
isSoAScalarTy TF64       = True
isSoAScalarTy TF32       = True
isSoAScalarTy TF16         = True
isSoAScalarTy TBF16        = True
isSoAScalarTy TF8E4M3      = True
isSoAScalarTy TF8E5M2      = True
isSoAScalarTy (TPacked4 _) = True
isSoAScalarTy _          = False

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

public export
flattenTree : FlatTree -> List SoAColumn
flattenTree = flattenTreeAt 0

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

-- 2. Mechanized Representation Invariants & Soundness Proofs

||| Every SoA column scalar is unboxed (no heap header / pointer indirection).
public export
soaScalarIsUnboxed : (t : Ty) -> isSoAScalarTy t = True -> isUnboxedScalar t = True
soaScalarIsUnboxed TBool _ = Refl; soaScalarIsUnboxed (TInt _ _) _ = Refl
soaScalarIsUnboxed TF64 _ = Refl; soaScalarIsUnboxed TF32 _ = Refl
soaScalarIsUnboxed TF16 _ = Refl; soaScalarIsUnboxed TBF16 _ = Refl
soaScalarIsUnboxed TF8E4M3 _ = Refl; soaScalarIsUnboxed TF8E5M2 _ = Refl; soaScalarIsUnboxed (TPacked4 _) _ = Refl
soaScalarIsUnboxed (TVec _ _) h = absurd h
soaScalarIsUnboxed TUnit h = absurd h; soaScalarIsUnboxed TChar h = absurd h
soaScalarIsUnboxed TBig h = absurd h; soaScalarIsUnboxed TStr h = absurd h
soaScalarIsUnboxed TBuilder h = absurd h; soaScalarIsUnboxed THandle h = absurd h
soaScalarIsUnboxed (TSum _) h = absurd h; soaScalarIsUnboxed (TProd _) h = absurd h
soaScalarIsUnboxed (TArray _ _) h = absurd h; soaScalarIsUnboxed (TLArray _ _) h = absurd h
soaScalarIsUnboxed TBuffer h = absurd h; soaScalarIsUnboxed (TIORef _) h = absurd h
soaScalarIsUnboxed (TIOArray _) h = absurd h; soaScalarIsUnboxed (TClosure _) h = absurd h
soaScalarIsUnboxed (TMemo _) h = absurd h; soaScalarIsUnboxed (THolePtr _) h = absurd h
soaScalarIsUnboxed TReuseTok h = absurd h; soaScalarIsUnboxed (TForeign _) h = absurd h

||| Every SoA column scalar requires zero Perceus RC traffic per element.
public export
soaScalarIsNotManaged : (t : Ty) -> isSoAScalarTy t = True -> isManagedTy t = False
soaScalarIsNotManaged TBool _ = Refl; soaScalarIsNotManaged (TInt _ _) _ = Refl
soaScalarIsNotManaged TF64 _ = Refl; soaScalarIsNotManaged TF32 _ = Refl
soaScalarIsNotManaged TF16 _ = Refl; soaScalarIsNotManaged TBF16 _ = Refl
soaScalarIsNotManaged TF8E4M3 _ = Refl; soaScalarIsNotManaged TF8E5M2 _ = Refl; soaScalarIsNotManaged (TPacked4 _) _ = Refl
soaScalarIsNotManaged (TVec _ _) h = absurd h
soaScalarIsNotManaged TUnit h = absurd h; soaScalarIsNotManaged TChar h = absurd h
soaScalarIsNotManaged TBig h = absurd h; soaScalarIsNotManaged TStr h = absurd h
soaScalarIsNotManaged TBuilder h = absurd h; soaScalarIsNotManaged THandle h = absurd h
soaScalarIsNotManaged (TSum _) h = absurd h; soaScalarIsNotManaged (TProd _) h = absurd h
soaScalarIsNotManaged (TArray _ _) h = absurd h; soaScalarIsNotManaged (TLArray _ _) h = absurd h
soaScalarIsNotManaged TBuffer h = absurd h; soaScalarIsNotManaged (TIORef _) h = absurd h
soaScalarIsNotManaged (TIOArray _) h = absurd h; soaScalarIsNotManaged (TClosure _) h = absurd h
soaScalarIsNotManaged (TMemo _) h = absurd h; soaScalarIsNotManaged (THolePtr _) h = absurd h
soaScalarIsNotManaged TReuseTok h = absurd h; soaScalarIsNotManaged (TForeign _) h = absurd h

||| Every SoA column scalar is automatically GPU/SIMD kernel-admissible.
public export
soaScalarIsGpuScalar : (t : Ty) -> isSoAScalarTy t = True -> isGpuScalarTy t = True
soaScalarIsGpuScalar TBool _ = Refl; soaScalarIsGpuScalar (TInt _ _) _ = Refl
soaScalarIsGpuScalar TF64 _ = Refl; soaScalarIsGpuScalar TF32 _ = Refl
soaScalarIsGpuScalar TF16 _ = Refl; soaScalarIsGpuScalar TBF16 _ = Refl
soaScalarIsGpuScalar TF8E4M3 _ = Refl; soaScalarIsGpuScalar TF8E5M2 _ = Refl; soaScalarIsGpuScalar (TPacked4 _) _ = Refl
soaScalarIsGpuScalar (TVec _ _) h = absurd h
soaScalarIsGpuScalar TUnit h = absurd h; soaScalarIsGpuScalar TChar h = absurd h
soaScalarIsGpuScalar TBig h = absurd h; soaScalarIsGpuScalar TStr h = absurd h
soaScalarIsGpuScalar TBuilder h = absurd h; soaScalarIsGpuScalar THandle h = absurd h
soaScalarIsGpuScalar (TSum _) h = absurd h; soaScalarIsGpuScalar (TProd _) h = absurd h
soaScalarIsGpuScalar (TArray _ _) h = absurd h; soaScalarIsGpuScalar (TLArray _ _) h = absurd h
soaScalarIsGpuScalar TBuffer h = absurd h; soaScalarIsGpuScalar (TIORef _) h = absurd h
soaScalarIsGpuScalar (TIOArray _) h = absurd h; soaScalarIsGpuScalar (TClosure _) h = absurd h
soaScalarIsGpuScalar (TMemo _) h = absurd h; soaScalarIsGpuScalar (THolePtr _) h = absurd h
soaScalarIsGpuScalar TReuseTok h = absurd h; soaScalarIsGpuScalar (TForeign _) h = absurd h

||| Every flattened `SoAColumn` yields a valid GPU/SIMD array element type.
public export
0 soaColumnIsGpuScalar : (c : SoAColumn) -> isGpuScalarTy c.scalarTy = True
soaColumnIsGpuScalar (MkSoAColumn _ _ ty ok) = soaScalarIsGpuScalar ty ok

lenAppend : (xs, ys : List a) -> length (xs ++ ys) = length xs + length ys
lenAppend []        _  = Refl
lenAppend (_ :: xs) ys = cong S (lenAppend xs ys)

lenMapPrepend : (fidx : Nat) -> (xs : List SoAColumn) -> length (mapPrependField fidx xs) = length xs
lenMapPrepend _    []        = Refl
lenMapPrepend fidx (_ :: xs) = cong S (lenMapPrepend fidx xs)

mutual
  ||| Flattening any `FlatTree` emits exactly `leafCount ft` scalar columns.
  public export
  flattenTreeLengthEq : (base : Nat) -> (ft : FlatTree) -> length (flattenTreeAt base ft) = leafCount ft
  flattenTreeLengthEq _    (FTLeaf _ _) = Refl
  flattenTreeLengthEq base (FTSum _ fs) = flattenListLengthEq base 0 fs
  flattenTreeLengthEq base (FTProd fs)  = flattenListLengthEq base 0 fs

  public export
  flattenListLengthEq : (base, fidx : Nat) -> (fs : List FlatTree) -> length (flattenListAt base fidx fs) = sumLeafCounts fs
  flattenListLengthEq _    _    []        = Refl
  flattenListLengthEq base fidx (t :: ts) =
    let l1 = lenAppend (mapPrependField fidx (flattenTreeAt base t)) (flattenListAt (base + leafCount t) (S fidx) ts)
        l2 = trans (lenMapPrepend fidx (flattenTreeAt base t)) (flattenTreeLengthEq base t)
        l3 = flattenListLengthEq (base + leafCount t) (S fidx) ts
    in trans l1 (cong2 (+) l2 l3)

data NthSplit : (k : Nat) -> (xs, ys : List a) -> (x : a) -> Type where
  InLeft  : (0 eq : listNth k xs = Just x) -> NthSplit k xs ys x
  InRight : (j : Nat) -> (0 kEq : k = length xs + j) -> (0 eq : listNth j ys = Just x) -> NthSplit k xs ys x

splitListNth : (k : Nat) -> (xs, ys : List a) -> (x : a) -> listNth k (xs ++ ys) = Just x -> NthSplit k xs ys x
splitListNth k     []        ys x prf = InRight k Refl prf
splitListNth Z     (_ :: _)  _  _ prf = InLeft prf
splitListNth (S k) (_ :: xs) ys x prf =
  case splitListNth k xs ys x prf of InLeft eq => InLeft eq; InRight j kEq eq => InRight j (cong S kEq) eq

listNthMapPrepend : (fidx, k : Nat) -> (xs : List SoAColumn) -> (y : SoAColumn) ->
                    listNth k (mapPrependField fidx xs) = Just y ->
                    (x : SoAColumn ** (listNth k xs = Just x, prependFieldIdx fidx x = y))
listNthMapPrepend _    _     []        _ prf = absurd prf
listNthMapPrepend fidx Z     (z :: _)  _ prf = (z ** (Refl, injective prf))
listNthMapPrepend fidx (S k) (_ :: xs) y prf = listNthMapPrepend fidx k xs y prf

plusZeroR : (n : Nat) -> n + 0 = n
plusZeroR Z = Refl; plusZeroR (S n) = cong S (plusZeroR n)

plusSuccR : (a, b : Nat) -> a + S b = S (a + b)
plusSuccR Z _ = Refl; plusSuccR (S a) b = cong S (plusSuccR a b)

mutual
  ||| Every flattened column at position `k` carries `colIdx = base + k`.
  public export
  0 soaColumnIndexMatchesPosition :
    (base : Nat) -> (ft : FlatTree) -> (k : Nat) -> (col : SoAColumn) ->
    listNth k (flattenTreeAt base ft) = Just col -> col.colIdx = base + k
  soaColumnIndexMatchesPosition base (FTLeaf ty ok) Z (MkSoAColumn ci path cty cok) prf =
    case injective prf of Refl => sym (plusZeroR base)
  soaColumnIndexMatchesPosition _ (FTLeaf _ _) (S _) _ prf = absurd prf
  soaColumnIndexMatchesPosition base (FTSum _ fs) k col prf = soaListIndexMatchesPosition base 0 fs k col prf
  soaColumnIndexMatchesPosition base (FTProd fs) k col prf = soaListIndexMatchesPosition base 0 fs k col prf

  0 soaListIndexMatchesPosition :
    (base, fidx : Nat) -> (fs : List FlatTree) -> (k : Nat) -> (col : SoAColumn) ->
    listNth k (flattenListAt base fidx fs) = Just col -> col.colIdx = base + k
  soaListIndexMatchesPosition _ _ [] _ _ prf = absurd prf
  soaListIndexMatchesPosition base fidx (t :: ts) k col prf =
    case splitListNth k (mapPrependField fidx (flattenTreeAt base t))
                        (flattenListAt (base + leafCount t) (S fidx) ts) col prf of
      InLeft eqL =>
        let (c0 ** (eq0, mapEq)) = listNthMapPrepend fidx k (flattenTreeAt base t) col eqL
            ciEq : (colIdx c0 = base + k)
            ciEq = soaColumnIndexMatchesPosition base t k c0 eq0
        in rewrite sym mapEq in case c0 of MkSoAColumn _ _ _ _ => ciEq
      InRight j kEq eqR =>
        let ih : (colIdx col = (base + leafCount t) + j)
            ih = soaListIndexMatchesPosition (base + leafCount t) (S fidx) ts j col eqR
            lenL : (length (mapPrependField fidx (flattenTreeAt base t)) = leafCount t)
            lenL = trans (lenMapPrepend fidx (flattenTreeAt base t)) (flattenTreeLengthEq base t)
            kRew : (k = leafCount t + j)
            kRew = trans kEq (cong (+ j) lenL)
        in trans ih (trans (sym (plusAssociative base (leafCount t) j)) (cong (base +) (sym kRew)))

mutual
  ||| Mechanized field-projection soundness: walking `col.fieldPath` via
  ||| `projectFieldPath` lands on the exact leaf `(col.colIdx, col.scalarTy)`.
  public export
  0 soaFieldProjectionSound :
    (base : Nat) -> (ft : FlatTree) -> (k : Nat) -> (col : SoAColumn) ->
    listNth k (flattenTreeAt base ft) = Just col ->
    projectFieldPath base col.fieldPath ft = Just (ProjLeaf col.colIdx col.scalarTy col.scalarOk)
  soaFieldProjectionSound base (FTLeaf ty ok) Z (MkSoAColumn ci path cty cok) prf =
    case injective prf of Refl => Refl
  soaFieldProjectionSound _ (FTLeaf _ _) (S _) _ prf = absurd prf
  soaFieldProjectionSound base (FTSum _ fs) k col prf =
    let (r ** subPath ** subBase ** subTree ** (pathEq, stepEq, subProj)) = soaListProjectionSound base 0 fs k col prf
    in rewrite pathEq in rewrite stepEq in subProj
  soaFieldProjectionSound base (FTProd fs) k col prf =
    let (r ** subPath ** subBase ** subTree ** (pathEq, stepEq, subProj)) = soaListProjectionSound base 0 fs k col prf
    in rewrite pathEq in rewrite stepEq in subProj

  0 soaListProjectionSound :
    (base, fidx : Nat) -> (fs : List FlatTree) -> (k : Nat) -> (col : SoAColumn) ->
    listNth k (flattenListAt base fidx fs) = Just col ->
    (r : Nat ** subPath : List Nat ** subBase : Nat ** subTree : FlatTree **
      (col.fieldPath = (fidx + r) :: subPath,
       stepFieldList base r fs = Just (subBase, subTree),
       projectFieldPath subBase subPath subTree = Just (ProjLeaf col.colIdx col.scalarTy col.scalarOk)))
  soaListProjectionSound _ _ [] _ _ prf = absurd prf
  soaListProjectionSound base fidx (t :: ts) k col prf =
    case splitListNth k (mapPrependField fidx (flattenTreeAt base t))
                        (flattenListAt (base + leafCount t) (S fidx) ts) col prf of
      InLeft eqL =>
        let (c0 ** (eq0, mapEq)) = listNthMapPrepend fidx k (flattenTreeAt base t) col eqL
            ih = soaFieldProjectionSound base t k c0 eq0
        in case mapEq of
             Refl => case c0 of
               MkSoAColumn _ _ _ _ => (0 ** c0.fieldPath ** base ** t ** (cong (:: c0.fieldPath) (sym (plusZeroR fidx)), Refl, ih))
      InRight j _ eqR =>
        let (r' ** sp ** sb ** st ** (pEq, sEq, proj)) = soaListProjectionSound (base + leafCount t) (S fidx) ts j col eqR
            idxEq : (S (fidx + r') = fidx + S r')
            idxEq = sym (plusSuccR fidx r')
        in (S r' ** sp ** sb ** st ** (trans pEq (cong (:: sp) idxEq), sEq, proj))

-- 3. FlatProduct Classifier, Statistics & Bundle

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

lookupSumCtors : Nat -> List (Nat, List (List Ty)) -> Maybe (List (List Ty))
lookupSumCtors _ [] = Nothing
lookupSumCtors sid ((k, cs) :: rest) = if k == sid then Just cs else lookupSumCtors sid rest

mutual
  parseFlatTree : List (Nat, List (List Ty)) -> List (Nat, List (List Ty)) -> List Nat -> Ty -> Maybe FlatTree
  parseFlatTree allSums rem vis ty with (isSoAScalarTy ty) proof eq
    _ | True  = Just (FTLeaf ty eq)
    _ | False = case ty of
      TSum sid => if elem sid vis then Nothing else case rem of
        [] => Nothing
        _ :: rest => case lookupSumCtors sid allSums of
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
classifyModuleFlatProduct : UIRModule -> Ty -> Maybe FlatProduct
classifyModuleFlatProduct mod = classifyFlatProduct mod.sums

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

||| SSA-register column bundle replacing one boxed AoS array with K scalar column arrays.
public export
record SoABundle where
  constructor MkSoABundle
  logicalArrId : UOpId
  colArrIds    : List UOpId
