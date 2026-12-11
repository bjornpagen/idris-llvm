-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Automatic Struct-of-Arrays (SoA) unboxing pass for flat single-constructor
||| scalar products (`TArray rank elemTy` and `TLArray 1 elemTy`).
|||
||| Splits non-escaping arrays of flat scalar products (`(F64, F64)`, `Vec3`,
||| nested `((F32, F32), F32)`, etc.) into K contiguous unboxed scalar column
||| arrays, eliminates per-element `OpCon` allocations inside `OpArrayBuild`
||| and `OpStore`, rewrites `OpField (OpArrayIndex arr idx) j` chains directly
||| into unit-stride scalar `OpArrayIndex col_j idx` (and `OpLoad col_j idx`),
||| and lowers `OpDrop arr` directly to K column drops.
|||
||| Because the resulting columns are pure unboxed numeric arrays (`isGpuScalarTy`),
||| downstream LLVM O3 / Apple Metal / NVIDIA PTX / Rangeify (`AxisUpcast`) can
||| auto-vectorize and coalesce memory accesses directly.
module UOp.Pass.SoAUnbox

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Layout

%default total

------------------------------------------------------------------------------
-- 1. Flat Scalar Product Classifier (`classifyFlatProduct`)
------------------------------------------------------------------------------

||| Unboxed numeric/boolean scalar types eligible to become contiguous SIMD/GPU
||| SoA columns. Strictly excludes zero-byte `TUnit`, capability tokens, handles,
||| and all heap-managed types.
public export
isSoAScalarTy : Ty -> Bool
isSoAScalarTy TBool      = True
isSoAScalarTy (TInt _ _) = True
isSoAScalarTy TF64       = True
isSoAScalarTy TF32       = True
isSoAScalarTy TF16       = True
isSoAScalarTy TBF16      = True
isSoAScalarTy _          = False

||| Descriptor for one flattened leaf scalar column of a flat scalar product.
||| Carries an erased witness `scalarOk` so non-scalar columns are unrepresentable.
public export
record SoAColumn where
  constructor MkSoAColumn
  colIdx     : Nat
  fieldPath  : List Nat
  scalarTy   : Ty
  0 scalarOk : isSoAScalarTy scalarTy = True

public export
Eq SoAColumn where
  a == b = a.colIdx == b.colIdx
        && a.fieldPath == b.fieldPath
        && a.scalarTy == b.scalarTy

public export
Show SoAColumn where
  show c = "col#" ++ show c.colIdx ++ "@" ++ show c.fieldPath ++ ":" ++ show c.scalarTy

||| Parsed tree of a flat single-constructor scalar product (possibly nested).
||| Constructed once at the boundary by `classifyFlatProduct`: multi-constructor
||| sums, empty atoms, cyclic sums, and managed fields cannot produce a `FlatTree`.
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
prependFieldIdx fidx (MkSoAColumn ci path ty ok) =
  MkSoAColumn ci (fidx :: path) ty ok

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
    mapPrependField fidx (flattenTreeAt base t)
      ++ flattenListAt (base + leafCount t) (S fidx) ts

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
  case stepFieldList base f ts of
    Nothing        => Nothing
    Just (b', sub) => projectFieldPath b' fs sub
projectFieldPath base (f :: fs) (FTProd ts)   =
  case stepFieldList base f ts of
    Nothing        => Nothing
    Just (b', sub) => projectFieldPath b' fs sub

||| Project a single `OpField` index `fidx` from `ft` at column offset `base`.
public export
stepFlatField : (base : Nat) -> (fidx : Nat) -> FlatTree -> Maybe FlatProjResult
stepFlatField base fidx ft = projectFieldPath base [fidx] ft

------------------------------------------------------------------------------
-- 2. Mechanized Representation Invariants & Soundness Proofs
------------------------------------------------------------------------------

||| Every SoA column scalar is unboxed (no heap header / pointer indirection).
public export
soaScalarIsUnboxed : (t : Ty) -> isSoAScalarTy t = True -> isUnboxedScalar t = True
soaScalarIsUnboxed TBool      _ = Refl
soaScalarIsUnboxed (TInt _ _) _ = Refl
soaScalarIsUnboxed TF64       _ = Refl
soaScalarIsUnboxed TF32       _ = Refl
soaScalarIsUnboxed TF16       _ = Refl
soaScalarIsUnboxed TBF16      _ = Refl
soaScalarIsUnboxed TUnit        h = absurd h
soaScalarIsUnboxed TChar        h = absurd h
soaScalarIsUnboxed TBig         h = absurd h
soaScalarIsUnboxed TStr         h = absurd h
soaScalarIsUnboxed TBuilder     h = absurd h
soaScalarIsUnboxed THandle      h = absurd h
soaScalarIsUnboxed (TSum _)     h = absurd h
soaScalarIsUnboxed (TProd _)    h = absurd h
soaScalarIsUnboxed (TArray _ _) h = absurd h
soaScalarIsUnboxed (TLArray _ _) h = absurd h
soaScalarIsUnboxed TBuffer      h = absurd h
soaScalarIsUnboxed (TIORef _)   h = absurd h
soaScalarIsUnboxed (TIOArray _) h = absurd h
soaScalarIsUnboxed (TClosure _) h = absurd h
soaScalarIsUnboxed (TMemo _)    h = absurd h
soaScalarIsUnboxed (THolePtr _) h = absurd h
soaScalarIsUnboxed TReuseTok    h = absurd h
soaScalarIsUnboxed (TForeign _) h = absurd h

||| Every SoA column scalar requires zero Perceus RC traffic per element.
public export
soaScalarIsNotManaged : (t : Ty) -> isSoAScalarTy t = True -> isManagedTy t = False
soaScalarIsNotManaged TBool      _ = Refl
soaScalarIsNotManaged (TInt _ _) _ = Refl
soaScalarIsNotManaged TF64       _ = Refl
soaScalarIsNotManaged TF32       _ = Refl
soaScalarIsNotManaged TF16       _ = Refl
soaScalarIsNotManaged TBF16      _ = Refl
soaScalarIsNotManaged TUnit        h = absurd h
soaScalarIsNotManaged TChar        h = absurd h
soaScalarIsNotManaged TBig         h = absurd h
soaScalarIsNotManaged TStr         h = absurd h
soaScalarIsNotManaged TBuilder     h = absurd h
soaScalarIsNotManaged THandle      h = absurd h
soaScalarIsNotManaged (TSum _)     h = absurd h
soaScalarIsNotManaged (TProd _)    h = absurd h
soaScalarIsNotManaged (TArray _ _) h = absurd h
soaScalarIsNotManaged (TLArray _ _) h = absurd h
soaScalarIsNotManaged TBuffer      h = absurd h
soaScalarIsNotManaged (TIORef _)   h = absurd h
soaScalarIsNotManaged (TIOArray _) h = absurd h
soaScalarIsNotManaged (TClosure _) h = absurd h
soaScalarIsNotManaged (TMemo _)    h = absurd h
soaScalarIsNotManaged (THolePtr _) h = absurd h
soaScalarIsNotManaged TReuseTok    h = absurd h
soaScalarIsNotManaged (TForeign _) h = absurd h

||| Every SoA column scalar is automatically GPU/SIMD kernel-admissible.
public export
soaScalarIsGpuScalar : (t : Ty) -> isSoAScalarTy t = True -> isGpuScalarTy t = True
soaScalarIsGpuScalar TBool      _ = Refl
soaScalarIsGpuScalar (TInt _ _) _ = Refl
soaScalarIsGpuScalar TF64       _ = Refl
soaScalarIsGpuScalar TF32       _ = Refl
soaScalarIsGpuScalar TF16       _ = Refl
soaScalarIsGpuScalar TBF16      _ = Refl
soaScalarIsGpuScalar TUnit        h = absurd h
soaScalarIsGpuScalar TChar        h = absurd h
soaScalarIsGpuScalar TBig         h = absurd h
soaScalarIsGpuScalar TStr         h = absurd h
soaScalarIsGpuScalar TBuilder     h = absurd h
soaScalarIsGpuScalar THandle      h = absurd h
soaScalarIsGpuScalar (TSum _)     h = absurd h
soaScalarIsGpuScalar (TProd _)    h = absurd h
soaScalarIsGpuScalar (TArray _ _) h = absurd h
soaScalarIsGpuScalar (TLArray _ _) h = absurd h
soaScalarIsGpuScalar TBuffer      h = absurd h
soaScalarIsGpuScalar (TIORef _)   h = absurd h
soaScalarIsGpuScalar (TIOArray _) h = absurd h
soaScalarIsGpuScalar (TClosure _) h = absurd h
soaScalarIsGpuScalar (TMemo _)    h = absurd h
soaScalarIsGpuScalar (THolePtr _) h = absurd h
soaScalarIsGpuScalar TReuseTok    h = absurd h
soaScalarIsGpuScalar (TForeign _) h = absurd h

||| Every flattened `SoAColumn` yields a valid GPU/SIMD array element type.
public export
0 soaColumnIsGpuScalar : (c : SoAColumn) -> isGpuScalarTy c.scalarTy = True
soaColumnIsGpuScalar (MkSoAColumn _ _ ty ok) = soaScalarIsGpuScalar ty ok

lenAppend : (xs, ys : List a) -> length (xs ++ ys) = length xs + length ys
lenAppend []        _  = Refl
lenAppend (_ :: xs) ys = cong S (lenAppend xs ys)

lenMapPrepend : (fidx : Nat) -> (xs : List SoAColumn) ->
                length (mapPrependField fidx xs) = length xs
lenMapPrepend _    []        = Refl
lenMapPrepend fidx (_ :: xs) = cong S (lenMapPrepend fidx xs)

mutual
  ||| Flattening any `FlatTree` emits exactly `leafCount ft` scalar columns.
  public export
  flattenTreeLengthEq : (base : Nat) -> (ft : FlatTree) ->
                        length (flattenTreeAt base ft) = leafCount ft
  flattenTreeLengthEq _    (FTLeaf _ _) = Refl
  flattenTreeLengthEq base (FTSum _ fs) = flattenListLengthEq base 0 fs
  flattenTreeLengthEq base (FTProd fs)  = flattenListLengthEq base 0 fs

  public export
  flattenListLengthEq : (base, fidx : Nat) -> (fs : List FlatTree) ->
                        length (flattenListAt base fidx fs) = sumLeafCounts fs
  flattenListLengthEq _    _    []        = Refl
  flattenListLengthEq base fidx (t :: ts) =
    let l1 = lenAppend (mapPrependField fidx (flattenTreeAt base t))
                       (flattenListAt (base + leafCount t) (S fidx) ts)
        l2 = trans (lenMapPrepend fidx (flattenTreeAt base t))
                   (flattenTreeLengthEq base t)
        l3 = flattenListLengthEq (base + leafCount t) (S fidx) ts
    in trans l1 (cong2 (+) l2 l3)

||| View splitting `listNth k (xs ++ ys) = Just x` into left or right segment.
data NthSplit : (k : Nat) -> (xs, ys : List a) -> (x : a) -> Type where
  InLeft  : (0 eq : listNth k xs = Just x) -> NthSplit k xs ys x
  InRight : (j : Nat) -> (0 kEq : k = length xs + j) ->
            (0 eq : listNth j ys = Just x) -> NthSplit k xs ys x

splitListNth : (k : Nat) -> (xs, ys : List a) -> (x : a) ->
               listNth k (xs ++ ys) = Just x -> NthSplit k xs ys x
splitListNth k     []        ys x prf = InRight k Refl prf
splitListNth Z     (_ :: _)  _  _ prf = InLeft prf
splitListNth (S k) (_ :: xs) ys x prf =
  case splitListNth k xs ys x prf of
    InLeft eq        => InLeft eq
    InRight j kEq eq => InRight j (cong S kEq) eq

listNthMapPrepend : (fidx, k : Nat) -> (xs : List SoAColumn) -> (y : SoAColumn) ->
                    listNth k (mapPrependField fidx xs) = Just y ->
                    (x : SoAColumn ** (listNth k xs = Just x, prependFieldIdx fidx x = y))
listNthMapPrepend _    _     []        _ prf = absurd prf
listNthMapPrepend fidx Z     (z :: _)  _ prf = (z ** (Refl, injective prf))
listNthMapPrepend fidx (S k) (_ :: xs) y prf = listNthMapPrepend fidx k xs y prf

plusZeroR : (n : Nat) -> n + 0 = n
plusZeroR Z     = Refl
plusZeroR (S n) = cong S (plusZeroR n)

plusSuccR : (a, b : Nat) -> a + S b = S (a + b)
plusSuccR Z     _ = Refl
plusSuccR (S a) b = cong S (plusSuccR a b)

mutual
  ||| Every flattened column at position `k` carries `colIdx = base + k`,
  ||| guaranteeing O(1) positional alignment between column indices and arrays.
  public export
  0 soaColumnIndexMatchesPosition :
    (base : Nat) -> (ft : FlatTree) -> (k : Nat) -> (col : SoAColumn) ->
    listNth k (flattenTreeAt base ft) = Just col -> col.colIdx = base + k
  soaColumnIndexMatchesPosition base (FTLeaf ty ok) Z (MkSoAColumn ci path cty cok) prf =
    case injective prf of
      Refl => sym (plusZeroR base)
  soaColumnIndexMatchesPosition _ (FTLeaf _ _) (S _) _ prf = absurd prf
  soaColumnIndexMatchesPosition base (FTSum _ fs) k col prf =
    soaListIndexMatchesPosition base 0 fs k col prf
  soaColumnIndexMatchesPosition base (FTProd fs) k col prf =
    soaListIndexMatchesPosition base 0 fs k col prf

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
        in rewrite sym mapEq in
           case c0 of
             MkSoAColumn _ _ _ _ => ciEq
      InRight j kEq eqR =>
        let ih : (colIdx col = (base + leafCount t) + j)
            ih = soaListIndexMatchesPosition (base + leafCount t) (S fidx) ts j col eqR
            lenL : (length (mapPrependField fidx (flattenTreeAt base t)) = leafCount t)
            lenL = trans (lenMapPrepend fidx (flattenTreeAt base t))
                         (flattenTreeLengthEq base t)
            kRew : (k = leafCount t + j)
            kRew = trans kEq (cong (+ j) lenL)
        in trans ih (trans (sym (plusAssociative base (leafCount t) j))
                           (cong (base +) (sym kRew)))

mutual
  ||| Mechanized field-projection soundness theorem: for EVERY flat product tree
  ||| `ft` and EVERY flattened leaf column `col` produced by `flattenTreeAt`,
  ||| walking `col.fieldPath` via `projectFieldPath` lands on the exact leaf
  ||| `(col.colIdx, col.scalarTy)` with zero misalignment or lost fields.
  public export
  0 soaFieldProjectionSound :
    (base : Nat) -> (ft : FlatTree) -> (k : Nat) -> (col : SoAColumn) ->
    listNth k (flattenTreeAt base ft) = Just col ->
    projectFieldPath base col.fieldPath ft = Just (ProjLeaf col.colIdx col.scalarTy col.scalarOk)
  soaFieldProjectionSound base (FTLeaf ty ok) Z (MkSoAColumn ci path cty cok) prf =
    case injective prf of
      Refl => Refl
  soaFieldProjectionSound _ (FTLeaf _ _) (S _) _ prf = absurd prf
  soaFieldProjectionSound base (FTSum _ fs) k col prf =
    let (r ** subPath ** subBase ** subTree ** (pathEq, stepEq, subProj)) =
          soaListProjectionSound base 0 fs k col prf
    in rewrite pathEq in
       rewrite stepEq in
       subProj
  soaFieldProjectionSound base (FTProd fs) k col prf =
    let (r ** subPath ** subBase ** subTree ** (pathEq, stepEq, subProj)) =
          soaListProjectionSound base 0 fs k col prf
    in rewrite pathEq in
       rewrite stepEq in
       subProj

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
               MkSoAColumn _ _ _ _ =>
                 (0 ** c0.fieldPath ** base ** t **
                   (cong (:: c0.fieldPath) (sym (plusZeroR fidx)), Refl, ih))
      InRight j _ eqR =>
        let (r' ** sp ** sb ** st ** (pEq, sEq, proj)) =
              soaListProjectionSound (base + leafCount t) (S fidx) ts j col eqR
            idxEq : (S (fidx + r') = fidx + S r')
            idxEq = sym (plusSuccR fidx r')
        in (S r' ** sp ** sb ** st **
             (trans pEq (cong (:: sp) idxEq), sEq, proj))

||| A verified flat single-constructor scalar product with K >= 2 leaf scalar columns.
||| Types with fewer than 2 scalar columns cannot construct a `FlatProduct`.
public export
record FlatProduct where
  constructor MkFlatProduct
  rootTy       : Ty
  tree         : FlatTree
  columns      : List SoAColumn
  0 colCountOk : length columns = leafCount tree
  0 atLeastTwo : LTE 2 (leafCount tree)

||| Machine-checked column-count preservation invariant on every `FlatProduct`.
public export
0 soaColumnCountPreserved : (fp : FlatProduct) -> length fp.columns = leafCount fp.tree
soaColumnCountPreserved fp = fp.colCountOk

-- Fuel-free structurally total classifier over finite `UIRModule.sums`

lookupSumCtors : Nat -> List (Nat, List (List Ty)) -> Maybe (List (List Ty))
lookupSumCtors _ [] = Nothing
lookupSumCtors sid ((k, cs) :: rest) =
  if k == sid then Just cs else lookupSumCtors sid rest

mutual
  parseFlatTree : (allSums : List (Nat, List (List Ty))) ->
                  (rem : List (Nat, List (List Ty))) ->
                  (vis : List Nat) ->
                  Ty -> Maybe FlatTree
  parseFlatTree allSums rem vis ty with (isSoAScalarTy ty) proof eq
    _ | True  = Just (FTLeaf ty eq)
    _ | False =
      case ty of
        TSum sid =>
          if elem sid vis then Nothing
          else case rem of
            []        => Nothing
            _ :: rest =>
              case lookupSumCtors sid allSums of
                Just [fields@(_ :: _)] =>
                  case parseFlatTreeList allSums rest (sid :: vis) fields of
                    Nothing  => Nothing
                    Just fts => Just (FTSum sid fts)
                _ => Nothing
        TProd fields@(_ :: _) =>
          case parseFlatTreeList allSums rem vis fields of
            Nothing  => Nothing
            Just fts => Just (FTProd fts)
        _ => Nothing

  parseFlatTreeList : (allSums : List (Nat, List (List Ty))) ->
                      (rem : List (Nat, List (List Ty))) ->
                      (vis : List Nat) ->
                      List Ty -> Maybe (List FlatTree)
  parseFlatTreeList _ _ _ [] = Just []
  parseFlatTreeList allSums rem vis (t :: ts) =
    case parseFlatTree allSums rem vis t of
      Nothing => Nothing
      Just ft =>
        case parseFlatTreeList allSums rem vis ts of
          Nothing  => Nothing
          Just fts => Just (ft :: fts)

||| Classify `ty` against `sums` as a flat single-constructor scalar product
||| with at least 2 unboxed scalar leaf columns (recursively flattening nested
||| flat products while rejecting cyclic sums, multi-ctor sums, and managed fields).
public export
classifyFlatProduct : List (Nat, List (List Ty)) -> Ty -> Maybe FlatProduct
classifyFlatProduct sums ty =
  case ty of
    TSum _  => build ty
    TProd _ => build ty
    _       => Nothing
  where
    build : Ty -> Maybe FlatProduct
    build rootT =
      case parseFlatTree sums sums [] rootT of
        Nothing => Nothing
        Just ft => buildWithCount rootT ft
      where
        buildWithCount : Ty -> (ft : FlatTree) -> Maybe FlatProduct
        buildWithCount rt ft with (leafCount ft) proof eq
          _ | Z       = Nothing
          _ | S Z     = Nothing
          _ | S (S _) =
            let 0 ge2 : LTE 2 (leafCount ft)
                ge2 = rewrite eq in LTESucc (LTESucc LTEZero)
            in Just (MkFlatProduct rt ft (flattenTreeAt 0 ft) (flattenTreeLengthEq 0 ft) ge2)

||| Convenience wrapper classifying `ty` against a `UIRModule`'s declared sums.
public export
classifyModuleFlatProduct : UIRModule -> Ty -> Maybe FlatProduct
classifyModuleFlatProduct mod = classifyFlatProduct mod.sums

------------------------------------------------------------------------------
-- 3. Pass Statistics, Column Bundle & Parsed Rewrite Plan Types
------------------------------------------------------------------------------

public export
record SoAStats where
  constructor MkSoAStats
  arraysUnboxed       : Nat
  columnsEmitted      : Nat
  fieldLoadsRewritten : Nat
  dropsRewritten      : Nat
  candidatesDeclined  : Nat

public export
Eq SoAStats where
  a == b = a.arraysUnboxed       == b.arraysUnboxed
        && a.columnsEmitted      == b.columnsEmitted
        && a.fieldLoadsRewritten == b.fieldLoadsRewritten
        && a.dropsRewritten      == b.dropsRewritten
        && a.candidatesDeclined  == b.candidatesDeclined

public export
Show SoAStats where
  show s = "SoAStats{unboxed=" ++ show s.arraysUnboxed
        ++ ", cols=" ++ show s.columnsEmitted
        ++ ", fieldLoads=" ++ show s.fieldLoadsRewritten
        ++ ", drops=" ++ show s.dropsRewritten
        ++ ", declined=" ++ show s.candidatesDeclined ++ "}"

public export
zeroSoAStats : SoAStats
zeroSoAStats = MkSoAStats 0 0 0 0 0

public export
addSoAStats : SoAStats -> SoAStats -> SoAStats
addSoAStats a b = MkSoAStats
  (a.arraysUnboxed       + b.arraysUnboxed)
  (a.columnsEmitted      + b.columnsEmitted)
  (a.fieldLoadsRewritten + b.fieldLoadsRewritten)
  (a.dropsRewritten      + b.dropsRewritten)
  (a.candidatesDeclined  + b.candidatesDeclined)

||| SSA-register column bundle replacing one boxed AoS array with K contiguous
||| unboxed scalar column arrays (zero wrapper heap cell allocated).
public export
record SoABundle where
  constructor MkSoABundle
  logicalArrId : UOpId
  colArrIds    : List UOpId

data ArrayKind : Type where
  AKBuild : (rank : Nat) -> (bodyR : RegionId) -> (retVal : UOpId) -> (exts : List UOpId) -> ArrayKind
  AKAlloc : (allocKind : AllocKind) -> (isLinear : Bool) -> (countId : UOpId) -> ArrayKind

colArrayTy : ArrayKind -> Ty -> Ty
colArrayTy (AKBuild rank _ _ _) sTy = TArray rank sTy
colArrayTy (AKAlloc _ True _)   sTy = TLArray 1 sTy
colArrayTy (AKAlloc _ False _)  sTy = TArray 1 sTy

isLinearKind : ArrayKind -> Bool
isLinearKind (AKAlloc _ True _) = True
isLinearKind _                  = False

record ViewInfo where
  constructor MkViewInfo
  viewId    : UOpId
  parentArr : UOpId
  outRank   : Nat
  home      : RegionId
  tailSrcs  : List UOpId
  flags     : Bits16

record LeafProjection where
  constructor MkLeafProjection
  projNodeId : UOpId
  colIdx     : Nat
  scalarTy   : Ty

record ElemReadInfo where
  constructor MkElemReadInfo
  readId      : UOpId
  arrOrViewId : UOpId
  isLoad      : Bool
  home        : RegionId
  idxSrcs     : List UOpId
  flags       : Bits16
  leaves      : List LeafProjection
  deadFields  : List UOpId

record StoreInfo where
  constructor MkStoreInfo
  storeId : UOpId
  home    : RegionId
  idxId   : UOpId
  valId   : UOpId
  flags   : Bits16

record SwapInfo where
  constructor MkSwapInfo
  swapId : UOpId
  home   : RegionId
  idxI   : UOpId
  idxJ   : UOpId
  flags  : Bits16

record DropInfo where
  constructor MkDropInfo
  dropId   : UOpId
  home     : RegionId
  dropKind : DropKind
  flags    : Bits16

record DupInfo where
  constructor MkDupInfo
  dupId : UOpId
  home  : RegionId
  flags : Bits16

||| Parsed, escape-verified SoA transformation plan for one AoS root array.
record SoAPlan where
  constructor MkSoAPlan
  rootId   : UOpId
  homeRgn  : RegionId
  arrKind  : ArrayKind
  product  : FlatProduct
  views    : List ViewInfo
  reads    : List ElemReadInfo
  stores   : List StoreInfo
  swaps    : List SwapInfo
  drops    : List DropInfo
  dups     : List DupInfo

------------------------------------------------------------------------------
-- 4. Flat NatMap Candidate Discovery, Body Cleanliness & Escape Analysis
------------------------------------------------------------------------------

isSoAAllocKind : AllocKind -> Bool
isSoAAllocKind AllocHeapObject    = True
isSoAAllocKind AllocHeapUncounted = True
isSoAAllocKind AllocLocal         = True
isSoAAllocKind AllocArena         = True
isSoAAllocKind _                  = False

||| Check whether a `FlatTree` path from `curTree` traverses only `FTSum` nodes
||| (required whenever projecting fields from a non-`OpCon` value via `OpField`).
pathUsesOnlySums : List Nat -> FlatTree -> Bool
pathUsesOnlySums []        _             = True
pathUsesOnlySums (f :: fs) (FTSum _ ts)  =
  case stepFieldList 0 f ts of
    Nothing       => False
    Just (_, sub) => pathUsesOnlySums fs sub
pathUsesOnlySums _         _             = False

||| Verify that cloning `startId` inside `bodyR` reaches zero un-eliminated `OpCon`
||| nodes (simplifying `OpField(OpCon)` and `OpTag(OpCon)` on the fly).
canCloneWithoutCon : NatMap UOpNode -> RegionId -> Nat -> UOpId -> Bool
canCloneWithoutCon nodeMap bodyR bound startId =
  go bound [startId] nsEmpty
  where
    go : Nat -> List UOpId -> NatSet -> Bool
    go _ [] _ = True
    go Z _ _  = False
    go (S fuel) (u :: work) seen =
      if nsMember u seen then go fuel work seen
      else case nmLookup u nodeMap of
        Nothing => False
        Just nd =>
          if nd.home /= bodyR then go fuel work (nsInsert u seen)
          else case (nd.op, nd.arg, nd.src) of
            (OpField, ArgField sid 0 fidx, [baseId]) =>
              case nmLookup baseId nodeMap of
                Just bnd =>
                  case (bnd.op, bnd.arg) of
                    (OpCon, ArgCon sid' 0 0) =>
                      if sid == sid'
                        then case listNth fidx bnd.src of
                               Just fArg => go fuel (fArg :: work) (nsInsert u seen)
                               Nothing   => False
                        else go fuel (baseId :: work) (nsInsert u seen)
                    _ => go fuel (baseId :: work) (nsInsert u seen)
                Nothing => False
            (OpTag, ArgNone, [baseId]) =>
              case nmLookup baseId nodeMap of
                Just bnd =>
                  case (bnd.op, bnd.arg) of
                    (OpCon, ArgCon _ _ 0) => go fuel work (nsInsert u seen)
                    _ => go fuel (baseId :: work) (nsInsert u seen)
                Nothing => False
            (OpCon, _, _) => False
            (OpParam, _, _) => go fuel work (nsInsert u seen)
            _ =>
              if opRole nd.op == RolePure
                then go fuel (nd.src ++ work) (nsInsert u seen)
                else False

||| Verify that leaf path `path` resolves from `curId` inside `bodyR` with zero
||| surviving `OpCon` nodes in the sliced column body.
canResolveBodyPath : NatMap UOpNode -> RegionId -> Nat -> UOpId -> List Nat -> FlatTree -> Bool
canResolveBodyPath _       _     Z        _     _    _       = False
canResolveBodyPath nodeMap bodyR (S fuel) curId path curTree =
  case path of
    [] => canCloneWithoutCon nodeMap bodyR (S fuel) curId
    (f :: rest) =>
      case nmLookup curId nodeMap of
        Nothing => False
        Just nd =>
          case (nd.op, nd.arg, nd.src) of
            (OpCon, ArgCon sid 0 0, args) =>
              case curTree of
                FTSum sid' ts =>
                  if sid == sid'
                    then case (listNth f args, stepFieldList 0 f ts) of
                           (Just childId, Just (_, subT)) =>
                             canResolveBodyPath nodeMap bodyR fuel childId rest subT
                           _ => False
                    else False
                _ => False
            (OpWhere, ArgNone, [condId, tId, eId]) =>
              if nd.home == bodyR
                then canCloneWithoutCon nodeMap bodyR (S fuel) condId
                  && canResolveBodyPath nodeMap bodyR fuel tId path curTree
                  && canResolveBodyPath nodeMap bodyR fuel eId path curTree
                else pathUsesOnlySums path curTree
            (OpField, ArgField sid 0 f0, [baseId]) =>
              case nmLookup baseId nodeMap of
                Just bnd =>
                  case (bnd.op, bnd.arg) of
                    (OpCon, ArgCon sid' 0 0) =>
                      if sid == sid'
                        then case listNth f0 bnd.src of
                               Just fArg => canResolveBodyPath nodeMap bodyR fuel fArg path curTree
                               Nothing   => False
                        else pathUsesOnlySums path curTree && canCloneWithoutCon nodeMap bodyR (S fuel) curId
                    _ => pathUsesOnlySums path curTree && canCloneWithoutCon nodeMap bodyR (S fuel) curId
                Nothing => False
            _ =>
              pathUsesOnlySums path curTree && canCloneWithoutCon nodeMap bodyR (S fuel) curId

||| Verify that a stored value `valId` in `OpStore` can be decomposed into K leaf
||| scalar values (via `OpCon` peeling and/or legal `OpField` projections).
canResolveStorePath : NatMap UOpNode -> Nat -> UOpId -> List Nat -> FlatTree -> Bool
canResolveStorePath _       Z        _     _    _       = False
canResolveStorePath nodeMap (S fuel) curId path curTree =
  case path of
    [] => True
    (f :: rest) =>
      case nmLookup curId nodeMap of
        Nothing => False
        Just nd =>
          case (nd.op, nd.arg, nd.src) of
            (OpCon, ArgCon sid 0 0, args) =>
              case curTree of
                FTSum sid' ts =>
                  if sid == sid'
                    then case (listNth f args, stepFieldList 0 f ts) of
                           (Just childId, Just (_, subT)) =>
                             canResolveStorePath nodeMap fuel childId rest subT
                           _ => False
                    else False
                _ => False
            _ => pathUsesOnlySums path curTree

bodyNodeClean : UOpId -> UOpId -> UOpNode -> Bool
bodyNodeClean rootId termId bn =
  not (elem rootId bn.src) &&
  (bn.nodeId == termId
   || bn.op == OpParam
   || opRole bn.op == RolePure
   || (case (bn.op, bn.arg) of
         (OpCon, ArgCon _ 0 0) => True
         _                     => False))

||| Extract candidate root producer (`OpArrayBuild` or `OpAlloc`) with its `FlatProduct`.
classifyRootCandidate : List (Nat, List (List Ty)) -> NatMap UOpNode -> NatMap RegionNode ->
                        NatMap (List RegionId) -> NatMap (List UOpNode) -> Nat ->
                        UOpNode -> Maybe (ArrayKind, FlatProduct)
classifyRootCandidate sums nodeMap rgnMap childMap rgnNodesMap nodeBound nd =
  case (nd.op, nd.arg, nd.ty) of
    (OpArrayBuild, ArgArrayBuild rank bodyR, TArray rk elemTy) =>
      if rank /= rk || length nd.src /= rank then Nothing
      else case classifyFlatProduct sums elemTy of
        Nothing => Nothing
        Just fp =>
          case nmLookup bodyR rgnMap of
            Nothing => Nothing
            Just bodyRn =>
              if bodyRn.kind /= RgnArrayBody
                 || bodyRn.parent /= Just nd.home
                 || length bodyRn.params /= rank
                 || not (isNil (fromMaybe [] (nmLookup bodyR childMap)))
                then Nothing
                else case nmLookup bodyRn.term nodeMap of
                  Just termNd =>
                    case (termNd.op, termNd.src) of
                      (OpReturn, [retVal]) =>
                        let bNodes = fromMaybe [] (nmLookup bodyR rgnNodesMap)
                        in if all (bodyNodeClean nd.nodeId bodyRn.term) bNodes
                              && all (\col => canResolveBodyPath nodeMap bodyR nodeBound retVal col.fieldPath fp.tree)
                                     fp.columns
                             then Just (AKBuild rank bodyR retVal nd.src, fp)
                             else Nothing
                      _ => Nothing
                  Nothing => Nothing
    (OpAlloc, ArgAlloc ak, TLArray 1 elemTy) =>
      if not (isSoAAllocKind ak) then Nothing
      else case nd.src of
        [cntId] => map (\fp => (AKAlloc ak True cntId, fp)) (classifyFlatProduct sums elemTy)
        _       => Nothing
    (OpAlloc, ArgAlloc ak, TArray 1 elemTy) =>
      if not (isSoAAllocKind ak) then Nothing
      else case nd.src of
        [cntId] => map (\fp => (AKAlloc ak False cntId, fp)) (classifyFlatProduct sums elemTy)
        _       => Nothing
    _ => Nothing

||| Check whether an `OpArrayBuild` / `OpAlloc` node has a `FlatProduct` element type
||| (used to count genuinely declined candidates once no eligible candidates remain).
isRawFlatProductArrayNode : List (Nat, List (List Ty)) -> UOpNode -> Bool
isRawFlatProductArrayNode sums nd =
  case (nd.op, nd.ty) of
    (OpArrayBuild, TArray _ elemTy)  => isJust (classifyFlatProduct sums elemTy)
    (OpAlloc,      TLArray 1 elemTy) => isJust (classifyFlatProduct sums elemTy)
    (OpAlloc,      TArray 1 elemTy)  => isJust (classifyFlatProduct sums elemTy)
    _                                => False

record GraphIndex where
  constructor MkGraphIndex
  nodeMap     : NatMap UOpNode
  rgnMap      : NatMap RegionNode
  useMap      : NatMap (List UOpId)
  childMap    : NatMap (List RegionId)
  rgnNodesMap : NatMap (List UOpNode)
  stmtSet     : NatSet

dedupIds : List UOpId -> List UOpId
dedupIds []        = []
dedupIds (x :: xs) = if elem x xs then dedupIds xs else x :: dedupIds xs

buildGraphIndex : FnGraph -> GraphIndex
buildGraphIndex fg =
  let nm  = nmFromList (map (\nd => (nd.nodeId, nd)) fg.nodes)
      rm  = nmFromList (map (\rn => (rn.rgnId, rn)) fg.regions)
      um  = foldl (\acc, nd => foldl (\a, s => nmCons s nd.nodeId a) acc (dedupIds nd.src)) nmEmpty fg.nodes
      cm  = foldl (\acc, rn => case rn.parent of
                                 Just p  => nmCons p rn.rgnId acc
                                 Nothing => acc) nmEmpty fg.regions
      rnm = foldl (\acc, nd => nmCons nd.home nd acc) nmEmpty fg.nodes
      ss  = foldl (\acc, rn => foldl (\s, u => nsInsert u s) acc rn.stmts) nsEmpty fg.regions
  in MkGraphIndex nm rm um cm rnm ss

||| Pure transitive `OpField` chain checker backed by O(log N) `NatMap`: accepts an
||| `OpArrayIndex` or `OpLoad` iff every transitive use projects to a leaf scalar column.
checkElemUses : GraphIndex -> Nat -> UOpId -> FlatTree ->
                Maybe (List LeafProjection, List UOpId)
checkElemUses gi maxSteps elemId rootTree =
  go maxSteps [(elemId, 0, rootTree)] [] []
  where
    stepUsers : UOpId -> Nat -> FlatTree -> List UOpId ->
                List (UOpId, Nat, FlatTree) -> List LeafProjection -> List UOpId ->
                Maybe (List (UOpId, Nat, FlatTree), List LeafProjection, List UOpId)
    stepUsers _ _ _ [] wk ls ds = Just (wk, ls, ds)
    stepUsers curId curBase curTree (uId :: us) wk ls ds =
      case nmLookup uId gi.nodeMap of
        Nothing => Nothing
        Just fNd =>
          case (fNd.op, fNd.arg, fNd.src, curTree) of
            (OpField, ArgField sid 0 fidx, [srcId], FTSum sid' _) =>
              if srcId /= curId || sid /= sid' then Nothing
              else case stepFlatField curBase fidx curTree of
                Just (ProjLeaf colIdx sTy _) =>
                  stepUsers curId curBase curTree us wk (MkLeafProjection uId colIdx sTy :: ls) ds
                Just (ProjSub nextBase subTree) =>
                  stepUsers curId curBase curTree us ((uId, nextBase, subTree) :: wk) ls (uId :: ds)
                Nothing => Nothing
            _ => Nothing

    go : Nat -> List (UOpId, Nat, FlatTree) -> List LeafProjection -> List UOpId ->
         Maybe (List LeafProjection, List UOpId)
    go _ [] ls ds = Just (reverse ls, reverse ds)
    go Z (_ :: _) _ _ = Nothing
    go (S fuel) ((curId, curBase, curTree) :: rest) ls ds =
      let users = fromMaybe [] (nmLookup curId gi.useMap)
      in case stepUsers curId curBase curTree users rest ls ds of
           Nothing               => Nothing
           Just (wk1, ls1, ds1)  => go fuel wk1 ls1 ds1

record CandAcc where
  constructor MkCandAcc
  vis    : NatSet
  work   : List UOpId
  views  : List ViewInfo
  reads  : List ElemReadInfo
  stores : List StoreInfo
  swaps  : List SwapInfo
  drops  : List DropInfo
  dups   : List DupInfo

||| Run escape analysis and parse a complete `SoAPlan` for one candidate root
||| using O(log N) flat `NatMap`/`NatSet` indices.
checkCandidate : GraphIndex -> Nat -> UOpNode -> ArrayKind -> FlatProduct -> Maybe SoAPlan
checkCandidate gi cap rootNd arrKind fp =
  go (S cap) (MkCandAcc (nsInsert rootNd.nodeId nsEmpty) [rootNd.nodeId] [] [] [] [] [] [])
  where
    stepUser : UOpId -> CandAcc -> UOpId -> Maybe CandAcc
    stepUser curArrId acc uId =
      case nmLookup uId gi.nodeMap of
        Nothing => Nothing
        Just uNd =>
          case (uNd.op, uNd.arg, uNd.src) of
            (OpArrayView, ArgArrayView outRk, base :: off :: tailRest) =>
              if base == curArrId && not (isLinearKind arrKind) && not (elem curArrId (off :: tailRest))
                then if nsMember uId acc.vis
                       then Just acc
                       else Just ({ vis   := nsInsert uId acc.vis
                                  , views := MkViewInfo uId curArrId outRk uNd.home (off :: tailRest) uNd.flags :: acc.views
                                  , work  := acc.work ++ [uId] } acc)
                else Nothing
            (OpArrayIndex, ArgNone, base :: idxs) =>
              if base == curArrId && not (isLinearKind arrKind) && not (elem curArrId idxs)
                then case checkElemUses gi (S cap) uId fp.tree of
                       Nothing       => Nothing
                       Just (ls, ds) =>
                         Just ({ reads := MkElemReadInfo uId curArrId False uNd.home idxs uNd.flags ls ds :: acc.reads } acc)
                else Nothing
            (OpLoad, ArgLoad LoadBorrow, [base, idx]) =>
              if base == curArrId && isLinearKind arrKind && idx /= curArrId
                then case checkElemUses gi (S cap) uId fp.tree of
                       Nothing       => Nothing
                       Just (ls, ds) =>
                         Just ({ reads := MkElemReadInfo uId curArrId True uNd.home [idx] uNd.flags ls ds :: acc.reads } acc)
                else Nothing
            (OpStore, ArgStore StoreRaw, [base, idx, val]) =>
              if base == curArrId && curArrId == rootNd.nodeId
                 && isLinearKind arrKind && idx /= curArrId && val /= curArrId
                 && all (\col => canResolveStorePath gi.nodeMap (S cap) val col.fieldPath fp.tree) fp.columns
                then Just ({ stores := MkStoreInfo uId uNd.home idx val uNd.flags :: acc.stores } acc)
                else Nothing
            (OpSwap, ArgNone, [base, idxI, idxJ]) =>
              if base == curArrId && curArrId == rootNd.nodeId
                 && isLinearKind arrKind && idxI /= curArrId && idxJ /= curArrId
                then Just ({ swaps := MkSwapInfo uId uNd.home idxI idxJ uNd.flags :: acc.swaps } acc)
                else Nothing
            (OpDrop, ArgDrop dk, [base]) =>
              if base == curArrId && curArrId == rootNd.nodeId
                 && dk /= DropToken && dk /= DropMaybeToken
                then Just ({ drops := MkDropInfo uId uNd.home dk uNd.flags :: acc.drops } acc)
                else Nothing
            (OpDup, ArgNone, [base]) =>
              if base == curArrId && curArrId == rootNd.nodeId
                then Just ({ dups := MkDupInfo uId uNd.home uNd.flags :: acc.dups } acc)
                else Nothing
            _ => Nothing

    stepUsers : UOpId -> List UOpId -> CandAcc -> Maybe CandAcc
    stepUsers _ [] acc = Just acc
    stepUsers curArrId (u :: us) acc =
      case stepUser curArrId acc u of
        Nothing   => Nothing
        Just acc1 => stepUsers curArrId us acc1

    go : Nat -> CandAcc -> Maybe SoAPlan
    go _ (MkCandAcc _ [] vs rs ss sw dr dp) =
      Just (MkSoAPlan rootNd.nodeId rootNd.home arrKind fp
              (reverse vs) (reverse rs) (reverse ss) (reverse sw) (reverse dr) (reverse dp))
    go Z _ = Nothing
    go (S fuel) acc =
      case acc.work of
        [] => Nothing
        (curArrId :: rest) =>
          let users = fromMaybe [] (nmLookup curArrId gi.useMap)
          in case stepUsers curArrId users ({ work := rest } acc) of
               Nothing   => Nothing
               Just acc1 => go fuel acc1

nextNodeIdS : FnGraph -> UOpId
nextNodeIdS fg = foldl (\acc, nd => max acc (S nd.nodeId)) 0 fg.nodes

nextRegionIdS : FnGraph -> RegionId
nextRegionIdS fg = foldl (\acc, rn => max acc (S rn.rgnId)) 0 fg.regions

||| Locate the first SoA-eligible candidate array in `fg`. When none is eligible,
||| also returns the count of remaining flat-product array nodes safely declined.
findFirstSoAPlan : List (Nat, List (List Ty)) -> FnGraph -> GraphIndex -> (Maybe SoAPlan, Nat)
findFirstSoAPlan sums fg gi =
  let cap = S (nextNodeIdS fg)
  in scan cap fg.nodes
  where
    scan : Nat -> List UOpNode -> (Maybe SoAPlan, Nat)
    scan _ [] =
      (Nothing, length (filter (isRawFlatProductArrayNode sums) fg.nodes))
    scan cap (nd :: ns) =
      case classifyRootCandidate sums gi.nodeMap gi.rgnMap gi.childMap gi.rgnNodesMap cap nd of
        Nothing => scan cap ns
        Just (ak, fp) =>
          case checkCandidate gi cap nd ak fp of
            Just plan => (Just plan, 0)
            Nothing   => scan cap ns

------------------------------------------------------------------------------
-- 5. Zero-Allocation SoA Column Rewrite (`applySoAPlan`)
------------------------------------------------------------------------------

record RwState where
  constructor MkRwState
  nextNode    : UOpId
  nextRgn     : RegionId
  newNodesRev : List UOpNode
  newRgnsRev  : List RegionNode
  stmtRepls   : NatMap (List UOpId)
  substMap    : NatMap UOpId
  deadNodes   : NatSet
  deadRgns    : NatSet
  peeledCons  : List UOpId

initRwState : FnGraph -> RwState
initRwState fg =
  MkRwState (nextNodeIdS fg) (nextRegionIdS fg) [] [] nmEmpty nmEmpty nsEmpty nsEmpty []

allocRwNode : Op -> Bits16 -> Ty -> RegionId -> List UOpId -> ArgPayload -> RwState -> (UOpId, RwState)
allocRwNode op fl ty home srcs arg st =
  let nid = st.nextNode
      nd  = MkUOpNode nid op fl ty home srcs arg
  in (nid, { nextNode := S nid, newNodesRev := nd :: st.newNodesRev } st)

allocRwRgnId : RwState -> (RegionId, RwState)
allocRwRgnId st = (st.nextRgn, { nextRgn := S st.nextRgn } st)

addRwRegion : RegionNode -> RwState -> RwState
addRwRegion rn st = { newRgnsRev := rn :: st.newRgnsRev } st

setStmtRepl : UOpId -> List UOpId -> RwState -> RwState
setStmtRepl oldId newIds st = { stmtRepls := nmInsert oldId newIds st.stmtRepls } st

addSubst : UOpId -> UOpId -> RwState -> RwState
addSubst oldId newId st = { substMap := nmInsert oldId newId st.substMap } st

markDeadNode : UOpId -> RwState -> RwState
markDeadNode u st = { deadNodes := nsInsert u st.deadNodes } st

markDeadRgn : RegionId -> RwState -> RwState
markDeadRgn r st = { deadRgns := nsInsert r st.deadRgns } st

recordPeeledCon : UOpId -> RwState -> RwState
recordPeeledCon u st = { peeledCons := u :: st.peeledCons } st

-- Per-column `OpArrayBuild` body slicer (zero `OpCon` emitted!)

mutual
  cloneBodyDep : NatMap UOpNode -> RegionId -> RegionId -> Nat ->
                 UOpId -> NatMap UOpId -> RwState -> (UOpId, NatMap UOpId, RwState)
  cloneBodyDep _ _ _ Z u cmap st = (u, cmap, st)
  cloneBodyDep nodeMap oldR newR (S fuel) u cmap st =
    case nmLookup u cmap of
      Just mapped => (mapped, cmap, st)
      Nothing =>
        case nmLookup u nodeMap of
          Nothing => (u, cmap, st)
          Just nd =>
            if nd.home /= oldR then (u, cmap, st)
            else case (nd.op, nd.arg, nd.src) of
              (OpField, ArgField sid 0 fidx, [baseId]) =>
                case nmLookup baseId nodeMap of
                  Just bnd =>
                    case (bnd.op, bnd.arg) of
                      (OpCon, ArgCon sid' 0 0) =>
                        if sid == sid'
                          then case listNth fidx bnd.src of
                                 Just fArg =>
                                   let (res, cm1, st1) = cloneBodyDep nodeMap oldR newR fuel fArg cmap st
                                   in (res, nmInsert u res cm1, st1)
                                 Nothing => cloneNormal nodeMap oldR newR fuel nd cmap st
                          else cloneNormal nodeMap oldR newR fuel nd cmap st
                      _ => cloneNormal nodeMap oldR newR fuel nd cmap st
                  Nothing => cloneNormal nodeMap oldR newR fuel nd cmap st
              (OpTag, ArgNone, [baseId]) =>
                case nmLookup baseId nodeMap of
                  Just bnd =>
                    case (bnd.op, bnd.arg) of
                      (OpCon, ArgCon _ cid 0) =>
                        let (cId, st1) = allocRwNode OpConst 0 (TInt W32 Unsigned) newR []
                                           (ArgConst (CBits W32 Unsigned (cast cid))) st
                        in (cId, nmInsert u cId cmap, st1)
                      _ => cloneNormal nodeMap oldR newR fuel nd cmap st
                  Nothing => cloneNormal nodeMap oldR newR fuel nd cmap st
              _ => cloneNormal nodeMap oldR newR fuel nd cmap st

  cloneNormal : NatMap UOpNode -> RegionId -> RegionId -> Nat ->
                UOpNode -> NatMap UOpId -> RwState -> (UOpId, NatMap UOpId, RwState)
  cloneNormal nodeMap oldR newR fuel nd cmap st =
    let (newSrcs, cm1, st1) = cloneBodyDepList nodeMap oldR newR fuel nd.src cmap st
        (newId, st2) = allocRwNode nd.op nd.flags nd.ty newR newSrcs nd.arg st1
    in (newId, nmInsert nd.nodeId newId cm1, st2)

  cloneBodyDepList : NatMap UOpNode -> RegionId -> RegionId -> Nat ->
                     List UOpId -> NatMap UOpId -> RwState -> (List UOpId, NatMap UOpId, RwState)
  cloneBodyDepList _ _ _ _ [] cmap st = ([], cmap, st)
  cloneBodyDepList nodeMap oldR newR fuel (s :: ss) cmap st =
    let (s', cm1, st1) = cloneBodyDep nodeMap oldR newR fuel s cmap st
        (ss', cm2, st2) = cloneBodyDepList nodeMap oldR newR fuel ss cm1 st1
    in (s' :: ss', cm2, st2)

||| Emit a pure `OpField` projection chain from an already-cloned/dominating struct
||| node down to the leaf column scalar.
emitFieldChain : RegionId -> UOpId -> List Nat -> FlatTree ->
                 List UOpId -> RwState -> (UOpId, List UOpId, RwState)
emitFieldChain _    curId []        _            accRev st = (curId, reverse accRev, st)
emitFieldChain home curId (f :: fs) (FTSum sid ts) accRev st =
  case stepFieldList 0 f ts of
    Nothing => (curId, reverse accRev, st)
    Just (_, subTree) =>
      let fTy = flatTreeTy subTree
          (fId, st1) = allocRwNode OpField 0 fTy home [curId] (ArgField sid 0 f) st
      in emitFieldChain home fId fs subTree (fId :: accRev) st1
emitFieldChain _ curId _ _ accRev st = (curId, reverse accRev, st)

||| Walk `path` from `curId` inside `oldR`, peeling `OpCon` and splitting `OpWhere`
||| so each column `OpArrayBuild` computes only its own scalar leaf with 0 `OpCon`s.
resolveLeafInBody : NatMap UOpNode -> RegionId -> RegionId -> Nat ->
                    UOpId -> List Nat -> FlatTree ->
                    NatMap UOpId -> List UOpId -> RwState ->
                    (UOpId, NatMap UOpId, List UOpId, RwState)
resolveLeafInBody _ _ _ Z curId _ _ cmap extraRev st = (curId, cmap, extraRev, st)
resolveLeafInBody nodeMap oldR newR (S fuel) curId path curTree cmap extraRev st =
  case path of
    [] =>
      let (nid, cm1, st1) = cloneBodyDep nodeMap oldR newR (S fuel) curId cmap st
      in (nid, cm1, extraRev, st1)
    (f :: rest) =>
      case nmLookup curId nodeMap of
        Nothing => (curId, cmap, extraRev, st)
        Just nd =>
          case (nd.op, nd.arg, nd.src) of
            (OpCon, ArgCon sid 0 0, args) =>
              case curTree of
                FTSum sid' ts =>
                  if sid == sid'
                    then case (listNth f args, stepFieldList 0 f ts) of
                           (Just childId, Just (_, subT)) =>
                             resolveLeafInBody nodeMap oldR newR fuel childId rest subT cmap extraRev st
                           _ => fallback curId cmap extraRev st
                    else fallback curId cmap extraRev st
                _ => fallback curId cmap extraRev st
            (OpWhere, ArgNone, [condId, tId, eId]) =>
              if nd.home == oldR
                then let (c', cm1, st1) = cloneBodyDep nodeMap oldR newR (S fuel) condId cmap st
                         (t', cm2, ex1, st2) = resolveLeafInBody nodeMap oldR newR fuel tId path curTree cm1 extraRev st1
                         (e', cm3, ex2, st3) = resolveLeafInBody nodeMap oldR newR fuel eId path curTree cm2 ex1 st2
                         leafTy = case projectFieldPath 0 path curTree of
                                    Just (ProjLeaf _ sTy _) => sTy
                                    _                       => nd.ty
                         (wId, st4) = allocRwNode OpWhere nd.flags leafTy newR [c', t', e'] ArgNone st3
                     in (wId, cm3, ex2, st4)
                else fallback curId cmap extraRev st
            (OpField, ArgField sid 0 f0, [baseId]) =>
              case nmLookup baseId nodeMap of
                Just bnd =>
                  case (bnd.op, bnd.arg) of
                    (OpCon, ArgCon sid' 0 0) =>
                      if sid == sid'
                        then case listNth f0 bnd.src of
                               Just fArg => resolveLeafInBody nodeMap oldR newR fuel fArg path curTree cmap extraRev st
                               Nothing   => fallback curId cmap extraRev st
                        else fallback curId cmap extraRev st
                    _ => fallback curId cmap extraRev st
                Nothing => fallback curId cmap extraRev st
            _ => fallback curId cmap extraRev st
  where
    fallback : UOpId -> NatMap UOpId -> List UOpId -> RwState ->
               (UOpId, NatMap UOpId, List UOpId, RwState)
    fallback baseOld cm exR st0 =
      let (baseCloned, cm1, st1) = cloneBodyDep nodeMap oldR newR (S fuel) baseOld cm st0
          (leafId, fChain, st2)  = emitFieldChain newR baseCloned path curTree [] st1
      in (leafId, cm1, reverse fChain ++ exR, st2)

cloneRegionParams : NatMap UOpNode -> RegionId -> List UOpId ->
                    NatMap UOpId -> RwState -> (List UOpId, NatMap UOpId, RwState)
cloneRegionParams _ _ [] cmap st = ([], cmap, st)
cloneRegionParams nodeMap newR (p :: ps) cmap st =
  let (ty, arg) = case nmLookup p nodeMap of
                    Just pnd => (pnd.ty, pnd.arg)
                    Nothing  => (TInt W64 Signed, ArgParamSlot 0 Borrow)
      (np, st1) = allocRwNode OpParam 0 ty newR [] arg st
      (restPs, cm1, st2) = cloneRegionParams nodeMap newR ps (nmInsert p np cmap) st1
  in (np :: restPs, cm1, st2)

buildColumnArrayNode : GraphIndex -> Nat -> RegionId -> Nat -> RegionId ->
                       UOpId -> List UOpId -> FlatTree -> SoAColumn ->
                       RwState -> (UOpId, RwState)
buildColumnArrayNode gi nodeBound homeRgn rank oldBodyR retVal exts rootTree col st0 =
  case nmLookup oldBodyR gi.rgnMap of
    Nothing => (0, st0)
    Just oldBody =>
      let (newR, st1) = allocRwRgnId st0
          (newParams, cmap0, st2) = cloneRegionParams gi.nodeMap newR oldBody.params nmEmpty st1
          bodyStartId = st2.nextNode
          (leafId, cmap1, extraFieldsRev, st3) =
            resolveLeafInBody gi.nodeMap oldBodyR newR nodeBound retVal col.fieldPath rootTree cmap0 [] st2
          baseStmts = collectLocalStmts bodyStartId cmap1 oldBody.stmts nsEmpty []
          newStmts  = baseStmts ++ reverse extraFieldsRev
          (termId, st4) = allocRwNode OpReturn 0 TUnit newR [leafId] ArgNone st3
          rNode = MkRegionNode newR (Just homeRgn) RgnArrayBody newParams newStmts termId
          st5   = addRwRegion rNode st4
      in allocRwNode OpArrayBuild 0 (TArray rank col.scalarTy) homeRgn exts (ArgArrayBuild rank newR) st5
  where
    collectLocalStmts : UOpId -> NatMap UOpId -> List UOpId -> NatSet -> List UOpId -> List UOpId
    collectLocalStmts _ _ [] _ accRev = reverse accRev
    collectLocalStmts minId cmap (s :: ss) seen accRev =
      case nmLookup s cmap of
        Just m =>
          if m >= minId && not (nsMember m seen)
            then collectLocalStmts minId cmap ss (nsInsert m seen) (m :: accRev)
            else collectLocalStmts minId cmap ss seen accRev
        Nothing => collectLocalStmts minId cmap ss seen accRev

emitRootColumns : GraphIndex -> Nat -> SoAPlan -> RwState -> (List UOpId, RwState)
emitRootColumns gi nodeBound plan st0 =
  case plan.arrKind of
    AKBuild rank bodyR retVal exts =>
      let (colIds, st1) = goBuild rank bodyR retVal exts plan.product.columns st0
          bNodes = fromMaybe [] (nmLookup bodyR gi.rgnNodesMap)
          st2 = foldl (\s, bn => markDeadNode bn.nodeId s) st1 bNodes
          st3 = markDeadRgn bodyR (markDeadNode plan.rootId (setStmtRepl plan.rootId colIds st2))
      in (colIds, st3)
    AKAlloc ak _ cntId =>
      let (colIds, st1) = goAlloc ak cntId plan.product.columns st0
          st2 = markDeadNode plan.rootId (setStmtRepl plan.rootId colIds st1)
      in (colIds, st2)
  where
    goBuild : Nat -> RegionId -> UOpId -> List UOpId -> List SoAColumn -> RwState -> (List UOpId, RwState)
    goBuild _ _ _ _ [] st = ([], st)
    goBuild rk bR rv ex (c :: cs) st =
      let (cid, st1) = buildColumnArrayNode gi nodeBound plan.homeRgn rk bR rv ex plan.product.tree c st
          (rest, st2) = goBuild rk bR rv ex cs st1
      in (cid :: rest, st2)

    goAlloc : AllocKind -> UOpId -> List SoAColumn -> RwState -> (List UOpId, RwState)
    goAlloc _ _ [] st = ([], st)
    goAlloc ak cnt (c :: cs) st =
      let ty = colArrayTy plan.arrKind c.scalarTy
          (cid, st1) = allocRwNode OpAlloc 0 ty plan.homeRgn [cnt] (ArgAlloc ak) st
          (rest, st2) = goAlloc ak cnt cs st1
      in (cid :: rest, st2)

emitColumnViews : List SoAColumn -> List ViewInfo -> NatMap (List UOpId) ->
                  RwState -> (NatMap (List UOpId), RwState)
emitColumnViews _ [] arrCols st = (arrCols, st)
emitColumnViews cols (vi :: rest) arrCols st0 =
  let parentCols = fromMaybe [] (nmLookup vi.parentArr arrCols)
      (viewCols, st1) = goCols cols parentCols st0
      st2 = markDeadNode vi.viewId (setStmtRepl vi.viewId viewCols st1)
  in emitColumnViews cols rest (nmInsert vi.viewId viewCols arrCols) st2
  where
    goCols : List SoAColumn -> List UOpId -> RwState -> (List UOpId, RwState)
    goCols [] _ st = ([], st)
    goCols _ [] st = ([], st)
    goCols (c :: cs) (p :: ps) st =
      let vTy = TArray vi.outRank c.scalarTy
          (vid, st1) = allocRwNode OpArrayView vi.flags vTy vi.home (p :: vi.tailSrcs) (ArgArrayView vi.outRank) st
          (rs, st2)  = goCols cs ps st1
      in (vid :: rs, st2)

distinctColIdxs : List LeafProjection -> List Nat
distinctColIdxs ls = reverse (foldl (\acc, lp => if elem lp.colIdx acc then acc else lp.colIdx :: acc) [] ls)

rewriteOneElemRead : GraphIndex -> List SoAColumn -> NatMap (List UOpId) ->
                     ElemReadInfo -> RwState -> (Nat, RwState)
rewriteOneElemRead gi cols arrCols ri st0 =
  let colArrs = fromMaybe [] (nmLookup ri.arrOrViewId arrCols)
      reqCols = distinctColIdxs ri.leaves
      (readPairs, st1) = emitReads colArrs reqCols st0
      readIds  = map Builtin.snd readPairs
      readMap  = nmFromList readPairs
      anchored = ri.isLoad || nsMember ri.readId gi.stmtSet
      st2 = if anchored
              then bindAnchored readMap readIds ri.leaves st1
              else bindUnanchored readMap ri.leaves nsEmpty st1
      st3 = foldl (\s, df => markDeadNode df (setStmtRepl df [] s)) st2 ri.deadFields
      st4 = markDeadNode ri.readId st3
  in (length ri.leaves, st4)
  where
    emitReads : List UOpId -> List Nat -> RwState -> (List (Nat, UOpId), RwState)
    emitReads _ [] st = ([], st)
    emitReads colArrs (ci :: rest) st =
      case (listNth ci colArrs, listNth ci cols) of
        (Just cArr, Just cMeta) =>
          let (op, arg) = if ri.isLoad then (OpLoad, ArgLoad LoadBorrow) else (OpArrayIndex, ArgNone)
              (rid, st1) = allocRwNode op ri.flags cMeta.scalarTy ri.home (cArr :: ri.idxSrcs) arg st
              (rs, st2)  = emitReads colArrs rest st1
          in ((ci, rid) :: rs, st2)
        _ => emitReads colArrs rest st

    bindAnchored : NatMap UOpId -> List UOpId -> List LeafProjection -> RwState -> RwState
    bindAnchored rmap newReads lps st =
      let st1 = setStmtRepl ri.readId newReads st
      in foldl (\s, lp =>
                  let nr = fromMaybe lp.projNodeId (nmLookup lp.colIdx rmap)
                  in markDeadNode lp.projNodeId (setStmtRepl lp.projNodeId [] (addSubst lp.projNodeId nr s)))
               st1 lps

    bindUnanchored : NatMap UOpId -> List LeafProjection -> NatSet -> RwState -> RwState
    bindUnanchored _    []          _      st = st
    bindUnanchored rmap (lp :: lps) placed st =
      let nr = fromMaybe lp.projNodeId (nmLookup lp.colIdx rmap)
          sameHomeAnchored =
            case nmLookup lp.projNodeId gi.nodeMap of
              Just lnd => lnd.home == ri.home && nsMember lp.projNodeId gi.stmtSet
              Nothing  => False
          (st1, placed1) =
            if sameHomeAnchored && not (nsMember nr placed)
              then (setStmtRepl lp.projNodeId [nr] st, nsInsert nr placed)
              else (setStmtRepl lp.projNodeId [] st, placed)
          st2 = markDeadNode lp.projNodeId (addSubst lp.projNodeId nr st1)
      in bindUnanchored rmap lps placed1 st2

rewriteAllReads : GraphIndex -> List SoAColumn -> NatMap (List UOpId) ->
                  List ElemReadInfo -> RwState -> (Nat, RwState)
rewriteAllReads _ _ _ [] st = (0, st)
rewriteAllReads gi cols arrCols (ri :: rest) st0 =
  let (n1, st1) = rewriteOneElemRead gi cols arrCols ri st0
      (n2, st2) = rewriteAllReads gi cols arrCols rest st1
  in (n1 + n2, st2)

resolveLeafInStore : NatMap UOpNode -> RegionId -> Nat ->
                     UOpId -> List Nat -> FlatTree ->
                     RwState -> (UOpId, List UOpId, RwState)
resolveLeafInStore _ _ Z curId _ _ st = (curId, [], st)
resolveLeafInStore nodeMap home (S fuel) curId path curTree st =
  case path of
    [] => (curId, [], st)
    (f :: rest) =>
      case nmLookup curId nodeMap of
        Nothing => (curId, [], st)
        Just nd =>
          case (nd.op, nd.arg, nd.src) of
            (OpCon, ArgCon sid 0 0, args) =>
              case curTree of
                FTSum sid' ts =>
                  if sid == sid'
                    then case (listNth f args, stepFieldList 0 f ts) of
                           (Just childId, Just (_, subT)) =>
                             resolveLeafInStore nodeMap home fuel childId rest subT (recordPeeledCon curId st)
                           _ => emitFieldChain home curId path curTree [] st
                    else emitFieldChain home curId path curTree [] st
                _ => emitFieldChain home curId path curTree [] st
            _ => emitFieldChain home curId path curTree [] st

rewriteAllStores : NatMap UOpNode -> Nat -> FlatProduct -> List UOpId ->
                   List StoreInfo -> RwState -> RwState
rewriteAllStores _ _ _ _ [] st = st
rewriteAllStores nodeMap bound fp rootCols (si :: rest) st0 =
  let (extraF, storeIds, st1) = goCols fp.columns rootCols st0
      st2 = markDeadNode si.storeId (setStmtRepl si.storeId (extraF ++ storeIds) st1)
  in rewriteAllStores nodeMap bound fp rootCols rest st2
  where
    goCols : List SoAColumn -> List UOpId -> RwState -> (List UOpId, List UOpId, RwState)
    goCols [] _ st = ([], [], st)
    goCols _ [] st = ([], [], st)
    goCols (c :: cs) (cArr :: cArrs) st =
      let (leafId, fIds, st1) = resolveLeafInStore nodeMap si.home bound si.valId c.fieldPath fp.tree st
          (stId, st2) = allocRwNode OpStore si.flags TUnit si.home [cArr, si.idxId, leafId] (ArgStore StoreRaw) st1
          (fRest, sRest, st3) = goCols cs cArrs st2
      in (fIds ++ fRest, stId :: sRest, st3)

rewriteAllSwaps : List UOpId -> List SwapInfo -> RwState -> RwState
rewriteAllSwaps _ [] st = st
rewriteAllSwaps rootCols (sw :: rest) st0 =
  let (swIds, st1) = goCols rootCols st0
      st2 = markDeadNode sw.swapId (setStmtRepl sw.swapId swIds st1)
  in rewriteAllSwaps rootCols rest st2
  where
    goCols : List UOpId -> RwState -> (List UOpId, RwState)
    goCols [] st = ([], st)
    goCols (cArr :: cs) st =
      let (id1, st1) = allocRwNode OpSwap sw.flags TUnit sw.home [cArr, sw.idxI, sw.idxJ] ArgNone st
          (rs, st2)  = goCols cs st1
      in (id1 :: rs, st2)

rewriteAllDrops : List UOpId -> List DropInfo -> RwState -> (Nat, RwState)
rewriteAllDrops _ [] st = (0, st)
rewriteAllDrops rootCols (dr :: rest) st0 =
  let (drIds, st1) = goCols rootCols st0
      st2 = markDeadNode dr.dropId (setStmtRepl dr.dropId drIds st1)
      (nRest, st3) = rewriteAllDrops rootCols rest st2
  in (S nRest, st3)
  where
    goCols : List UOpId -> RwState -> (List UOpId, RwState)
    goCols [] st = ([], st)
    goCols (cArr :: cs) st =
      let (id1, st1) = allocRwNode OpDrop dr.flags TUnit dr.home [cArr] (ArgDrop dr.dropKind) st
          (rs, st2)  = goCols cs st1
      in (id1 :: rs, st2)

rewriteAllDups : List UOpId -> List DupInfo -> RwState -> RwState
rewriteAllDups _ [] st = st
rewriteAllDups rootCols (dp :: rest) st0 =
  let (dpIds, st1) = goCols rootCols st0
      st2 = markDeadNode dp.dupId (setStmtRepl dp.dupId dpIds st1)
  in rewriteAllDups rootCols rest st2
  where
    goCols : List UOpId -> RwState -> (List UOpId, RwState)
    goCols [] st = ([], st)
    goCols (cArr :: cs) st =
      let (id1, st1) = allocRwNode OpDup dp.flags TUnit dp.home [cArr] ArgNone st
          (rs, st2)  = goCols cs st1
      in (id1 :: rs, st2)

||| Iteratively delete peeled `OpCon` nodes whose uses dropped to zero after
||| splitting `OpStore` into direct scalar column stores.
pruneDeadPeeledCons : List UOpId -> FnGraph -> FnGraph
pruneDeadPeeledCons [] fg = fg
pruneDeadPeeledCons peeled fg0 = go (S (length peeled)) peeled fg0
  where
    usedSet : List UOpNode -> NatSet
    usedSet ns = foldl (\acc, nd => foldl (\s, u => nsInsert u s) acc nd.src) nsEmpty ns

    go : Nat -> List UOpId -> FnGraph -> FnGraph
    go Z _ fg = fg
    go (S fuel) cands fg =
      let used = usedSet fg.nodes
          dead = filter (\u => not (nsMember u used)) cands
      in if isNil dead then fg
         else let deadSet = nsFromList dead
                  nodes1  = filter (\nd => not (nsMember nd.nodeId deadSet)) fg.nodes
                  rgns1   = map (\rn => { stmts := filter (\s => not (nsMember s deadSet)) rn.stmts } rn) fg.regions
                  remCands = filter (\u => not (nsMember u deadSet)) cands
              in go fuel remCands ({ nodes := nodes1, regions := rgns1 } fg)

applySoAPlan : FnGraph -> GraphIndex -> SoAPlan -> (FnGraph, SoABundle, SoAStats)
applySoAPlan fg gi plan =
  let nodeBound = S (length fg.nodes)
      st0 = initRwState fg
      (rootCols, st1) = emitRootColumns gi nodeBound plan st0
      arrCols0        = nmInsert plan.rootId rootCols nmEmpty
      (arrCols1, st2) = emitColumnViews plan.product.columns plan.views arrCols0 st1
      (readsRw, st3)  = rewriteAllReads gi plan.product.columns arrCols1 plan.reads st2
      st4 = rewriteAllStores gi.nodeMap nodeBound plan.product rootCols plan.stores st3
      st5 = rewriteAllSwaps rootCols plan.swaps st4
      (dropsRw, st6) = rewriteAllDrops rootCols plan.drops st5
      st7 = rewriteAllDups rootCols plan.dups st6
      substOne : UOpId -> UOpId
      substOne u = fromMaybe u (nmLookup u st7.substMap)
      keptNodes = filter (\nd => not (nsMember nd.nodeId st7.deadNodes)) fg.nodes
      allNodes  = map (\nd => { src := map substOne nd.src } nd)
                      (keptNodes ++ reverse st7.newNodesRev)
      keptRgns  = filter (\rn => not (nsMember rn.rgnId st7.deadRgns)) fg.regions
      updRgns   = map (\rn => { stmts := concatMap (\s => fromMaybe [s] (nmLookup s st7.stmtRepls)) rn.stmts } rn)
                      keptRgns
      allRgns   = updRgns ++ reverse st7.newRgnsRev
      fgRaw     = { nodes := allNodes, regions := allRgns } fg
      fgClean   = pruneDeadPeeledCons st7.peeledCons fgRaw
      bundle    = MkSoABundle plan.rootId rootCols
      stats     = MkSoAStats 1 (length rootCols) readsRw dropsRw 0
  in (fgClean, bundle, stats)

------------------------------------------------------------------------------
-- 6. Top-Level Struct-of-Arrays Unboxing Pass
------------------------------------------------------------------------------

||| Unbox all non-escaping flat-product arrays in one function `fg`.
||| Each step strictly reduces the number of flat-product array nodes, so the
||| fixpoint converges in at most `length fg.nodes` steps.
public export
runSoAUnboxFnWithStats : List (Nat, List (List Ty)) -> FnGraph -> (FnGraph, SoAStats)
runSoAUnboxFnWithStats sums fg0 =
  if not (any (\n => n.op == OpArrayBuild) fg0.nodes)
    then (fg0, zeroSoAStats)
    else go (S (length fg0.nodes)) fg0 zeroSoAStats
  where
    go : Nat -> FnGraph -> SoAStats -> (FnGraph, SoAStats)
    go Z fg acc = (fg, acc)
    go (S fuel) fg acc =
      let gi = buildGraphIndex fg
      in case findFirstSoAPlan sums fg gi of
           (Nothing, declined) =>
             (fg, { candidatesDeclined := acc.candidatesDeclined + declined } acc)
           (Just plan, _) =>
             let (fg1, _, st1) = applySoAPlan fg gi plan
             in go fuel fg1 (addSoAStats acc st1)

public export
runSoAUnboxFn : List (Nat, List (List Ty)) -> FnGraph -> FnGraph
runSoAUnboxFn sums fg = Builtin.fst (runSoAUnboxFnWithStats sums fg)

||| Run Struct-of-Arrays unboxing across every function in a `UIRModule`.
public export
runSoAUnboxWithStats : UIRModule -> (UIRModule, SoAStats)
runSoAUnboxWithStats mod =
  let (fns', st) = go mod.fns
  in ({ fns := fns' } mod, st)
  where
    go : List FnGraph -> (List FnGraph, SoAStats)
    go [] = ([], zeroSoAStats)
    go (fg :: rest) =
      let (fg1, s1) = runSoAUnboxFnWithStats mod.sums fg
          (rs1, s2) = go rest
      in (fg1 :: rs1, addSoAStats s1 s2)

public export
runSoAUnbox : UIRModule -> UIRModule
runSoAUnbox mod = Builtin.fst (runSoAUnboxWithStats mod)
