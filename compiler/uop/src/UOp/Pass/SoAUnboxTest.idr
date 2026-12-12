-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Comprehensive `%default total` verification suite for `UOp.Pass.SoAUnbox`.
|||
||| Checks contracts and differential semantics (never brittle SSA IDs or op order):
||| - Flat product classifier & small-scope exhaustive tree search + proof witnesses
||| - `Array (Double, Double)` dot-product & SAXPY (`OpArrayBuild` + `OpReduce`)
||| - N-body `Vec3 = (F64, F64, F64)` 3-column SoA + GPU/SIMD admissibility unlock
||| - Nested product `((F32, F32), F32)` flattened into 3 unboxed `TArray 1 TF32` columns
||| - Executable `UOp.Eval.runFn` differential oracle (bit-identical results + 0 heap cells)
|||   for `Array (I64, I64)`, nested `((I64, I64), I64)`, `OpArrayView`, and chained pass-through
||| - Linear `OpAlloc` + `OpRange` + `OpStore` + `OpLoad` + swap-via-load/store + `OpDrop` with
|||   `verifyModule PhPostMemory` + `verifyPerceus` (0 leaks) + `UOp.Eval` parity
||| - Full escape-safety negative suite (`OpExtCall`, `OpCall`, `OpReturn`, escaping view,
|||   escaping whole element, impure `OpArrayBuild` body) + selective mixed-function unboxing.
module UOp.Pass.SoAUnboxTest

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import System
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.SoAUnbox

%default total

------------------------------------------------------------------------------
-- Contract Assertion, Verifier & Evaluator Helpers
------------------------------------------------------------------------------

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq lbl expected actual =
  if expected == actual
    then Right ("PASS: " ++ lbl)
    else Left ("FAIL: " ++ lbl ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _   (Right x)  = Right x
assertOk lbl (Left err) = Left ("FAIL: " ++ lbl ++ " -> " ++ show err)

moduleTypeEnvT : UIRModule -> TypeEnv
moduleTypeEnvT m = MkTypeEnv (map (\(sid, cs) => MkSumMeta sid cs False) m.sums) []

moduleFnSigsT : UIRModule -> List FnSig
moduleFnSigsT m = map (\fg => MkFnSig fg.fnName fg.params fg.retTy) m.fns

verifyMod : Phase -> UIRModule -> Either VerifyError ()
verifyMod ph m = go m.fns
  where
    tenv : TypeEnv
    tenv = moduleTypeEnvT m

    sigs : List FnSig
    sigs = moduleFnSigsT m

    go : List FnGraph -> Either VerifyError ()
    go [] = Right ()
    go (fg :: rest) = do
      _ <- verifyFn ph tenv sigs fg
      go rest

verifyModPerceus : Phase -> UIRModule -> Either OwnershipError ()
verifyModPerceus ph m = go m.fns
  where
    sigs : List FnSig
    sigs = moduleFnSigsT m

    go : List FnGraph -> Either OwnershipError ()
    go [] = Right ()
    go (fg :: rest) = do
      verifyPerceus ph sigs fg
      go rest

findFn : String -> UIRModule -> Either String FnGraph
findFn nm m = go m.fns
  where
    go : List FnGraph -> Either String FnGraph
    go [] = Left ("missing function @" ++ nm)
    go (fg :: rest) = if fg.fnName == nm then Right fg else go rest

countOp : Op -> FnGraph -> Nat
countOp o fg = length (filter (\n => n.op == o) fg.nodes)

countOpWithTy : Op -> Ty -> FnGraph -> Nat
countOpWithTy o t fg = length (filter (\n => n.op == o && n.ty == t) fg.nodes)

countConInArrayBodies : FnGraph -> Nat
countConInArrayBodies fg =
  let arrRgns = map (.rgnId) (filter (\r => r.kind == RgnArrayBody) fg.regions)
  in length (filter (\n => n.op == OpCon && elem n.home arrRgns) fg.nodes)

countDirectScalarIndexes : Ty -> FnGraph -> Nat
countDirectScalarIndexes elemTy fg =
  length (filter isDirectScalarIdx fg.nodes)
  where
    isDirectScalarIdx : UOpNode -> Bool
    isDirectScalarIdx n =
      case (n.op, n.src) of
        (OpArrayIndex, arrId :: _) =>
          n.ty == elemTy &&
          (case lookupNode arrId fg.nodes of
             Just an => case an.ty of
                          TArray _ et => et == elemTy
                          _           => False
             Nothing => False)
        _ => False

||| Pre-Rangeify GPU/SIMD readiness check over `UOp.TargetProofs`: every value
||| has a pure unboxed GPU scalar or scalar-array type (`isGpuParamTy`) and every
||| op is either already `gpuOpAllowed` or a pure scalar `OpArrayBuild` ready for
||| `ArraysFuse` + `Rangeify` fusion/vectorization (zero `OpCon`, zero `OpField`,
||| zero boxed `TSum` values).
fnIsGpuSimdReady : FnGraph -> Bool
fnIsGpuSimdReady fg =
  if isNil fg.nodes || isNil fg.regions || not (isGpuParamTy fg.retTy) then False
  else all (\(t, _) => isGpuParamTy t) fg.params
       && all nodeGpuOk fg.nodes
  where
    nodeGpuOk : UOpNode -> Bool
    nodeGpuOk n =
      (gpuOpAllowed n.op || n.op == OpArrayBuild)
      && isGpuParamTy n.ty
      && (n.op /= OpConst || isGpuScalarTy n.ty)
      && (case (n.op, n.arg) of
            (OpAlloc, ArgAlloc AllocLocal) => True
            (OpAlloc, _)                   => False
            _                              => True)

evalFn : UIRModule -> String -> List Val -> Either String (Val, Heap)
evalFn m fnNm args = do
  fg <- findFn fnNm m
  case runFn 4000 m.fns fg args emptyHeap of
    OutReturned v h  => Right (v, h)
    OutFault f _     => Left ("eval fault in " ++ fnNm ++ ": " ++ show f)
    OutExited c _    => Left ("eval exit in " ++ fnNm ++ ": " ++ show c)
    OutCrashed c _ _ => Left ("eval crash in " ++ fnNm ++ ": " ++ show c)

i64Ty : Ty
i64Ty = TInt W64 Signed

i32Ty : Ty
i32Ty = TInt W32 Signed

extArg : BuiltinSym -> ArgPayload
extArg bs = ArgExtSym (symId bs) (symName bs)

-- IEEE-754 double bit constants
f64Zero : Bits64
f64Zero = 0x0000000000000000

f64One : Bits64
f64One = 0x3FF0000000000000

f64Two : Bits64
f64Two = 0x4000000000000000

f64Three : Bits64
f64Three = 0x4008000000000000

------------------------------------------------------------------------------
-- 1. Mechanized Proof Witness Checks & Small-Scope Tree Property Search
------------------------------------------------------------------------------

public export
sampleNestedTree : FlatTree
sampleNestedTree = FTSum 2 [FTSum 1 [FTLeaf TF32 Refl, FTLeaf TF32 Refl], FTLeaf TF32 Refl]

public export
sampleCol0 : SoAColumn
sampleCol0 = MkSoAColumn 0 [0, 0] TF32 Refl

public export
sampleCol1 : SoAColumn
sampleCol1 = MkSoAColumn 1 [0, 1] TF32 Refl

public export
sampleCol2 : SoAColumn
sampleCol2 = MkSoAColumn 2 [1] TF32 Refl

||| Compile-time proof instantiation verifying that `soaColumnCountPreserved`,
||| `soaColumnIndexMatchesPosition`, and `soaFieldProjectionSound` reduce cleanly
||| on concrete nested trees.
public export
0 nestedTreeProofWitness :
  (length (flattenTreeAt 0 SoAUnboxTest.sampleNestedTree) = 3,
   colIdx SoAUnboxTest.sampleCol2 = 2,
   projectFieldPath 0 (fieldPath SoAUnboxTest.sampleCol0) SoAUnboxTest.sampleNestedTree = Just (ProjLeaf 0 TF32 Refl),
   projectFieldPath 0 (fieldPath SoAUnboxTest.sampleCol1) SoAUnboxTest.sampleNestedTree = Just (ProjLeaf 1 TF32 Refl),
   projectFieldPath 0 (fieldPath SoAUnboxTest.sampleCol2) SoAUnboxTest.sampleNestedTree = Just (ProjLeaf 2 TF32 Refl))
nestedTreeProofWitness =
  (flattenTreeLengthEq 0 sampleNestedTree,
   soaColumnIndexMatchesPosition 0 sampleNestedTree 2 sampleCol2 Refl,
   soaFieldProjectionSound 0 sampleNestedTree 0 sampleCol0 Refl,
   soaFieldProjectionSound 0 sampleNestedTree 1 sampleCol1 Refl,
   soaFieldProjectionSound 0 sampleNestedTree 2 sampleCol2 Refl)

||| Small-scope property search checking every flattened column of a `FlatProduct`
||| against its tree projection, positional index, and unboxed/GPU scalar invariants.
checkFlatProductContract : FlatProduct -> Bool
checkFlatProductContract fp =
     length fp.columns == leafCount fp.tree
  && length fp.columns >= 2
  && go 0 fp.columns
  where
    go : Nat -> List SoAColumn -> Bool
    go _ [] = True
    go k (col :: rest) =
      let idxOk = col.colIdx == k
          scOk  = isSoAScalarTy col.scalarTy
               && isUnboxedScalar col.scalarTy
               && not (isManagedTy col.scalarTy)
               && isGpuScalarTy col.scalarTy
          projOk = case projectFieldPath 0 col.fieldPath fp.tree of
                     Just (ProjLeaf ci st _) => ci == col.colIdx && st == col.scalarTy
                     _                       => False
      in idxOk && scOk && projOk && go (S k) rest

testClassifierAndSearch : Either String (List String)
testClassifierAndSearch = do
  let sums : List (Nat, List (List Ty)) =
        [ (1, [[TF64, TF64]])                              -- PairF64
        , (2, [[TF64, TF64, TF64]])                        -- Vec3F64
        , (3, [[TF32, TF32]])                              -- InnerF32
        , (4, [[TSum 3, TF32]])                            -- OuterF32 = ((F32, F32), F32)
        , (5, [[i32Ty, TBool]])                            -- PairI32Bool
        , (6, [[TF16, TBF16]])                             -- PairHalf
        , (7, [[TSum 5, TSum 6]])                          -- Deep4 = ((I32, Bool), (F16, BF16))
        , (8, [[TF64]])                                    -- 1-field wrapper (K=1 -> reject)
        , (9, [[], [TF64]])                                -- Maybe F64 (2 ctors -> reject)
        , (10, [])                                         -- Void (0 ctors -> reject)
        , (11, [[]])                                       -- Unit (0 fields -> reject)
        , (12, [[TF64, TStr]])                             -- Managed TStr field -> reject
        , (13, [[TF64, TArray 1 TF64]])                    -- Managed TArray field -> reject
        , (14, [[TSum 14, TF64]])                          -- Direct cyclic sum -> reject
        , (15, [[TSum 16, TF64]])                          -- Mutual cycle A -> B -> A -> reject
        , (16, [[TSum 15, TF64]])                          -- Mutual cycle B -> A -> B -> reject
        ]
  let okTys = [TSum 1, TSum 2, TSum 4, TSum 7, TProd [TF64, i32Ty, TBool], TProd [TSum 3, TSum 6]]
  let okCounts = map (\t => map (\fp => (length fp.columns, checkFlatProductContract fp)) (classifyFlatProduct sums t)) okTys
  r1 <- assertEq "classifyFlatProduct accepts flat/nested/TProd & satisfies all contracts"
          [Just (2, True), Just (3, True), Just (3, True), Just (4, True), Just (3, True), Just (4, True)]
          okCounts
  let nestedCols = case classifyFlatProduct sums (TSum 4) of
                     Just fp => map (\c => (c.colIdx, c.fieldPath, c.scalarTy)) fp.columns
                     Nothing => []
  r2 <- assertEq "nested ((F32, F32), F32) flattens to exact column descriptors"
          [(0, [0, 0], TF32), (1, [0, 1], TF32), (2, [1], TF32)]
          nestedCols
  let badTys = [TF64, TUnit, TSum 8, TSum 9, TSum 10, TSum 11, TSum 12, TSum 13, TSum 14, TSum 15, TSum 999, TProd [TF64]]
  let badRes = map (\t => isJust (classifyFlatProduct sums t)) badTys
  r3 <- assertEq "classifyFlatProduct rejects scalar/K<2/multi-ctor/managed/cyclic/unknown"
          (replicate (length badTys) False) badRes
  Right [r1, r2, r3]

------------------------------------------------------------------------------
-- 2. Fixture A: `Array (Double, Double)` Dot Product (`OpArrayBuild` + `OpReduce`)
------------------------------------------------------------------------------

mkDotProductF64Mod : UIRModule
mkDotProductF64Mod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      f64Arr = TArray 1 TF64
      -- fn dot_pairs(n: i64, xs: TArray 1 f64, ys: TArray 1 f64) -> f64
      --   pairs = ArrayBuild[n](\i => MkPair (xs[i]) (ys[i]))
      --   reduce(+ , n, 0.0, \j => let p = pairs[j] in p.0 * p.1)
      fg = MkFnGraph "dot_pairs" [(i64Ty, Borrow), (f64Arr, Borrow), (f64Arr, Borrow)] TF64 0
        [ MkUOpNode 0  OpParam      0 i64Ty  0 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam      0 f64Arr 0 []       (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpParam      0 f64Arr 0 []       (ArgParamSlot 2 Borrow)
        , MkUOpNode 3  OpArrayBuild 0 arrTy  0 [0]      (ArgArrayBuild 1 1)
        , MkUOpNode 4  OpConst      0 TF64   0 []       (ArgConst (CF64 f64Zero))
        , MkUOpNode 5  OpReduce     0 TF64   0 [0, 4]   (ArgReduce AcAdd 2)
        , MkUOpNode 6  OpReturn     0 TUnit  0 [5]      ArgNone
        -- Rgn 1 (RgnArrayBody): \i => MkPair xs[i] ys[i]
        , MkUOpNode 7  OpParam      0 i64Ty  1 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 8  OpArrayIndex 0 TF64   1 [1, 7]   ArgNone
        , MkUOpNode 9  OpArrayIndex 0 TF64   1 [2, 7]   ArgNone
        , MkUOpNode 10 OpCon        0 pairTy 1 [8, 9]   (ArgCon 1 0 0)
        , MkUOpNode 11 OpReturn     0 TUnit  1 [10]     ArgNone
        -- Rgn 2 (RgnReduceBody): \j => let p = pairs[j] in p.0 * p.1
        , MkUOpNode 12 OpParam      0 i64Ty  2 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 13 OpArrayIndex 0 pairTy 2 [3, 12]  ArgNone
        , MkUOpNode 14 OpField      0 TF64   2 [13]     (ArgField 1 0 0)
        , MkUOpNode 15 OpField      0 TF64   2 [13]     (ArgField 1 0 1)
        , MkUOpNode 16 OpAlu        0 TF64   2 [14, 15] (ArgAlu AluFMul)
        , MkUOpNode 17 OpReturn     0 TUnit  2 [16]     ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [0, 1, 2] [3, 5]      6
        , MkRegionNode 1 (Just 0) RgnArrayBody  [7]       [8, 9, 10]  11
        , MkRegionNode 2 (Just 0) RgnReduceBody [12]      [13, 14, 15] 17
        ]
  in MkUIRModule "dot_pairs" [(1, [[TF64, TF64]])] [fg]

------------------------------------------------------------------------------
-- 3. Fixture B: Chained SAXPY on `Array (Double, Double)` (FMA + 2 SoA arrays!)
------------------------------------------------------------------------------

mkSaxpyF64Mod : UIRModule
mkSaxpyF64Mod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      f64Arr = TArray 1 TF64
      -- fn saxpy_pairs(n: i64, a: f64, xs: TArray 1 f64, ys: TArray 1 f64) -> f64
      --   inArr  = ArrayBuild[n](\i => MkPair xs[i] ys[i])
      --   outArr = ArrayBuild[n](\i => let p = inArr[i] in MkPair p.0 (fma a p.0 p.1))
      --   reduce(+, n, 0.0, \j => let q = outArr[j] in q.0 + q.1)
      fg = MkFnGraph "saxpy_pairs"
             [(i64Ty, Borrow), (TF64, Borrow), (f64Arr, Borrow), (f64Arr, Borrow)] TF64 0
        [ MkUOpNode 0  OpParam      0 i64Ty  0 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam      0 TF64   0 []           (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpParam      0 f64Arr 0 []           (ArgParamSlot 2 Borrow)
        , MkUOpNode 3  OpParam      0 f64Arr 0 []           (ArgParamSlot 3 Borrow)
        , MkUOpNode 4  OpArrayBuild 0 arrTy  0 [0]          (ArgArrayBuild 1 1)
        , MkUOpNode 5  OpArrayBuild 0 arrTy  0 [0]          (ArgArrayBuild 1 2)
        , MkUOpNode 6  OpConst      0 TF64   0 []           (ArgConst (CF64 f64Zero))
        , MkUOpNode 7  OpReduce     0 TF64   0 [0, 6]       (ArgReduce AcAdd 3)
        , MkUOpNode 8  OpReturn     0 TUnit  0 [7]          ArgNone
        -- Rgn 1: inArr[i] = MkPair xs[i] ys[i]
        , MkUOpNode 9  OpParam      0 i64Ty  1 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 10 OpArrayIndex 0 TF64   1 [2, 9]       ArgNone
        , MkUOpNode 11 OpArrayIndex 0 TF64   1 [3, 9]       ArgNone
        , MkUOpNode 12 OpCon        0 pairTy 1 [10, 11]     (ArgCon 1 0 0)
        , MkUOpNode 13 OpReturn     0 TUnit  1 [12]         ArgNone
        -- Rgn 2: outArr[i] = MkPair p.0 (fma a p.0 p.1)
        , MkUOpNode 14 OpParam      0 i64Ty  2 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 15 OpArrayIndex 0 pairTy 2 [4, 14]      ArgNone
        , MkUOpNode 16 OpField      0 TF64   2 [15]         (ArgField 1 0 0)
        , MkUOpNode 17 OpField      0 TF64   2 [15]         (ArgField 1 0 1)
        , MkUOpNode 18 OpAlu        0 TF64   2 [1, 16, 17]  (ArgAlu AluFma)
        , MkUOpNode 19 OpCon        0 pairTy 2 [16, 18]     (ArgCon 1 0 0)
        , MkUOpNode 20 OpReturn     0 TUnit  2 [19]         ArgNone
        -- Rgn 3: reduce \j => q.0 + q.1
        , MkUOpNode 21 OpParam      0 i64Ty  3 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 22 OpArrayIndex 0 pairTy 3 [5, 21]      ArgNone
        , MkUOpNode 23 OpField      0 TF64   3 [22]         (ArgField 1 0 0)
        , MkUOpNode 24 OpField      0 TF64   3 [22]         (ArgField 1 0 1)
        , MkUOpNode 25 OpAlu        0 TF64   3 [23, 24]     (ArgAlu AluFAdd)
        , MkUOpNode 26 OpReturn     0 TUnit  3 [25]         ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [0, 1, 2, 3] [4, 5, 7]            8
        , MkRegionNode 1 (Just 0) RgnArrayBody  [9]          [10, 11, 12]         13
        , MkRegionNode 2 (Just 0) RgnArrayBody  [14]         [15, 16, 17, 19]     20
        , MkRegionNode 3 (Just 0) RgnReduceBody [21]         [22, 23, 24]         26
        ]
  in MkUIRModule "saxpy_pairs" [(1, [[TF64, TF64]])] [fg]

------------------------------------------------------------------------------
-- 4. Fixture C: N-Body `Vec3 = (F64, F64, F64)` 3-Column SoA Kernel
------------------------------------------------------------------------------

mkNBodyVec3Mod : UIRModule
mkNBodyVec3Mod =
  let vec3Ty = TSum 1
      arrTy  = TArray 1 vec3Ty
      -- fn nbody_energy(n: i64) -> f64
      --   pos = ArrayBuild[n](\i => let fi = sitofp i in MkVec3 fi (fi*2.0) (fi*3.0))
      --   reduce(+, n, 0.0, \i =>
      --     let p = pos[i] in
      --     reduce(+, n, 0.0, \j =>
      --       let q = pos[j]
      --           dx = p.x - q.x; dy = p.y - q.y; dz = p.z - q.z
      --       in dx*dx + dy*dy + dz*dz))
      fg = MkFnGraph "nbody_energy" [(i64Ty, Borrow)] TF64 0
        [ MkUOpNode 0  OpParam      0 i64Ty  0 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpArrayBuild 0 arrTy  0 [0]      (ArgArrayBuild 1 1)
        , MkUOpNode 2  OpConst      0 TF64   0 []       (ArgConst (CF64 f64Zero))
        , MkUOpNode 3  OpReduce     0 TF64   0 [0, 2]   (ArgReduce AcAdd 2)
        , MkUOpNode 4  OpReturn     0 TUnit  0 [3]      ArgNone
        -- Rgn 1: pos[i] = MkVec3 fi (fi * 2.0) (fi * 3.0)
        , MkUOpNode 5  OpParam      0 i64Ty  1 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 6  OpCast       0 TF64   1 [5]      (ArgCast CastSIToFP)
        , MkUOpNode 7  OpConst      0 TF64   1 []       (ArgConst (CF64 f64Two))
        , MkUOpNode 8  OpConst      0 TF64   1 []       (ArgConst (CF64 f64Three))
        , MkUOpNode 9  OpAlu        0 TF64   1 [6, 7]   (ArgAlu AluFMul)
        , MkUOpNode 10 OpAlu        0 TF64   1 [6, 8]   (ArgAlu AluFMul)
        , MkUOpNode 11 OpCon        0 vec3Ty 1 [6, 9, 10] (ArgCon 1 0 0)
        , MkUOpNode 12 OpReturn     0 TUnit  1 [11]     ArgNone
        -- Rgn 2: outer reduce over i
        , MkUOpNode 13 OpParam      0 i64Ty  2 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 14 OpArrayIndex 0 vec3Ty 2 [1, 13]  ArgNone
        , MkUOpNode 15 OpField      0 TF64   2 [14]     (ArgField 1 0 0)
        , MkUOpNode 16 OpField      0 TF64   2 [14]     (ArgField 1 0 1)
        , MkUOpNode 17 OpField      0 TF64   2 [14]     (ArgField 1 0 2)
        , MkUOpNode 18 OpReduce     0 TF64   2 [0, 2]   (ArgReduce AcAdd 3)
        , MkUOpNode 19 OpReturn     0 TUnit  2 [18]     ArgNone
        -- Rgn 3: inner reduce over j
        , MkUOpNode 20 OpParam      0 i64Ty  3 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 21 OpArrayIndex 0 vec3Ty 3 [1, 20]  ArgNone
        , MkUOpNode 22 OpField      0 TF64   3 [21]     (ArgField 1 0 0)
        , MkUOpNode 23 OpField      0 TF64   3 [21]     (ArgField 1 0 1)
        , MkUOpNode 24 OpField      0 TF64   3 [21]     (ArgField 1 0 2)
        , MkUOpNode 25 OpAlu        0 TF64   3 [15, 22] (ArgAlu AluFSub)
        , MkUOpNode 26 OpAlu        0 TF64   3 [16, 23] (ArgAlu AluFSub)
        , MkUOpNode 27 OpAlu        0 TF64   3 [17, 24] (ArgAlu AluFSub)
        , MkUOpNode 28 OpAlu        0 TF64   3 [25, 25] (ArgAlu AluFMul)
        , MkUOpNode 29 OpAlu        0 TF64   3 [26, 26] (ArgAlu AluFMul)
        , MkUOpNode 30 OpAlu        0 TF64   3 [27, 27] (ArgAlu AluFMul)
        , MkUOpNode 31 OpAlu        0 TF64   3 [28, 29] (ArgAlu AluFAdd)
        , MkUOpNode 32 OpAlu        0 TF64   3 [31, 30] (ArgAlu AluFAdd)
        , MkUOpNode 33 OpReturn     0 TUnit  3 [32]     ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [0]  [1, 3]               4
        , MkRegionNode 1 (Just 0) RgnArrayBody  [5]  [11]                 12
        , MkRegionNode 2 (Just 0) RgnReduceBody [13] [14, 15, 16, 17, 18] 19
        , MkRegionNode 3 (Just 2) RgnReduceBody [20] [21, 22, 23, 24]     33
        ]
  in MkUIRModule "nbody_energy" [(1, [[TF64, TF64, TF64]])] [fg]

------------------------------------------------------------------------------
-- 5. Fixture D: Nested Product `((F32, F32), F32)` -> 3 Scalar `TF32` Columns
------------------------------------------------------------------------------

mkNestedF32Mod : UIRModule
mkNestedF32Mod =
  let innerTy = TSum 1
      outerTy = TSum 2
      arrTy   = TArray 1 outerTy
      f32Arr  = TArray 1 TF32
      -- fn nested_f32(n: i64, c0: TArray 1 f32, c1: TArray 1 f32, c2: TArray 1 f32) -> f32
      --   arr = ArrayBuild[n](\i => MkOuter (MkInner c0[i] c1[i]) c2[i])
      --   reduce(+, n, c0[0], \j => let o = arr[j]; inV = o.0 in (inV.0 + inV.1) + o.1)
      fg = MkFnGraph "nested_f32"
             [(i64Ty, Borrow), (f32Arr, Borrow), (f32Arr, Borrow), (f32Arr, Borrow)] TF32 0
        [ MkUOpNode 0  OpParam      0 i64Ty   0 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam      0 f32Arr  0 []       (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpParam      0 f32Arr  0 []       (ArgParamSlot 2 Borrow)
        , MkUOpNode 3  OpParam      0 f32Arr  0 []       (ArgParamSlot 3 Borrow)
        , MkUOpNode 4  OpArrayBuild 0 arrTy   0 [0]      (ArgArrayBuild 1 1)
        , MkUOpNode 5  OpConst      0 i64Ty   0 []       (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 6  OpArrayIndex 0 TF32    0 [1, 5]   ArgNone
        , MkUOpNode 7  OpReduce     0 TF32    0 [0, 6]   (ArgReduce AcAdd 2)
        , MkUOpNode 8  OpReturn     0 TUnit   0 [7]      ArgNone
        -- Rgn 1: \i => MkOuter (MkInner c0[i] c1[i]) c2[i]
        , MkUOpNode 9  OpParam      0 i64Ty   1 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 10 OpArrayIndex 0 TF32    1 [1, 9]   ArgNone
        , MkUOpNode 11 OpArrayIndex 0 TF32    1 [2, 9]   ArgNone
        , MkUOpNode 12 OpArrayIndex 0 TF32    1 [3, 9]   ArgNone
        , MkUOpNode 13 OpCon        0 innerTy 1 [10, 11] (ArgCon 1 0 0)
        , MkUOpNode 14 OpCon        0 outerTy 1 [13, 12] (ArgCon 2 0 0)
        , MkUOpNode 15 OpReturn     0 TUnit   1 [14]     ArgNone
        -- Rgn 2: \j => let o = arr[j]; inV = o.0 in (inV.0 + inV.1) + o.1
        , MkUOpNode 16 OpParam      0 i64Ty   2 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 17 OpArrayIndex 0 outerTy 2 [4, 16]  ArgNone
        , MkUOpNode 18 OpField      0 innerTy 2 [17]     (ArgField 2 0 0)
        , MkUOpNode 19 OpField      0 TF32    2 [18]     (ArgField 1 0 0)
        , MkUOpNode 20 OpField      0 TF32    2 [18]     (ArgField 1 0 1)
        , MkUOpNode 21 OpField      0 TF32    2 [17]     (ArgField 2 0 1)
        , MkUOpNode 22 OpAlu        0 TF32    2 [19, 20] (ArgAlu AluFAdd)
        , MkUOpNode 23 OpAlu        0 TF32    2 [22, 21] (ArgAlu AluFAdd)
        , MkUOpNode 24 OpReturn     0 TUnit   2 [23]     ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [0, 1, 2, 3] [4, 6, 7]             8
        , MkRegionNode 1 (Just 0) RgnArrayBody  [9]          [10, 11, 12, 13, 14]  15
        , MkRegionNode 2 (Just 0) RgnReduceBody [16]         [17, 18, 19, 20, 21]  24
        ]
  in MkUIRModule "nested_f32" [(1, [[TF32, TF32]]), (2, [[TSum 1, TF32]])] [fg]

------------------------------------------------------------------------------
-- 6. Fixture E: Executable `UOp.Eval` Differential Oracle
--    (Nested `((I64, I64), I64)` + `OpArrayView` slice + `OpReduce AcAdd`)
------------------------------------------------------------------------------

mkEvalNestedViewI64Mod : UIRModule
mkEvalNestedViewI64Mod =
  let innerTy = TSum 1
      outerTy = TSum 2
      arrTy   = TArray 1 outerTy
      -- fn eval_nested_view(n: i64) -> i64
      --   arr  = ArrayBuild[n](\i => MkOuter (MkInner (i + 1) (i * 3)) (i * 5 + 2))
      --   view = ArrayView(rank=1, base=arr, off=0, ext=n, stride=1)
      --   reduce(AcAdd, n, 0, \j => let o = view[j]; inV = o.0 in inV.0 * inV.1 + o.1)
      fg = MkFnGraph "eval_nested_view" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam      0 i64Ty   0 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpArrayBuild 0 arrTy   0 [0]          (ArgArrayBuild 1 1)
        , MkUOpNode 2  OpConst      0 i64Ty   0 []           (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 3  OpConst      0 i64Ty   0 []           (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 4  OpArrayView  0 arrTy   0 [1, 2, 0, 3] (ArgArrayView 1)
        , MkUOpNode 5  OpReduce     0 i64Ty   0 [0, 2]       (ArgReduce AcAdd 2)
        , MkUOpNode 6  OpReturn     0 TUnit   0 [5]          ArgNone
        -- Rgn 1: \i => MkOuter (MkInner (i + 1) (i * 3)) (i * 5 + 2)
        , MkUOpNode 7  OpParam      0 i64Ty   1 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 8  OpConst      0 i64Ty   1 []           (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 9  OpConst      0 i64Ty   1 []           (ArgConst (CBits W64 Signed 3))
        , MkUOpNode 10 OpConst      0 i64Ty   1 []           (ArgConst (CBits W64 Signed 5))
        , MkUOpNode 11 OpConst      0 i64Ty   1 []           (ArgConst (CBits W64 Signed 2))
        , MkUOpNode 12 OpAlu        0 i64Ty   1 [7, 8]       (ArgAlu AluAdd)
        , MkUOpNode 13 OpAlu        0 i64Ty   1 [7, 9]       (ArgAlu AluMul)
        , MkUOpNode 14 OpAlu        0 i64Ty   1 [7, 10]      (ArgAlu AluMul)
        , MkUOpNode 15 OpAlu        0 i64Ty   1 [14, 11]     (ArgAlu AluAdd)
        , MkUOpNode 16 OpCon        0 innerTy 1 [12, 13]     (ArgCon 1 0 0)
        , MkUOpNode 17 OpCon        0 outerTy 1 [16, 15]     (ArgCon 2 0 0)
        , MkUOpNode 18 OpReturn     0 TUnit   1 [17]         ArgNone
        -- Rgn 2: \j => let o = view[j]; inV = o.0 in inV.0 * inV.1 + o.1
        , MkUOpNode 19 OpParam      0 i64Ty   2 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 20 OpArrayIndex 0 outerTy 2 [4, 19]      ArgNone
        , MkUOpNode 21 OpField      0 innerTy 2 [20]         (ArgField 2 0 0)
        , MkUOpNode 22 OpField      0 i64Ty   2 [21]         (ArgField 1 0 0)
        , MkUOpNode 23 OpField      0 i64Ty   2 [21]         (ArgField 1 0 1)
        , MkUOpNode 24 OpField      0 i64Ty   2 [20]         (ArgField 2 0 1)
        , MkUOpNode 25 OpAlu        0 i64Ty   2 [22, 23]     (ArgAlu AluMul)
        , MkUOpNode 26 OpAlu        0 i64Ty   2 [25, 24]     (ArgAlu AluAdd)
        , MkUOpNode 27 OpReturn     0 TUnit   2 [26]         ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [0]  [1, 5]               6
        , MkRegionNode 1 (Just 0) RgnArrayBody  [7]  [16, 17]             18
        , MkRegionNode 2 (Just 0) RgnReduceBody [19] [20, 21, 22, 23, 24] 27
        ]
  in MkUIRModule "eval_nested_view" [(1, [[i64Ty, i64Ty]]), (2, [[TSum 1, i64Ty]])] [fg]

------------------------------------------------------------------------------
-- 7. Fixture F: Linear `OpAlloc` + `OpRange` + `OpStore` + `OpLoad` + swap + `OpDrop`
--    (PhPostMemory + `verifyPerceus` + `UOp.Eval` zero-cell & zero-leak oracle!)
------------------------------------------------------------------------------

mkLinearAllocDropMod : UIRModule
mkLinearAllocDropMod =
  let pairTy = TSum 1
      larrTy = TLArray 1 pairTy
      -- fn linear_soa_drop(n: i64) -> i64
      --   buf = OpAlloc(AllocHeapObject, n) : TLArray 1 (I64, I64)
      --   OpRange[n](\i => OpStore buf i (MkPair (i + 1) (i * 2)))
      --   OpRange[n](\i => let p = OpLoad buf i in OpStore buf i (MkPair (p.0 + 10) (p.1 * 3)))
      --   let p0 = OpLoad buf 0; pn = OpLoad buf (n - 1)
      --   OpStore buf 0 (MkPair pn.0 pn.1); OpStore buf (n - 1) (MkPair p0.0 p0.1)
      --   acc = OpReduce(AcAdd, n, 0, \j => let q = OpLoad buf j in q.0 + q.1)
      --   OpDrop(DropFull, buf)
      --   return acc
      fg = MkFnGraph "linear_soa_drop" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam  0 i64Ty  0 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpAlloc  0 larrTy 0 [0]          (ArgAlloc AllocHeapObject)
        , MkUOpNode 2  OpRange  0 TUnit  0 [0]          (ArgRange AxisLoop 1)
        , MkUOpNode 3  OpRange  0 TUnit  0 [0]          (ArgRange AxisLoop 2)
        , MkUOpNode 4  OpConst  0 i64Ty  0 []           (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 5  OpConst  0 i64Ty  0 []           (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 6  OpAlu    0 i64Ty  0 [0, 5]       (ArgAlu AluSub)
        -- Swap endpoints via Load + Load + Store + Store
        , MkUOpNode 38 OpLoad   0 pairTy 0 [1, 4]       (ArgLoad LoadBorrow)
        , MkUOpNode 39 OpField  0 i64Ty  0 [38]         (ArgField 1 0 0)
        , MkUOpNode 40 OpField  0 i64Ty  0 [38]         (ArgField 1 0 1)
        , MkUOpNode 41 OpLoad   0 pairTy 0 [1, 6]       (ArgLoad LoadBorrow)
        , MkUOpNode 42 OpField  0 i64Ty  0 [41]         (ArgField 1 0 0)
        , MkUOpNode 43 OpField  0 i64Ty  0 [41]         (ArgField 1 0 1)
        , MkUOpNode 44 OpCon    0 pairTy 0 [42, 43]     (ArgCon 1 0 0)
        , MkUOpNode 45 OpStore  0 TUnit  0 [1, 4, 44]   (ArgStore StoreRaw)
        , MkUOpNode 46 OpCon    0 pairTy 0 [39, 40]     (ArgCon 1 0 0)
        , MkUOpNode 7  OpStore  0 TUnit  0 [1, 6, 46]   (ArgStore StoreRaw)
        , MkUOpNode 8  OpReduce 0 i64Ty  0 [0, 4]       (ArgReduce AcAdd 3)
        , MkUOpNode 9  OpDrop   0 TUnit  0 [1]          (ArgDrop DropFull)
        , MkUOpNode 10 OpReturn 0 TUnit  0 [8]          ArgNone
        -- Rgn 1: init loop
        , MkUOpNode 11 OpParam  0 i64Ty  1 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 12 OpConst  0 i64Ty  1 []           (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 13 OpConst  0 i64Ty  1 []           (ArgConst (CBits W64 Signed 2))
        , MkUOpNode 14 OpAlu    0 i64Ty  1 [11, 12]     (ArgAlu AluAdd)
        , MkUOpNode 15 OpAlu    0 i64Ty  1 [11, 13]     (ArgAlu AluMul)
        , MkUOpNode 16 OpCon    0 pairTy 1 [14, 15]     (ArgCon 1 0 0)
        , MkUOpNode 17 OpStore  0 TUnit  1 [1, 11, 16]  (ArgStore StoreRaw)
        , MkUOpNode 18 OpConst  0 TUnit  1 []           (ArgConst CUnit)
        , MkUOpNode 19 OpReturn 0 TUnit  1 [18]         ArgNone
        -- Rgn 2: in-place load-modify-store loop (also tests causal load-before-store!)
        , MkUOpNode 20 OpParam  0 i64Ty  2 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 21 OpLoad   0 pairTy 2 [1, 20]      (ArgLoad LoadBorrow)
        , MkUOpNode 22 OpField  0 i64Ty  2 [21]         (ArgField 1 0 0)
        , MkUOpNode 23 OpField  0 i64Ty  2 [21]         (ArgField 1 0 1)
        , MkUOpNode 24 OpConst  0 i64Ty  2 []           (ArgConst (CBits W64 Signed 10))
        , MkUOpNode 25 OpConst  0 i64Ty  2 []           (ArgConst (CBits W64 Signed 3))
        , MkUOpNode 26 OpAlu    0 i64Ty  2 [22, 24]     (ArgAlu AluAdd)
        , MkUOpNode 27 OpAlu    0 i64Ty  2 [23, 25]     (ArgAlu AluMul)
        , MkUOpNode 28 OpCon    0 pairTy 2 [26, 27]     (ArgCon 1 0 0)
        , MkUOpNode 29 OpStore  0 TUnit  2 [1, 20, 28]  (ArgStore StoreRaw)
        , MkUOpNode 30 OpConst  0 TUnit  2 []           (ArgConst CUnit)
        , MkUOpNode 31 OpReturn 0 TUnit  2 [30]         ArgNone
        -- Rgn 3: reduce sum
        , MkUOpNode 32 OpParam  0 i64Ty  3 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 33 OpLoad   0 pairTy 3 [1, 32]      (ArgLoad LoadBorrow)
        , MkUOpNode 34 OpField  0 i64Ty  3 [33]         (ArgField 1 0 0)
        , MkUOpNode 35 OpField  0 i64Ty  3 [33]         (ArgField 1 0 1)
        , MkUOpNode 36 OpAlu    0 i64Ty  3 [34, 35]     (ArgAlu AluAdd)
        , MkUOpNode 37 OpReturn 0 TUnit  3 [36]         ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [0]  [1, 2, 3, 38, 39, 40, 41, 42, 43, 44, 45, 46, 7, 8, 9] 10
        , MkRegionNode 1 (Just 0) RgnRangeBody  [11] [16, 17]            19
        , MkRegionNode 2 (Just 0) RgnRangeBody  [20] [21, 22, 23, 28, 29] 31
        , MkRegionNode 3 (Just 0) RgnReduceBody [32] [33, 34, 35]        37
        ]
  in MkUIRModule "linear_soa_drop" [(1, [[i64Ty, i64Ty]])] [fg]

------------------------------------------------------------------------------
-- 8. Fixtures G1-G6: Escape-Safety Negative Suite (Must Safely Decline!)
------------------------------------------------------------------------------

-- G1: Escapes directly to opaque `OpExtCall`
mkEscapeExtCallMod : UIRModule
mkEscapeExtCallMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      fg = MkFnGraph "escape_ext" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam      0 i64Ty  0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpArrayBuild 0 arrTy  0 [0]    (ArgArrayBuild 1 1)
        , MkUOpNode 2 OpExtCall    0 i64Ty  0 [1]    (ArgExtSym 9999 "opaque_arr_sink")
        , MkUOpNode 3 OpReturn     0 TUnit  0 [2]    ArgNone
        , MkUOpNode 4 OpParam      0 i64Ty  1 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 5 OpCon        0 pairTy 1 [4, 4] (ArgCon 1 0 0)
        , MkUOpNode 6 OpReturn     0 TUnit  1 [5]    ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1, 2] 3
        , MkRegionNode 1 (Just 0) RgnArrayBody [4] [5]    6
        ]
  in MkUIRModule "escape_ext" [(1, [[i64Ty, i64Ty]])] [fg]

-- G2: Escapes to an unknown `OpCall`
mkEscapeCallMod : UIRModule
mkEscapeCallMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      sinkFn = MkFnGraph "sink_arr" [(arrTy, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 arrTy 0 []  (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpConst  0 i64Ty 0 []  (ArgConst (CBits W64 Signed 7))
        , MkUOpNode 2 OpReturn 0 TUnit 0 [1] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [] 2 ]
      caller = MkFnGraph "escape_call" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam      0 i64Ty  0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpArrayBuild 0 arrTy  0 [0]    (ArgArrayBuild 1 1)
        , MkUOpNode 2 OpCall       0 i64Ty  0 [1]    (ArgCall 0 "sink_arr")
        , MkUOpNode 3 OpReturn     0 TUnit  0 [2]    ArgNone
        , MkUOpNode 4 OpParam      0 i64Ty  1 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 5 OpCon        0 pairTy 1 [4, 4] (ArgCon 1 0 0)
        , MkUOpNode 6 OpReturn     0 TUnit  1 [5]    ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1, 2] 3
        , MkRegionNode 1 (Just 0) RgnArrayBody [4] [5]    6
        ]
  in MkUIRModule "escape_call" [(1, [[i64Ty, i64Ty]])] [sinkFn, caller]

-- G3: Escapes via `OpReturn`
mkEscapeReturnMod : UIRModule
mkEscapeReturnMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      fg = MkFnGraph "escape_ret" [(i64Ty, Borrow)] arrTy 0
        [ MkUOpNode 0 OpParam      0 i64Ty  0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpArrayBuild 0 arrTy  0 [0]    (ArgArrayBuild 1 1)
        , MkUOpNode 2 OpReturn     0 TUnit  0 [1]    ArgNone
        , MkUOpNode 3 OpParam      0 i64Ty  1 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 4 OpCon        0 pairTy 1 [3, 3] (ArgCon 1 0 0)
        , MkUOpNode 5 OpReturn     0 TUnit  1 [4]    ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1] 2
        , MkRegionNode 1 (Just 0) RgnArrayBody [3] [4] 5
        ]
  in MkUIRModule "escape_ret" [(1, [[i64Ty, i64Ty]])] [fg]

-- G4: Escapes transitively through `OpArrayView` -> `OpExtCall`
mkEscapeViewMod : UIRModule
mkEscapeViewMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      fg = MkFnGraph "escape_view" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam      0 i64Ty  0 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpArrayBuild 0 arrTy  0 [0]          (ArgArrayBuild 1 1)
        , MkUOpNode 2 OpConst      0 i64Ty  0 []           (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 3 OpConst      0 i64Ty  0 []           (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 4 OpArrayView  0 arrTy  0 [1, 2, 0, 3] (ArgArrayView 1)
        , MkUOpNode 5 OpExtCall    0 i64Ty  0 [4]          (ArgExtSym 9999 "opaque_view_sink")
        , MkUOpNode 6 OpReturn     0 TUnit  0 [5]          ArgNone
        , MkUOpNode 7 OpParam      0 i64Ty  1 []           (ArgParamSlot 0 Borrow)
        , MkUOpNode 8 OpCon        0 pairTy 1 [7, 7]       (ArgCon 1 0 0)
        , MkUOpNode 9 OpReturn     0 TUnit  1 [8]          ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1, 5] 6
        , MkRegionNode 1 (Just 0) RgnArrayBody [7] [8]    9
        ]
  in MkUIRModule "escape_view" [(1, [[i64Ty, i64Ty]])] [fg]

-- G5: Whole element `arr[0]` escapes via `OpReturn` (no `OpField` projection)
mkEscapeElemMod : UIRModule
mkEscapeElemMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      fg = MkFnGraph "escape_elem" [(i64Ty, Borrow)] pairTy 0
        [ MkUOpNode 0 OpParam      0 i64Ty  0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpArrayBuild 0 arrTy  0 [0]    (ArgArrayBuild 1 1)
        , MkUOpNode 2 OpConst      0 i64Ty  0 []     (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 3 OpArrayIndex 0 pairTy 0 [1, 2] ArgNone
        , MkUOpNode 4 OpReturn     0 TUnit  0 [3]    ArgNone
        , MkUOpNode 5 OpParam      0 i64Ty  1 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 6 OpCon        0 pairTy 1 [5, 5] (ArgCon 1 0 0)
        , MkUOpNode 7 OpReturn     0 TUnit  1 [6]    ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1, 3] 4
        , MkRegionNode 1 (Just 0) RgnArrayBody [5] [6]    7
        ]
  in MkUIRModule "escape_elem" [(1, [[i64Ty, i64Ty]])] [fg]

-- G6: Impure `OpArrayBuild` body (IO `OpExtCall` inside builder -> must preserve eager order!)
mkImpureBodyMod : UIRModule
mkImpureBodyMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      fg = MkFnGraph "impure_build" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam      0 i64Ty  0 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpArrayBuild 0 arrTy  0 [0]    (ArgArrayBuild 1 1)
        , MkUOpNode 2  OpConst      0 i64Ty  0 []     (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 3  OpArrayIndex 0 pairTy 0 [1, 2] ArgNone
        , MkUOpNode 4  OpField      0 i64Ty  0 [3]    (ArgField 1 0 0)
        , MkUOpNode 5  OpReturn     0 TUnit  0 [4]    ArgNone
        -- Rgn 1 has an IO side effect (`SymIoPutS`)!
        , MkUOpNode 6  OpParam      0 i64Ty  1 []     (ArgParamSlot 0 Borrow)
        , MkUOpNode 7  OpExtCall    0 TUnit  1 [6]    (extArg SymIoPutS)
        , MkUOpNode 8  OpCon        0 pairTy 1 [6, 6] (ArgCon 1 0 0)
        , MkUOpNode 9  OpReturn     0 TUnit  1 [8]    ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1, 3, 4] 5
        , MkRegionNode 1 (Just 0) RgnArrayBody [6] [7, 8]    9
        ]
  in MkUIRModule "impure_build" [(1, [[i64Ty, i64Ty]])] [fg]

------------------------------------------------------------------------------
-- 9. Fixture H: Selective Unboxing (1 Local SoA Array + 1 Escaping Array in SAME fn!)
------------------------------------------------------------------------------

mkMixedLocalAndEscapeMod : UIRModule
mkMixedLocalAndEscapeMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      -- fn mixed(n: i64) -> i64
      --   localArr = ArrayBuild[n](\i => MkPair (i + 1) (i + 2))
      --   escArr   = ArrayBuild[n](\i => MkPair i i)
      --   _        = OpExtCall "sink" [escArr]
      --   sum      = reduce(+, n, 0, \j => let p = localArr[j] in p.0 + p.1)
      --   return sum
      fg = MkFnGraph "mixed" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam      0 i64Ty  0 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpArrayBuild 0 arrTy  0 [0]      (ArgArrayBuild 1 1)
        , MkUOpNode 2  OpArrayBuild 0 arrTy  0 [0]      (ArgArrayBuild 1 2)
        , MkUOpNode 3  OpExtCall    0 TUnit  0 [2]      (ArgExtSym 9999 "sink")
        , MkUOpNode 4  OpConst      0 i64Ty  0 []       (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 5  OpReduce     0 i64Ty  0 [0, 4]   (ArgReduce AcAdd 3)
        , MkUOpNode 6  OpReturn     0 TUnit  0 [5]      ArgNone
        -- Rgn 1: localArr
        , MkUOpNode 7  OpParam      0 i64Ty  1 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 8  OpConst      0 i64Ty  1 []       (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 9  OpConst      0 i64Ty  1 []       (ArgConst (CBits W64 Signed 2))
        , MkUOpNode 10 OpAlu        0 i64Ty  1 [7, 8]   (ArgAlu AluAdd)
        , MkUOpNode 11 OpAlu        0 i64Ty  1 [7, 9]   (ArgAlu AluAdd)
        , MkUOpNode 12 OpCon        0 pairTy 1 [10, 11] (ArgCon 1 0 0)
        , MkUOpNode 13 OpReturn     0 TUnit  1 [12]     ArgNone
        -- Rgn 2: escArr
        , MkUOpNode 14 OpParam      0 i64Ty  2 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 15 OpCon        0 pairTy 2 [14, 14] (ArgCon 1 0 0)
        , MkUOpNode 16 OpReturn     0 TUnit  2 [15]     ArgNone
        -- Rgn 3: reduce over localArr
        , MkUOpNode 17 OpParam      0 i64Ty  3 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 18 OpArrayIndex 0 pairTy 3 [1, 17]  ArgNone
        , MkUOpNode 19 OpField      0 i64Ty  3 [18]     (ArgField 1 0 0)
        , MkUOpNode 20 OpField      0 i64Ty  3 [18]     (ArgField 1 0 1)
        , MkUOpNode 21 OpAlu        0 i64Ty  3 [19, 20] (ArgAlu AluAdd)
        , MkUOpNode 22 OpReturn     0 TUnit  3 [21]     ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [0]  [1, 2, 3, 5] 6
        , MkRegionNode 1 (Just 0) RgnArrayBody  [7]  [12]         13
        , MkRegionNode 2 (Just 0) RgnArrayBody  [14] [15]         16
        , MkRegionNode 3 (Just 0) RgnReduceBody [17] [18, 19, 20] 22
        ]
  in MkUIRModule "mixed" [(1, [[i64Ty, i64Ty]])] [fg]

------------------------------------------------------------------------------
-- 10. Fixture I: Chained Whole-Substruct Pass-Through (`arr2[i] = MkOuter (arr1[i]) z`)
------------------------------------------------------------------------------

mkChainedPassThroughMod : UIRModule
mkChainedPassThroughMod =
  let innerTy = TSum 1
      outerTy = TSum 2
      arr1Ty  = TArray 1 innerTy
      arr2Ty  = TArray 1 outerTy
      -- fn chained_nested(n: i64) -> i64
      --   arr1 = ArrayBuild[n](\i => MkInner (i + 1) (i * 2))
      --   arr2 = ArrayBuild[n](\i => MkOuter (arr1[i]) (i + 10))
      --   reduce(+, n, 0, \j => let o = arr2[j]; inV = o.0 in inV.0 + inV.1 + o.1)
      fg = MkFnGraph "chained_nested" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam      0 i64Ty   0 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpArrayBuild 0 arr1Ty  0 [0]      (ArgArrayBuild 1 1)
        , MkUOpNode 2  OpArrayBuild 0 arr2Ty  0 [0]      (ArgArrayBuild 1 2)
        , MkUOpNode 3  OpConst      0 i64Ty   0 []       (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 4  OpReduce     0 i64Ty   0 [0, 3]   (ArgReduce AcAdd 3)
        , MkUOpNode 5  OpReturn     0 TUnit   0 [4]      ArgNone
        -- Rgn 1: arr1[i] = MkInner (i + 1) (i * 2)
        , MkUOpNode 6  OpParam      0 i64Ty   1 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 7  OpConst      0 i64Ty   1 []       (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 8  OpConst      0 i64Ty   1 []       (ArgConst (CBits W64 Signed 2))
        , MkUOpNode 9  OpAlu        0 i64Ty   1 [6, 7]   (ArgAlu AluAdd)
        , MkUOpNode 10 OpAlu        0 i64Ty   1 [6, 8]   (ArgAlu AluMul)
        , MkUOpNode 11 OpCon        0 innerTy 1 [9, 10]  (ArgCon 1 0 0)
        , MkUOpNode 12 OpReturn     0 TUnit   1 [11]     ArgNone
        -- Rgn 2: arr2[i] = MkOuter (arr1[i]) (i + 10)  (whole arr1[i] passed without projection!)
        , MkUOpNode 13 OpParam      0 i64Ty   2 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 14 OpArrayIndex 0 innerTy 2 [1, 13]  ArgNone
        , MkUOpNode 15 OpConst      0 i64Ty   2 []       (ArgConst (CBits W64 Signed 10))
        , MkUOpNode 16 OpAlu        0 i64Ty   2 [13, 15] (ArgAlu AluAdd)
        , MkUOpNode 17 OpCon        0 outerTy 2 [14, 16] (ArgCon 2 0 0)
        , MkUOpNode 18 OpReturn     0 TUnit   2 [17]     ArgNone
        -- Rgn 3: reduce \j => inV.0 + inV.1 + o.1
        , MkUOpNode 19 OpParam      0 i64Ty   3 []       (ArgParamSlot 0 Borrow)
        , MkUOpNode 20 OpArrayIndex 0 outerTy 3 [2, 19]  ArgNone
        , MkUOpNode 21 OpField      0 innerTy 3 [20]     (ArgField 2 0 0)
        , MkUOpNode 22 OpField      0 i64Ty   3 [21]     (ArgField 1 0 0)
        , MkUOpNode 23 OpField      0 i64Ty   3 [21]     (ArgField 1 0 1)
        , MkUOpNode 24 OpField      0 i64Ty   3 [20]     (ArgField 2 0 1)
        , MkUOpNode 25 OpAlu        0 i64Ty   3 [22, 23] (ArgAlu AluAdd)
        , MkUOpNode 26 OpAlu        0 i64Ty   3 [25, 24] (ArgAlu AluAdd)
        , MkUOpNode 27 OpReturn     0 TUnit   3 [26]     ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [0]  [1, 2, 4]            5
        , MkRegionNode 1 (Just 0) RgnArrayBody  [6]  [11]                 12
        , MkRegionNode 2 (Just 0) RgnArrayBody  [13] [14, 17]             18
        , MkRegionNode 3 (Just 0) RgnReduceBody [19] [20, 21, 22, 23, 24] 27
        ]
  in MkUIRModule "chained_nested" [(1, [[i64Ty, i64Ty]]), (2, [[TSum 1, i64Ty]])] [fg]

------------------------------------------------------------------------------
-- 11. Fixture J: `OpWhere` over `OpCon` inside `OpArrayBuild` (Zero-Con Split!)
------------------------------------------------------------------------------

mkWhereConMod : UIRModule
mkWhereConMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      -- fn where_con(n: i64) -> i64
      --   arr = ArrayBuild[n](\i => Where (i < 3) (MkPair (i + 1) (i * 2)) (MkPair (i * 10) (i + 5)))
      --   reduce(+, n, 0, \j => let p = arr[j] in p.0 + p.1)
      fg = MkFnGraph "where_con" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0  OpParam      0 i64Ty  0 []          (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpArrayBuild 0 arrTy  0 [0]         (ArgArrayBuild 1 1)
        , MkUOpNode 2  OpConst      0 i64Ty  0 []          (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 3  OpReduce     0 i64Ty  0 [0, 2]      (ArgReduce AcAdd 2)
        , MkUOpNode 4  OpReturn     0 TUnit  0 [3]         ArgNone
        -- Rgn 1: OpWhere selecting between two OpCons!
        , MkUOpNode 5  OpParam      0 i64Ty  1 []          (ArgParamSlot 0 Borrow)
        , MkUOpNode 6  OpConst      0 i64Ty  1 []          (ArgConst (CBits W64 Signed 3))
        , MkUOpNode 7  OpAlu        0 TBool  1 [5, 6]      (ArgAlu AluSLt)
        , MkUOpNode 8  OpConst      0 i64Ty  1 []          (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 9  OpConst      0 i64Ty  1 []          (ArgConst (CBits W64 Signed 2))
        , MkUOpNode 10 OpConst      0 i64Ty  1 []          (ArgConst (CBits W64 Signed 10))
        , MkUOpNode 11 OpConst      0 i64Ty  1 []          (ArgConst (CBits W64 Signed 5))
        , MkUOpNode 12 OpAlu        0 i64Ty  1 [5, 8]      (ArgAlu AluAdd)
        , MkUOpNode 13 OpAlu        0 i64Ty  1 [5, 9]      (ArgAlu AluMul)
        , MkUOpNode 14 OpAlu        0 i64Ty  1 [5, 10]     (ArgAlu AluMul)
        , MkUOpNode 15 OpAlu        0 i64Ty  1 [5, 11]     (ArgAlu AluAdd)
        , MkUOpNode 16 OpCon        0 pairTy 1 [12, 13]    (ArgCon 1 0 0)
        , MkUOpNode 17 OpCon        0 pairTy 1 [14, 15]    (ArgCon 1 0 0)
        , MkUOpNode 18 OpWhere      0 pairTy 1 [7, 16, 17] ArgNone
        , MkUOpNode 19 OpReturn     0 TUnit  1 [18]        ArgNone
        -- Rgn 2: reduce
        , MkUOpNode 20 OpParam      0 i64Ty  2 []          (ArgParamSlot 0 Borrow)
        , MkUOpNode 21 OpArrayIndex 0 pairTy 2 [1, 20]     ArgNone
        , MkUOpNode 22 OpField      0 i64Ty  2 [21]        (ArgField 1 0 0)
        , MkUOpNode 23 OpField      0 i64Ty  2 [21]        (ArgField 1 0 1)
        , MkUOpNode 24 OpAlu        0 i64Ty  2 [22, 23]    (ArgAlu AluAdd)
        , MkUOpNode 25 OpReturn     0 TUnit  2 [24]        ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [0]  [1, 3]       4
        , MkRegionNode 1 (Just 0) RgnArrayBody  [5]  [16, 17]     19
        , MkRegionNode 2 (Just 0) RgnReduceBody [20] [21, 22, 23] 25
        ]
  in MkUIRModule "where_con" [(1, [[i64Ty, i64Ty]])] [fg]

------------------------------------------------------------------------------
-- 12. Fixture K: Load-Before-Overwrite-Store Causal Order Soundness
------------------------------------------------------------------------------

mkLoadBeforeOverwriteMod : UIRModule
mkLoadBeforeOverwriteMod =
  let pairTy = TSum 1
      larrTy = TLArray 1 pairTy
      -- fn load_before_overwrite() -> i64
      --   buf = OpAlloc(1)
      --   OpStore buf 0 (MkPair 17 25)
      --   p   = OpLoad buf 0             -- MUST capture (17, 25) BEFORE overwrite!
      --   OpStore buf 0 (MkPair 999 888) -- overwrites slot 0!
      --   x   = OpField 0 p              -- projected AFTER overwrite -> must equal 17!
      --   y   = OpField 1 p              -- projected AFTER overwrite -> must equal 25!
      --   OpDrop buf
      --   return (x + y)                 -- must equal 42, NEVER 1887!
      fg = MkFnGraph "load_before_overwrite" [] i64Ty 0
        [ MkUOpNode 0  OpConst  0 i64Ty  0 []          (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 1  OpConst  0 i64Ty  0 []          (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 2  OpAlloc  0 larrTy 0 [0]         (ArgAlloc AllocHeapObject)
        , MkUOpNode 3  OpConst  0 i64Ty  0 []          (ArgConst (CBits W64 Signed 17))
        , MkUOpNode 4  OpConst  0 i64Ty  0 []          (ArgConst (CBits W64 Signed 25))
        , MkUOpNode 5  OpCon    1 pairTy 0 [3, 4]      (ArgCon 1 0 0)
        , MkUOpNode 6  OpStore  0 TUnit  0 [2, 1, 5]   (ArgStore StoreRaw)
        , MkUOpNode 7  OpLoad   0 pairTy 0 [2, 1]      (ArgLoad LoadBorrow)
        , MkUOpNode 8  OpConst  0 i64Ty  0 []          (ArgConst (CBits W64 Signed 999))
        , MkUOpNode 9  OpConst  0 i64Ty  0 []          (ArgConst (CBits W64 Signed 888))
        , MkUOpNode 10 OpCon    1 pairTy 0 [8, 9]      (ArgCon 1 0 0)
        , MkUOpNode 11 OpStore  0 TUnit  0 [2, 1, 10]  (ArgStore StoreRaw)
        , MkUOpNode 12 OpField  0 i64Ty  0 [7]         (ArgField 1 0 0)
        , MkUOpNode 13 OpField  0 i64Ty  0 [7]         (ArgField 1 0 1)
        , MkUOpNode 14 OpAlu    0 i64Ty  0 [12, 13]    (ArgAlu AluAdd)
        , MkUOpNode 15 OpDrop   0 TUnit  0 [2]         (ArgDrop DropFull)
        , MkUOpNode 16 OpReturn 0 TUnit  0 [14]        ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [] [2, 5, 6, 7, 10, 11, 12, 13, 15] 16 ]
  in MkUIRModule "load_before_overwrite" [(1, [[i64Ty, i64Ty]])] [fg]

------------------------------------------------------------------------------
-- 13. Fixture L: Rank-2 2D Grid `TArray 2 Vec3` Multi-Dimensional SoA
------------------------------------------------------------------------------

mkRank2GridMod : UIRModule
mkRank2GridMod =
  let vec3Ty = TSum 1
      arr2Ty = TArray 2 vec3Ty
      -- fn grid2d_vec3(m: i64, n: i64) -> f64
      --   grid = ArrayBuild[m, n](\i, j => let fi = sitofp i; fj = sitofp j in MkVec3 fi fj (fi + fj))
      --   reduce(+, m, 0.0, \i => reduce(+, n, 0.0, \j => let p = grid[i, j] in p.x + p.y + p.z))
      fg = MkFnGraph "grid2d_vec3" [(i64Ty, Borrow), (i64Ty, Borrow)] TF64 0
        [ MkUOpNode 0  OpParam      0 i64Ty  0 []          (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam      0 i64Ty  0 []          (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpArrayBuild 0 arr2Ty 0 [0, 1]      (ArgArrayBuild 2 1)
        , MkUOpNode 3  OpConst      0 TF64   0 []          (ArgConst (CF64 f64Zero))
        , MkUOpNode 4  OpReduce     0 TF64   0 [0, 3]      (ArgReduce AcAdd 2)
        , MkUOpNode 5  OpReturn     0 TUnit  0 [4]         ArgNone
        -- Rgn 1: 2D array body (2 params)
        , MkUOpNode 6  OpParam      0 i64Ty  1 []          (ArgParamSlot 0 Borrow)
        , MkUOpNode 7  OpParam      0 i64Ty  1 []          (ArgParamSlot 1 Borrow)
        , MkUOpNode 8  OpCast       0 TF64   1 [6]         (ArgCast CastSIToFP)
        , MkUOpNode 9  OpCast       0 TF64   1 [7]         (ArgCast CastSIToFP)
        , MkUOpNode 10 OpAlu        0 TF64   1 [8, 9]      (ArgAlu AluFAdd)
        , MkUOpNode 11 OpCon        0 vec3Ty 1 [8, 9, 10]  (ArgCon 1 0 0)
        , MkUOpNode 12 OpReturn     0 TUnit  1 [11]        ArgNone
        -- Rgn 2: outer reduce i
        , MkUOpNode 13 OpParam      0 i64Ty  2 []          (ArgParamSlot 0 Borrow)
        , MkUOpNode 14 OpReduce     0 TF64   2 [1, 3]      (ArgReduce AcAdd 3)
        , MkUOpNode 15 OpReturn     0 TUnit  2 [14]        ArgNone
        -- Rgn 3: inner reduce j reading grid[i, j]
        , MkUOpNode 16 OpParam      0 i64Ty  3 []          (ArgParamSlot 0 Borrow)
        , MkUOpNode 17 OpArrayIndex 0 vec3Ty 3 [2, 13, 16] ArgNone
        , MkUOpNode 18 OpField      0 TF64   3 [17]        (ArgField 1 0 0)
        , MkUOpNode 19 OpField      0 TF64   3 [17]        (ArgField 1 0 1)
        , MkUOpNode 20 OpField      0 TF64   3 [17]        (ArgField 1 0 2)
        , MkUOpNode 21 OpAlu        0 TF64   3 [18, 19]    (ArgAlu AluFAdd)
        , MkUOpNode 22 OpAlu        0 TF64   3 [21, 20]    (ArgAlu AluFAdd)
        , MkUOpNode 23 OpReturn     0 TUnit  3 [22]        ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [0, 1] [2, 4]          5
        , MkRegionNode 1 (Just 0) RgnArrayBody  [6, 7] [11]            12
        , MkRegionNode 2 (Just 0) RgnReduceBody [13]   [14]            15
        , MkRegionNode 3 (Just 2) RgnReduceBody [16]   [17, 18, 19, 20] 23
        ]
  in MkUIRModule "grid2d_vec3" [(1, [[TF64, TF64, TF64]])] [fg]

------------------------------------------------------------------------------
-- Complete Verification Runner
------------------------------------------------------------------------------

checkEvalParitySizes : UIRModule -> UIRModule -> String -> List Integer -> Either String ()
checkEvalParitySizes _ _ _ [] = Right ()
checkEvalParitySizes preMod postMod fnNm (n :: ns) = do
  (vPre,  hPre)  <- evalFn preMod  fnNm [VBits W64 Signed n]
  (vPost, hPost) <- evalFn postMod fnNm [VBits W64 Signed n]
  _ <- assertEq (fnNm ++ "(n=" ++ show n ++ ") differential eval parity") vPre vPost
  _ <- assertEq (fnNm ++ "(n=" ++ show n ++ ") post-SoA allocates 0 heap cells") 0 (length hPost.cells)
  if n > 0
    then do
      _ <- assertEq (fnNm ++ "(n=" ++ show n ++ ") pre-SoA allocated boxed cells") True (length hPre.cells > 0)
      checkEvalParitySizes preMod postMod fnNm ns
    else checkEvalParitySizes preMod postMod fnNm ns

public export
runSoAUnboxSuite : Either String (List String)
runSoAUnboxSuite = do
  -- 1. Classifier, nested flattening, negative rejection & proof witnesses
  clsMsgs <- testClassifierAndSearch

  -- 2. Array (Double, Double) dot-product
  let dotPre = mkDotProductF64Mod
  _ <- assertOk "dot_pairs pre-pass verify" (verifyMod PhPostDefunc dotPre)
  dotPreFn <- findFn "dot_pairs" dotPre
  rDotPre <- assertEq "dot_pairs pre-pass: 1 OpCon in ArrayBody, 2 OpField, GPU=False"
               (1, 2, False)
               (countConInArrayBodies dotPreFn, countOp OpField dotPreFn, fnIsGpuSimdReady dotPreFn)
  let (dotPost, dotSt) = runSoAUnboxWithStats dotPre
  _ <- assertOk "dot_pairs post-pass verify" (verifyMod PhPostDefunc dotPost)
  dotPostFn <- findFn "dot_pairs" dotPost
  rDotPost <- assertEq "dot_pairs post-pass: 0 OpCon, 0 OpField, 2 TArray TF64 builds, 4 direct TF64 reads, GPU=True"
                (MkSoAStats 1 2 2 0 0, [0, 0, 2], [True, True])
                (dotSt,
                 [countConInArrayBodies dotPostFn,
                  countOp OpField dotPostFn,
                  countOpWithTy OpArrayBuild (TArray 1 TF64) dotPostFn],
                 [countDirectScalarIndexes TF64 dotPostFn >= 4,
                  fnIsGpuSimdReady dotPostFn])

  -- 3. Chained SAXPY on Array (Double, Double)
  let saxPre = mkSaxpyF64Mod
  _ <- assertOk "saxpy_pairs pre-pass verify" (verifyMod PhPostDefunc saxPre)
  let (saxPost, saxSt) = runSoAUnboxWithStats saxPre
  _ <- assertOk "saxpy_pairs post-pass verify" (verifyMod PhPostDefunc saxPost)
  saxPostFn <- findFn "saxpy_pairs" saxPost
  rSax <- assertEq "saxpy_pairs post-pass: 2 arrays -> 4 TArray TF64 cols, 0 OpCon, 0 OpField, GPU=True"
            (MkSoAStats 2 4 4 0 0, [0, 0, 4], True)
            (saxSt,
             [countOp OpCon saxPostFn,
              countOp OpField saxPostFn,
              countOpWithTy OpArrayBuild (TArray 1 TF64) saxPostFn],
             fnIsGpuSimdReady saxPostFn)

  -- 4. N-Body Vec3 = (F64, F64, F64)
  let nbPre = mkNBodyVec3Mod
  _ <- assertOk "nbody_energy pre-pass verify" (verifyMod PhPostDefunc nbPre)
  nbPreFn <- findFn "nbody_energy" nbPre
  let (nbPost, nbSt) = runSoAUnboxWithStats nbPre
  _ <- assertOk "nbody_energy post-pass verify" (verifyMod PhPostDefunc nbPost)
  nbPostFn <- findFn "nbody_energy" nbPost
  rNb <- assertEq "nbody_energy Vec3: GPU flips False->True, 0 OpCon, 0 OpField, 3 TArray TF64 cols, 6 direct scalar loads"
           ([False, True], MkSoAStats 1 3 6 0 0, [0, 0, 3, 6])
           ([fnIsGpuSimdReady nbPreFn, fnIsGpuSimdReady nbPostFn],
            nbSt,
            [countOp OpCon nbPostFn,
             countOp OpField nbPostFn,
             countOpWithTy OpArrayBuild (TArray 1 TF64) nbPostFn,
             countDirectScalarIndexes TF64 nbPostFn])

  -- 5. Nested ((F32, F32), F32) -> 3 scalar TArray 1 TF32 columns
  let n32Pre = mkNestedF32Mod
  _ <- assertOk "nested_f32 pre-pass verify" (verifyMod PhPostDefunc n32Pre)
  n32PreFn <- findFn "nested_f32" n32Pre
  let (n32Post, n32St) = runSoAUnboxWithStats n32Pre
  _ <- assertOk "nested_f32 post-pass verify" (verifyMod PhPostDefunc n32Post)
  n32PostFn <- findFn "nested_f32" n32Post
  rN32 <- assertEq "nested ((F32,F32),F32): 2 OpCon->0, 4 OpField->0, 3 TArray TF32 cols, GPU=True"
            ([2, 4, 0, 0, 3], [False, True], MkSoAStats 1 3 3 0 0)
            ([countConInArrayBodies n32PreFn,
              countOp OpField n32PreFn,
              countOp OpCon n32PostFn,
              countOp OpField n32PostFn,
              countOpWithTy OpArrayBuild (TArray 1 TF32) n32PostFn],
             [fnIsGpuSimdReady n32PreFn, fnIsGpuSimdReady n32PostFn],
             n32St)

  -- 6. Executable differential oracle (`UOp.Eval`) on nested ((I64, I64), I64) + OpArrayView
  let evPre = mkEvalNestedViewI64Mod
  _ <- assertOk "eval_nested_view pre-pass verify" (verifyMod PhPostDefunc evPre)
  let (evPost, evSt) = runSoAUnboxWithStats evPre
  _ <- assertOk "eval_nested_view post-pass verify" (verifyMod PhPostDefunc evPost)
  evPostFn <- findFn "eval_nested_view" evPost
  _ <- checkEvalParitySizes evPre evPost "eval_nested_view" [0, 1, 4, 8]
  rEv <- assertEq "eval_nested_view: 3 scalar cols, 3 scalar views, 0 OpCon, 0 OpField, bit-exact Eval + 0 heap cells"
           (MkSoAStats 1 3 3 0 0, [0, 0, 3, 3])
           (evSt,
            [countOp OpCon evPostFn,
             countOp OpField evPostFn,
             countOpWithTy OpArrayBuild (TArray 1 i64Ty) evPostFn,
             countOpWithTy OpArrayView (TArray 1 i64Ty) evPostFn])

  -- 7. Linear OpAlloc + OpRange + OpStore + OpLoad + swap + OpDrop (PhPostMemory + Perceus + Eval!)
  let linPre = mkLinearAllocDropMod
  _ <- assertOk "linear_soa_drop pre-pass verify" (verifyMod PhPostMemory linPre)
  _ <- assertOk "linear_soa_drop pre-pass Perceus" (verifyModPerceus PhPostMemory linPre)
  let (linPost, linSt) = runSoAUnboxWithStats linPre
  _ <- assertOk "linear_soa_drop post-pass verify" (verifyMod PhPostMemory linPost)
  _ <- assertOk "linear_soa_drop post-pass Perceus (0 leaks!)" (verifyModPerceus PhPostMemory linPost)
  linPostFn <- findFn "linear_soa_drop" linPost
  (linVPre,  linHPre)  <- evalFn linPre  "linear_soa_drop" [VBits W64 Signed 6]
  (linVPost, linHPost) <- evalFn linPost "linear_soa_drop" [VBits W64 Signed 6]
  rLin <- assertEq "linear_soa_drop: 0 OpCon, 2 TLArray i64 allocs, 2 OpDrop, 8 OpStore, Perceus OK, Eval exact & 0 cells/leaks"
            (MkSoAStats 1 2 8 1 0, [0, 0, 2, 2, 8, 0, 0], (True, linVPre))
            (linSt,
             [countOp OpCon linPostFn,
              countOp OpField linPostFn,
              countOpWithTy OpAlloc (TLArray 1 i64Ty) linPostFn,
              countOp OpDrop linPostFn,
              countOp OpStore linPostFn,
              length linHPost.cells,
              linHPost.liveAllocCount],
             (length linHPre.cells > 0, linVPost))

  -- 8. Escape-safety negative rejection suite (all 6 must remain untouched!)
  let negCases : List (String, UIRModule) =
        [ ("escape_ext",   mkEscapeExtCallMod)
        , ("escape_call",  mkEscapeCallMod)
        , ("escape_ret",   mkEscapeReturnMod)
        , ("escape_view",  mkEscapeViewMod)
        , ("escape_elem",  mkEscapeElemMod)
        , ("impure_build", mkImpureBodyMod)
        ]
  negMsgs <- checkNegatives negCases

  -- 9. Selective unboxing in a mixed function (1 local unboxed + 1 escaping preserved)
  let mixPre = mkMixedLocalAndEscapeMod
  _ <- assertOk "mixed pre-pass verify" (verifyMod PhPostDefunc mixPre)
  let (mixPost, mixSt) = runSoAUnboxWithStats mixPre
  _ <- assertOk "mixed post-pass verify" (verifyMod PhPostDefunc mixPost)
  mixPostFn <- findFn "mixed" mixPost
  rMix <- assertEq "mixed function: unboxes local (2 cols), safely declines escaping (1 OpCon kept)"
            (MkSoAStats 1 2 2 0 1, [2, 1, 1])
            (mixSt,
             [countOpWithTy OpArrayBuild (TArray 1 i64Ty) mixPostFn,
              countOpWithTy OpArrayBuild (TArray 1 (TSum 1)) mixPostFn,
              countOp OpCon mixPostFn])

  -- 10. Chained whole-substruct pass-through (multi-iteration SoA fixpoint + Eval oracle)
  let chPre = mkChainedPassThroughMod
  _ <- assertOk "chained_nested pre-pass verify" (verifyMod PhPostDefunc chPre)
  let (chPost, chSt) = runSoAUnboxWithStats chPre
  _ <- assertOk "chained_nested post-pass verify" (verifyMod PhPostDefunc chPost)
  chPostFn <- findFn "chained_nested" chPost
  _ <- checkEvalParitySizes chPre chPost "chained_nested" [0, 1, 5, 10]
  rCh <- assertEq "chained_nested: 2-stage fixpoint unboxes BOTH arrays (5 scalar cols, 0 OpCon, 0 OpField, Eval exact)"
           (MkSoAStats 2 5 5 0 0, [0, 0, 5])
           (chSt,
            [countOp OpCon chPostFn,
             countOp OpField chPostFn,
             countOpWithTy OpArrayBuild (TArray 1 i64Ty) chPostFn])

  -- 11. OpWhere over OpCon inside OpArrayBuild (zero OpCon + Eval differential parity)
  let whPre = mkWhereConMod
  _ <- assertOk "where_con pre-pass verify" (verifyMod PhPostDefunc whPre)
  let (whPost, whSt) = runSoAUnboxWithStats whPre
  _ <- assertOk "where_con post-pass verify" (verifyMod PhPostDefunc whPost)
  whPostFn <- findFn "where_con" whPost
  _ <- checkEvalParitySizes whPre whPost "where_con" [0, 2, 6, 10]
  rWh <- assertEq "where_con: OpWhere over 2 OpCons splits into 2 scalar OpWheres, 0 OpCon, Eval exact"
           (MkSoAStats 1 2 2 0 0, [0, 0, 2, 2])
           (whSt,
            [countOp OpCon whPostFn,
             countOp OpField whPostFn,
             countOpWithTy OpArrayBuild (TArray 1 i64Ty) whPostFn,
             countOp OpWhere whPostFn])

  -- 12. Load-before-overwrite-store causal soundness (must return 42, NEVER 1887!)
  let lboPre = mkLoadBeforeOverwriteMod
  _ <- assertOk "load_before_overwrite pre-pass verify" (verifyMod PhPostMemory lboPre)
  _ <- assertOk "load_before_overwrite pre-pass Perceus" (verifyModPerceus PhPostMemory lboPre)
  let (lboPost, lboSt) = runSoAUnboxWithStats lboPre
  _ <- assertOk "load_before_overwrite post-pass verify" (verifyMod PhPostMemory lboPost)
  _ <- assertOk "load_before_overwrite post-pass Perceus" (verifyModPerceus PhPostMemory lboPost)
  (lboVPre,  _)       <- evalFn lboPre  "load_before_overwrite" []
  (lboVPost, lboHPost) <- evalFn lboPost "load_before_overwrite" []
  rLbo <- assertEq "load_before_overwrite: causal placement preserves old value 42, 0 cells, 0 leaks"
            (VBits W64 Signed 42, VBits W64 Signed 42, [0, 0])
            (lboVPre, lboVPost, [length lboHPost.cells, lboHPost.liveAllocCount])

  -- 13. Rank-2 2D Grid TArray 2 Vec3 -> 3 unboxed TArray 2 TF64 columns
  let g2Pre = mkRank2GridMod
  _ <- assertOk "grid2d_vec3 pre-pass verify" (verifyMod PhPostDefunc g2Pre)
  let (g2Post, g2St) = runSoAUnboxWithStats g2Pre
  _ <- assertOk "grid2d_vec3 post-pass verify" (verifyMod PhPostDefunc g2Post)
  g2PostFn <- findFn "grid2d_vec3" g2Post
  rG2 <- assertEq "grid2d_vec3 (rank=2): 3 TArray 2 TF64 cols, 0 OpCon, 0 OpField, GPU=True"
           (MkSoAStats 1 3 3 0 0, [0, 0, 3], True)
           (g2St,
            [countOp OpCon g2PostFn,
             countOp OpField g2PostFn,
             countOpWithTy OpArrayBuild (TArray 2 TF64) g2PostFn],
            fnIsGpuSimdReady g2PostFn)

  -- 14. Universal pass idempotence: running SoAUnbox a second time is a strict no-op!
  let allPostMods = [dotPost, saxPost, nbPost, n32Post, evPost, linPost, mixPost, chPost, whPost, lboPost, g2Post]
  let idemOk = all (\m => let (m2, st2) = runSoAUnboxWithStats m in m2 == m && st2.arraysUnboxed == 0) allPostMods
  rIdem <- assertEq "universal pass idempotence across all 11 transformed modules" True idemOk

  Right (clsMsgs ++ [rDotPre, rDotPost, rSax, rNb, rN32, rEv, rLin] ++ negMsgs ++ [rMix, rCh, rWh, rLbo, rG2, rIdem])
  where
    checkNegatives : List (String, UIRModule) -> Either String (List String)
    checkNegatives [] = Right []
    checkNegatives ((nm, m) :: rest) = do
      _ <- assertOk (nm ++ " pre-pass verify") (verifyMod PhPostDefunc m)
      let (out, st) = runSoAUnboxWithStats m
      _ <- assertOk (nm ++ " post-pass verify") (verifyMod PhPostDefunc out)
      msg <- assertEq (nm ++ " safely declined (untouched, declined=1)")
               (MkSoAStats 0 0 0 0 1, True) (st, out == m)
      rs <- checkNegatives rest
      Right (msg :: rs)

export
main : IO ()
main =
  case runSoAUnboxSuite of
    Left err => do
      putStrLn err
      exitFailure
    Right msgs => do
      traverse_ putStrLn msgs
      putStrLn ("ALL " ++ show (length msgs) ++ " SOA UNBOXING TESTS PASSED")
