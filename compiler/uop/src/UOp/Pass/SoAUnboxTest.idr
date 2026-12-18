-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Product layouts, escape and read barriers, and observable array results.
module UOp.Pass.SoAUnboxTest

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import UOp.Arena
import UOp.Pass.ExpandReuse
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Pass.Layout
import UOp.Pass.SoAUnbox
import UOp.Pass.Pipeline as Pipeline
import UOp.Pass.Demand

%default total

-- Contract Assertion, Verifier & Evaluator Helpers

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq lbl expected actual =
  if expected == actual
    then Right ("PASS: " ++ lbl)
    else Left ("FAIL: " ++ lbl ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _   (Right x)  = Right x
assertOk lbl (Left err) = Left ("FAIL: " ++ lbl ++ " -> " ++ show err)

verifyMod : Phase -> UIRModule -> Either VerifyError ()
verifyMod ph m = map (const ()) (verifyModule ph noImports m)

verifyModPerceus : UIRModule -> Either String ()
verifyModPerceus m = do
  linked <- assertOk "linked linear graph" (checkLinked PhPostMemory noImports m)
  _ <- assertOk "linear graph ownership" (verifyModulePerceus (computeLayouts m targetAppleM6) m linked)
  Right ()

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
      && (case n.instr of
            InstAlloc AllocLocal => True
            InstAlloc _          => False
            _                    => True)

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

-- IEEE-754 double bit constants
f64Zero : Bits64
f64Zero = 0x0000000000000000

f64One : Bits64
f64One = 0x3FF0000000000000

f64Two : Bits64
f64Two = 0x4000000000000000

f64Three : Bits64
f64Three = 0x4008000000000000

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

mkDotProductF64Mod : UIRModule
mkDotProductF64Mod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      f64Arr = TArray 1 TF64
      -- fn dot_pairs(n: i64, xs: TArray 1 f64, ys: TArray 1 f64) -> f64
      --   pairs = ArrayBuild[n](\i => MkPair (xs[i]) (ys[i]))
      --   reduce(+ , n, 0.0, \j => let p = pairs[j] in p.0 * p.1)
      fg = MkFnGraph "dot_pairs" TF64 0
        [ bindNode 3 arrTy  0 [0]      (InstArrayBuild 1 1)
        , bindNode 4 TF64   0 []       (InstConst (CF64 f64Zero))
        , mkReduction 5 fpContractStrict AcAdd TF64 0 0 4 2
        , (mkTermNode 6 0 [5] InstReturn).node
        -- Rgn 1 (RgnArrayBody): \i => MkPair xs[i] ys[i]
        , bindNode 8 TF64   1 [1, 7]   InstArrayIndex
        , bindNode 9 TF64   1 [2, 7]   InstArrayIndex
        , bindNode 10 (TSum 1) 1 [8, 9]   (InstCon 1 0 FreshCell)
        , (mkTermNode 11 1 [10] InstReturn).node
        -- Rgn 2 (RgnReduceBody): \j => let p = pairs[j] in p.0 * p.1
        , bindNode 13 pairTy 2 [3, 12]  InstArrayIndex
        , bindNode 14 TF64   2 [13]     (InstField 1 0 0)
        , bindNode 15 TF64   2 [13]     (InstField 1 0 1)
        , bindNode 16 TF64   2 [14, 15] (InstAlu AluFMul)
        , (mkTermNode 17 2 [16] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 f64Arr Borrow, MkBlockArg 2 f64Arr Borrow] [] [3, 5]      6
        , MkRegionNode 1 (Just 0) RgnArrayBody  [MkBlockArg 7 i64Ty Borrow] [] [8, 9, 10]  11
        , MkRegionNode 2 (Just 0) RgnReduceBody [MkBlockArg 12 i64Ty Borrow] [] [13, 14, 15] 17
        ]
  in MkUIRModule "dot_pairs" [(1, [[TF64, TF64]])] [] [fg]

mkSaxpyF64Mod : UIRModule
mkSaxpyF64Mod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      f64Arr = TArray 1 TF64
      -- fn saxpy_pairs(n: i64, a: f64, xs: TArray 1 f64, ys: TArray 1 f64) -> f64
      --   inArr  = ArrayBuild[n](\i => MkPair xs[i] ys[i])
      --   outArr = ArrayBuild[n](\i => let p = inArr[i] in MkPair p.0 (fma a p.0 p.1))
      --   reduce(+, n, 0.0, \j => let q = outArr[j] in q.0 + q.1)
      fg = MkFnGraph "saxpy_pairs" TF64 0
        [ bindNode 4 arrTy  0 [0]          (InstArrayBuild 1 1)
        , bindNode 5 arrTy  0 [0]          (InstArrayBuild 1 2)
        , bindNode 6 TF64   0 []           (InstConst (CF64 f64Zero))
        , mkReduction 7 fpContractStrict AcAdd TF64 0 0 6 3
        , (mkTermNode 8 0 [7] InstReturn).node
        -- Rgn 1: inArr[i] = MkPair xs[i] ys[i]
        , bindNode 10 TF64   1 [2, 9]       InstArrayIndex
        , bindNode 11 TF64   1 [3, 9]       InstArrayIndex
        , bindNode 12 (TSum 1) 1 [10, 11]     (InstCon 1 0 FreshCell)
        , (mkTermNode 13 1 [12] InstReturn).node
        -- Rgn 2: outArr[i] = MkPair p.0 (fma a p.0 p.1)
        , bindNode 15 pairTy 2 [4, 14]      InstArrayIndex
        , bindNode 16 TF64   2 [15]         (InstField 1 0 0)
        , bindNode 17 TF64   2 [15]         (InstField 1 0 1)
        , bindNode 18 TF64   2 [1, 16, 17]  (InstAlu AluFma)
        , bindNode 19 (TSum 1) 2 [16, 18]     (InstCon 1 0 FreshCell)
        , (mkTermNode 20 2 [19] InstReturn).node
        -- Rgn 3: reduce \j => q.0 + q.1
        , bindNode 22 pairTy 3 [5, 21]      InstArrayIndex
        , bindNode 23 TF64   3 [22]         (InstField 1 0 0)
        , bindNode 24 TF64   3 [22]         (InstField 1 0 1)
        , bindNode 25 TF64   3 [23, 24]     (InstAlu AluFAdd)
        , (mkTermNode 26 3 [25] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 TF64 Borrow, MkBlockArg 2 f64Arr Borrow, MkBlockArg 3 f64Arr Borrow] [] [4, 5, 7]            8
        , MkRegionNode 1 (Just 0) RgnArrayBody  [MkBlockArg 9 i64Ty Borrow] [] [10, 11, 12]         13
        , MkRegionNode 2 (Just 0) RgnArrayBody  [MkBlockArg 14 i64Ty Borrow] [] [15, 16, 17, 19]     20
        , MkRegionNode 3 (Just 0) RgnReduceBody [MkBlockArg 21 i64Ty Borrow] [] [22, 23, 24]         26
        ]
  in MkUIRModule "saxpy_pairs" [(1, [[TF64, TF64]])] [] [fg]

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
      fg = MkFnGraph "nbody_energy" TF64 0
        [ bindNode 1 arrTy  0 [0]      (InstArrayBuild 1 1)
        , bindNode 2 TF64   0 []       (InstConst (CF64 f64Zero))
        , mkReduction 3 fpContractStrict AcAdd TF64 0 0 2 2
        , (mkTermNode 4 0 [3] InstReturn).node
        -- Rgn 1: pos[i] = MkVec3 fi (fi * 2.0) (fi * 3.0)
        , bindNode 6 TF64   1 [5]      (InstCast CastSIToFP)
        , bindNode 7 TF64   1 []       (InstConst (CF64 f64Two))
        , bindNode 8 TF64   1 []       (InstConst (CF64 f64Three))
        , bindNode 9 TF64   1 [6, 7]   (InstAlu AluFMul)
        , bindNode 10 TF64   1 [6, 8]   (InstAlu AluFMul)
        , bindNode 11 (TSum 1) 1 [6, 9, 10] (InstCon 1 0 FreshCell)
        , (mkTermNode 12 1 [11] InstReturn).node
        -- Rgn 2: outer reduce over i
        , bindNode 14 vec3Ty 2 [1, 13]  InstArrayIndex
        , bindNode 15 TF64   2 [14]     (InstField 1 0 0)
        , bindNode 16 TF64   2 [14]     (InstField 1 0 1)
        , bindNode 17 TF64   2 [14]     (InstField 1 0 2)
        , mkReduction 18 fpContractStrict AcAdd TF64 2 0 2 3
        , (mkTermNode 19 2 [18] InstReturn).node
        -- Rgn 3: inner reduce over j
        , bindNode 21 vec3Ty 3 [1, 20]  InstArrayIndex
        , bindNode 22 TF64   3 [21]     (InstField 1 0 0)
        , bindNode 23 TF64   3 [21]     (InstField 1 0 1)
        , bindNode 24 TF64   3 [21]     (InstField 1 0 2)
        , bindNode 25 TF64   3 [15, 22] (InstAlu AluFSub)
        , bindNode 26 TF64   3 [16, 23] (InstAlu AluFSub)
        , bindNode 27 TF64   3 [17, 24] (InstAlu AluFSub)
        , bindNode 28 TF64   3 [25, 25] (InstAlu AluFMul)
        , bindNode 29 TF64   3 [26, 26] (InstAlu AluFMul)
        , bindNode 30 TF64   3 [27, 27] (InstAlu AluFMul)
        , bindNode 31 TF64   3 [28, 29] (InstAlu AluFAdd)
        , bindNode 32 TF64   3 [31, 30] (InstAlu AluFAdd)
        , (mkTermNode 33 3 [32] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow] [] [1, 3]               4
        , MkRegionNode 1 (Just 0) RgnArrayBody  [MkBlockArg 5 i64Ty Borrow] [] [11]                 12
        , MkRegionNode 2 (Just 0) RgnReduceBody [MkBlockArg 13 i64Ty Borrow] [] [14, 15, 16, 17, 18] 19
        , MkRegionNode 3 (Just 2) RgnReduceBody [MkBlockArg 20 i64Ty Borrow] [] [21, 22, 23, 24]     33
        ]
  in MkUIRModule "nbody_energy" [(1, [[TF64, TF64, TF64]])] [] [fg]

mkNestedF32Mod : UIRModule
mkNestedF32Mod =
  let innerTy = TSum 1
      outerTy = TSum 2
      arrTy   = TArray 1 outerTy
      f32Arr  = TArray 1 TF32
      -- fn nested_f32(n: i64, c0: TArray 1 f32, c1: TArray 1 f32, c2: TArray 1 f32) -> f32
      --   arr = ArrayBuild[n](\i => MkOuter (MkInner c0[i] c1[i]) c2[i])
      --   reduce(+, n, c0[0], \j => let o = arr[j]; inV = o.0 in (inV.0 + inV.1) + o.1)
      fg = MkFnGraph "nested_f32" TF32 0
        [ bindNode 4 arrTy   0 [0]      (InstArrayBuild 1 1)
        , bindNode 5 i64Ty   0 []       (InstConst (CBits W64 Signed 0))
        , bindNode 6 TF32    0 [1, 5]   InstArrayIndex
        , mkReduction 7 fpContractStrict AcAdd TF32 0 0 6 2
        , (mkTermNode 8 0 [7] InstReturn).node
        -- Rgn 1: \i => MkOuter (MkInner c0[i] c1[i]) c2[i]
        , bindNode 10 TF32    1 [1, 9]   InstArrayIndex
        , bindNode 11 TF32    1 [2, 9]   InstArrayIndex
        , bindNode 12 TF32    1 [3, 9]   InstArrayIndex
        , bindNode 13 (TSum 1) 1 [10, 11] (InstCon 1 0 FreshCell)
        , bindNode 14 (TSum 2) 1 [13, 12] (InstCon 2 0 FreshCell)
        , (mkTermNode 15 1 [14] InstReturn).node
        -- Rgn 2: \j => let o = arr[j]; inV = o.0 in (inV.0 + inV.1) + o.1
        , bindNode 17 outerTy 2 [4, 16]  InstArrayIndex
        , bindNode 18 innerTy 2 [17]     (InstField 2 0 0)
        , bindNode 19 TF32    2 [18]     (InstField 1 0 0)
        , bindNode 20 TF32    2 [18]     (InstField 1 0 1)
        , bindNode 21 TF32    2 [17]     (InstField 2 0 1)
        , bindNode 22 TF32    2 [19, 20] (InstAlu AluFAdd)
        , bindNode 23 TF32    2 [22, 21] (InstAlu AluFAdd)
        , (mkTermNode 24 2 [23] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 f32Arr Borrow, MkBlockArg 2 f32Arr Borrow, MkBlockArg 3 f32Arr Borrow] [] [4, 6, 7]             8
        , MkRegionNode 1 (Just 0) RgnArrayBody  [MkBlockArg 9 i64Ty Borrow] [] [10, 11, 12, 13, 14]  15
        , MkRegionNode 2 (Just 0) RgnReduceBody [MkBlockArg 16 i64Ty Borrow] [] [17, 18, 19, 20, 21]  24
        ]
  in MkUIRModule "nested_f32" [(1, [[TF32, TF32]]), (2, [[TSum 1, TF32]])] [] [fg]

mkEvalNestedViewI64Mod : UIRModule
mkEvalNestedViewI64Mod =
  let innerTy = TSum 1
      outerTy = TSum 2
      arrTy   = TArray 1 outerTy
      -- fn eval_nested_view(n: i64) -> i64
      --   arr  = ArrayBuild[n](\i => MkOuter (MkInner (i + 1) (i * 3)) (i * 5 + 2))
      --   view = ArrayView(rank=1, base=arr, off=0, ext=n, stride=1)
      --   reduce(AcAdd, n, 0, \j => let o = view[j]; inV = o.0 in inV.0 * inV.1 + o.1)
      fg = MkFnGraph "eval_nested_view" i64Ty 0
        [ bindNode 1 arrTy   0 [0]          (InstArrayBuild 1 1)
        , bindNode 2 i64Ty   0 []           (InstConst (CBits W64 Signed 0))
        , bindNode 3 i64Ty   0 []           (InstConst (CBits W64 Signed 1))
        , bindNode 4 arrTy   0 [1, 2, 0, 3] (InstArrayView 1)
        , mkReduction 5 fpContractStrict AcAdd i64Ty 0 0 2 2
        , (mkTermNode 6 0 [5] InstReturn).node
        -- Rgn 1: \i => MkOuter (MkInner (i + 1) (i * 3)) (i * 5 + 2)
        , bindNode 8 i64Ty   1 []           (InstConst (CBits W64 Signed 1))
        , bindNode 9 i64Ty   1 []           (InstConst (CBits W64 Signed 3))
        , bindNode 10 i64Ty   1 []           (InstConst (CBits W64 Signed 5))
        , bindNode 11 i64Ty   1 []           (InstConst (CBits W64 Signed 2))
        , bindNode 12 i64Ty   1 [7, 8]       (InstAlu AluAdd)
        , bindNode 13 i64Ty   1 [7, 9]       (InstAlu AluMul)
        , bindNode 14 i64Ty   1 [7, 10]      (InstAlu AluMul)
        , bindNode 15 i64Ty   1 [14, 11]     (InstAlu AluAdd)
        , bindNode 16 (TSum 1) 1 [12, 13]     (InstCon 1 0 FreshCell)
        , bindNode 17 (TSum 2) 1 [16, 15]     (InstCon 2 0 FreshCell)
        , (mkTermNode 18 1 [17] InstReturn).node
        -- Rgn 2: \j => let o = view[j]; inV = o.0 in inV.0 * inV.1 + o.1
        , bindNode 20 outerTy 2 [4, 19]      InstArrayIndex
        , bindNode 21 innerTy 2 [20]         (InstField 2 0 0)
        , bindNode 22 i64Ty   2 [21]         (InstField 1 0 0)
        , bindNode 23 i64Ty   2 [21]         (InstField 1 0 1)
        , bindNode 24 i64Ty   2 [20]         (InstField 2 0 1)
        , bindNode 25 i64Ty   2 [22, 23]     (InstAlu AluMul)
        , bindNode 26 i64Ty   2 [25, 24]     (InstAlu AluAdd)
        , (mkTermNode 27 2 [26] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow] [] [1, 4, 5]               6
        , MkRegionNode 1 (Just 0) RgnArrayBody  [MkBlockArg 7 i64Ty Borrow] [] [16, 17]             18
        , MkRegionNode 2 (Just 0) RgnReduceBody [MkBlockArg 19 i64Ty Borrow] [] [20, 21, 22, 23, 24] 27
        ]
  in MkUIRModule "eval_nested_view" [(1, [[i64Ty, i64Ty]]), (2, [[TSum 1, i64Ty]])] [] [fg]

mkLinearBuildDropMod : UIRModule
mkLinearBuildDropMod =
  let pairTy = TSum 1
      larrTy = TLArray 1 pairTy
      -- fn linear_soa_drop(n: i64) -> i64
      --   buf = ArrayBuild[n](\i => MkPair (i + 1) (i * 2))
      --   OpRange[n](\i => let p = OpLoad buf i in OpStore buf i (MkPair (p.0 + 10) (p.1 * 3)))
      --   let p0 = OpLoad buf 0; pn = OpLoad buf (n - 1)
      --   OpStore buf 0 (MkPair pn.0 pn.1); OpStore buf (n - 1) (MkPair p0.0 p0.1)
      --   acc = OpReduce(AcAdd, n, 0, \j => let q = OpLoad buf j in q.0 + q.1)
      --   OpDrop(DropFull, buf)
      --   return acc
      fg = MkFnGraph "linear_soa_drop" i64Ty 0
        [ bindNode 1 larrTy 0 [0]          (InstArrayBuild 1 1)
        , bindNode 3 TUnit  0 [0]          (InstRange AxisLoop 2)
        , bindNode 4 i64Ty  0 []           (InstConst (CBits W64 Signed 0))
        , bindNode 5 i64Ty  0 []           (InstConst (CBits W64 Signed 1))
        , bindNode 6 i64Ty  0 [0, 5]       (InstAlu AluSub)
        -- Swap endpoints via Load + Load + Store + Store
        , bindNode 38 pairTy 0 [1, 4]       InstLoad
        , bindNode 39 i64Ty  0 [38]         (InstField 1 0 0)
        , bindNode 40 i64Ty  0 [38]         (InstField 1 0 1)
        , bindNode 41 pairTy 0 [1, 6]       InstLoad
        , bindNode 42 i64Ty  0 [41]         (InstField 1 0 0)
        , bindNode 43 i64Ty  0 [41]         (InstField 1 0 1)
        , bindNode 44 (TSum 1) 0 [42, 43]     (InstCon 1 0 FreshCell)
        , bindNode 45 TUnit  0 [1, 4, 44]   InstStore
        , bindNode 46 (TSum 1) 0 [39, 40]     (InstCon 1 0 FreshCell)
        , bindNode 7 TUnit  0 [1, 6, 46]   InstStore
        , mkReduction 8 fpContractStrict AcAdd i64Ty 0 0 4 3
        , (mkTermNode 10 0 [8] InstReturn).node
        -- Rgn 1: init loop
        , bindNode 12 i64Ty  1 []           (InstConst (CBits W64 Signed 1))
        , bindNode 13 i64Ty  1 []           (InstConst (CBits W64 Signed 2))
        , bindNode 14 i64Ty  1 [11, 12]     (InstAlu AluAdd)
        , bindNode 15 i64Ty  1 [11, 13]     (InstAlu AluMul)
        , bindNode 16 (TSum 1) 1 [14, 15]     (InstCon 1 0 FreshCell)
        , (mkTermNode 19 1 [16] InstReturn).node
        -- Rgn 2: in-place load-modify-store loop (also tests causal load-before-store!)
        , bindNode 21 pairTy 2 [1, 20]      InstLoad
        , bindNode 22 i64Ty  2 [21]         (InstField 1 0 0)
        , bindNode 23 i64Ty  2 [21]         (InstField 1 0 1)
        , bindNode 24 i64Ty  2 []           (InstConst (CBits W64 Signed 10))
        , bindNode 25 i64Ty  2 []           (InstConst (CBits W64 Signed 3))
        , bindNode 26 i64Ty  2 [22, 24]     (InstAlu AluAdd)
        , bindNode 27 i64Ty  2 [23, 25]     (InstAlu AluMul)
        , bindNode 28 (TSum 1) 2 [26, 27]     (InstCon 1 0 FreshCell)
        , bindNode 29 TUnit  2 [1, 20, 28]  InstStore
        , bindNode 30 TUnit  2 []           (InstConst CUnit)
        , (mkTermNode 31 2 [30] InstReturn).node
        -- Rgn 3: reduce sum
        , bindNode 33 pairTy 3 [1, 32]      InstLoad
        , bindNode 34 i64Ty  3 [33]         (InstField 1 0 0)
        , bindNode 35 i64Ty  3 [33]         (InstField 1 0 1)
        , bindNode 36 i64Ty  3 [34, 35]     (InstAlu AluAdd)
        , (mkTermNode 37 3 [36] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow] [] [1, 3, 38, 39, 40, 41, 42, 43, 44, 45, 46, 7, 8] 10
        , MkRegionNode 1 (Just 0) RgnArrayBody  [MkBlockArg 11 i64Ty Borrow] [] [16]            19
        , MkRegionNode 2 (Just 0) RgnRangeBody  [MkBlockArg 20 i64Ty Borrow] [] [21, 22, 23, 28, 29] 31
        , MkRegionNode 3 (Just 0) RgnReduceBody [MkBlockArg 32 i64Ty Borrow] [] [33, 34, 35]        37
        ]
  in MkUIRModule "linear_soa_drop" [(1, [[i64Ty, i64Ty]])] [] [fg]

-- G1: Escapes directly to opaque `OpExtCall`
mkEscapeExtCallMod : UIRModule
mkEscapeExtCallMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      fg = MkFnGraph "escape_ext" i64Ty 0
        [ bindNode 1 arrTy  0 [0]    (InstArrayBuild 1 1)
        , bindNode 2 i64Ty  0 [1]    (InstExtCall (RustCall "opaque_arr_sink"))
        , (mkTermNode 3 0 [2] InstReturn).node
        , bindNode 5 (TSum 1) 1 [4, 4] (InstCon 1 0 FreshCell)
        , (mkTermNode 6 1 [5] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow] [] [1, 2] 3
        , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 4 i64Ty Borrow] [] [5]    6
        ]
  in MkUIRModule "escape_ext" [(1, [[i64Ty, i64Ty]])] [] [fg]

-- G2: Escapes to an unknown `OpCall`
mkEscapeCallMod : UIRModule
mkEscapeCallMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      sinkFn = MkFnGraph "sink_arr" i64Ty 0
        [ bindNode 1 i64Ty 0 []  (InstConst (CBits W64 Signed 7))
        , (mkTermNode 2 0 [1] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 arrTy Borrow] [] [] 2 ]
      caller = MkFnGraph "escape_call" i64Ty 0
        [ bindNode 1 arrTy  0 [0]    (InstArrayBuild 1 1)
        , bindNode 2 i64Ty  0 [1]    (InstCall "sink_arr")
        , (mkTermNode 3 0 [2] InstReturn).node
        , bindNode 5 (TSum 1) 1 [4, 4] (InstCon 1 0 FreshCell)
        , (mkTermNode 6 1 [5] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow] [] [1, 2] 3
        , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 4 i64Ty Borrow] [] [5]    6
        ]
  in MkUIRModule "escape_call" [(1, [[i64Ty, i64Ty]])] [] [sinkFn, caller]

-- G3: Escapes via `OpReturn`
mkEscapeReturnMod : UIRModule
mkEscapeReturnMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      fg = MkFnGraph "escape_ret" arrTy 0
        [ bindNode 1 arrTy  0 [0]    (InstArrayBuild 1 1)
        , (mkTermNode 2 0 [1] InstReturn).node
        , bindNode 4 (TSum 1) 1 [3, 3] (InstCon 1 0 FreshCell)
        , (mkTermNode 5 1 [4] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow] [] [1] 2
        , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 3 i64Ty Borrow] [] [4] 5
        ]
  in MkUIRModule "escape_ret" [(1, [[i64Ty, i64Ty]])] [] [fg]

-- The view belongs to its producer and cannot escape by call.
mkEscapeViewMod : UIRModule
mkEscapeViewMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      sink = MkFnGraph "sink" i64Ty 0
        [ bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 7))
        , (mkTermNode 2 0 [1] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 arrTy Borrow] [] [] 2 ]
      fg = MkFnGraph "escape_view" i64Ty 0
        [ bindNode 1 arrTy  0 [0]          (InstArrayBuild 1 1)
        , bindNode 2 i64Ty  0 []           (InstConst (CBits W64 Signed 0))
        , bindNode 3 i64Ty  0 []           (InstConst (CBits W64 Signed 1))
        , bindNode 4 arrTy  0 [1, 2, 0, 3] (InstArrayView 1)
        , bindNode 5 i64Ty  0 [4]          (InstCall "sink")
        , (mkTermNode 6 0 [5] InstReturn).node
        , bindNode 8 (TSum 1) 1 [7, 7]       (InstCon 1 0 FreshCell)
        , (mkTermNode 9 1 [8] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow] [] [1, 4, 5] 6
        , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 7 i64Ty Borrow] [] [8]    9
        ]
  in MkUIRModule "escape_view" [(1, [[i64Ty, i64Ty]])] [] [fg, sink]

-- G5: Whole element `arr[0]` escapes via `OpReturn` (no `OpField` projection)
mkEscapeElemMod : UIRModule
mkEscapeElemMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      fg = MkFnGraph "escape_elem" pairTy 0
        [ bindNode 1 arrTy  0 [0]    (InstArrayBuild 1 1)
        , bindNode 2 i64Ty  0 []     (InstConst (CBits W64 Signed 0))
        , bindNode 3 pairTy 0 [1, 2] InstArrayIndex
        , (mkTermNode 4 0 [3] InstReturn).node
        , bindNode 6 (TSum 1) 1 [5, 5] (InstCon 1 0 FreshCell)
        , (mkTermNode 7 1 [6] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow] [] [1, 3] 4
        , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 5 i64Ty Borrow] [] [6]    7
        ]
  in MkUIRModule "escape_elem" [(1, [[i64Ty, i64Ty]])] [] [fg]

-- G6: Impure `OpArrayBuild` body (IO `OpExtCall` inside builder -> must preserve eager order!)
mkImpureBodyMod : UIRModule
mkImpureBodyMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      fg = MkFnGraph "impure_build" i64Ty 0
        [ bindNode 1 arrTy  0 [0]    (InstArrayBuild 1 1)
        , bindNode 2 i64Ty  0 []     (InstConst (CBits W64 Signed 0))
        , bindNode 3 pairTy 0 [1, 2] InstArrayIndex
        , bindNode 4 i64Ty  0 [3]    (InstField 1 0 0)
        , (mkTermNode 5 0 [4] InstReturn).node
        -- Rgn 1 has an IO side effect (`SymIoPutS`)!
        , bindNode 7 TUnit  1 [6]    (InstExtCall (BuiltinCall SymIoPutS))
        , bindNode 8 (TSum 1) 1 [6, 6] (InstCon 1 0 FreshCell)
        , (mkTermNode 9 1 [8] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [MkBlockArg 0 i64Ty Borrow] [] [1, 3, 4] 5
        , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 6 i64Ty Borrow] [] [7, 8]    9
        ]
  in MkUIRModule "impure_build" [(1, [[i64Ty, i64Ty]])] [] [fg]

mkMixedLocalAndEscapeMod : UIRModule
mkMixedLocalAndEscapeMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      -- fn mixed(n: i64) -> i64
      --   localArr = ArrayBuild[n](\i => MkPair (i + 1) (i + 2))
      --   escArr   = ArrayBuild[n](\i => MkPair i i)
      --   _        = OpCall "sink" [escArr]
      --   sum      = reduce(+, n, 0, \j => let p = localArr[j] in p.0 + p.1)
      --   return sum
      fg = MkFnGraph "mixed" i64Ty 0
        [ bindNode 1 arrTy  0 [0]      (InstArrayBuild 1 1)
        , bindNode 2 arrTy  0 [0]      (InstArrayBuild 1 2)
        , bindNode 3 TUnit  0 [2]      (InstCall "sink")
        , bindNode 4 i64Ty  0 []       (InstConst (CBits W64 Signed 0))
        , mkReduction 5 fpContractStrict AcAdd i64Ty 0 0 4 3
        , (mkTermNode 6 0 [5] InstReturn).node
        -- Rgn 1: localArr
        , bindNode 8 i64Ty  1 []       (InstConst (CBits W64 Signed 1))
        , bindNode 9 i64Ty  1 []       (InstConst (CBits W64 Signed 2))
        , bindNode 10 i64Ty  1 [7, 8]   (InstAlu AluAdd)
        , bindNode 11 i64Ty  1 [7, 9]   (InstAlu AluAdd)
        , bindNode 12 (TSum 1) 1 [10, 11] (InstCon 1 0 FreshCell)
        , (mkTermNode 13 1 [12] InstReturn).node
        -- Rgn 2: escArr
        , bindNode 15 (TSum 1) 2 [14, 14] (InstCon 1 0 FreshCell)
        , (mkTermNode 16 2 [15] InstReturn).node
        -- Rgn 3: reduce over localArr
        , bindNode 18 pairTy 3 [1, 17]  InstArrayIndex
        , bindNode 19 i64Ty  3 [18]     (InstField 1 0 0)
        , bindNode 20 i64Ty  3 [18]     (InstField 1 0 1)
        , bindNode 21 i64Ty  3 [19, 20] (InstAlu AluAdd)
        , (mkTermNode 22 3 [21] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow] [] [1, 2, 3, 5] 6
        , MkRegionNode 1 (Just 0) RgnArrayBody  [MkBlockArg 7 i64Ty Borrow] [] [12]         13
        , MkRegionNode 2 (Just 0) RgnArrayBody  [MkBlockArg 14 i64Ty Borrow] [] [15]         16
        , MkRegionNode 3 (Just 0) RgnReduceBody [MkBlockArg 17 i64Ty Borrow] [] [18, 19, 20] 22
        ]
      sink = MkFnGraph "sink" TUnit 0
        [ bindNode 1 TUnit 0 [] (InstConst CUnit)
        , (mkTermNode 2 0 [1] InstReturn).node ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 arrTy Borrow] [] [] 2 ]
  in MkUIRModule "mixed" [(1, [[i64Ty, i64Ty]])] [] [fg, sink]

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
      fg = MkFnGraph "chained_nested" i64Ty 0
        [ bindNode 1 arr1Ty  0 [0]      (InstArrayBuild 1 1)
        , bindNode 2 arr2Ty  0 [0]      (InstArrayBuild 1 2)
        , bindNode 3 i64Ty   0 []       (InstConst (CBits W64 Signed 0))
        , mkReduction 4 fpContractStrict AcAdd i64Ty 0 0 3 3
        , (mkTermNode 5 0 [4] InstReturn).node
        -- Rgn 1: arr1[i] = MkInner (i + 1) (i * 2)
        , bindNode 7 i64Ty   1 []       (InstConst (CBits W64 Signed 1))
        , bindNode 8 i64Ty   1 []       (InstConst (CBits W64 Signed 2))
        , bindNode 9 i64Ty   1 [6, 7]   (InstAlu AluAdd)
        , bindNode 10 i64Ty   1 [6, 8]   (InstAlu AluMul)
        , bindNode 11 (TSum 1) 1 [9, 10]  (InstCon 1 0 FreshCell)
        , (mkTermNode 12 1 [11] InstReturn).node
        -- Rgn 2: arr2[i] = MkOuter (arr1[i]) (i + 10)  (whole arr1[i] passed without projection!)
        , bindNode 14 innerTy 2 [1, 13]  InstArrayIndex
        , bindNode 15 i64Ty   2 []       (InstConst (CBits W64 Signed 10))
        , bindNode 16 i64Ty   2 [13, 15] (InstAlu AluAdd)
        , bindNode 17 (TSum 2) 2 [14, 16] (InstCon 2 0 FreshCell)
        , (mkTermNode 18 2 [17] InstReturn).node
        -- Rgn 3: reduce \j => inV.0 + inV.1 + o.1
        , bindNode 20 outerTy 3 [2, 19]  InstArrayIndex
        , bindNode 21 innerTy 3 [20]     (InstField 2 0 0)
        , bindNode 22 i64Ty   3 [21]     (InstField 1 0 0)
        , bindNode 23 i64Ty   3 [21]     (InstField 1 0 1)
        , bindNode 24 i64Ty   3 [20]     (InstField 2 0 1)
        , bindNode 25 i64Ty   3 [22, 23] (InstAlu AluAdd)
        , bindNode 26 i64Ty   3 [25, 24] (InstAlu AluAdd)
        , (mkTermNode 27 3 [26] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow] [] [1, 2, 4]            5
        , MkRegionNode 1 (Just 0) RgnArrayBody  [MkBlockArg 6 i64Ty Borrow] [] [11]                 12
        , MkRegionNode 2 (Just 0) RgnArrayBody  [MkBlockArg 13 i64Ty Borrow] [] [14, 17]             18
        , MkRegionNode 3 (Just 0) RgnReduceBody [MkBlockArg 19 i64Ty Borrow] [] [20, 21, 22, 23, 24] 27
        ]
  in MkUIRModule "chained_nested" [(1, [[i64Ty, i64Ty]]), (2, [[TSum 1, i64Ty]])] [] [fg]

mkWhereConMod : UIRModule
mkWhereConMod =
  let pairTy = TSum 1
      arrTy  = TArray 1 pairTy
      -- fn where_con(n: i64) -> i64
      --   arr = ArrayBuild[n](\i => Where (i < 3) (MkPair (i + 1) (i * 2)) (MkPair (i * 10) (i + 5)))
      --   reduce(+, n, 0, \j => let p = arr[j] in p.0 + p.1)
      fg = MkFnGraph "where_con" i64Ty 0
        [ bindNode 1 arrTy  0 [0]         (InstArrayBuild 1 1)
        , bindNode 2 i64Ty  0 []          (InstConst (CBits W64 Signed 0))
        , mkReduction 3 fpContractStrict AcAdd i64Ty 0 0 2 2
        , (mkTermNode 4 0 [3] InstReturn).node
        -- Rgn 1: OpWhere selecting between two OpCons!
        , bindNode 6 i64Ty  1 []          (InstConst (CBits W64 Signed 3))
        , bindNode 7 TBool  1 [5, 6]      (InstAlu AluSLt)
        , bindNode 8 i64Ty  1 []          (InstConst (CBits W64 Signed 1))
        , bindNode 9 i64Ty  1 []          (InstConst (CBits W64 Signed 2))
        , bindNode 10 i64Ty  1 []          (InstConst (CBits W64 Signed 10))
        , bindNode 11 i64Ty  1 []          (InstConst (CBits W64 Signed 5))
        , bindNode 12 i64Ty  1 [5, 8]      (InstAlu AluAdd)
        , bindNode 13 i64Ty  1 [5, 9]      (InstAlu AluMul)
        , bindNode 14 i64Ty  1 [5, 10]     (InstAlu AluMul)
        , bindNode 15 i64Ty  1 [5, 11]     (InstAlu AluAdd)
        , bindNode 16 (TSum 1) 1 [12, 13]    (InstCon 1 0 FreshCell)
        , bindNode 17 (TSum 1) 1 [14, 15]    (InstCon 1 0 FreshCell)
        , bindNode 18 pairTy 1 [7, 16, 17] InstWhere
        , (mkTermNode 19 1 [18] InstReturn).node
        -- Rgn 2: reduce
        , bindNode 21 pairTy 2 [1, 20]     InstArrayIndex
        , bindNode 22 i64Ty  2 [21]        (InstField 1 0 0)
        , bindNode 23 i64Ty  2 [21]        (InstField 1 0 1)
        , bindNode 24 i64Ty  2 [22, 23]    (InstAlu AluAdd)
        , (mkTermNode 25 2 [24] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow] [] [1, 3]       4
        , MkRegionNode 1 (Just 0) RgnArrayBody  [MkBlockArg 5 i64Ty Borrow] [] [16, 17, 18] 19
        , MkRegionNode 2 (Just 0) RgnReduceBody [MkBlockArg 20 i64Ty Borrow] [] [21, 22, 23] 25
        ]
  in MkUIRModule "where_con" [(1, [[i64Ty, i64Ty]])] [] [fg]

readSite, writeSite : Loc
readSite = MkLoc "update" 2 4
writeSite = MkLoc "update" 3 4

mkLoadBeforeOverwriteMod : UIRModule
mkLoadBeforeOverwriteMod =
  let pairTy = TSum 1
      larrTy = TLArray 1 pairTy
      -- The first pair is projected only after the overwrite. Return
      -- its sum if both fields of the second read observe the write.
      fg = MkFnGraph "load_before_overwrite" i64Ty 0
        [ bindNode 0 i64Ty  0 []          (InstConst (CBits W64 Signed 1))
        , bindNode 1 i64Ty  0 []          (InstConst (CBits W64 Signed 0))
        , bindNode 2 larrTy 0 [0]         (InstArrayBuild 1 1)
        , bindNode 3 i64Ty  0 []          (InstConst (CBits W64 Signed 17))
        , bindNode 4 i64Ty  0 []          (InstConst (CBits W64 Signed 25))
        , bindNode 5 (TSum 1) 1 [3, 4]      (InstCon 1 0 FreshCell)
        , (mkTermNode 6 1 [5] InstReturn).node
        , bindNode 20 i64Ty 0 [18, 0]     (InstGuard GuardInBounds CrashIndexOutOfBounds readSite)
        , bindNode 7 pairTy 0 [2, 20]     InstLoad
        , bindNode 21 i64Ty 0 [19, 0]     (InstGuard GuardInBounds CrashIndexOutOfBounds writeSite)
        , bindNode 8 i64Ty  0 []          (InstConst (CBits W64 Signed 999))
        , bindNode 9 i64Ty  0 []          (InstConst (CBits W64 Signed 888))
        , bindNode 10 (TSum 1) 0 [8, 9]      (InstCon 1 0 FreshCell)
        , bindNode 11 TUnit  0 [2, 21, 10] InstStore
        , bindNode 12 i64Ty  0 [7]         (InstField 1 0 0)
        , bindNode 13 i64Ty  0 [7]         (InstField 1 0 1)
        , bindNode 14 i64Ty  0 [12, 13]    (InstAlu AluAdd)
        , bindNode 22 pairTy 0 [2, 20]    InstLoad
        , bindNode 23 i64Ty 0 [22]        (InstField 1 0 0)
        , bindNode 24 i64Ty 0 [22]        (InstField 1 0 1)
        , bindNode 25 TBool 0 [23, 8]     (InstAlu AluEq)
        , bindNode 26 TBool 0 [24, 9]     (InstAlu AluEq)
        , bindNode 27 i64Ty 0 [25, 14, 1] InstWhere
        , bindNode 28 i64Ty 0 [26, 27, 1] InstWhere
        , (mkTermNode 16 0 [28] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 18 i64Ty Borrow, MkBlockArg 19 i64Ty Borrow]
            [] [2, 20, 7, 21, 10, 11, 12, 13, 22, 23, 24] 16
        , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 17 i64Ty Borrow] [] [5] 6 ]
  in MkUIRModule "load_before_overwrite" [(1, [[i64Ty, i64Ty]])] [] [fg]

mkRank2GridMod : UIRModule
mkRank2GridMod =
  let vec3Ty = TSum 1
      arr2Ty = TArray 2 vec3Ty
      -- fn grid2d_vec3(m: i64, n: i64) -> f64
      --   grid = ArrayBuild[m, n](\i, j => let fi = sitofp i; fj = sitofp j in MkVec3 fi fj (fi + fj))
      --   reduce(+, m, 0.0, \i => reduce(+, n, 0.0, \j => let p = grid[i, j] in p.x + p.y + p.z))
      fg = MkFnGraph "grid2d_vec3" TF64 0
        [ bindNode 2 arr2Ty 0 [0, 1]      (InstArrayBuild 2 1)
        , bindNode 3 TF64   0 []          (InstConst (CF64 f64Zero))
        , mkReduction 4 fpContractStrict AcAdd TF64 0 0 3 2
        , (mkTermNode 5 0 [4] InstReturn).node
        -- Rgn 1: 2D array body (2 params)
        , bindNode 8 TF64   1 [6]         (InstCast CastSIToFP)
        , bindNode 9 TF64   1 [7]         (InstCast CastSIToFP)
        , bindNode 10 TF64   1 [8, 9]      (InstAlu AluFAdd)
        , bindNode 11 (TSum 1) 1 [8, 9, 10]  (InstCon 1 0 FreshCell)
        , (mkTermNode 12 1 [11] InstReturn).node
        -- Rgn 2: outer reduce i
        , mkReduction 14 fpContractStrict AcAdd TF64 2 1 3 3
        , (mkTermNode 15 2 [14] InstReturn).node
        -- Rgn 3: inner reduce j reading grid[i, j]
        , bindNode 17 vec3Ty 3 [2, 13, 16] InstArrayIndex
        , bindNode 18 TF64   3 [17]        (InstField 1 0 0)
        , bindNode 19 TF64   3 [17]        (InstField 1 0 1)
        , bindNode 20 TF64   3 [17]        (InstField 1 0 2)
        , bindNode 21 TF64   3 [18, 19]    (InstAlu AluFAdd)
        , bindNode 22 TF64   3 [21, 20]    (InstAlu AluFAdd)
        , (mkTermNode 23 3 [22] InstReturn).node
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody     [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 i64Ty Borrow] [] [2, 4]          5
        , MkRegionNode 1 (Just 0) RgnArrayBody  [MkBlockArg 6 i64Ty Borrow, MkBlockArg 7 i64Ty Borrow] [] [11]            12
        , MkRegionNode 2 (Just 0) RgnReduceBody [MkBlockArg 13 i64Ty Borrow] [] [14]            15
        , MkRegionNode 3 (Just 2) RgnReduceBody [MkBlockArg 16 i64Ty Borrow] [] [17, 18, 19, 20] 23
        ]
  in MkUIRModule "grid2d_vec3" [(1, [[TF64, TF64, TF64]])] [] [fg]

-- Complete Verification Runner

checkSizes : UIRModule -> String -> (Integer -> Integer) -> List Integer -> Either String ()
checkSizes m name term = traverse_ check
  where
    check : Integer -> Either String ()
    check n = do
      (v, h) <- evalFn m name [mkVBits W64 Signed n]
      _ <- assertEq (name ++ " size " ++ show n)
             (mkVBits W64 Signed (sum (map term (take (cast n) [0..n]))), 0) (v, length h.cells)
      Right ()

-- A body-local index consumes an anchored read. Column splitting would
-- clone that read, so the ordinary schedule has to lower the intact body.
scheduleReads : UIRModule -> Either String String
scheduleReads m = do
  let (out, st) = runSoAUnboxWithStats m
  _ <- assertEq (m.entryName ++ " keeps scheduled reads intact") (True, 0) (out == m, st.arraysUnboxed)
  program <- assertOk (m.entryName ++ " array scheduling") (Pipeline.prepareArrays targetAppleM6 noImports m)
  _ <- findFn m.entryName (Pipeline.arrayModule program)
  Right ("PASS: scheduled " ++ m.entryName)

liveHeapCount : LayoutTable -> Heap -> Nat
liveHeapCount lays h =
  let liveCells = length (filter isHeapCell h.cells)
      liveArrs  = length (filter isLiveArr h.arrays)
      liveMemos = length (filter isLiveMemo h.memos)
  in liveCells + liveArrs + liveMemos
  where
    isHeapCell : (a, CellState) -> Bool
    isHeapCell (_, CellLive _ sid _ _) = maybe True (.needsRC) (findSum sid lays)
    isHeapCell (_, CellToken sid _ _)  = maybe True (.needsRC) (findSum sid lays)
    isHeapCell _ = False

    isLiveArr : (a, ArrState) -> Bool
    isLiveArr (_, ArrLive _ _) = True
    isLiveArr _ = False

    isLiveMemo : (a, MemoState) -> Bool
    isLiveMemo (_, MemoLive _ _) = True
    isLiveMemo _ = False

checkLinear : UIRModule -> List Val -> Integer -> Either String (UIRModule, UIRModule, String)
checkLinear m args expected = do
  _ <- assertOk "initialized linear storage" (verifyMod PhPostDefunc m)
  let (out, _) = runSoAUnboxWithStats m
  _ <- assertOk "linear array after column planning" (verifyMod PhPostArrays out)
  let lays  = computeLayouts out targetAppleM6
      owned = runMemoryPass (observeCalls out) lays
  _ <- verifyModPerceus owned
  (v, h) <- evalFn owned m.entryName args
  msg <- assertEq (m.entryName ++ " observes the old fields and releases all storage")
           (mkVBits W64 Signed expected,0) (v,liveHeapCount lays h)
  Right (out,owned,msg)

public export
runSoAUnboxSuite : Either String (List String)
runSoAUnboxSuite = do
  clsMsgs <- testClassifierAndSearch

  let dotPre = mkDotProductF64Mod
  _ <- assertOk "dot_pairs pre-pass verify" (verifyMod PhPostDefunc dotPre)
  dotPreFn <- findFn "dot_pairs" dotPre
  rDotPre <- assertEq "dot_pairs pre-pass: 1 OpCon in ArrayBody, 2 OpField, GPU=False"
               (1, 2, False)
               (countConInArrayBodies dotPreFn, countOp OpField dotPreFn, fnIsGpuSimdReady dotPreFn)
  rDotPost <- scheduleReads dotPre
  rSax <- scheduleReads mkSaxpyF64Mod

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

  rN32 <- scheduleReads mkNestedF32Mod

  let evPre = mkEvalNestedViewI64Mod
  _ <- assertOk "eval_nested_view pre-pass verify" (verifyMod PhPostDefunc evPre)
  let (evPost, evSt) = runSoAUnboxWithStats evPre
  _ <- assertOk "eval_nested_view post-pass verify" (verifyMod PhPostDefunc evPost)
  evPostFn <- findFn "eval_nested_view" evPost
  _ <- checkSizes evPost "eval_nested_view" (\i => (i + 1) * i * 3 + i * 5 + 2) [0, 1, 4, 8]
  rEv <- assertEq "eval_nested_view: 3 scalar cols, 3 scalar views, 0 OpCon, 0 OpField, bit-exact Eval + 0 heap cells"
           (MkSoAStats 1 3 3 0 0, [0, 0, 3, 3])
           (evSt,
            [countOp OpCon evPostFn,
             countOp OpField evPostFn,
             countOpWithTy OpArrayBuild (TArray 1 i64Ty) evPostFn,
             countOpWithTy OpArrayView (TArray 1 i64Ty) evPostFn])

  -- Managed products must be initialized by construction.
  _ <- assertEq "zero-filled storage cannot manufacture product owners"
              Nothing (allocationInputs AllocHeapObject (TLArray 1 (TSum 1)))
  (linPost, _, rLin) <- checkLinear mkLinearBuildDropMod [mkVBits W64 Signed 6] 171
  _ <- assertEq "unbounded count retains the managed allocation limit" True (linPost == mkLinearBuildDropMod)

  let negCases : List (String, UIRModule) =
        [ ("escape_call",  mkEscapeCallMod)
        , ("escape_ret",   mkEscapeReturnMod)
        , ("escape_elem",  mkEscapeElemMod)
        , ("impure_build", mkImpureBodyMod)
        ]
  declines <- checkNegatives negCases
  ext <- refused "undeclared array import" OpExtCall mkEscapeExtCallMod
  view <- refused "array view escaping through a call" OpCall mkEscapeViewMod
  let negMsgs = ext :: view :: declines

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

  -- A whole nested product comes from an anchored read of the inner array.
  rCh <- scheduleReads mkChainedPassThroughMod
  traverse_ checkChain [0,1,5,10]

  let whPre = mkWhereConMod
  _ <- assertOk "where_con pre-pass verify" (verifyMod PhPostDefunc whPre)
  let (whPost, whSt) = runSoAUnboxWithStats whPre
  _ <- assertOk "where_con post-pass verify" (verifyMod PhPostDefunc whPost)
  whPostFn <- findFn "where_con" whPost
  _ <- checkSizes whPost "where_con" (\i => if i < 3 then 3 * i + 1 else 11 * i + 5) [0, 2, 6, 10]
  rWh <- assertEq "where_con: OpWhere over 2 OpCons splits into 2 scalar OpWheres, 0 OpCon, Eval exact"
           (MkSoAStats 1 2 2 0 0, [0, 0, 2, 2])
           (whSt,
            [countOp OpCon whPostFn,
             countOp OpField whPostFn,
             countOpWithTy OpArrayBuild (TArray 1 i64Ty) whPostFn,
             countOp OpWhere whPostFn])

  -- Loading before the overwrite must preserve both fields of the old pair.
  let at = mkVBits W64 Signed
  (lboPost, owned, rLbo) <- checkLinear mkLoadBeforeOverwriteMod [at 0, at 0] 42
  update <- findFn owned.entryName owned
  OutCrashed CrashIndexOutOfBounds first _ <- pure (runFn 4000 owned.fns update [at 1, at 1] emptyHeap)
    | _ => Left "both invalid indices must report the read first"
  OutCrashed CrashIndexOutOfBounds second _ <- pure (runFn 4000 owned.fns update [at 0, at 1] emptyHeap)
    | _ => Left "a valid read must reach the invalid write"
  _ <- assertEq "first failing access retains its site" (readSite,writeSite) (first,second)
  initialized <- findFn lboPost.entryName lboPost
  _ <- assertEq "bounded update initializes both columns and eliminates product storage"
         (2, 0) (countOpWithTy OpArrayBuild (TLArray 1 i64Ty) initialized, countOp OpCon initialized)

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

  let allPostMods = [nbPost, evPost, linPost, mixPost, whPost, lboPost, g2Post]
  let idemOk = all (\m => let (m2, st2) = runSoAUnboxWithStats m in m2 == m && st2.arraysUnboxed == 0) allPostMods
  rIdem <- assertEq "universal pass idempotence across transformed modules" True idemOk

  Right (clsMsgs ++ [rDotPre, rDotPost, rSax, rNb, rN32, rEv, rLin] ++ negMsgs ++ [rMix, rCh, rWh, rLbo, rG2, rIdem])
  where
    checkChain : Integer -> Either String ()
    checkChain n = do
      (v, _) <- evalFn mkChainedPassThroughMod "chained_nested" [mkVBits W64 Signed n]
      _ <- assertEq "whole nested product" (mkVBits W64 Signed (2 * n * n + 9 * n)) v
      Right ()

    refused : String -> Op -> UIRModule -> Either String String
    refused name op m = case verifyMod PhPostDefunc m of
      Left (ErrInFunction fn (ErrTypeMismatch u _)) => do
        f <- findFn fn m
        Just n <- pure (lookupNode u f.nodes) | Nothing => Left ("unknown operand in " ++ name)
        assertEq ("rejected " ++ name) (m.entryName,op) (fn,n.op)
      Left e => Left ("unrelated refusal for " ++ name ++ ": " ++ show e)
      Right _ => Left ("admitted " ++ name)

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
