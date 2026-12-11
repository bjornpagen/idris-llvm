-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract, algebraic, barrier-eviction, target-cost, determinism, idempotence,
||| and randomized differential search oracle tests for `UOp.Pass.Aegraph`.
module UOp.Pass.AegraphTest

import Data.Bits
import Data.List
import Data.Maybe
import System
import UOp.Arena
import UOp.Bits
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Aegraph
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

-- 1. Compact graph builders, counters, verifiers, and differential eval oracle
i64Ty : Ty; i64Ty = TInt W64 Signed
u64Ty : Ty; u64Ty = TInt W64 Unsigned
u8Ty  : Ty; u8Ty  = TInt W8 Unsigned
f64Ty : Ty; f64Ty = TF64
emptyTEnv : TypeEnv; emptyTEnv = MkTypeEnv [] []
noFmaTarget : HwTarget; noFmaTarget = { hasFma := False } targetZen3

nPar : UOpId -> Nat -> Ty -> UOpNode; nPar i s t = MkUOpNode i OpParam 0 t 0 [] (ArgParamSlot s Borrow)
nI64 : UOpId -> Integer -> UOpNode; nI64 i v = MkUOpNode i OpConst 0 i64Ty 0 [] (ArgConst (CBits W64 Signed (maskBits W64 v)))
nU64 : UOpId -> Integer -> UOpNode; nU64 i v = MkUOpNode i OpConst 0 u64Ty 0 [] (ArgConst (CBits W64 Unsigned (maskBits W64 v)))
nU8  : UOpId -> Integer -> UOpNode; nU8  i v = MkUOpNode i OpConst 0 u8Ty  0 [] (ArgConst (CBits W8 Unsigned (maskBits W8 v)))
nAlu : UOpId -> Ty -> AluOp -> List UOpId -> UOpNode; nAlu i t a ss = MkUOpNode i OpAlu 0 t 0 ss (ArgAlu a)
nWhr : UOpId -> Ty -> UOpId -> UOpId -> UOpId -> UOpNode; nWhr i ty c t f = MkUOpNode i OpWhere 0 ty 0 [c, t, f] ArgNone
nRet : UOpId -> Ty -> UOpId -> UOpNode; nRet i ty v = MkUOpNode i OpReturn 0 ty 0 [v] ArgNone

mkFn : String -> List (UOpId, Ty) -> Ty -> List UOpId -> UOpId -> List UOpNode -> FnGraph
mkFn nm ps rt stmts term ns =
  MkFnGraph nm (map (\(_, t) => (t, Borrow)) ps) rt 0 ns [MkRegionNode 0 Nothing RgnFnBody (map fst ps) stmts term]

countOp : Op -> FnGraph -> Nat; countOp o fg = length (filter (\n => n.op == o) fg.nodes)
countAlu : AluOp -> FnGraph -> Nat; countAlu a fg = length (filter (\n => n.op == OpAlu && n.arg == ArgAlu a) fg.nodes)
countCast : CastOp -> FnGraph -> Nat; countCast c fg = length (filter (\n => n.op == OpCast && n.arg == ArgCast c) fg.nodes)

assertTrue : String -> Bool -> Either String ()
assertTrue _ True = Right ()
assertTrue msg False = Left ("FAIL: " ++ msg)

assertEq : (Eq a, Show a) => String -> a -> a -> Either String ()
assertEq lbl ex ac = if ex == ac then Right () else Left ("FAIL: " ++ lbl ++ " expected=" ++ show ex ++ " actual=" ++ show ac)

verifyOne : String -> FnGraph -> Either String ()
verifyOne lbl fg = case verifyFn PhPostDefunc emptyTEnv [MkFnSig fg.fnName fg.params fg.retTy] fg of
  Right _ => Right ()
  Left e  => Left ("FAIL verifyFn(" ++ lbl ++ "): " ++ show e)

evalRet : String -> FnGraph -> List Val -> Either String Val
evalRet lbl fg args = case runFn 600 [fg] fg args emptyHeap of
  OutReturned v _ => Right v
  OutFault f _    => Left ("FAIL eval fault(" ++ lbl ++ "): " ++ show f)
  OutCrashed c _ _ => Left ("FAIL eval crash(" ++ lbl ++ "): " ++ show c)
  OutExited n _   => Left ("FAIL eval exit(" ++ lbl ++ "): " ++ show n)

checkAllVecs : String -> FnGraph -> FnGraph -> List (List Val) -> Either String ()
checkAllVecs _ _ _ [] = Right ()
checkAllVecs lbl f0 f1 (args :: rest) = do
  v0 <- evalRet (lbl ++ ":orig") f0 args
  v1 <- evalRet (lbl ++ ":opt")  f1 args
  assertEq (lbl ++ " eval " ++ show args) v0 v1
  checkAllVecs lbl f0 f1 rest

optAndCheck : String -> HwTarget -> FnGraph -> List (List Val) -> Either String (FnGraph, AegraphStats)
optAndCheck lbl tgt fg vecs = do
  verifyOne (lbl ++ ":in") fg
  let (fg1, st1) = aegraphFn tgt emptyTEnv fg
      (fg2, _)   = aegraphFn tgt emptyTEnv fg
      (fgId, _)  = aegraphFn tgt emptyTEnv fg1
  verifyOne (lbl ++ ":out") fg1
  assertTrue (lbl ++ ": deterministic") (fg1 == fg2)
  assertTrue (lbl ++ ": idempotent") (fg1 == fgId)
  checkAllVecs lbl fg fg1 vecs
  Right (fg1, st1)

vI64 : Integer -> Val; vI64 n = VBits W64 Signed (maskBits W64 n)
vU64 : Integer -> Val; vU64 n = VBits W64 Unsigned (maskBits W64 n)
vU8  : Integer -> Val; vU8  n = VBits W8 Unsigned (maskBits W8 n)
edgePairs : List (List Val)
edgePairs = [[vI64 0, vI64 0], [vI64 1, vI64 (-1)], [vI64 42, vI64 (-17)], [vI64 9223372036854775807, vI64 (-9223372036854775808)], [vI64 (-1), vI64 255]]

-- 2. Test 1: FMA fusion `(a*b)+c` & `c+(a*b)` <-> `AluFma` + target-aware extraction
testFma : Either String String
testFma = do
  let fLeft = mkFn "fma_left" [(0, f64Ty), (1, f64Ty), (2, f64Ty)] f64Ty [] 5
                [nPar 0 0 f64Ty, nPar 1 1 f64Ty, nPar 2 2 f64Ty, nAlu 3 f64Ty AluFMul [0, 1], nAlu 4 f64Ty AluFAdd [3, 2], nRet 5 f64Ty 4]
      fRight = mkFn "fma_right" [(0, f64Ty), (1, f64Ty), (2, f64Ty)] f64Ty [] 5
                 [nPar 0 0 f64Ty, nPar 1 1 f64Ty, nPar 2 2 f64Ty, nAlu 3 f64Ty AluFMul [0, 1], nAlu 4 f64Ty AluFAdd [2, 3], nRet 5 f64Ty 4]
      fExisting = mkFn "fma_unfuse" [(0, f64Ty), (1, f64Ty), (2, f64Ty)] f64Ty [] 4
                    [nPar 0 0 f64Ty, nPar 1 1 f64Ty, nPar 2 2 f64Ty, nAlu 3 f64Ty AluFma [0, 1, 2], nRet 4 f64Ty 3]
  (lM6, _) <- optAndCheck "fma_left_m6" targetAppleM6 fLeft []
  (rM6, _) <- optAndCheck "fma_right_m6" targetAppleM6 fRight []
  (lNo, _) <- optAndCheck "fma_left_nofma" noFmaTarget fLeft []
  (uNo, _) <- optAndCheck "fma_unfuse_nofma" noFmaTarget fExisting []
  assertEq "fma_left_m6 AluFma"  1 (countAlu AluFma lM6)
  assertEq "fma_left_m6 AluFMul" 0 (countAlu AluFMul lM6)
  assertEq "fma_left_m6 AluFAdd" 0 (countAlu AluFAdd lM6)
  assertEq "fma_right_m6 AluFma" 1 (countAlu AluFma rM6)
  assertEq "fma_left_nofma AluFma" 0 (countAlu AluFma lNo)
  assertEq "fma_unfuse AluFma"   0 (countAlu AluFma uNo)
  assertEq "fma_unfuse AluFMul"  1 (countAlu AluFMul uNo)
  assertEq "fma_unfuse AluFAdd"  1 (countAlu AluFAdd uNo)
  Right "PASS: testFma (left/right fusion on hasFma=True, unfusion on hasFma=False)"

-- 3. Test 2: Multi-step algebraic cancellation, identities, absorbing, assoc folding
testAlgebra : Either String String
testAlgebra = do
  -- ((x + 5) + (-5)) + (x - x) + (x ^ x) + (neg (neg y)) + (y * 0) + ((y & y) - y) + ((x | x) - x) -> x + y
  let fCancel = mkFn "alg_cancel" [(0, i64Ty), (1, i64Ty)] i64Ty [] 24
        [ nPar 0 0 i64Ty, nPar 1 1 i64Ty, nI64 2 5, nI64 3 (-5), nI64 4 0, nI64 5 1
        , nAlu 6 i64Ty AluAdd [0, 2], nAlu 7 i64Ty AluAdd [6, 3]       -- (x+5)+(-5) -> x
        , nAlu 8 i64Ty AluSub [0, 0], nAlu 9 i64Ty AluXor [0, 0]       -- 0, 0
        , nAlu 10 i64Ty AluNeg [1], nAlu 11 i64Ty AluNeg [10]          -- neg(neg y) -> y
        , nAlu 12 i64Ty AluMul [1, 4], nAlu 13 i64Ty AluAnd [1, 1]     -- 0, y
        , nAlu 14 i64Ty AluSub [13, 1], nAlu 15 i64Ty AluOr [0, 0]     -- 0, x
        , nAlu 16 i64Ty AluSub [15, 0], nAlu 17 i64Ty AluMul [7, 5]    -- 0, x*1 -> x
        , nAlu 18 i64Ty AluAdd [17, 8], nAlu 19 i64Ty AluAdd [18, 9]   -- x
        , nAlu 20 i64Ty AluAdd [19, 11], nAlu 21 i64Ty AluAdd [20, 12] -- x + y
        , nAlu 22 i64Ty AluAdd [21, 14], nAlu 23 i64Ty AluAdd [22, 16] -- x + y
        , nRet 24 i64Ty 23 ]
      -- ((x + y) - y) + ((x - y) + y) + ((x ^ y) ^ y) + (x + (-x)) -> 3*x
      fInv = mkFn "alg_inverses" [(0, i64Ty), (1, i64Ty)] i64Ty [] 13
        [ nPar 0 0 i64Ty, nPar 1 1 i64Ty
        , nAlu 2 i64Ty AluAdd [0, 1], nAlu 3 i64Ty AluSub [2, 1]       -- x
        , nAlu 4 i64Ty AluSub [0, 1], nAlu 5 i64Ty AluAdd [4, 1]       -- x
        , nAlu 6 i64Ty AluXor [0, 1], nAlu 7 i64Ty AluXor [6, 1]       -- x
        , nAlu 8 i64Ty AluNeg [0],    nAlu 9 i64Ty AluAdd [0, 8]       -- 0
        , nAlu 10 i64Ty AluAdd [3, 5], nAlu 11 i64Ty AluAdd [10, 7], nAlu 12 i64Ty AluAdd [11, 9]
        , nRet 13 i64Ty 12 ]
      -- (x + 10) + 32 -> x + 42
      fAssoc = mkFn "alg_assoc" [(0, i64Ty), (1, i64Ty)] i64Ty [] 6
        [ nPar 0 0 i64Ty, nPar 1 1 i64Ty, nI64 2 10, nI64 3 32
        , nAlu 4 i64Ty AluAdd [0, 2], nAlu 5 i64Ty AluAdd [4, 3], nRet 6 i64Ty 5 ]
  (cOpt, _) <- optAndCheck "alg_cancel" targetAppleM6 fCancel edgePairs
  (iOpt, _) <- optAndCheck "alg_inverses" targetAppleM6 fInv edgePairs
  (aOpt, _) <- optAndCheck "alg_assoc" targetAppleM6 fAssoc edgePairs
  assertEq "alg_cancel AluAdd" 1 (countAlu AluAdd cOpt)
  assertEq "alg_cancel AluSub" 0 (countAlu AluSub cOpt)
  assertEq "alg_cancel AluMul" 0 (countAlu AluMul cOpt)
  assertEq "alg_cancel AluNeg" 0 (countAlu AluNeg cOpt)
  assertEq "alg_inverses AluSub" 0 (countAlu AluSub iOpt)
  assertEq "alg_inverses AluXor" 0 (countAlu AluXor iOpt)
  assertEq "alg_inverses AluNeg" 0 (countAlu AluNeg iOpt)
  assertEq "alg_assoc AluAdd" 1 (countAlu AluAdd aOpt)
  Right "PASS: testAlgebra (multi-step cancellation, inverses, assoc folding)"

-- 4. Test 3: Phase-ordering strength reduction & bitwise De Morgan / absorption
testStrengthAndBits : Either String String
testStrengthAndBits = do
  -- (x * 2) * 4 -> x << 3 (tests e-graph preserving Mul alongside x+x!)
  let fPhase = mkFn "str_phase" [(0, i64Ty), (1, i64Ty)] i64Ty [] 6
        [ nPar 0 0 i64Ty, nPar 1 1 i64Ty, nI64 2 2, nI64 3 4
        , nAlu 4 i64Ty AluMul [0, 2], nAlu 5 i64Ty AluMul [4, 3], nRet 6 i64Ty 5 ]
      -- (x * 3) + (x * 5) -> x * 8 -> x << 3
      fDist = mkFn "str_factor" [(0, i64Ty), (1, i64Ty)] i64Ty [] 7
        [ nPar 0 0 i64Ty, nPar 1 1 i64Ty, nI64 2 3, nI64 3 5
        , nAlu 4 i64Ty AluMul [0, 2], nAlu 5 i64Ty AluMul [0, 3], nAlu 6 i64Ty AluAdd [4, 5], nRet 7 i64Ty 6 ]
      -- ((x + 1) * 2) + ((y + 3) * 5) -> non-leaf DAG sharing: a+a and (b<<2)+b
      fDag = mkFn "str_dag" [(0, i64Ty), (1, i64Ty)] i64Ty [] 11
        [ nPar 0 0 i64Ty, nPar 1 1 i64Ty, nI64 2 1, nI64 3 2, nI64 4 3, nI64 5 5
        , nAlu 6 i64Ty AluAdd [0, 2], nAlu 7 i64Ty AluMul [6, 3]
        , nAlu 8 i64Ty AluAdd [1, 4], nAlu 9 i64Ty AluMul [8, 5], nAlu 10 i64Ty AluAdd [7, 9], nRet 11 i64Ty 10 ]
      -- (~a & ~b) + ((a & 0xff) & 0x0f) + (a & (a | b)) + ~(~b)
      fBit = mkFn "bit_demorgan" [(0, i64Ty), (1, i64Ty)] i64Ty [] 15
        [ nPar 0 0 i64Ty, nPar 1 1 i64Ty, nI64 2 255, nI64 3 15
        , nAlu 4 i64Ty AluBitNot [0], nAlu 5 i64Ty AluBitNot [1], nAlu 6 i64Ty AluAnd [4, 5] -- ~(a|b)
        , nAlu 7 i64Ty AluAnd [0, 2], nAlu 8 i64Ty AluAnd [7, 3]                              -- a & 15
        , nAlu 9 i64Ty AluOr [0, 1],  nAlu 10 i64Ty AluAnd [0, 9]                             -- a
        , nAlu 11 i64Ty AluBitNot [5]                                                         -- b
        , nAlu 12 i64Ty AluAdd [6, 8], nAlu 13 i64Ty AluAdd [12, 10], nAlu 14 i64Ty AluAdd [13, 11]
        , nRet 15 i64Ty 14 ]
  (pOpt, _) <- optAndCheck "str_phase" targetAppleM6 fPhase edgePairs
  (fOpt, _) <- optAndCheck "str_factor" targetAppleM6 fDist edgePairs
  (dOpt, _) <- optAndCheck "str_dag" targetAppleM6 fDag edgePairs
  (bOpt, _) <- optAndCheck "bit_demorgan" targetAppleM6 fBit edgePairs
  assertEq "str_phase AluShlS" 1 (countAlu AluShlS pOpt)
  assertEq "str_phase AluMul"  0 (countAlu AluMul pOpt)
  assertEq "str_factor AluShlS" 1 (countAlu AluShlS fOpt)
  assertEq "str_factor AluMul"  0 (countAlu AluMul fOpt)
  assertEq "str_dag AluMul"    0 (countAlu AluMul dOpt)
  assertEq "str_dag AluShlS"   1 (countAlu AluShlS dOpt)
  assertEq "bit_demorgan AluBitNot" 1 (countAlu AluBitNot bOpt)
  assertEq "bit_demorgan AluAnd"    1 (countAlu AluAnd bOpt)
  Right "PASS: testStrengthAndBits (phase-order mul->shl, factor, non-leaf DAG, De Morgan)"

-- 5. Test 4: Branchless `OpWhere` -> `Min`/`Max`/not-flip/`CastZExt`
testWhere : Either String String
testWhere = do
  -- signed min + max + where (not (a < b)) a b -> max + where c x x -> x
  let fMinMax = mkFn "where_minmax" [(0, i64Ty), (1, i64Ty)] i64Ty [] 10
        [ nPar 0 0 i64Ty, nPar 1 1 i64Ty
        , nAlu 2 TBool AluSLt [0, 1]
        , nWhr 3 i64Ty 2 0 1                             -- min(a,b)
        , nWhr 4 i64Ty 2 1 0                             -- max(a,b)
        , nAlu 5 TBool AluNot [2], nWhr 6 i64Ty 5 0 1    -- max(a,b) (CSEs with 4!)
        , nWhr 7 i64Ty 2 3 3                             -- 3
        , nAlu 8 i64Ty AluAdd [7, 4], nAlu 9 i64Ty AluAdd [8, 6], nRet 10 i64Ty 9 ]
      -- where (not (not c)) a b & where (not c) a b
      fFlip = mkFn "where_flip" [(0, TBool), (1, i64Ty), (2, i64Ty)] i64Ty [] 7
        [ nPar 0 0 TBool, nPar 1 1 i64Ty, nPar 2 2 i64Ty
        , nAlu 3 TBool AluNot [0], nAlu 4 TBool AluNot [3]
        , nWhr 5 i64Ty 3 1 2, nWhr 6 i64Ty 4 2 1, nRet 7 i64Ty 5 ]
      -- unsigned min
      fUMin = mkFn "where_umin" [(0, u64Ty), (1, u64Ty)] u64Ty [] 4
        [ nPar 0 0 u64Ty, nPar 1 1 u64Ty, nAlu 2 TBool AluULt [0, 1], nWhr 3 u64Ty 2 0 1, nRet 4 u64Ty 3 ]
      -- where ((y & 1 : u8) != 0) (1 : i64) (0 : i64) -> CastZExt (y & 1)
      fZExt = mkFn "where_zext" [(0, u8Ty)] i64Ty [] 8
        [ nPar 0 0 u8Ty, nU8 1 1, nU8 2 0, nI64 3 1, nI64 4 0
        , nAlu 5 u8Ty AluAnd [0, 1], nAlu 6 TBool AluNe [5, 2], nWhr 7 i64Ty 6 3 4, nRet 8 i64Ty 7 ]
  (mmOpt, _) <- optAndCheck "where_minmax" targetAppleM6 fMinMax edgePairs
  (flOpt, _) <- optAndCheck "where_flip" targetAppleM6 fFlip [[VBool True, vI64 11, vI64 22], [VBool False, vI64 11, vI64 22]]
  (umOpt, _) <- optAndCheck "where_umin" targetAppleM6 fUMin [[vU64 0, vU64 1], [vU64 99, vU64 3], [vU64 18446744073709551615, vU64 7]]
  (zxOpt, _) <- optAndCheck "where_zext" targetAppleM6 fZExt [[vU8 0], [vU8 1], [vU8 42], [vU8 254], [vU8 255]]
  assertEq "where_minmax OpWhere" 0 (countOp OpWhere mmOpt)
  assertEq "where_minmax AluMin"  1 (countAlu AluMin mmOpt)
  assertEq "where_minmax AluMax"  1 (countAlu AluMax mmOpt)
  assertEq "where_flip AluNot"    0 (countAlu AluNot flOpt)
  assertEq "where_umin OpWhere"   0 (countOp OpWhere umOpt)
  assertEq "where_umin AluMin"    1 (countAlu AluMin umOpt)
  assertEq "where_zext OpWhere"   0 (countOp OpWhere zxOpt)
  assertEq "where_zext CastZExt"  1 (countCast CastZExt zxOpt)
  Right "PASS: testWhere (Min/Max/Not-flip/ZExt + bit-exact Eval parity)"

-- 6. Test 5: Memory-barrier eviction (`OpStore` MUST evict `OpLoad`, MUST keep `pureGvn`)
testBarrierEviction : Either String String
testBarrierEviction = do
  let arrTy = TIOArray i64Ty
      fMem = mkFn "barrier_evict" [(0, i64Ty), (1, i64Ty)] i64Ty [5, 6, 7, 8, 10, 11] 17
        [ nPar 0 0 i64Ty, nPar 1 1 i64Ty, nI64 2 2, nI64 3 0, nI64 4 7
        , MkUOpNode 5  OpAlloc 0 arrTy 0 [2]       (ArgAlloc AllocIOArray)
        , MkUOpNode 6  OpStore 0 TUnit 0 [5, 3, 0] (ArgStore StoreRaw)       -- arr[0] := x
        , MkUOpNode 7  OpLoad  0 i64Ty 0 [5, 3]    (ArgLoad LoadBorrow)      -- l1 = x
        , MkUOpNode 8  OpLoad  0 i64Ty 0 [5, 3]    (ArgLoad LoadBorrow)      -- l2 = x (MUST CSE -> l1!)
        , nAlu 9 i64Ty AluAdd [0, 4]                                         -- p1 = x + 7
        , MkUOpNode 10 OpStore 0 TUnit 0 [5, 3, 1] (ArgStore StoreRaw)       -- BARRIER: arr[0] := y
        , MkUOpNode 11 OpLoad  0 i64Ty 0 [5, 3]    (ArgLoad LoadBorrow)      -- l3 = y (MUST NOT CSE!)
        , nAlu 12 i64Ty AluAdd [0, 4]                                        -- p2 = x + 7 (MUST STILL CSE -> p1!)
        , nAlu 13 i64Ty AluAdd [7, 8], nAlu 14 i64Ty AluAdd [13, 11]         -- l1 + l2 + l3 = 2x + y
        , nAlu 15 i64Ty AluAdd [9, 12], nAlu 16 i64Ty AluAdd [14, 15], nRet 17 i64Ty 16 ]
      -- Also exercise the universal proof `epochBarrierEvictsHeap` directly
      staleBucket : List GvnEntry
      staleBucket = [MkGvnEntry 0 OpLoad (TInt W64 Signed) [5, 3] (ArgLoad LoadBorrow) 7]
      prf : lookupEpochEntries 1 OpLoad (TInt W64 Signed) [5, 3] (ArgLoad LoadBorrow) staleBucket = Nothing
      prf = epochBarrierEvictsHeap 1 OpLoad (TInt W64 Signed) [5, 3] (ArgLoad LoadBorrow) staleBucket (AOECons Refl AOENil)
  (mOpt, st) <- optAndCheck "barrier_evict" targetAppleM6 fMem [[vI64 10, vI64 99], [vI64 (-5), vI64 1234], [vI64 0, vI64 7]]
  assertEq "barrier_evict OpLoad count (pre-store CSE + post-store kept)" 2 (countOp OpLoad mOpt)
  assertEq "barrier_evict OpStore count" 2 (countOp OpStore mOpt)
  assertTrue "barrier_evict pureGvn survived store (<= 5 AluAdd)" (countAlu AluAdd mOpt <= 5)
  assertTrue "barrier_evict recorded GVN hits" (st.gvnHits >= 2)
  assertTrue "barrier_evict proof witness" (case prf of Refl => True)
  Right "PASS: testBarrierEviction (OpLoad CSEs pre-store, NEVER across OpStore; pureGvn survives)"

-- 7. Test 6: Deterministic tie-breaking & `aegraphModuleWithStats`
testDeterminism : Either String String
testDeterminism = do
  assertTrue "cost dominates opCode" (isBetterChoice (1, 99, 99) (2, 0, 0))
  assertTrue "opCode breaks cost tie" (isBetterChoice (3, 1, 99) (3, 2, 0))
  assertTrue "nodeId breaks opCode tie" (isBetterChoice (3, 5, 4) (3, 5, 7))
  assertTrue "irreflexive" (not (isBetterChoice (3, 5, 4) (3, 5, 4)))
  assertTrue "antisymmetric" (not (isBetterChoice (3, 5, 7) (3, 5, 4)))
  assertEq "maxEClassAlts cap" 4 maxEClassAlts
  Right "PASS: testDeterminism (strict total ChoiceKey order + bounded maxEClassAlts=4)"

-- 8. Test 7: Randomized differential search oracle (40 random 14-node pure DAGs x 5 inputs = 200 evals)
lcgNext : Bits64 -> Bits64; lcgNext st = st * 6364136223846793005 + 1442695040888963407
lcgMod : Bits64 -> Nat -> Nat; lcgMod st m = case m of Z => 0; S k => cast (mod (cast {to=Integer} (shiftR st 16)) (cast (S k)))

constPool : List Integer; constPool = [0, 1, 2, 3, 4, 5, 7, 8, -1, 15, 255]
binPool : List AluOp; binPool = [AluAdd, AluSub, AluMul, AluAnd, AluOr, AluXor, AluMin, AluMax]

nthOr : a -> Nat -> List a -> a
nthOr d _ [] = d; nthOr _ Z (x :: _) = x; nthOr d (S k) (_ :: xs) = nthOr d k xs

genRandFn : Nat -> Bits64 -> (FnGraph, Bits64)
genRandFn idx seed0 =
  let baseIds : List UOpId = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
      base : List UOpNode = [nPar 0 0 i64Ty, nPar 1 1 i64Ty, nPar 2 2 i64Ty] ++
                            zipWith (\i, v => nI64 i v) [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] constPool
      (extraRev, nextId, lastI64, seedEnd) = genNodes 14 14 0 baseIds seed0 []
      ns = base ++ reverse extraRev ++ [nRet nextId i64Ty lastI64]
  in (mkFn ("rand_" ++ show idx) [(0, i64Ty), (1, i64Ty), (2, i64Ty)] i64Ty [] nextId ns, seedEnd)
  where
    genNodes : Nat -> UOpId -> UOpId -> List UOpId -> Bits64 -> List UOpNode -> (List UOpNode, UOpId, UOpId, Bits64)
    genNodes Z nid lastVal _ st acc = (acc, nid, lastVal, st)
    genNodes (S rem) nid _ pool st0 acc =
      let st1 = lcgNext st0; st2 = lcgNext st1; st3 = lcgNext st2; st4 = lcgNext st3
          nPool = length pool
          kind = lcgMod st1 10
          a = nthOr 0 (lcgMod st2 nPool) pool; b = nthOr 1 (lcgMod st3 nPool) pool
      in if kind == 0 then genNodes rem (S nid) nid (nid :: pool) st4 (nAlu nid i64Ty AluNeg [a] :: acc)
         else if kind == 1 then genNodes rem (S nid) nid (nid :: pool) st4 (nAlu nid i64Ty AluBitNot [a] :: acc)
         else if kind == 2 then
           let cmp = if lcgMod st4 2 == 0 then AluSLt else AluSLe
               t = if lcgMod st2 2 == 0 then a else b
               f = if lcgMod st3 2 == 0 then b else a
           in genNodes rem (S (S nid)) (S nid) (S nid :: pool) st4 (nWhr (S nid) i64Ty nid t f :: nAlu nid TBool cmp [a, b] :: acc)
         else if kind == 3 then
           let shc = nthOr 3 (lcgMod st3 4) [3, 4, 5, 6] -- constants 0, 1, 2, 3
           in genNodes rem (S nid) nid (nid :: pool) st4 (nAlu nid i64Ty AluShlS [a, shc] :: acc)
         else
           let op = nthOr AluAdd (lcgMod st4 8) binPool
               rhs = if lcgMod st1 3 == 0 then 3 + lcgMod st3 11 else b
           in genNodes rem (S nid) nid (nid :: pool) st4 (nAlu nid i64Ty op [a, rhs] :: acc)

randInputs : List (List Val)
randInputs =
  [ [vI64 0, vI64 1, vI64 (-1)]
  , [vI64 7, vI64 (-13), vI64 42]
  , [vI64 (-1), vI64 (-1), vI64 0]
  , [vI64 1023, vI64 255, vI64 (-512)]
  , [vI64 9223372036854775807, vI64 (-9223372036854775808), vI64 17] ]

testRandOracle : Either String String
testRandOracle = go 40 0 0x9e3779b97f4a7c15 0
  where
    go : Nat -> Nat -> Bits64 -> Nat -> Either String String
    go Z n _ elim = Right ("PASS: testRandOracle (" ++ show n ++ " random DAGs x 5 inputs = " ++ show (n * 5) ++ " bit-exact evals, " ++ show elim ++ " nodes eliminated)")
    go (S k) idx seed elim = do
      let (fg, seed') = genRandFn idx seed
      (_, st) <- optAndCheck ("rand_" ++ show idx) targetAppleM6 fg randInputs
      go k (S idx) seed' (elim + st.nodesEliminated)

-- 9. Test runner
runAll : List (Either String String) -> IO ()
runAll [] = putStrLn "ALL AEGRAPH TESTS PASSED"
runAll (Right msg :: rest) = do putStrLn msg; runAll rest
runAll (Left err :: _) = do putStrLn err; exitFailure

export
main : IO ()
main = runAll [testFma, testAlgebra, testStrengthAndBits, testWhere, testBarrierEviction, testDeterminism, testRandOracle]
