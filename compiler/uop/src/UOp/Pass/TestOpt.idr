-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Self-contained verification suite for `UOp.ExtSym` (`BuiltinSym`),
||| `UOp.Pass.Zone`, `UOp.Pass.Rewrite`, `UOp.Pass.Borrow`, and `UOp.Pass.Perceus`
||| (including `verifyFn`, `verifyPerceus`, and differential `UOp.Eval.runFn` parity).
module UOp.Pass.TestOpt

import Data.Bits
import Data.List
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
import UOp.Pass.Layout
import UOp.Pass.Zone
import UOp.Pass.Rewrite
import UOp.Pass.Borrow
import UOp.Pass.Perceus
import UOp.Pass.Pipeline as Pipe

%default total

-- Shared assertion & signature helpers

assertEq : (Eq a, Show a) => String -> a -> a -> Either String String
assertEq lbl expected actual =
  if expected == actual
    then Right ("PASS: " ++ lbl)
    else Left ("FAIL: " ++ lbl ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

assertOk : Show e => String -> Either e a -> Either String a
assertOk _ (Right x) = Right x
assertOk lbl (Left err) = Left ("FAIL: " ++ lbl ++ " -> " ++ show err)

countOp : Op -> FnGraph -> Nat
countOp o fg = length (filter (\n => n.op == o) fg.nodes)

findFn : String -> UIRModule -> Either String FnGraph
findFn nm m = go m.fns
  where
    go : List FnGraph -> Either String FnGraph
    go [] = Left ("missing function " ++ nm)
    go (fg :: rest) = if fg.fnName == nm then Right fg else go rest

i64Ty : Ty
i64Ty = TInt W64 Signed

u32Ty : Ty
u32Ty = TInt W32 Unsigned

u8Ty : Ty
u8Ty = TInt W8 Unsigned

listSumId : Nat
listSumId = 1

listTy : Ty
listTy = TSum listSumId

-- Shared List Int64 sum layout: 0 = Nil [], 1 = Cons [i64, TSum 1]
-- Plus Bool sum layout: 2 = False [], 3 = True [] (Wait: sumId=2, ctors [[], []])
listSums : List (Nat, List (List Ty))
listSums = [ (1, [[], [i64Ty, listTy]])
           , (2, [[], []]) ]

loc0 : Loc
loc0 = MkLoc "test" 1 1

-- Extract observable value from a heap (so differential parity compares structural content,
-- not raw cell addresses when reuse vs fresh allocation differs).
readListVal : Nat -> Heap -> Val -> Either String (List Integer)
readListVal Z _ _ = Left "readListVal depth exceeded"
readListVal (S k) h (VAtom 1 0) = Right []
readListVal (S k) h (VCell a) =
  case lookup a h.cells of
    Just (CellLive _ 1 1 [VBits W64 Signed hd, tl]) => do
      rest <- readListVal k h tl
      Right (interpBits W64 Signed hd :: rest)
    _ => Left ("unexpected cell at addr " ++ show a)
readListVal _ _ v = Left ("unexpected list val: " ++ show v)

evalVal : UIRModule -> String -> List Val -> Heap -> Either String (Val, Heap)
evalVal m fnNm args h = do
  fg <- findFn fnNm m
  case runFn 200 m.fns fg args h of
    OutReturned v h1  => Right (v, h1)
    OutFault f _      => Left ("eval fault in " ++ fnNm ++ ": " ++ show f)
    OutExited c _     => Left ("eval exit in " ++ fnNm ++ ": " ++ show c)
    OutCrashed c _ _  => Left ("eval crash in " ++ fnNm ++ ": " ++ show c)

-- Fixture 1: Algebra + Where + Cast + Field(Con) + Tag(Con) + BuiltinSym folding + StrConcat
-- fn algebra_test(x : i64, cond : Bool) -> i64
--   computes:
--     a = ((x + 0) * 1) + (x * 0)               => x
--     c = CastTrunc_i64(CastSExt_i64 x)          => x
--     cell = Con(1, 1, [a, Nil])
--     hd = Field(1, 1, 0, cell)                  => x
--     tg = CastZExt_i64(Tag cell)                => 1
--     big = SymBigToInt(SymBigAdd(SymNatFromBig(-7), SymBigMul(6, 7))) => 42
--     s = StrConcat ["", "hi", " ", "idris", ""] => "hi idris" (len 8 via SymStrLength -> 8)
--     picked = Where(Not(Not(cond)), hd + big, c + tg + slen)
mkAlgebraMod : UIRModule
mkAlgebraMod =
  let nodes : List UOpNode =
        [ MkUOpNode 0 0 i64Ty 0 [] (InstParam 0 Borrow)
        , MkUOpNode 1 0 TBool 0 [] (InstParam 1 Borrow)
        , MkUOpNode 2 0 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , MkUOpNode 3 0 i64Ty 0 [] (InstConst (CBits W64 Signed 1))
        , MkUOpNode 4 0 i64Ty 0 [0, 2] (InstAlu AluAdd)        -- x + 0
        , MkUOpNode 5 0 i64Ty 0 [4, 3] (InstAlu AluMul)        -- (x + 0) * 1
        , MkUOpNode 6 0 i64Ty 0 [0, 2] (InstAlu AluMul)        -- x * 0
        , MkUOpNode 7 0 i64Ty 0 [5, 6] (InstAlu AluAdd)        -- x + 0
        , MkUOpNode 8 0 i64Ty 0 [0]    (InstCast CastBitcast)  -- same-ty cast => x
        , MkUOpNode 9 0 listTy 0 []    (InstConst (CAtom 1 0))
        , MkUOpNode 10 0 listTy 0 [7, 9] (InstCon 1 1 0)
        , MkUOpNode 11 0 i64Ty 0 [10]   (InstField 1 1 0)       -- Field(Con) => x
        , MkUOpNode 12 0 u32Ty 0 [10]   InstTag                -- Tag(Con) => 1u32
        , MkUOpNode 13 0 i64Ty 0 [12]   (InstCast CastZExt)     -- 1i64
        , MkUOpNode 14 0 TBig  0 []     (InstConst (CBig (-7)))
        , MkUOpNode 15 0 TBig  0 [14]   (InstExtCall (symId SymNatFromBig) "") -- 0
        , MkUOpNode 16 0 TBig  0 []     (InstConst (CBig 6))
        , MkUOpNode 17 0 TBig  0 []     (InstConst (CBig 7))
        , MkUOpNode 18 0 TBig  0 [16, 17] (InstExtCall (symId SymBigMul) "")   -- 42
        , MkUOpNode 19 0 TBig  0 [15, 18] (InstExtCall (symId SymBigAdd) "")   -- 42
        , MkUOpNode 20 0 i64Ty 0 [19]     (InstExtCall (symId SymBigToInt) "") -- 42i64
        , MkUOpNode 21 0 TStr  0 []     (InstConst (CStr ""))
        , MkUOpNode 22 0 TStr  0 []     (InstConst (CStr "hi"))
        , MkUOpNode 23 0 TStr  0 []     (InstConst (CStr " "))
        , MkUOpNode 24 0 TStr  0 []     (InstConst (CStr "idris"))
        , MkUOpNode 25 0 TStr  0 [21, 22, 23, 24, 21] (InstExtCall (symId SymStrConcat) "") -- "hi idris"
        , MkUOpNode 26 0 i64Ty 0 [25]   (InstExtCall (symId SymStrLength) "")  -- 8i64
        , MkUOpNode 27 0 TBool 0 [1]    (InstAlu AluNot)
        , MkUOpNode 28 0 TBool 0 [27]   (InstAlu AluNot)        -- Not(Not cond) => cond
        , MkUOpNode 29 0 i64Ty 0 [11, 20] (InstAlu AluAdd)      -- x + 42
        , MkUOpNode 30 0 i64Ty 0 [8, 13]  (InstAlu AluAdd)      -- x + 1
        , MkUOpNode 31 0 i64Ty 0 [30, 26] (InstAlu AluAdd)      -- x + 9
        , MkUOpNode 32 0 i64Ty 0 [28, 29, 31] InstWhere
        , MkUOpNode 33 0 TUnit 0 [32]   InstReturn
        ]
      r0 = MkRegionNode 0 Nothing RgnFnBody [0, 1] [10, 11, 12, 15, 18, 19, 20, 25, 26] 33
      fg = MkFnGraph "algebra_test" [(i64Ty, Borrow), (TBool, Borrow)] i64Ty 0 nodes [r0]
  in MkUIRModule "algebra_test" listSums [fg]

-- Fixture 2: Scoped CSE + Memory-Barrier Heap-Read Eviction
-- fn cse_barrier_test(xs : List, flag : Bool, ref : IORef i64) -> i64
--   f1 = Field(1,1,0,xs); f2 = Field(1,1,0,xs)  -- CSE'd!
--   s1 = f1 + f2; s2 = f1 + f2                  -- CSE'd!
--   Store(ref, s1)                              -- Memory barrier!
--   f3 = Field(1,1,0,xs)                        -- MUST NOT be CSE'd with f1!
--   return s2 + f3
mkCseBarrierMod : UIRModule
mkCseBarrierMod =
  let refTy = TIORef i64Ty
      nodes : List UOpNode =
        [ MkUOpNode 0 0 listTy 0 [] (InstParam 0 Borrow)
        , MkUOpNode 1 0 refTy  0 [] (InstParam 1 Borrow)
        , MkUOpNode 2 0 i64Ty  0 [0] (InstField 1 1 0)
        , MkUOpNode 3 0 i64Ty  0 [0] (InstField 1 1 0) -- duplicate before barrier -> CSE!
        , MkUOpNode 4 0 i64Ty  0 [2, 3] (InstAlu AluAdd)
        , MkUOpNode 5 0 i64Ty  0 [2, 3] (InstAlu AluAdd) -- duplicate ALU -> CSE!
        , MkUOpNode 6 0 TUnit  0 [1, 4] (InstStore StoreRaw) -- memory barrier!
        , MkUOpNode 7 0 i64Ty  0 [0] (InstField 1 1 0) -- AFTER barrier -> MUST survive!
        , MkUOpNode 8 0 i64Ty  0 [5, 7] (InstAlu AluAdd)
        , MkUOpNode 9 0 TUnit  0 [8] InstReturn
        ]
      r0 = MkRegionNode 0 Nothing RgnFnBody [0, 1] [2, 3, 6, 7] 9
      fg = MkFnGraph "cse_barrier_test" [(listTy, Borrow), (refTy, Borrow)] i64Ty 0 nodes [r0]
  in MkUIRModule "cse_barrier_test" listSums [fg]

-- Fixture 3: Miné DBM Zone Guard Elimination (GuardNonZero, GuardInBounds, GuardFitsByte, GuardInRange)
-- fn zone_guards_test(i : i64, n : i64, b : u8) -> i64
--   if (i == 0) -> return 0
--   else:
--     gNz = GuardNonZero i                 -- ELIMINATED via Switch default (i /= 0)!
--     if (0 <= i):
--       if (i < n):
--         gIb = GuardInBounds(gNz, n)      -- ELIMINATED via 0 <= i && i < n!
--         z   = CastZExt_i64 b
--         gFb = GuardFitsByte z            -- ELIMINATED via u8 ZExt range [0, 255]!
--         gR1 = GuardInRange(gIb, 100)     -- kept (records i <= 100)
--         gR2 = GuardInRange(gIb, 100)     -- ELIMINATED by dominating gR1!
--         return gR2 + gFb
--       else: return 1
--     else: return 2
mkZoneMod : UIRModule
mkZoneMod =
  let nodes : List UOpNode =
        [ MkUOpNode 0 0 i64Ty 0 [] (InstParam 0 Borrow)
        , MkUOpNode 1 0 i64Ty 0 [] (InstParam 1 Borrow)
        , MkUOpNode 2 0 u8Ty  0 [] (InstParam 2 Borrow)
        , MkUOpNode 3 0 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
        , MkUOpNode 4 0 TBool 0 [0, 3] (InstAlu AluEq)   -- i == 0
        , MkUOpNode 5 0 TUnit 0 [4]    (InstSwitch [(1, 1)] 2)
        -- Rgn 1: i == 0
        , MkUOpNode 6 0 TUnit 1 [3] InstReturn
        -- Rgn 2: i /= 0
        , MkUOpNode 7 0 i64Ty 2 [0]    (InstGuard GuardNonZero CrashDivisionByZero loc0)
        , MkUOpNode 8 0 TBool 2 [3, 7] (InstAlu AluSLe)  -- 0 <= i
        , MkUOpNode 9 0 TUnit 2 [8]    (InstSwitch [(1, 3)] 4)
        -- Rgn 4: i < 0
        , MkUOpNode 10 0 i64Ty 4 [] (InstConst (CBits W64 Signed 2))
        , MkUOpNode 11 0 TUnit 4 [10] InstReturn
        -- Rgn 3: 0 <= i
        , MkUOpNode 12 0 TBool 3 [7, 1] (InstAlu AluSLt)  -- i < n
        , MkUOpNode 13 0 TUnit 3 [12]   (InstSwitch [(1, 5)] 6)
        -- Rgn 6: i >= n
        , MkUOpNode 14 0 i64Ty 6 [] (InstConst (CBits W64 Signed 1))
        , MkUOpNode 15 0 TUnit 6 [14] InstReturn
        -- Rgn 5: 0 <= i && i < n
        , MkUOpNode 16 0 i64Ty 5 [7, 1] (InstGuard GuardInBounds CrashIndexOutOfBounds loc0)
        , MkUOpNode 17 0 i64Ty 5 [2]    (InstCast CastZExt) -- zext(u8) in [0, 255]
        , MkUOpNode 18 0 i64Ty 5 [17]   (InstGuard GuardFitsByte CrashExitStatusOutOfRange loc0)
        , MkUOpNode 19 0 i64Ty 5 []     (InstConst (CBits W64 Signed 1))
        , MkUOpNode 20 0 i64Ty 5 [16, 19, 1] (InstGuard GuardInRange CrashIndexOutOfBounds loc0) -- 0<=i, i+1<=n => ELIMINATED!
        , MkUOpNode 21 0 i64Ty 5 []     (InstConst (CBits W64 Signed 2))
        , MkUOpNode 22 0 i64Ty 5 [16, 21, 1] (InstGuard GuardInRange CrashIndexOutOfBounds loc0) -- i+2<=n NOT implied => KEPT!
        , MkUOpNode 23 0 TF64  5 []     (InstConst (CF64 0x3FF0000000000000)) -- 1.0 finite
        , MkUOpNode 24 0 TF64  5 [23]   (InstGuard GuardFinite CrashNonFiniteCast loc0) -- ELIMINATED!
        , MkUOpNode 25 0 TStr  5 []     (InstConst (CStr "ok"))
        , MkUOpNode 26 0 TStr  5 [25]   (InstGuard GuardNonEmpty CrashHeadOfEmptyString loc0) -- ELIMINATED!
        , MkUOpNode 27 0 i64Ty 5 [22, 18] (InstAlu AluAdd)
        , MkUOpNode 28 0 TUnit 5 [27] InstReturn
        ]
      r0 = MkRegionNode 0 Nothing  RgnFnBody    [0, 1, 2] [] 5
      r1 = MkRegionNode 1 (Just 0) RgnSwitchArm [] [] 6
      r2 = MkRegionNode 2 (Just 0) RgnSwitchArm [] [7] 9
      r3 = MkRegionNode 3 (Just 2) RgnSwitchArm [] [] 13
      r4 = MkRegionNode 4 (Just 2) RgnSwitchArm [] [] 11
      r5 = MkRegionNode 5 (Just 3) RgnSwitchArm [] [16, 18, 20, 22, 24, 26] 28
      r6 = MkRegionNode 6 (Just 3) RgnSwitchArm [] [] 15
      fg = MkFnGraph "zone_guards_test" [(i64Ty, Borrow), (i64Ty, Borrow), (u8Ty, Borrow)] i64Ty
                     0 nodes [r0, r1, r2, r3, r4, r5, r6]
  in MkUIRModule "zone_guards_test" listSums [fg]

-- Fixture 4: Constant OpSwitch Folding + Constructor Eta
mkSwitchAndEtaMod : UIRModule
mkSwitchAndEtaMod =
  let swNodes : List UOpNode =
        [ MkUOpNode 0 0 i64Ty 0 [] (InstConst (CBits W64 Signed 1))
        , MkUOpNode 1 0 TUnit 0 [0] (InstSwitch [(0, 1), (1, 2)] 3)
        , MkUOpNode 2 0 TUnit 1 [] (InstCrash CrashDivisionByZero loc0)
        , MkUOpNode 3 0 i64Ty 2 [] (InstConst (CBits W64 Signed 42))
        , MkUOpNode 4 0 TUnit 2 [3] InstReturn
        , MkUOpNode 5 0 TUnit 3 [] (InstCrash CrashDivisionByZero loc0)
        ]
      swFg = MkFnGraph "const_switch" [] i64Ty 0 swNodes
               [ MkRegionNode 0 Nothing  RgnFnBody    [] [] 1
               , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] 2
               , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] 4
               , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] 5 ]
      etaNodes : List UOpNode =
        [ MkUOpNode 0 0 listTy 0 [] (InstParam 0 Borrow)
        , MkUOpNode 1 0 i64Ty  0 [0] (InstField 1 1 0)
        , MkUOpNode 2 0 listTy 0 [0] (InstField 1 1 1)
        , MkUOpNode 3 0 listTy 0 [1, 2] (InstCon 1 1 0) -- eta => 0!
        , MkUOpNode 4 0 TUnit  0 [3] InstReturn
        ]
      etaFg = MkFnGraph "con_eta" [(listTy, Borrow)] listTy 0 etaNodes
                [ MkRegionNode 0 Nothing RgnFnBody [0] [1, 2, 3] 4 ]
  in MkUIRModule "const_switch" listSums [swFg, etaFg]

-- Fixture 5: Borrow inference + Perceus + Same-Region FBIP Reuse (`inc_hd`)
-- Also includes:
--   `head_or_zero(xs : Owned List) -> i64`      -> inferred Borrow!
--   `call_head(xs : Owned List) -> i64`         -> inferred Borrow!
--   `inc_hd(xs : Owned List) -> List`           -> stays Owned (FBIP Reset+Reuse, unchangedMask=2)!
--   `tail_target(xs : Owned List) -> i64`       -> stays Owned (TailCall passes freshly allocated Con)!
--   `make_and_tail(v : i64) -> i64`             -> TailCall tail_target(Con(v, Nil))
mkMemorySuiteMod : UIRModule
mkMemorySuiteMod =
  -- 1. head_or_zero(xs)
  let headFg = MkFnGraph "head_or_zero" [(listTy, Owned)] i64Ty 0
        [ MkUOpNode 0 0 listTy 0 [] (InstParam 0 Owned)
        , MkUOpNode 1 0 u32Ty  0 [0] InstTag
        , MkUOpNode 2 0 TUnit  0 [1] (InstSwitch [(0, 1)] 2)
        , MkUOpNode 3 0 i64Ty  1 [] (InstConst (CBits W64 Signed 0))
        , MkUOpNode 4 0 TUnit  1 [3] InstReturn
        , MkUOpNode 5 0 i64Ty  2 [0] (InstField 1 1 0)
        , MkUOpNode 6 0 TUnit  2 [5] InstReturn
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1] 2
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []  4
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [5] 6 ]
  -- 2. call_head(xs)
      callHeadFg = MkFnGraph "call_head" [(listTy, Owned)] i64Ty 0
        [ MkUOpNode 0 0 listTy 0 [] (InstParam 0 Owned)
        , MkUOpNode 1 0 i64Ty  0 [0] (InstCall 0 "head_or_zero")
        , MkUOpNode 2 0 TUnit  0 [1] InstReturn
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [1] 2 ]
  -- 3. inc_hd(xs): pre-memory IR (zero manual Dup/Drop/Reset/Reuse!)
      incHdFg = MkFnGraph "inc_hd" [(listTy, Owned)] listTy 0
        [ MkUOpNode 0 0 listTy 0 [] (InstParam 0 Owned)
        , MkUOpNode 1 0 u32Ty  0 [0] InstTag
        , MkUOpNode 2 0 TUnit  0 [1] (InstSwitch [(0, 1)] 2)
        -- Arm 1 (Nil): return Nil
        , MkUOpNode 3 0 listTy 1 [] (InstConst (CAtom 1 0))
        , MkUOpNode 4 0 TUnit  1 [3] InstReturn
        -- Arm 2 (Cons): extract h, tl; return Cons(h + 1, tl)
        , MkUOpNode 5 0 i64Ty  2 [0] (InstField 1 1 0)
        , MkUOpNode 6 0 listTy 2 [0] (InstField 1 1 1)
        , MkUOpNode 7 0 i64Ty  2 [] (InstConst (CBits W64 Signed 1))
        , MkUOpNode 8 0 i64Ty  2 [5, 7] (InstAlu AluAdd)
        , MkUOpNode 9 0 listTy 2 [8, 6] (InstCon 1 1 0)
        , MkUOpNode 10 0 TUnit 2 [9] InstReturn
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1] 2
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []  4
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [5, 6, 9] 10 ]
  -- 4. tail_target(xs) + make_and_tail(v)
      tailTargetFg = MkFnGraph "tail_target" [(listTy, Owned)] i64Ty 0
        [ MkUOpNode 0 0 listTy 0 [] (InstParam 0 Owned)
        , MkUOpNode 1 0 i64Ty  0 [0] (InstField 1 1 0)
        , MkUOpNode 2 0 TUnit  0 [1] InstReturn
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [1] 2 ]
      makeAndTailFg = MkFnGraph "make_and_tail" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 0 i64Ty  0 [] (InstParam 0 Borrow)
        , MkUOpNode 1 0 listTy 0 [] (InstConst (CAtom 1 0))
        , MkUOpNode 2 0 listTy 0 [0, 1] (InstCon 1 1 0)
        , MkUOpNode 3 0 TUnit  0 [2] (InstTailCall 3 "tail_target")
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [2] 3 ]
  -- 5. pure_enum_id(b : Owned Bool) -> Bool (pure-atom sumId=2 => 0 Dup, 0 Drop!)
      enumFg = MkFnGraph "pure_enum_id" [(TSum 2, Owned)] (TSum 2) 0
        [ MkUOpNode 0 0 (TSum 2) 0 [] (InstParam 0 Owned)
        , MkUOpNode 1 0 TUnit    0 [0] InstReturn
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [] 1 ]
  in MkUIRModule "inc_hd" listSums [headFg, callHeadFg, incHdFg, tailTargetFg, makeAndTailFg, enumFg]

-- Fixture 6: Cross-Region Switch-Arm FBIP Reuse
-- fn maybe_inc(xs : Owned List, flag : Bool) -> List
--   h  = Field(1, 1, 0, xs)
--   tl = Field(1, 1, 1, xs)   -- promoted to Owned across descendant SwitchArm!
--   -- xs dies right here -> Drop(Full, xs) before Switch -> Reset(xs)!
--   Switch flag:
--     1 => Con(1, 1, [h + 1, tl])  -> Reuse(tok, 1, 1, mask=2, [h+1, tl])!
--     default => return Nil        -> Drop(MaybeToken, tok) + Drop(Full, tl)!
mkCrossRegionReuseMod : UIRModule
mkCrossRegionReuseMod =
  let fg = MkFnGraph "maybe_inc" [(listTy, Owned), (TBool, Borrow)] listTy 0
        [ MkUOpNode 0 0 listTy 0 [] (InstParam 0 Owned)
        , MkUOpNode 1 0 TBool  0 [] (InstParam 1 Borrow)
        , MkUOpNode 2 0 i64Ty  0 [0] (InstField 1 1 0)
        , MkUOpNode 3 0 listTy 0 [0] (InstField 1 1 1)
        , MkUOpNode 4 0 TUnit  0 [1] (InstSwitch [(1, 1)] 2)
        -- Arm 1 (flag = True): rebuild Cons(h + 1, tl)
        , MkUOpNode 5 0 i64Ty  1 [] (InstConst (CBits W64 Signed 1))
        , MkUOpNode 6 0 i64Ty  1 [2, 5] (InstAlu AluAdd)
        , MkUOpNode 7 0 listTy 1 [6, 3] (InstCon 1 1 0)
        , MkUOpNode 8 0 TUnit  1 [7] InstReturn
        -- Arm 2 (flag = False): return Nil (sibling arm gets DropMaybeToken!)
        , MkUOpNode 9 0 listTy 2 [] (InstConst (CAtom 1 0))
        , MkUOpNode 10 0 TUnit  2 [9] InstReturn
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0, 1] [2, 3] 4
        , MkRegionNode 1 (Just 0) RgnSwitchArm []     [7]    8
        , MkRegionNode 2 (Just 0) RgnSwitchArm []     []     10 ]
  in MkUIRModule "maybe_inc" listSums [fg]

-- All the nested views share the same right input. A node budget
-- is sound only when repeated edges cannot crowd out the fresh call.
data ViewUse = ReturnView | PackViews | TailView

sharedViews : Nat -> ViewUse -> UIRModule
sharedViews n use =
  let out = n + 5
      (ret, finish, last) = case use of
        ReturnView => (listTy, [nd (S out) TUnit [out] InstReturn], out)
        PackViews => (TSum 3, [nd (S out) (TSum 3) [out,out,out] (InstCon 3 0 0),
                               nd (S (S out)) TUnit [S out] InstReturn], S out)
        TailView => (i64Ty, [nd (S out) TUnit [out] (InstTailCall 2 "read")], out)
      choose = MkFnGraph "choose" [(TBool,Owned),(TBool,Owned),(listTy,Borrow),(listTy,Borrow)] ret 0
        ([nd 0 TBool [] (InstParam 0 Owned), nd 1 TBool [] (InstParam 1 Owned),
          nd 2 listTy [] (InstParam 2 Borrow), nd 3 listTy [] (InstParam 3 Borrow),
          nd 4 listTy [] (InstCall 1 "fresh")] ++ map branch [1..n] ++
         [nd out listTy [1,4,n+4] InstWhere] ++ finish)
        [mkRootRegion 0 [0,1,2,3] (if last == out then [4] else [4,last]) (S last)]
      fresh = MkFnGraph "fresh" [] listTy 0
        [nd 0 i64Ty [] (InstConst (CBits W64 Signed 41)), nd 1 listTy [] (InstConst (CAtom 1 0)),
         nd 2 listTy [0,1] (InstCon 1 1 0), nd 3 TUnit [2] InstReturn] [mkRootRegion 0 [] [2] 3]
      read = MkFnGraph "read" [(listTy,Owned)] i64Ty 0
        [nd 0 listTy [] (InstParam 0 Owned), nd 1 i64Ty [0] (InstField 1 1 0),
         nd 2 TUnit [1] InstReturn] [mkRootRegion 0 [0] [1] 2]
  in MkUIRModule "choose" ((3,[[listTy,listTy,listTy]]) :: listSums) [choose,fresh,read]
  where
    nd : Nat -> Ty -> List Nat -> Instruction -> UOpNode
    nd u t = MkUOpNode u 0 t 0

    branch : Nat -> UOpNode
    branch i = nd (i+4) listTy [0,if i == 1 then 2 else i+3,3] InstWhere

checkViews : Nat -> ViewUse -> Either String ()
checkViews n use = do
  let m = sharedViews n use
      layouts = computeLayouts m targetAppleM6
  _ <- assertOk "verify shared views" (Pipe.verifyModule PhPostArrays m)
  let out = runMemoryPass m layouts
  _ <- assertOk "verify lowered shared views" (Pipe.verifyModule PhPostMemory out)
  _ <- assertOk "verify shared ownership" (Pipe.verifyModulePerceus PhPostMemory layouts out)
  case use of
    TailView => do
      target <- findFn "read" out
      _ <- assertEq "tail path includes an owned value" [(listTy,Owned)] target.params
      Right ()
    _ => Right ()
  traverse_ (observe out) [(True,True,41),(True,False,11),(False,False,22)]
  where
    observe : UIRModule -> (Bool,Bool,Integer) -> Either String ()
    observe m (c,d,expected) = do
      let (x,h) = allocCell 1 1 [VBits W64 Signed 11,VAtom 1 0] emptyHeap
          (y,h0) = allocCell 1 1 [VBits W64 Signed 22,VAtom 1 0] h
      (v,h1) <- evalVal m "choose" [VBool c,VBool d,VCell x,VCell y] h0
      values <- case (use,v) of
        (ReturnView,_) => readListVal 2 h1 v
        (PackViews,VCell a) => do
          Just (CellLive _ 3 0 vs) <- pure (lookup a h1.cells) | _ => Left "missing shared results"
          concat <$> traverse (readListVal 2 h1) vs
        (TailView,VBits W64 Signed i) => Right [i]
        _ => Left "wrong shared result type"
      h2 <- assertOk "release result" (dropVal DropFull v h1)
      h3 <- assertOk "release left" (dropVal DropFull (VCell x) h2)
      h4 <- assertOk "release right" (dropVal DropFull (VCell y) h3)
      let copies : Nat = case use of PackViews => 3; _ => 1
      _ <- assertEq "view contents and balanced references" (replicate copies expected, 0)
             (values,h4.liveAllocCount)
      Right ()

public export
runOptAndMemorySuite : Either String (List String)
runOptAndMemorySuite = do
  -- 1. BuiltinSym ADT bijection & zero-string resolution
  let allOk = all (\s => symFromId (symId s) == Just s) allBuiltinSyms
  o1 <- assertEq "BuiltinSym wire ID bijection and complete ABI table"
          (True, the (List Nat) [0 .. 119], 120)
          (allOk, map (.symId) coreExtSyms, length allBuiltinSyms)
  o2 <- assertEq "resolveBuiltinSym resolves strictly by ID with empty name (zero strings)"
          (Just SymBigAdd, Just SymNatFromBig, Just SymShardFork)
          (resolveBuiltinSym (symId SymBigAdd) "",
           resolveBuiltinSym (symId SymNatFromBig) "",
           resolveBuiltinSym (symId SymShardFork) "")

  -- 2. Rewrite: Algebra + Field(Con) + Tag(Con) + BuiltinSym folding + StrConcat + Eval parity
  let algMod = mkAlgebraMod
  _ <- assertOk "verify pre-rewrite algebra_test" (Pipe.verifyModule PhPostDefunc algMod)
  let (algRw, algSt) = rewriteModuleWithStats algMod
  _ <- assertOk "verify post-rewrite algebra_test" (Pipe.verifyModule PhPostDefunc algRw)
  algFg <- findFn "algebra_test" algRw
  o3 <- assertEq "algebra_test folds all ExtCall/SymStrConcat/Field/Tag/Con away"
          ([0, 0, 0, 0], True, True)
          ([countOp OpExtCall algFg,
            countOp OpField algFg, countOp OpTag algFg, countOp OpCon algFg],
           algSt.folded >= 10, algSt.dced >= 15)
  (aPreT, _) <- evalVal algMod "algebra_test" [VBits W64 Signed 10, VBool True]  emptyHeap
  (aPostT, _) <- evalVal algRw  "algebra_test" [VBits W64 Signed 10, VBool True]  emptyHeap
  (aPreF, _) <- evalVal algMod "algebra_test" [VBits W64 Signed 10, VBool False] emptyHeap
  (aPostF, _) <- evalVal algRw  "algebra_test" [VBits W64 Signed 10, VBool False] emptyHeap
  o4 <- assertEq "differential Eval parity pre vs post Rewrite (algebra_test True & False)"
          (VBits W64 Signed 52, VBits W64 Signed 52, VBits W64 Signed 19, VBits W64 Signed 19)
          (aPreT, aPostT, aPreF, aPostF)

  -- 3. Rewrite: Scoped CSE + Memory-Barrier Heap-Read Eviction
  let cseMod = mkCseBarrierMod
  _ <- assertOk "verify pre-rewrite cse_barrier_test" (Pipe.verifyModule PhPostDefunc cseMod)
  let (cseRw, cseSt) = rewriteModuleWithStats cseMod
  _ <- assertOk "verify post-rewrite cse_barrier_test" (Pipe.verifyModule PhPostDefunc cseRw)
  cseFg <- findFn "cse_barrier_test" cseRw
  -- 2 Fields before barrier CSE into 1, 1 Field after OpStore barrier MUST survive => 2 Fields total!
  o5 <- assertEq "CSE deduplicates pre-barrier Field+ALU and preserves post-barrier Field"
          (2, 2, True)
          (countOp OpField cseFg, countOp OpAlu cseFg, cseSt.csed >= 2)

  -- 4. Rewrite: Miné DBM Zone Guard Elimination + differential Eval parity
  let zoneMod = mkZoneMod
  _ <- assertOk "verify pre-rewrite zone_guards_test" (Pipe.verifyModule PhPostDefunc zoneMod)
  let (zoneRw, zoneSt) = rewriteModuleWithStats zoneMod
  _ <- assertOk "verify post-rewrite zone_guards_test" (Pipe.verifyModule PhPostDefunc zoneRw)
  zoneFg <- findFn "zone_guards_test" zoneRw
  -- 7 original guards -> 6 eliminated (NonZero, InBounds, FitsByte, InRange[i,1,n], Finite, NonEmpty), 1 kept (InRange[i,2,n])!
  o6 <- assertEq "Zone eliminates all 6 redundant guards (NonZero/InBounds/FitsByte/InRange/Finite/NonEmpty) & keeps unproved guard"
          (6, 1) (zoneSt.guardsEliminated, countOp OpGuard zoneFg)
  (zPre1, _) <- evalVal zoneMod "zone_guards_test" [VBits W64 Signed 5, VBits W64 Signed 10, VBits W8 Unsigned 200] emptyHeap
  (zPost1, _) <- evalVal zoneRw  "zone_guards_test" [VBits W64 Signed 5, VBits W64 Signed 10, VBits W8 Unsigned 200] emptyHeap
  (zPre2, _) <- evalVal zoneMod "zone_guards_test" [VBits W64 Signed 0, VBits W64 Signed 10, VBits W8 Unsigned 7]   emptyHeap
  (zPost2, _) <- evalVal zoneRw  "zone_guards_test" [VBits W64 Signed 0, VBits W64 Signed 10, VBits W8 Unsigned 7]   emptyHeap
  o7 <- assertEq "differential Eval parity pre vs post Zone guard elimination"
          (VBits W64 Signed 205, VBits W64 Signed 205, VBits W64 Signed 0, VBits W64 Signed 0)
          (zPre1, zPost1, zPre2, zPost2)

  -- 5. Rewrite: Constant OpSwitch Folding & Constructor Eta
  let seMod = mkSwitchAndEtaMod
  _ <- assertOk "verify pre-rewrite switch_eta" (Pipe.verifyModule PhPostDefunc seMod)
  let (seRw, seSt) = rewriteModuleWithStats seMod
  _ <- assertOk "verify post-rewrite switch_eta" (Pipe.verifyModule PhPostDefunc seRw)
  swFg  <- findFn "const_switch" seRw
  etaFg <- findFn "con_eta" seRw
  o8 <- assertEq "const_switch folds switch+crashes away and con_eta eliminates OpCon"
          [1, 0, 0, 0]
          [seSt.switchesFolded, countOp OpSwitch swFg, countOp OpCrash swFg, countOp OpCon etaFg]
  (swV, _) <- evalVal seRw "const_switch" [] emptyHeap
  let (etaAddr, hEta) = allocCell 1 1 [VBits W64 Signed 99, VAtom 1 0] emptyHeap
  (etaPre, _)  <- evalVal seMod "con_eta" [VCell etaAddr] hEta
  (etaPost, _) <- evalVal seRw  "con_eta" [VCell etaAddr] hEta
  o9 <- assertEq "const_switch returns 42 and con_eta preserves exact list value"
          (VBits W64 Signed 42, VCell etaAddr, Right [99])
          (swV, etaPost, readListVal 10 hEta etaPost)

  -- 6. Borrow Inference + Perceus + Same-Region FBIP Reuse (`inc_hd`)
  let memMod = mkMemorySuiteMod
  let lt = computeLayouts memMod targetAppleM6
  _ <- assertOk "verify pre-memory suite" (Pipe.verifyModule PhPostDefunc memMod)
  let (memOut, memSt) = runMemoryPassWithStats memMod lt
  _ <- assertOk "verify post-memory suite (structural + types)" (Pipe.verifyModule PhPostMemory memOut)
  _ <- assertOk "verify ownership of every memory function" (Pipe.verifyModulePerceus PhPostMemory lt memOut)
  headFn  <- findFn "head_or_zero"  memOut
  callHFn <- findFn "call_head"     memOut
  incHdFn <- findFn "inc_hd"        memOut
  tailTFn <- findFn "tail_target"   memOut
  _ <- findFn "make_and_tail" memOut
  enumFn  <- findFn "pure_enum_id"  memOut
  o10 <- assertEq "BorrowInfer promotes read-only helpers, preserves FBIP inc_hd & TailCall target"
           (2, [(listTy, Borrow)], [(listTy, Borrow)], [(listTy, Owned)], [(listTy, Owned)])
           (memSt.borrowParams, headFn.params, callHFn.params, incHdFn.params, tailTFn.params)

  let reuseMasks = map (\n => case n.instr of InstReuse _ _ m => m; _ => 0)
                       (filter (\n => n.op == OpReuse) incHdFn.nodes)
  o11 <- assertEq "inc_hd emits 1 Reset + 1 Reuse with unchangedMask=2 (tail preserved) and 0 OpCon"
           ([1, 1, 0], [2])
           ([countOp OpReset incHdFn, countOp OpReuse incHdFn, countOp OpCon incHdFn], reuseMasks)

  o12 <- assertEq "pure_enum_id (maxCellBytes=0) emits 0 OpDup and 0 OpDrop"
           (0, 0) (countOp OpDup enumFn, countOp OpDrop enumFn)

  -- Differential Eval parity on `inc_hd` — UNIQUE cell (`Cons 41 Nil`): 0 new allocs, same addr!
  let (uAddr, hU0) = allocCell 1 1 [VBits W64 Signed 41, VAtom 1 0] emptyHeap
  let madeBefore = hU0.allocsMade
  (incPreU, hPreU)   <- evalVal memMod "inc_hd" [VCell uAddr] hU0
  (incPostU, hPostU) <- evalVal memOut "inc_hd" [VCell uAddr] hU0
  preListU  <- readListVal 10 hPreU  incPreU
  postListU <- readListVal 10 hPostU incPostU
  hPostUDropped <- assertOk "drop inc_hd unique result" (dropVal DropFull incPostU hPostU)
  o13 <- assertEq "inc_hd UNIQUE: differential parity [42], same addr reused, 0 new allocs, 0 leaks"
           ([42], [42], VCell uAddr, madeBefore, 0)
           (preListU, postListU, incPostU, hPostU.allocsMade, hPostUDropped.liveAllocCount)

  -- Differential Eval parity on `inc_hd` — SHARED cell (`rc = 2`, `Cons 41 Nil`): fresh cell, original intact, 0 leaks!
  let (sAddr, hS0) = allocCell 1 1 [VBits W64 Signed 41, VAtom 1 0] emptyHeap
  hS1 <- assertOk "dup shared input" (dupVal (VCell sAddr) hS0)
  (incPostS, hPostS) <- evalVal memOut "inc_hd" [VCell sAddr] hS1
  postListS <- readListVal 10 hPostS incPostS
  origListS <- readListVal 10 hPostS (VCell sAddr)
  hPostS1 <- assertOk "drop inc_hd shared result" (dropVal DropFull incPostS hPostS)
  hPostS2 <- assertOk "drop original shared input" (dropVal DropFull (VCell sAddr) hPostS1)
  o14 <- assertEq "inc_hd SHARED: fresh cell [42], original [41] intact, 0 leaks"
           ([42], [41], True, 0)
           (postListS, origListS, incPostS /= VCell sAddr, hPostS2.liveAllocCount)

  -- Differential Eval parity on `call_head` + `make_and_tail` (Borrow + Perceus + TailCall, 0 leaks!)
  (mtPre, _)     <- evalVal memMod "make_and_tail" [VBits W64 Signed 77] emptyHeap
  (mtPost, hMt)  <- evalVal memOut "make_and_tail" [VBits W64 Signed 77] emptyHeap
  let (chAddr, hCh0) = allocCell 1 1 [VBits W64 Signed 55, VAtom 1 0] emptyHeap
  (chPost, hCh1) <- evalVal memOut "call_head" [VCell chAddr] hCh0
  hCh2 <- assertOk "drop borrowed input after call_head" (dropVal DropFull (VCell chAddr) hCh1)
  o15 <- assertEq "make_and_tail + call_head differential Eval parity & 0 heap leaks"
           (VBits W64 Signed 77, VBits W64 Signed 77, 0, VBits W64 Signed 55, 0)
           (mtPre, mtPost, hMt.liveAllocCount, chPost, hCh2.liveAllocCount)

  -- 7. Cross-Region Switch-Arm FBIP Reuse (`maybe_inc`)
  let crMod = mkCrossRegionReuseMod
  let ltCr  = computeLayouts crMod targetAppleM6
  _ <- assertOk "verify pre-memory maybe_inc" (Pipe.verifyModule PhPostDefunc crMod)
  let (crOut, crSt) = runMemoryPassWithStats crMod ltCr
  _ <- assertOk "verify post-memory maybe_inc (structural + types)" (Pipe.verifyModule PhPostMemory crOut)
  _ <- assertOk "verifyPerceus maybe_inc (cross-region Reset/Reuse + DropMaybeToken)"
          (Pipe.verifyModulePerceus PhPostMemory ltCr crOut)
  crFn <- findFn "maybe_inc" crOut
  let maybeTokDrops = length (filter (\n => n.instr == InstDrop DropMaybeToken) crFn.nodes)
  o16 <- assertEq "maybe_inc emits cross-region Reset + Reuse + sibling Drop(MaybeToken)"
           [1, 1, 1, 0]
           [countOp OpReset crFn, countOp OpReuse crFn, maybeTokDrops, countOp OpCon crFn]

  -- Eval maybe_inc on flag=True (reuses in-place, 0 allocs!) AND flag=False (drops MaybeToken, 0 leaks!)
  let (c1Addr, hC1) = allocCell 1 1 [VBits W64 Signed 10, VAtom 1 0] emptyHeap
  let madeC1 = hC1.allocsMade
  (crTruePre, hCrTPre)   <- evalVal crMod "maybe_inc" [VCell c1Addr, VBool True]  hC1
  (crTruePost, hCrTPost) <- evalVal crOut "maybe_inc" [VCell c1Addr, VBool True]  hC1
  lCrTPre  <- readListVal 10 hCrTPre  crTruePre
  lCrTPost <- readListVal 10 hCrTPost crTruePost
  hCrTDrop <- assertOk "drop maybe_inc True result" (dropVal DropFull crTruePost hCrTPost)
  let (c2Addr, hC2) = allocCell 1 1 [VBits W64 Signed 10, VAtom 1 0] emptyHeap
  (crFalsePre, _)         <- evalVal crMod "maybe_inc" [VCell c2Addr, VBool False] hC2
  (crFalsePost, hCrFPost) <- evalVal crOut "maybe_inc" [VCell c2Addr, VBool False] hC2
  o17 <- assertEq "maybe_inc cross-region flag=True: parity [11], same addr reused, 0 allocs, 0 leaks"
           ([11], [11], VCell c1Addr, madeC1, 0)
           (lCrTPre, lCrTPost, crTruePost, hCrTPost.allocsMade, hCrTDrop.liveAllocCount)
  o18 <- assertEq "maybe_inc cross-region flag=False: parity Nil, DropMaybeToken frees token (0 leaks)"
           (VAtom 1 0, VAtom 1 0, 0)
           (crFalsePre, crFalsePost, hCrFPost.liveAllocCount)

  traverse_ (\n => traverse_ (checkViews n) [ReturnView,PackViews,TailView]) ([1..16] ++ [32])
  let views = "PASS: shared views preserve every owner and repeated transfer"
  Right [o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, views]
