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

fnSigsOf : UIRModule -> List FnSig
fnSigsOf m = map (\fg => MkFnSig fg.fnName fg.params fg.retTy) m.fns

verifyMod : Phase -> UIRModule -> Either VerifyError ()
verifyMod ph m = go m.fns
  where
    tenv : TypeEnv
    tenv = moduleTypeEnv m

    sigs : List FnSig
    sigs = fnSigsOf m

    go : List FnGraph -> Either VerifyError ()
    go [] = Right ()
    go (fg :: rest) = do
      _ <- verifyFn ph tenv sigs fg
      go rest

verifyModPerceus : Phase -> UIRModule -> Either OwnershipError ()
verifyModPerceus ph m = go m.fns
  where
    sigs : List FnSig
    sigs = fnSigsOf m

    go : List FnGraph -> Either OwnershipError ()
    go [] = Right ()
    go (fg :: rest) = do
      verifyPerceus ph sigs fg
      go rest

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
        [ MkUOpNode 0  OpParam     0 i64Ty 0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam     0 TBool 0 [] (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpConst     0 i64Ty 0 [] (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 3  OpConst     0 i64Ty 0 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 4  OpAlu       0 i64Ty 0 [0, 2] (ArgAlu AluAdd)        -- x + 0
        , MkUOpNode 5  OpAlu       0 i64Ty 0 [4, 3] (ArgAlu AluMul)        -- (x + 0) * 1
        , MkUOpNode 6  OpAlu       0 i64Ty 0 [0, 2] (ArgAlu AluMul)        -- x * 0
        , MkUOpNode 7  OpAlu       0 i64Ty 0 [5, 6] (ArgAlu AluAdd)        -- x + 0
        , MkUOpNode 8  OpCast      0 i64Ty 0 [0]    (ArgCast CastBitcast)  -- same-ty cast => x
        , MkUOpNode 9  OpConst     0 listTy 0 []    (ArgConst (CAtom 1 0))
        , MkUOpNode 10 OpCon       0 listTy 0 [7, 9] (ArgCon 1 1 0)
        , MkUOpNode 11 OpField     0 i64Ty 0 [10]   (ArgField 1 1 0)       -- Field(Con) => x
        , MkUOpNode 12 OpTag       0 u32Ty 0 [10]   ArgNone                -- Tag(Con) => 1u32
        , MkUOpNode 13 OpCast      0 i64Ty 0 [12]   (ArgCast CastZExt)     -- 1i64
        , MkUOpNode 14 OpConst     0 TBig  0 []     (ArgConst (CBig (-7)))
        , MkUOpNode 15 OpExtCall   0 TBig  0 [14]   (ArgExtSym (symId SymNatFromBig) "") -- 0
        , MkUOpNode 16 OpConst     0 TBig  0 []     (ArgConst (CBig 6))
        , MkUOpNode 17 OpConst     0 TBig  0 []     (ArgConst (CBig 7))
        , MkUOpNode 18 OpExtCall   0 TBig  0 [16, 17] (ArgExtSym (symId SymBigMul) "")   -- 42
        , MkUOpNode 19 OpExtCall   0 TBig  0 [15, 18] (ArgExtSym (symId SymBigAdd) "")   -- 42
        , MkUOpNode 20 OpExtCall   0 i64Ty 0 [19]     (ArgExtSym (symId SymBigToInt) "") -- 42i64
        , MkUOpNode 21 OpConst     0 TStr  0 []     (ArgConst (CStr ""))
        , MkUOpNode 22 OpConst     0 TStr  0 []     (ArgConst (CStr "hi"))
        , MkUOpNode 23 OpConst     0 TStr  0 []     (ArgConst (CStr " "))
        , MkUOpNode 24 OpConst     0 TStr  0 []     (ArgConst (CStr "idris"))
        , MkUOpNode 25 OpStrConcat 0 TStr  0 [21, 22, 23, 24, 21] ArgNone                -- "hi idris"
        , MkUOpNode 26 OpExtCall   0 i64Ty 0 [25]   (ArgExtSym (symId SymStrLength) "")  -- 8i64
        , MkUOpNode 27 OpAlu       0 TBool 0 [1]    (ArgAlu AluNot)
        , MkUOpNode 28 OpAlu       0 TBool 0 [27]   (ArgAlu AluNot)        -- Not(Not cond) => cond
        , MkUOpNode 29 OpAlu       0 i64Ty 0 [11, 20] (ArgAlu AluAdd)      -- x + 42
        , MkUOpNode 30 OpAlu       0 i64Ty 0 [8, 13]  (ArgAlu AluAdd)      -- x + 1
        , MkUOpNode 31 OpAlu       0 i64Ty 0 [30, 26] (ArgAlu AluAdd)      -- x + 9
        , MkUOpNode 32 OpWhere     0 i64Ty 0 [28, 29, 31] ArgNone
        , MkUOpNode 33 OpReturn    0 TUnit 0 [32]   ArgNone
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
        [ MkUOpNode 0  OpParam  0 listTy 0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam  0 refTy  0 [] (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpField  0 i64Ty  0 [0] (ArgField 1 1 0)
        , MkUOpNode 3  OpField  0 i64Ty  0 [0] (ArgField 1 1 0) -- duplicate before barrier -> CSE!
        , MkUOpNode 4  OpAlu    0 i64Ty  0 [2, 3] (ArgAlu AluAdd)
        , MkUOpNode 5  OpAlu    0 i64Ty  0 [2, 3] (ArgAlu AluAdd) -- duplicate ALU -> CSE!
        , MkUOpNode 6  OpStore  0 TUnit  0 [1, 4] (ArgStore StoreRaw) -- memory barrier!
        , MkUOpNode 7  OpField  0 i64Ty  0 [0] (ArgField 1 1 0) -- AFTER barrier -> MUST survive!
        , MkUOpNode 8  OpAlu    0 i64Ty  0 [5, 7] (ArgAlu AluAdd)
        , MkUOpNode 9  OpReturn 0 TUnit  0 [8] ArgNone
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
        [ MkUOpNode 0  OpParam  0 i64Ty 0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1  OpParam  0 i64Ty 0 [] (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpParam  0 u8Ty  0 [] (ArgParamSlot 2 Borrow)
        , MkUOpNode 3  OpConst  0 i64Ty 0 [] (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 4  OpAlu    0 TBool 0 [0, 3] (ArgAlu AluEq)   -- i == 0
        , MkUOpNode 5  OpSwitch 0 TUnit 0 [4]    (ArgSwitch [(1, 1)] 2)
        -- Rgn 1: i == 0
        , MkUOpNode 6  OpReturn 0 TUnit 1 [3] ArgNone
        -- Rgn 2: i /= 0
        , MkUOpNode 7  OpGuard  0 i64Ty 2 [0]    (ArgGuard GuardNonZero CrashDivisionByZero loc0)
        , MkUOpNode 8  OpAlu    0 TBool 2 [3, 7] (ArgAlu AluSLe)  -- 0 <= i
        , MkUOpNode 9  OpSwitch 0 TUnit 2 [8]    (ArgSwitch [(1, 3)] 4)
        -- Rgn 4: i < 0
        , MkUOpNode 10 OpConst  0 i64Ty 4 [] (ArgConst (CBits W64 Signed 2))
        , MkUOpNode 11 OpReturn 0 TUnit 4 [10] ArgNone
        -- Rgn 3: 0 <= i
        , MkUOpNode 12 OpAlu    0 TBool 3 [7, 1] (ArgAlu AluSLt)  -- i < n
        , MkUOpNode 13 OpSwitch 0 TUnit 3 [12]   (ArgSwitch [(1, 5)] 6)
        -- Rgn 6: i >= n
        , MkUOpNode 14 OpConst  0 i64Ty 6 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 15 OpReturn 0 TUnit 6 [14] ArgNone
        -- Rgn 5: 0 <= i && i < n
        , MkUOpNode 16 OpGuard  0 i64Ty 5 [7, 1] (ArgGuard GuardInBounds CrashIndexOutOfBounds loc0)
        , MkUOpNode 17 OpCast   0 i64Ty 5 [2]    (ArgCast CastZExt) -- zext(u8) in [0, 255]
        , MkUOpNode 18 OpGuard  0 i64Ty 5 [17]   (ArgGuard GuardFitsByte CrashExitStatusOutOfRange loc0)
        , MkUOpNode 19 OpConst  0 i64Ty 5 []     (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 20 OpGuard  0 i64Ty 5 [16, 19, 1] (ArgGuard GuardInRange CrashIndexOutOfBounds loc0) -- 0<=i, i+1<=n => ELIMINATED!
        , MkUOpNode 21 OpConst  0 i64Ty 5 []     (ArgConst (CBits W64 Signed 2))
        , MkUOpNode 22 OpGuard  0 i64Ty 5 [16, 21, 1] (ArgGuard GuardInRange CrashIndexOutOfBounds loc0) -- i+2<=n NOT implied => KEPT!
        , MkUOpNode 23 OpConst  0 TF64  5 []     (ArgConst (CF64 0x3FF0000000000000)) -- 1.0 finite
        , MkUOpNode 24 OpGuard  0 TF64  5 [23]   (ArgGuard GuardFinite CrashNonFiniteCast loc0) -- ELIMINATED!
        , MkUOpNode 25 OpConst  0 TStr  5 []     (ArgConst (CStr "ok"))
        , MkUOpNode 26 OpGuard  0 TStr  5 [25]   (ArgGuard GuardNonEmpty CrashHeadOfEmptyString loc0) -- ELIMINATED!
        , MkUOpNode 27 OpAlu    0 i64Ty 5 [22, 18] (ArgAlu AluAdd)
        , MkUOpNode 28 OpReturn 0 TUnit 5 [27] ArgNone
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
        [ MkUOpNode 0 OpConst  0 i64Ty 0 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 1 OpSwitch 0 TUnit 0 [0] (ArgSwitch [(0, 1), (1, 2)] 3)
        , MkUOpNode 2 OpCrash  0 TUnit 1 [] (ArgCrash CrashDivisionByZero loc0)
        , MkUOpNode 3 OpConst  0 i64Ty 2 [] (ArgConst (CBits W64 Signed 42))
        , MkUOpNode 4 OpReturn 0 TUnit 2 [3] ArgNone
        , MkUOpNode 5 OpCrash  0 TUnit 3 [] (ArgCrash CrashDivisionByZero loc0)
        ]
      swFg = MkFnGraph "const_switch" [] i64Ty 0 swNodes
               [ MkRegionNode 0 Nothing  RgnFnBody    [] [] 1
               , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] 2
               , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] 4
               , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] 5 ]
      etaNodes : List UOpNode =
        [ MkUOpNode 0 OpParam  0 listTy 0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpField  0 i64Ty  0 [0] (ArgField 1 1 0)
        , MkUOpNode 2 OpField  0 listTy 0 [0] (ArgField 1 1 1)
        , MkUOpNode 3 OpCon    0 listTy 0 [1, 2] (ArgCon 1 1 0) -- eta => 0!
        , MkUOpNode 4 OpReturn 0 TUnit  0 [3] ArgNone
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
        [ MkUOpNode 0 OpParam  0 listTy 0 [] (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpTag    0 u32Ty  0 [0] ArgNone
        , MkUOpNode 2 OpSwitch 0 TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        , MkUOpNode 3 OpConst  0 i64Ty  1 [] (ArgConst (CBits W64 Signed 0))
        , MkUOpNode 4 OpReturn 0 TUnit  1 [3] ArgNone
        , MkUOpNode 5 OpField  0 i64Ty  2 [0] (ArgField 1 1 0)
        , MkUOpNode 6 OpReturn 0 TUnit  2 [5] ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1] 2
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []  4
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [5] 6 ]
  -- 2. call_head(xs)
      callHeadFg = MkFnGraph "call_head" [(listTy, Owned)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 listTy 0 [] (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpCall   0 i64Ty  0 [0] (ArgCall 0 "head_or_zero")
        , MkUOpNode 2 OpReturn 0 TUnit  0 [1] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [1] 2 ]
  -- 3. inc_hd(xs): pre-memory IR (zero manual Dup/Drop/Reset/Reuse!)
      incHdFg = MkFnGraph "inc_hd" [(listTy, Owned)] listTy 0
        [ MkUOpNode 0 OpParam  0 listTy 0 [] (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpTag    0 u32Ty  0 [0] ArgNone
        , MkUOpNode 2 OpSwitch 0 TUnit  0 [1] (ArgSwitch [(0, 1)] 2)
        -- Arm 1 (Nil): return Nil
        , MkUOpNode 3 OpConst  0 listTy 1 [] (ArgConst (CAtom 1 0))
        , MkUOpNode 4 OpReturn 0 TUnit  1 [3] ArgNone
        -- Arm 2 (Cons): extract h, tl; return Cons(h + 1, tl)
        , MkUOpNode 5 OpField  0 i64Ty  2 [0] (ArgField 1 1 0)
        , MkUOpNode 6 OpField  0 listTy 2 [0] (ArgField 1 1 1)
        , MkUOpNode 7 OpConst  0 i64Ty  2 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 8 OpAlu    0 i64Ty  2 [5, 7] (ArgAlu AluAdd)
        , MkUOpNode 9 OpCon    0 listTy 2 [8, 6] (ArgCon 1 1 0)
        , MkUOpNode 10 OpReturn 0 TUnit 2 [9] ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0] [1] 2
        , MkRegionNode 1 (Just 0) RgnSwitchArm []  []  4
        , MkRegionNode 2 (Just 0) RgnSwitchArm []  [5, 6, 9] 10 ]
  -- 4. tail_target(xs) + make_and_tail(v)
      tailTargetFg = MkFnGraph "tail_target" [(listTy, Owned)] i64Ty 0
        [ MkUOpNode 0 OpParam  0 listTy 0 [] (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpField  0 i64Ty  0 [0] (ArgField 1 1 0)
        , MkUOpNode 2 OpReturn 0 TUnit  0 [1] ArgNone
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [1] 2 ]
      makeAndTailFg = MkFnGraph "make_and_tail" [(i64Ty, Borrow)] i64Ty 0
        [ MkUOpNode 0 OpParam    0 i64Ty  0 [] (ArgParamSlot 0 Borrow)
        , MkUOpNode 1 OpConst    0 listTy 0 [] (ArgConst (CAtom 1 0))
        , MkUOpNode 2 OpCon      0 listTy 0 [0, 1] (ArgCon 1 1 0)
        , MkUOpNode 3 OpTailCall 0 TUnit  0 [2] (ArgCall 3 "tail_target")
        ]
        [ MkRegionNode 0 Nothing RgnFnBody [0] [2] 3 ]
  -- 5. pure_enum_id(b : Owned Bool) -> Bool (pure-atom sumId=2 => 0 Dup, 0 Drop!)
      enumFg = MkFnGraph "pure_enum_id" [(TSum 2, Owned)] (TSum 2) 0
        [ MkUOpNode 0 OpParam  0 (TSum 2) 0 [] (ArgParamSlot 0 Owned)
        , MkUOpNode 1 OpReturn 0 TUnit    0 [0] ArgNone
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
        [ MkUOpNode 0  OpParam  0 listTy 0 [] (ArgParamSlot 0 Owned)
        , MkUOpNode 1  OpParam  0 TBool  0 [] (ArgParamSlot 1 Borrow)
        , MkUOpNode 2  OpField  0 i64Ty  0 [0] (ArgField 1 1 0)
        , MkUOpNode 3  OpField  0 listTy 0 [0] (ArgField 1 1 1)
        , MkUOpNode 4  OpSwitch 0 TUnit  0 [1] (ArgSwitch [(1, 1)] 2)
        -- Arm 1 (flag = True): rebuild Cons(h + 1, tl)
        , MkUOpNode 5  OpConst  0 i64Ty  1 [] (ArgConst (CBits W64 Signed 1))
        , MkUOpNode 6  OpAlu    0 i64Ty  1 [2, 5] (ArgAlu AluAdd)
        , MkUOpNode 7  OpCon    0 listTy 1 [6, 3] (ArgCon 1 1 0)
        , MkUOpNode 8  OpReturn 0 TUnit  1 [7] ArgNone
        -- Arm 2 (flag = False): return Nil (sibling arm gets DropMaybeToken!)
        , MkUOpNode 9  OpConst  0 listTy 2 [] (ArgConst (CAtom 1 0))
        , MkUOpNode 10 OpReturn 0 TUnit  2 [9] ArgNone
        ]
        [ MkRegionNode 0 Nothing  RgnFnBody    [0, 1] [2, 3] 4
        , MkRegionNode 1 (Just 0) RgnSwitchArm []     [7]    8
        , MkRegionNode 2 (Just 0) RgnSwitchArm []     []     10 ]
  in MkUIRModule "maybe_inc" listSums [fg]

public export
runOptAndMemorySuite : Either String (List String)
runOptAndMemorySuite = do
  -- 1. BuiltinSym ADT bijection & zero-string resolution
  let allOk = all (\s => symFromId (symId s) == Just s) allBuiltinSyms
  o1 <- assertEq "BuiltinSym 109-ctor wire ID bijection & coreExtSyms count"
          (True, 109, 109) (allOk, length allBuiltinSyms, length coreExtSyms)
  o2 <- assertEq "resolveBuiltinSym resolves strictly by ID with empty name (zero strings)"
          (Just SymBigAdd, Just SymNatFromBig, Just SymShardFork)
          (resolveBuiltinSym (symId SymBigAdd) "",
           resolveBuiltinSym (symId SymNatFromBig) "",
           resolveBuiltinSym (symId SymShardFork) "")

  -- 2. Rewrite: Algebra + Field(Con) + Tag(Con) + BuiltinSym folding + StrConcat + Eval parity
  let algMod = mkAlgebraMod
  _ <- assertOk "verify pre-rewrite algebra_test" (verifyMod PhPostDefunc algMod)
  let (algRw, algSt) = rewriteModuleWithStats algMod
  _ <- assertOk "verify post-rewrite algebra_test" (verifyMod PhPostDefunc algRw)
  algFg <- findFn "algebra_test" algRw
  o3 <- assertEq "algebra_test folds all ExtCall/StrConcat/Field/Tag/Con away"
          ([0, 0, 0, 0, 0], True, True)
          ([countOp OpExtCall algFg, countOp OpStrConcat algFg,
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
  _ <- assertOk "verify pre-rewrite cse_barrier_test" (verifyMod PhPostDefunc cseMod)
  let (cseRw, cseSt) = rewriteModuleWithStats cseMod
  _ <- assertOk "verify post-rewrite cse_barrier_test" (verifyMod PhPostDefunc cseRw)
  cseFg <- findFn "cse_barrier_test" cseRw
  -- 2 Fields before barrier CSE into 1, 1 Field after OpStore barrier MUST survive => 2 Fields total!
  o5 <- assertEq "CSE deduplicates pre-barrier Field+ALU and preserves post-barrier Field"
          (2, 2, True)
          (countOp OpField cseFg, countOp OpAlu cseFg, cseSt.csed >= 2)

  -- 4. Rewrite: Miné DBM Zone Guard Elimination + differential Eval parity
  let zoneMod = mkZoneMod
  _ <- assertOk "verify pre-rewrite zone_guards_test" (verifyMod PhPostDefunc zoneMod)
  let (zoneRw, zoneSt) = rewriteModuleWithStats zoneMod
  _ <- assertOk "verify post-rewrite zone_guards_test" (verifyMod PhPostDefunc zoneRw)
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
  _ <- assertOk "verify pre-rewrite switch_eta" (verifyMod PhPostDefunc seMod)
  let (seRw, seSt) = rewriteModuleWithStats seMod
  _ <- assertOk "verify post-rewrite switch_eta" (verifyMod PhPostDefunc seRw)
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
  _ <- assertOk "verify pre-memory suite" (verifyMod PhPostDefunc memMod)
  let (memOut, memSt) = runMemoryPassWithStats memMod lt
  _ <- assertOk "verify post-memory suite (structural + types)" (verifyMod PhPostMemory memOut)
  -- Check Perceus linear ownership on all List-typed functions (note: pure_enum_id uses Bool, maxCellBytes=0)
  let sigsMem = fnSigsOf memOut
  headFn  <- findFn "head_or_zero"  memOut
  callHFn <- findFn "call_head"     memOut
  incHdFn <- findFn "inc_hd"        memOut
  tailTFn <- findFn "tail_target"   memOut
  mkTailF <- findFn "make_and_tail" memOut
  enumFn  <- findFn "pure_enum_id"  memOut
  _ <- assertOk "verifyPerceus head_or_zero"  (verifyPerceus PhPostMemory sigsMem headFn)
  _ <- assertOk "verifyPerceus call_head"     (verifyPerceus PhPostMemory sigsMem callHFn)
  _ <- assertOk "verifyPerceus inc_hd"        (verifyPerceus PhPostMemory sigsMem incHdFn)
  _ <- assertOk "verifyPerceus tail_target"   (verifyPerceus PhPostMemory sigsMem tailTFn)
  _ <- assertOk "verifyPerceus make_and_tail" (verifyPerceus PhPostMemory sigsMem mkTailF)

  o10 <- assertEq "BorrowInfer promotes read-only helpers, preserves FBIP inc_hd & TailCall target"
           (2, [(listTy, Borrow)], [(listTy, Borrow)], [(listTy, Owned)], [(listTy, Owned)])
           (memSt.borrowParams, headFn.params, callHFn.params, incHdFn.params, tailTFn.params)

  let reuseMasks = map (\n => case n.arg of ArgReuse _ _ m => m; _ => 0)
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
  _ <- assertOk "verify pre-memory maybe_inc" (verifyMod PhPostDefunc crMod)
  let (crOut, crSt) = runMemoryPassWithStats crMod ltCr
  _ <- assertOk "verify post-memory maybe_inc (structural + types)" (verifyMod PhPostMemory crOut)
  _ <- assertOk "verifyPerceus maybe_inc (cross-region Reset/Reuse + DropMaybeToken)"
          (verifyModPerceus PhPostMemory crOut)
  crFn <- findFn "maybe_inc" crOut
  let maybeTokDrops = length (filter (\n => n.op == OpDrop && n.arg == ArgDrop DropMaybeToken) crFn.nodes)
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

  Right [o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18]
