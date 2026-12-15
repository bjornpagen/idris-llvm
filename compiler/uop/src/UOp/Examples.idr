-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed source, ownership and frame programs for the kernel contracts.
module UOp.Examples

import Data.List.Elem
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types

%default total

||| Shared schema for examples: sum#1 = `List Int64` (`Nil | Cons Int64 List`).
public export
exampleTypeEnv : TypeEnv
exampleTypeEnv = MkTypeEnv
  [ MkSumMeta 1 [[], [TInt W64 Signed, TSum 1]] False ]

||| Shared closure-family environment for pre-defunc examples: closure#0 : Int64 -> Int64.
public export
exampleClosEnv : ClosEnv
exampleClosEnv = [MkClosSig [(TInt W64 Signed, Borrow)] (TInt W64 Signed)]

loc0 : Loc
loc0 = MkLoc "Example.idr" 1 1

-- Hello world + exact guarded exit

public export
fnHello : FnGraph
fnHello = MkFnGraph "hello" TUnit 0
  [bindNode 0 TStr 0 [] (InstConst (CStr "hello\n")),
   allocatedNode 1 TUnit 0 [0] (InstExtCall (BuiltinCall SymIoPutStr)),
   (mkTermNode 2 0 [1] InstReturn).node]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [1] 2]

public export
fnExitGuarded : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostFrames
fnExitGuarded = MkTypedFn "exit_guarded" [(TInt W64 Signed, Borrow)] TUnit $
  SGuard GuardFitsByte CrashExitStatusOutOfRange loc0 (TInt W64 Signed) [] Here NilV $
    SLet (ECast CastTrunc Here (TInt W8 Unsigned)) $
    SExtCall SymExit (ConsV Here NilV) $
    TReturn Here

-- Unforgeable Perceus FBIP `RESET` + `REUSE` (zero `CastBitcast`!)

public export
fnUpdateHeadFBIP : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostMemory
fnUpdateHeadFBIP = MkTypedFn "update_head_fbip"
  [(TSum 1, Owned), (TInt W64 Signed, Borrow)] (TSum 1) $
  -- ctx = [cell(0), newVal(1)]
  SReset Here $
  -- ctx = [tok(0), cell(1), newVal(2)]
  SLet (EConst (CAtom 1 0)) $
  -- ctx = [nil(0), tok(1), cell(2), newVal(3)]
  SReuse (There Here) 1 1 0 [TInt W64 Signed, TSum 1]
    (ConsV (There (There (There Here))) (ConsV Here NilV)) $
  TReturn Here

-- Clean TRMC across rejoin (`keepOdd`) using `SHoleRoot`/`SHoleField`/`SHoleFill`/`SHoleTake`
--    Zero `CHole`, zero `FieldHoleAddr`, zero dummy `idx = 0`!

public export
fnKeepOddTRMC : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostTRMC
fnKeepOddTRMC = MkTypedFn "keep_odd_trmc" [(TSum 1, Borrow)] (TSum 1) $
  -- ctx: [xs(0)]
  SLet (EConst (CBits W64 Signed 1)) $
  -- ctx: [one(0), xs(1)]
  SHoleRoot (TSum 1) $
  -- ctx: [rootSlot(0), one(1), xs(2)]
  SLoop [(TSum 1, Borrow), (THolePtr (TSum 1), Owned)]
    (ConsV (There (There Here)) (ConsV Here NilV))
    -- loop body ctx: [cur(0), dst(1), rootSlot(2), one(3), xs(4)]
    ( SLet (ETag Here) $
      -- ctx: [tag(0), cur(1), dst(2), rootSlot(3), one(4), xs(5)]
      TSwitch Here
        [ (0,
            SLet (EConst (CAtom 1 0)) $
            -- [nil(0), tag(1), cur(2), dst(3), rootSlot(4), one(5), xs(6)]
            SHoleFill (There (There (There Here))) Here $
            SHoleTake (TSum 1) (There (There (There (There Here)))) $
            TReturn Here)
        ]
        ( SLet (EFieldVal 1 1 0 (TInt W64 Signed) (There Here)) $
          -- [x(0), tag(1), cur(2), dst(3), rootSlot(4), one(5), xs(6)]
          SLet (EFieldVal 1 1 1 (TSum 1) (There (There Here))) $
          -- [tail(0), x(1), tag(2), cur(3), dst(4), rootSlot(5), one(6), xs(7)]
          SLet (EConst (CBits W64 Signed 2)) $
          -- [two(0), tail(1), x(2), tag(3), cur(4), dst(5), rootSlot(6), one(7), xs(8)]
          SGuard GuardNonZero CrashDivisionByZero loc0 (TInt W64 Signed) [] Here NilV $
            -- [two_nz(0), two(1), tail(2), x(3), tag(4), cur(5), dst(6), rootSlot(7), one(8), xs(9)]
            SLet (EAluDiv AluEuclidMod (TInt W64 Signed) (There (There (There Here))) Here) $
            -- [rem(0), two_nz(1), two(2), tail(3), x(4), tag(5), cur(6), dst(7), rootSlot(8), one(9), xs(10)]
            SLet (EAluBin AluEq Here (There (There (There (There (There (There (There (There (There Here))))))))) TBool) $
            -- [isOdd(0), rem(1), two_nz(2), two(3), tail(4), x(5), tag(6), cur(7), dst(8), rootSlot(9), one(10), xs(11)]
            TSwitch Here
              [ (1,
                  -- Allocate Cons(x, HOLE), fill *dst = cell, extract nextDst = hole.field#1(cell)
                  SCon 1 1 [TInt W64 Signed, TSum 1]
                    (FIVal (There (There (There (There (There Here))))) (FIHole (TSum 1) FINil)) $
                  -- [cell(0), isOdd(1), rem(2), two_nz(3), two(4), tail(5), x(6), tag(7), cur(8), dst(9), rootSlot(10), one(11), xs(12)]
                  SHoleFill (There (There (There (There (There (There (There (There (There Here))))))))) Here $
                  SHoleField 1 1 1 (TSum 1) Here $
                  -- [nextDst(0), cell(1), isOdd(2), rem(3), two_nz(4), two(5), tail(6), x(7), tag(8), cur(9), dst(10), rootSlot(11), one(12), xs(13)]
                  TJumpLoop LHere
                    (ConsV (There (There (There (There (There (There Here))))))
                      (ConsV Here NilV)))
              ]
              ( TJumpLoop LHere
                  (ConsV (There (There (There (There Here))))
                    (ConsV (There (There (There (There (There (There (There (There Here)))))))) NilV)) ) ) )

-- Linear array swap via Load + Load + Store + Store

public export
fnSwapLArray : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostMemory
fnSwapLArray = MkTypedFn "swap_larray"
  [(TLArray 1 (TInt W64 Signed), Owned), (TInt W64 Signed, Borrow), (TInt W64 Signed, Borrow)]
  (TLArray 1 (TInt W64 Signed)) $
  -- ctx = [arr(0), i(1), j(2)]
  SLoad (TInt W64 Signed) (ConsV Here (ConsV (There Here) NilV)) $
  -- ctx = [vi(0), arr(1), i(2), j(3)]
  SLoad (TInt W64 Signed) (ConsV (There Here) (ConsV (There (There (There Here))) NilV)) $
  -- ctx = [vj(0), vi(1), arr(2), i(3), j(4)]
  SStore (ConsV (There (There Here)) (ConsV (There (There (There Here))) (ConsV Here NilV))) $
  SStore (ConsV (There (There Here)) (ConsV (There (There (There (There Here)))) (ConsV (There Here) NilV))) $
  TReturn (There (There Here))

-- Pull-array `ARRAY_BUILD` (Vect rank) + strided `ARRAY_VIEW` + `ARRAY_INDEX`

public export
fnBuildDoubled : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostDefunc
fnBuildDoubled = MkTypedFn "build_doubled" [(TInt W64 Signed, Borrow)] (TArray 1 (TInt W64 Signed)) $
  SArrayBuild {elemTy = TInt W64 Signed} (TArray 1 (TInt W64 Signed)) [Here]
    ( SLet (EAluBin AluAdd Here Here (TInt W64 Signed)) $
      TReturn Here ) $
  TReturn Here

public export
fnStridedViewLookup : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostDefunc
fnStridedViewLookup = MkTypedFn "strided_view_lookup"
  [(TArray 1 (TInt W64 Signed), Borrow), (TInt W64 Signed, Borrow)] (TInt W64 Signed) $
  -- View starting at offset 1, extent 3, stride 2: picks indices 1, 3, 5!
  SLet (EConst (CBits W64 Signed 1)) $
  SLet (EConst (CBits W64 Signed 3)) $
  SLet (EConst (CBits W64 Signed 2)) $
  -- ctx = [stride=2(0), ext=3(1), off=1(2), arr(3), i(4)]
  SLet (EArrayView (TInt W64 Signed) (There (There (There Here))) 1 (There (There Here)) [There Here] [Here]) $
  -- ctx = [view(0), stride(1), ext(2), off(3), arr(4), i(5)]
  SLet (EArrayIndex (TInt W64 Signed) Here [There (There (There (There (There Here))))]) $
  TReturn Here

-- Memo, before suspension closure conversion

public export
fnMemo : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPreDefunc
fnMemo = MkTypedFn "delayed_add" [(TInt W64 Signed, Borrow)] (TInt W64 Signed) $
  SMemoDelay (TInt W64 Signed) False [TInt W64 Signed] (ConsV Here NilV)
    ( SLet (EConst (CBits W64 Signed 10)) $
      SLet (EAluBin AluAdd Here (There Here) (TInt W64 Signed)) $
      TReturn Here ) $
  SMemoForce (TInt W64 Signed) Here $
  TReturn Here

-- Linear 4-word string builder via typed `SExtCall SymStrPut*`

public export
fnBuildGreeting : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostMemory
fnBuildGreeting = MkTypedFn "build_greeting" [(TInt W64 Signed, Borrow)] TStr $
  SAlloc AllocBuilder NilV TBuilder $
  SLet (EConst (CStr "count=")) $
  SLet (EConst (CStr "!")) $
  -- ctx = ["!"(0), "count="(1), bld0(2), n(3)]
  SExtCall SymStrPutS (ConsV (There (There Here)) (ConsV (There Here) NilV)) $
  -- ctx = [bld1(0), "!"(1), "count="(2), bld0(3), n(4)]
  SExtCall SymStrPutI (ConsV Here (ConsV (There (There (There (There Here)))) NilV)) $
  -- ctx = [bld2(0), bld1(1), "!"(2), "count="(3), bld0(4), n(5)]
  SExtCall SymStrPutS (ConsV Here (ConsV (There (There Here)) NilV)) $
  SExtCall SymStrFreeze (ConsV Here NilV) $
  TReturn Here

-- Scoped hash-consing + IEEE-754 `-0.0` vs `+0.0` distinctness + non-consed CON

public export
fnScopedConsDemo : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostDefunc
fnScopedConsDemo = MkTypedFn "scoped_cons_demo"
  [(TInt W64 Signed, Borrow), (TBool, Borrow)] (TInt W64 Signed) $
  -- Same-scope `x + 1` twice -> MUST cons to 1 ALU node
  SLet (EConst (CBits W64 Signed 1)) $
  SLet (EAluBin AluAdd (There Here) Here (TInt W64 Signed)) $
  SLet (EAluBin AluAdd (There (There Here)) (There Here) (TInt W64 Signed)) $
  -- IEEE-754 `+0.0` and `-0.0` MUST stay 2 distinct CONST nodes!
  SLet (EConst (CF64 f64PosZeroBits)) $
  SLet (EConst (CF64 f64NegZeroBits)) $
  -- Same-scope identical CON twice -> MUST stay 2 distinct CON nodes!
  SLet (EConst (CAtom 1 0)) $
  SCon 1 1 [TInt W64 Signed, TSum 1] (FIVal (There (There (There (There (There (There Here)))))) (FIVal Here FINil)) $
  SCon 1 1 [TInt W64 Signed, TSum 1] (FIVal (There (There (There (There (There (There (There Here))))))) (FIVal (There Here) FINil)) $
  -- ctx = [c2(0), c1(1), nil(2), nz(3), pz(4), a2(5), a1(6), one(7), x(8), flag(9)]
  TSwitch (There (There (There (There (There (There (There (There (There Here)))))))))
    [ (1,
        SLet (EConst (CBits W64 Signed 7)) $
        SLet (EAluBin AluAdd (There (There (There (There (There (There (There (There (There Here))))))))) Here (TInt W64 Signed)) $
        TReturn Here)
    ]
    ( SLet (EConst (CBits W64 Signed 7)) $
      SLet (EAluBin AluAdd (There (There (There (There (There (There (There (There (There Here))))))))) Here (TInt W64 Signed)) $
      TReturn Here )

-- Atomic `ARRAY_UPDATE` using unforgeable `SReset` + `SReuse` (0 allocs!)

public export
fnArrayUpdateInPlace : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostMemory
fnArrayUpdateInPlace = MkTypedFn "array_update_inplace"
  [(TLArray 1 (TSum 1), Owned), (TInt W64 Signed, Borrow)] (TLArray 1 (TSum 1)) $
  SArrayUpdate (TSum 1) Here (There Here)
    -- Isolated region ctx = [oldElem(0)]
    ( SLet (EFieldVal 1 1 0 (TInt W64 Signed) Here) $
      -- [x(0), oldElem(1)]
      SLet (EConst (CBits W64 Signed 100)) $
      -- [100(0), x(1), oldElem(2)]
      SLet (EAluBin AluAdd (There Here) Here (TInt W64 Signed)) $
      -- [x+100(0), 100(1), x(2), oldElem(3)]
      SLet (EConst (CAtom 1 0)) $
      -- [nil(0), x+100(1), 100(2), x(3), oldElem(4)]
      SReset (There (There (There (There Here)))) $
      -- [tok(0), nil(1), x+100(2), 100(3), x(4), oldElem(5)]
      SReuse Here 1 1 0 [TInt W64 Signed, TSum 1]
        (ConsV (There (There Here)) (ConsV (There Here) NilV)) $
      TReturn Here ) $
  TReturn Here

-- `REDUCE(AcAdd)` + `EXCHANGE` + explicit `DROP`

public export
fnReduceSum : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostArrays
fnReduceSum = MkTypedFn "reduce_sum" [(TInt W64 Signed, Borrow)] (TInt W64 Signed) $
  SLet (EConst (CBits W64 Signed 0)) $
  SReduce (MkScalarStep AcAdd (TInt W64 Signed) ReduceInt) fpContractStrict (There Here) Here (TReturn Here) $
  TReturn Here

public export
fnExchangeSlot : FnGraph
fnExchangeSlot = MkFnGraph "exchange_slot" (TLArray 1 (TSum 1)) 0
  [bindNode 3 (TSum 1) 0 [0, 1, 2] (InstExchange ScopeDevice CacheDefault),
   bindNode 4 TUnit 0 [3] (InstDrop DropFull),
   (mkTermNode 5 0 [0] InstReturn).node]
  [MkRegionNode 0 Nothing RgnFnBody
    [MkBlockArg 0 (TLArray 1 (TSum 1)) Owned,
     MkBlockArg 1 (TInt W64 Signed) Borrow,
     MkBlockArg 2 (TSum 1) Owned] [] [3, 4] 5]

-- LIFO `FRAME_OP` push / store / load / pop (post-Frames)

public export
fnFrameRoundtrip : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostFrames
fnFrameRoundtrip = MkTypedFn "frame_roundtrip" [(TInt W64 Signed, Borrow)] (TInt W64 Signed) $
  SFrameOp FramePush 16 (TInt W64 Signed) NilV $
  SFrameOp FrameFieldStore 8 TUnit (ConsV Here (ConsV (There Here) NilV)) $
  SFrameOp FrameFieldLoad 8 (TInt W64 Signed) (ConsV (There Here) NilV) $
  SFrameOp FramePop 16 TUnit NilV $
  TReturn (There Here)

-- Pre-defunc `LAMBDA` + `APPLY` closure capture

public export
fnLambdaCapture : TypedFn UOp.Examples.exampleTypeEnv [] UOp.Examples.exampleClosEnv PhPreDefunc
fnLambdaCapture = MkTypedFn "lambda_capture"
  [(TInt W64 Signed, Borrow), (TInt W64 Signed, Borrow)] (TInt W64 Signed) $
  -- Capture x (Here), take arg y, return y + x
  SLambda 0 [TInt W64 Signed] [(TInt W64 Signed, Borrow)] (TInt W64 Signed) (ConsV Here NilV)
    ( SLet (EAluBin AluAdd Here (There Here) (TInt W64 Signed)) $
      TReturn Here ) $
  -- ctx = [clos(0), x(1), y(2)]
  SApply Here [(TInt W64 Signed, Borrow)] (TInt W64 Signed) (ConsV (There (There Here)) NilV) $
  TReturn Here

-- Constant-foldable + dead-pure-binding + constant-switch function

public export
fnConstFoldTarget : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostFrames
fnConstFoldTarget = MkTypedFn "const_fold_target" [(TInt W64 Signed, Borrow)] (TInt W64 Signed) $
  SLet (EConst (CBits W64 Signed 20)) $
  SLet (EConst (CBits W64 Signed 22)) $
  SLet (EAluBin AluAdd (There Here) Here (TInt W64 Signed)) $
  -- Dead pure computation that must be eliminated
  SLet (EAluBin AluMul Here Here (TInt W64 Signed)) $
  SLet (EConst (CBool True)) $
  TSwitch Here
    [ (1, TReturn (There (There Here))) ]
    ( TReturn (There (There (There (There (There Here))))) )

-- `SBarrier` must flush cached heap reads (`FIELD` before/after stay 2 distinct nodes)

public export
fnBarrierNoStaleField : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostFrames
fnBarrierNoStaleField = MkTypedFn "barrier_no_stale_field" [(TSum 1, Borrow)] (TInt W64 Signed) $
  SLet (EFieldVal 1 1 0 (TInt W64 Signed) Here) $
  SBarrier ScopeDevice $
  SLet (EFieldVal 1 1 0 (TInt W64 Signed) (There Here)) $
  SLet (EAluBin AluAdd (There Here) Here (TInt W64 Signed)) $
  TReturn Here

-- Isolated regions (`SLambda`, `SMemoDelay`, `SArrayUpdate`) MUST NOT
--     hash-cons pure constants to outer-region `UOpId`s (`ErrIsolationBreach`).

public export
fnIsolatedOuterConst : TypedFn UOp.Examples.exampleTypeEnv [] UOp.Examples.exampleClosEnv PhPreDefunc
fnIsolatedOuterConst = MkTypedFn "isolated_outer_const" [(TInt W64 Signed, Borrow)] (TInt W64 Signed) $
  -- Outer scope binds `const 10` BEFORE entering isolated `SLambda` & `SMemoDelay` that also use `const 10`!
  SLet (EConst (CBits W64 Signed 10)) $
  SLambda 0 [] [(TInt W64 Signed, Borrow)] (TInt W64 Signed) NilV
    ( SLet (EConst (CBits W64 Signed 10)) $
      SLet (EAluBin AluAdd Here (There Here) (TInt W64 Signed)) $
      TReturn Here ) $
  SMemoDelay (TInt W64 Signed) False [] NilV
    ( SLet (EConst (CBits W64 Signed 10)) $
      TReturn Here ) $
  -- ctx = [memo(0), lam(1), ten(2), x(3)]
  SMemoForce (TInt W64 Signed) Here $
  -- ctx = [tenM(0), memo(1), lam(2), ten(3), x(4)]
  SApply (There (There Here)) [(TInt W64 Signed, Borrow)] (TInt W64 Signed) (ConsV (There (There (There (There Here)))) NilV) $
  -- ctx = [xPlus10(0), tenM(1), memo(2), lam(3), ten(4), x(5)]
  SLet (EAluBin AluAdd Here (There Here) (TInt W64 Signed)) $
  -- ctx = [xPlus20(0), xPlus10(1), tenM(2), memo(3), lam(4), ten(5), x(6)]
  SLet (EAluBin AluAdd Here (There (There (There (There (There Here))))) (TInt W64 Signed)) $
  TReturn Here

-- Structured region ops (`SRange`, `SReduce`) MUST flush cached heap reads
--     both on child entry and after completion (no stale `OpField` reuse).

public export
fnRangeNoStaleField : TypedFn UOp.Examples.exampleTypeEnv [] [] PhPostFrames
fnRangeNoStaleField = MkTypedFn "range_no_stale_field" [(TSum 1, Borrow), (TInt W64 Signed, Borrow)] (TInt W64 Signed) $
  SLet (EFieldVal 1 1 0 (TInt W64 Signed) Here) $
  SRange AxisLoop (There (There Here))
    ( SLet (EFieldVal 1 1 0 (TInt W64 Signed) (There (There Here))) $
      SLet (EConst CUnit) $
      TReturn Here ) $
  SLet (EFieldVal 1 1 0 (TInt W64 Signed) (There Here)) $
  SLet (EAluBin AluAdd (There Here) Here (TInt W64 Signed)) $
  TReturn Here
