-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scalar selection is part of the scoped rewrite. Check the resulting
||| program against its arithmetic, observation and scheduling contracts.
module UOp.Pass.Test.Rewrite

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Eval
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Op
import UOp.Pass.OptNotes
import UOp.Pass.Rewrite
import UOp.Pass.Test.Pipeline
import UOp.Pass.Test.Sweep.Clients.Occurrences
import UOp.Props
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total

i64, u64, u8 : Ty
i64 = TInt W64 Signed
u64 = TInt W64 Unsigned
u8 = TInt W8 Unsigned

int : Integer -> Val
int x = mkVBits W64 Signed x

lit : UOpId -> Integer -> UOpNode
lit u x = mkConstNode u 0 (CBits W64 Signed (maskBits W64 x))

export
alu : UOpId -> Ty -> (op : AluOp) -> (args : List UOpId) ->
      {auto 0 ok : aluArity op = length args} -> UOpNode
alu u t op args {ok} = bindNode u t 0 args (InstAlu op) {arity = ok}

export
select : UOpId -> Ty -> UOpId -> UOpId -> UOpId -> UOpNode
select u t c x y = bindNode u t 0 [c,x,y] InstWhere

export
body : String -> List Ty -> Ty -> List UOpId -> List UOpNode -> UOpId -> FnGraph
body name params r stmts nodes value =
  let args = zipWith (\i,t => MkBlockArg (idAt i) t Borrow) [0..length params] params
      term = idAt (length args + length nodes)
  in MkFnGraph 0 name r 0 (nodes ++ [(mkTermNode term 0 [value] InstReturn).node])
       [MkRegionNode 0 Nothing RgnFnBody args [] stmts term]

export
checked : HwTarget -> FnGraph -> Tested FnGraph
checked hw fg = do
  done <- probeSimplify hw (moduleOf fg.fnId [] [] [fg])
  let [result] = done.simplified.fns | _ => Left (Broken (fg.fnName ++ " lost function"))
  pure result

export
count : FnGraph -> Instruction -> Nat
count g ins = length (filter (\n => n.instr == ins) g.nodes)

export
result : FnGraph -> List Val -> Tested Val
result g args = map fst (evalFn (moduleOf g.fnId [] [] [g]) g.fnName args emptyHeap)

export
returns : FnGraph -> List Val -> Val -> Tested ()
returns g args wanted = result g args >>= expect (g.fnName ++ show args) wanted

edges : List (Integer, Integer)
edges = [(0,0), (1,-1), (-3,12), (42,-17), (9223372036854775807,-9223372036854775808)]

arithmetic : FnGraph -> (Integer -> Integer -> Integer) -> Tested ()
arithmetic g f = traverse_ (\(x,y) => returns g [int x,int y] (int (f x y))) edges

-- FMA changes the number of roundings. The target's price does not
-- authorize either contracting an ordinary sum or splitting an explicit FMA.
rounding : Tested ()
rounding = traverse_ forTarget [targetAppleM6, targetWasm64]
  where
    forTarget : HwTarget -> Tested ()
    forTarget hw = do
      let ternary = body "rounding" [TF64,TF64,TF64] TF64 []
      fused <- checked hw (ternary [alu 3 TF64 AluFma [0,1,2]] 3)
      expect "explicit FMA lost its single rounding" True (count fused (InstAlu AluFma) == 1)
      for_ [(3,2),(2,3)] $ \(x,y) => do
        separate <- checked hw (ternary [alu 3 TF64 AluFMul [0,1], alu 4 TF64 AluFAdd [x,y]] 4)
        expect "unauthorized contraction" True (count separate (InstAlu AluFma) == 0 &&
          count separate (InstAlu AluFMul) == 1 && count separate (InstAlu AluFAdd) == 1)

algebra : Tested ()
algebra = do
  g <- checked targetAppleM6 (body "cancel" [i64,i64] i64 []
    [lit 2 5, lit 3 (-5), lit 4 0, alu 5 i64 AluAdd [0,2], alu 6 i64 AluAdd [5,3],
     alu 7 i64 AluMul [0,4], alu 8 i64 AluAdd [6,7], alu 9 i64 AluXor [1,1],
     alu 10 i64 AluSub [8,9], alu 11 i64 AluNeg [1], alu 12 i64 AluNeg [11],
     alu 13 i64 AluAdd [10,12]] 13)
  arithmetic g (+)
  expect "uncancelled integer work" True (count g (InstAlu AluAdd) == 1 &&
    all (\op => count g (InstAlu op) == 0) [AluMul,AluSub,AluNeg,AluXor])
  stable <- checked targetAppleM6 g
  expect "normal form was rewritten" True (g == stable)
  bits <- checked targetAppleM6 (body "absorb" [i64,i64] i64 []
    [alu 2 i64 AluBitNot [0], alu 3 i64 AluBitNot [1], alu 4 i64 AluAnd [2,3],
     alu 5 i64 AluOr [0,1], alu 6 i64 AluAnd [0,5], alu 7 i64 AluAdd [4,6]] 7)
  expect "absorption or De Morgan missed" True (count bits (InstAlu AluBitNot) == 1 &&
    count bits (InstAlu AluAnd) == 0)
  arithmetic bits (\x,y => x - 1 - bitOr W64 x y)

strength : Tested ()
strength = do
  let pair = body "strength" [i64,i64] i64 []
  chain <- checked targetAppleM6 (pair
    [lit 2 2, lit 3 4, alu 4 i64 AluMul [0,2], alu 5 i64 AluMul [4,3]] 5)
  factors <- checked targetAppleM6 (pair
    [lit 2 3, lit 3 5, alu 4 i64 AluMul [0,2], alu 5 i64 AluMul [0,3],
     alu 6 i64 AluAdd [4,5]] 6)
  for_ [chain,factors] $ \g => do
    arithmetic g (\x,_ => x*8)
    expect "constant multiply remained" True (count g (InstAlu AluMul) == 0 && count g (InstAlu AluShlS) > 0)
  shared <- checked targetAppleM6 (pair
    [lit 2 1, lit 3 5, alu 4 i64 AluAdd [0,2], alu 5 i64 AluMul [4,3], alu 6 i64 AluAdd [4,5]] 6)
  arithmetic shared (\x,_ => (x+1)*6)
  expect "shared producer lost" True (count shared (InstAlu AluMul) == 0 && count shared (InstAlu AluShlS) == 1)

choices : Tested ()
choices = do
  let pair = body "minmax" [i64,i64] i64 []
  g <- checked targetAppleM6 (pair
    [alu 2 TBool AluSLt [0,1], select 3 i64 2 0 1, select 4 i64 2 1 0, alu 5 i64 AluSub [4,3]] 5)
  arithmetic g (\x,y => max x y - min x y)
  expect "signed min/max" True (count g InstWhere == 0 && count g (InstAlu AluMin) == 1 &&
    count g (InstAlu AluMax) == 1)
  low <- checked targetAppleM6 (body "unsigned" [u64,u64] u64 []
    [alu 2 TBool AluULe [0,1], select 3 u64 2 0 1] 3)
  expect "unsigned min" True (count low InstWhere == 0 && count low (InstAlu AluMin) == 1)
  let unsigned = mkVBits W64 Unsigned
  returns low [unsigned (-1), unsigned 7] (unsigned 7)
  rev <- checked targetAppleM6 (body "flip" [TBool,i64,i64] i64 []
    [alu 3 TBool AluNot [0], select 4 i64 3 1 2] 4)
  expect "inverted choice" True (count rev (InstAlu AluNot) == 0)
  for_ [True, False] $ \c => returns rev [(_ ** VBool c),int 7,int 8] (int (if c then 8 else 7))
  -- Q5 pure second-round wakeup: `Where [Not b, False, True] -> Not (Not b) -> b`, `b == b -> True`
  woke <- checked targetAppleM6 (body "wakeup" [TBool] TBool []
    [mkConstNode 1 0 (CBool False), mkConstNode 2 0 (CBool True),
     alu 3 TBool AluNot [0], select 4 TBool 3 1 2, alu 5 TBool AluEq [0, 4]] 5)
  expect "second-round pure wakeup missed" True
    (count woke InstWhere == 0 && count woke (InstAlu AluNot) == 0 && count woke (InstAlu AluEq) == 0)
  for_ [True, False] $ \c => returns woke [(_ ** VBool c)] (_ ** VBool True)
  let bitChoice = \bit,k => checked targetAppleM6 (body "bit" [u8] u64 []
        [mkConstNode 1 0 (CBits W8 Unsigned k), mkConstNode 2 0 (CBits W8 Unsigned 0),
         bit, alu 4 TBool AluNe [3,2],
         mkConstNode 5 0 (CBits W64 Unsigned 1), mkConstNode 6 0 (CBits W64 Unsigned 0),
         select 7 u64 4 5 6] 7)
  lsb <- bitChoice (alu 3 u8 AluAnd [0,1]) 1
  msb <- bitChoice (alu 3 u8 AluShrU [0,1]) 7
  many <- bitChoice (alu 3 u8 AluAnd [0,1]) 3
  for_ [lsb,msb] $ \g => expect "single bit widening" True
    (count g InstWhere == 0 && count g (InstCast CastZExt) == 1)
  for_ [0..255] $ \x => do
    let arg = [mkVBits W8 Unsigned x]
    returns lsb arg (unsigned (mod x 2))
    returns msb arg (unsigned (div x 128))
    returns many arg (unsigned (if mod x 4 == 0 then 0 else 1))

-- A store invalidates every projected value. A mutable load is itself
-- scheduled, even if two successive reads have the same address.
0 writesEvict : (sc : ScopeStack) -> (n : UOpNode) -> isHeapReadOp n.op = True ->
                (instrInvalidatesHeapReads InstStore = True,
                 instrInvalidatesHeapReads (InstHole HoleTake) = True,
                 lookupCse (barrierHeapReads sc) n = Nothing)
writesEvict sc n read = (Refl, Refl, barrierEvictsHeapCse sc n read)

memory : Tested ()
memory = do
  g <- checked targetAppleM6 (body "store" [i64,i64] i64 [2,3,4,6,7]
    [bindNode 2 (TIORef i64) 0 [0] (InstAlloc AllocIORef),
     bindNode 3 i64 0 [2] InstLoad, bindNode 4 i64 0 [2] InstLoad,
     alu 5 i64 AluAdd [0,1], bindNode 6 TUnit 0 [2,5] InstStore,
     bindNode 7 i64 0 [2] InstLoad, alu 8 i64 AluAdd [0,1],
     alu 9 i64 AluAdd [3,4], alu 10 i64 AluAdd [9,7], alu 11 i64 AluAdd [10,8]] 11)
  arithmetic g (\x,y => 4*x + 2*y)
  expect "mutable observations or pure common value lost" True
    (count g InstLoad == 3 && count g InstStore == 1 && count g (InstAlu AluAdd) == 4)

strict : Tested ()
strict = do
  let prints : Nat -> Nat -> UOpNode
      prints u i = bindNode (idAt u) TUnit 0 [idAt i] (InstExtCall (BuiltinCall SymIoPutS))
      doubled = body "doubled" [i64] i64 [65] (map (\i => alu (idAt (S i)) i64 AluAdd [idAt i, idAt i]) [0 .. 63] ++ [prints 65 63]) 64
      chained = body "chained" [i64] i64 (map (\i => idAt (8000 + i)) [1 .. 8000])
        (map (\i => alu (idAt (S i)) i64 AluAdd [idAt i, 0]) [0 .. 7999] ++ map (\i => prints (8000 + i) 8000) [1 .. 8000]) 8000
  -- If every statement worked the chain out again, this would outlast the run's limit.
  returns chained [int 1] (int 8001)
  OutReturned end h <- pure (runFn 128 [] doubled [int 1] emptyHeap) | _ => Left (Broken "doubling must return")
  _ <- expect "64 doublings, each computed once" (int 0, ["-9223372036854775808"]) (end, heapStdout h)
  g <- checked targetAppleM6 (body "guard" [i64,i64] i64 [2]
    [bindNode 2 i64 0 [1] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "rate" 4 7)),
     alu 3 i64 AluEuclidDiv [0,2], lit 4 0, alu 5 i64 AluMul [3,4]] 5)
  returns g [int 10,int 2] (int 0)
  let wide = body "big guard" [TBig] TBig [1] [bindNode 1 TBig 0 [0] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "rate" 4 7))] 1
      nonzero = (TBig ** VBig 18446744073709551616)
  returns wide [nonzero] nonzero
  for_ [(g, [int 10,int 0]), (wide, [(TBig ** VBig 0)])] $ \(fg,args) => case runFn 128 [fg] fg args emptyHeap of
    OutCrashed CrashDivisionByZero (MkLoc "rate" 4 7) _ => Right ()
    _ => Left (Broken "absorbing zero discarded the divisor guard or moved its failure")

-- Shared-DAG discardability: `x(i+1) = mul xi xi`, build
-- pair [y, x_N], project field 0. Must stay linear in the DAG (no 2^N rewalk,
-- no magic depth 64) and refuse discarding an undroppable floating ancestor.
buildMulChain : Nat -> Nat -> UOpId -> (List UOpNode, UOpId)
buildMulChain Z _ cur = ([], cur)
buildMulChain (S k) nextId cur =
  let nid = idAt nextId
      nd = alu nid i64 AluMul [cur, cur]
      (rest, top) = buildMulChain k (S nextId) nid
  in (nd :: rest, top)

mkSharedPairFn : Nat -> Bool -> FnGraph
mkSharedPairFn depth undroppable =
  let args = [MkBlockArg 0 i64 Borrow, MkBlockArg 1 i64 Borrow]
      (prefixNodes, prefixStmts, startIdx, seed) =
        if undroppable
          then ( [ bindNode 2 i64 0 [1] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "shared" 1 1))
                 , lit 3 10
                 , alu 4 i64 AluEuclidDiv [3, 2] ]
               , [idAt 2]
               , the Nat 5
               , idAt 4 )
          else ([], [], the Nat 2, idAt 1)
      (mulNodes, top) = buildMulChain depth startIdx seed
      pairId = idAt (startIdx + depth)
      projId = idAt (S (startIdx + depth))
      termId = idAt (S (S (startIdx + depth)))
      pairNd = bindNode pairId (TSum 0) 0 [0, top] (InstCon 0 0 FreshCell)
      projNd = bindNode projId i64 0 [pairId] (InstField 0 0 0)
      termNd = (mkTermNode termId 0 [projId] InstReturn).node
  in MkFnGraph 0 ("shared_discard_" ++ show depth ++ if undroppable then "_crash" else "_pure") i64 0
       (prefixNodes ++ mulNodes ++ [pairNd, projNd, termNd])
       [MkRegionNode 0 Nothing RgnFnBody args [] (prefixStmts ++ [pairId, projId]) termId]

iterSq : Nat -> Integer -> Integer
iterSq Z x = maskBits W64 x
iterSq (S k) x =
  let m = maskBits W64 x
  in iterSq k (maskBits W64 (m * m))

mkSharedIoLeafPairFn : Nat -> FnGraph
mkSharedIoLeafPairFn depth =
  let args = [MkBlockArg 0 i64 Borrow, MkBlockArg 1 i64 Borrow]
      msgId = idAt 2; prtId = idAt 3
      msgNd = mkConstNode msgId 0 (CStr "leaf")
      prtNd = bindNode prtId TUnit 0 [msgId] (InstExtCall (BuiltinCall SymIoPutStr))
      (mulNodes, top) = buildMulChain depth 4 (idAt 1)
      pairId = idAt (4 + depth)
      projId = idAt (S (4 + depth))
      termId = idAt (S (S (4 + depth)))
      pairNd = bindNode pairId (TSum 0) 0 [0, top] (InstCon 0 0 FreshCell)
      projNd = bindNode projId i64 0 [pairId] (InstField 0 0 0)
      termNd = (mkTermNode termId 0 [projId] InstReturn).node
  in MkFnGraph 0 ("shared_io_leaf_" ++ show depth) i64 0
       (msgNd :: prtNd :: mulNodes ++ [pairNd, projNd, termNd])
       [MkRegionNode 0 Nothing RgnFnBody args [] [prtId, pairId, projId] termId]

mkSharedDistinctUseFn : Nat -> FnGraph
mkSharedDistinctUseFn depth =
  let args = [MkBlockArg 0 i64 Borrow, MkBlockArg 1 i64 Borrow]
      (mulNodes, top) = buildMulChain depth 2 (idAt 1)
      pairId = idAt (2 + depth)
      projId = idAt (S (2 + depth))
      sumId = idAt (S (S (2 + depth)))
      termId = idAt (S (S (S (2 + depth))))
      pairNd = bindNode pairId (TSum 0) 0 [0, top] (InstCon 0 0 FreshCell)
      projNd = bindNode projId i64 0 [pairId] (InstField 0 0 0)
      sumNd = alu sumId i64 AluAdd [projId, top]
      termNd = (mkTermNode termId 0 [sumId] InstReturn).node
  in MkFnGraph 0 ("shared_distinct_use_" ++ show depth) i64 0
       (mulNodes ++ [pairNd, projNd, sumNd, termNd])
       [MkRegionNode 0 Nothing RgnFnBody args [] [pairId, projId] termId]

sharedDiscard : Tested ()
sharedDiscard = do
  for_ [8, 16, 65] $ \depth => do
    let fg = mkSharedPairFn depth False
    done <- probeSimplify targetAppleM6 (moduleOf 0 [(0, [[i64, i64]])] [] [fg])
    let [out] = done.simplified.fns | _ => Left (Broken (fg.fnName ++ " lost function"))
    expect (fg.fnName ++ " drops shared pure chain and pair projection") True
      (count out (InstField 0 0 0) == 0 && count out (InstCon 0 0 FreshCell) == 0 && count out (InstAlu AluMul) == 0)
    res <- map fst (evalFn done.simplified out.fnName [int 42, int 3] emptyHeap)
    expect (fg.fnName ++ " preserves projected value") (int 42) res
  for_ [8, 16, 65] $ \depth => do
    let fg = mkSharedPairFn depth True
    done <- probeSimplify targetAppleM6 (moduleOf 0 [(0, [[i64, i64]])] [] [fg])
    let [out] = done.simplified.fns | _ => Left (Broken (fg.fnName ++ " lost function"))
    expect (fg.fnName ++ " keeps undroppable shared crash chain") True
      (count out (InstField 0 0 0) == 1 && count out (InstCon 0 0 FreshCell) == 1 && count out (InstAlu AluEuclidDiv) == 1)
    case runFn 512 done.simplified.fns out [int 42, int 0] emptyHeap of
      OutCrashed CrashDivisionByZero (MkLoc "shared" 1 1) _ => Right ()
      _ => Left (Broken (fg.fnName ++ " lost eager division-by-zero crash"))
    case runFn 512 done.simplified.fns out [int 42, int 2] emptyHeap of
      OutReturned val _ => expect (fg.fnName ++ " preserves return value when nonzero") (int 42) val
      _ => Left (Broken (fg.fnName ++ " did not return when divisor nonzero"))
  for_ [16, 65] $ \depth => do
    let fg = mkSharedIoLeafPairFn depth
    done <- probeSimplify targetAppleM6 (moduleOf 0 [(0, [[i64, i64]])] [] [fg])
    let [out] = done.simplified.fns | _ => Left (Broken (fg.fnName ++ " lost function"))
    expect (fg.fnName ++ " drops pair/muls while keeping scheduled IO leaf") True
      (count out (InstField 0 0 0) == 0 && count out (InstCon 0 0 FreshCell) == 0 &&
       count out (InstAlu AluMul) == 0 && count out (InstExtCall (BuiltinCall SymIoPutStr)) == 1)
    case runFn 512 done.simplified.fns out [int 42, int 3] emptyHeap of
      OutReturned val h => do
        _ <- expect (fg.fnName ++ " preserves value") (int 42) val
        expect (fg.fnName ++ " preserves IO leaf") ["leaf"] (heapStdout h)
      _ => Left (Broken (fg.fnName ++ " did not return"))
  let distFg = mkSharedDistinctUseFn 16
  distDone <- probeSimplify targetAppleM6 (moduleOf 0 [(0, [[i64, i64]])] [] [distFg])
  let [distOut] = distDone.simplified.fns | _ => Left (Broken (distFg.fnName ++ " lost function"))
  expect "shared distinct-use drops pair/proj and keeps 16 muls" True
    (count distOut (InstField 0 0 0) == 0 && count distOut (InstCon 0 0 FreshCell) == 0 &&
     count distOut (InstAlu AluMul) == 16)
  distRes <- map fst (evalFn distDone.simplified distOut.fnName [int 42, int 3] emptyHeap)
  expect "shared distinct-use value" (int (42 + iterSq 16 3)) distRes
  -- Pure rewrites/peepholes must also refuse dropping an undroppable floating operand (O(arity) pureDone guard).
  let mulZero = body "mul_zero_crash" [i64, i64] i64 [2]
        [bindNode 2 i64 0 [1] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "mz" 1 1)),
         lit 3 10, alu 4 i64 AluEuclidDiv [3, 2], lit 5 0, alu 6 i64 AluMul [4, 5]] 6
      absorbCrash = body "absorb_crash" [i64, i64] i64 [2]
        [bindNode 2 i64 0 [1] (InstGuard GuardNonZero CrashDivisionByZero (MkLoc "ab" 2 1)),
         lit 3 10, alu 4 i64 AluEuclidDiv [3, 2], alu 5 i64 AluOr [0, 4], alu 6 i64 AluAnd [0, 5]] 6
  for_ (the (List (FnGraph, String, Nat)) [(mulZero, "mz", 1), (absorbCrash, "ab", 2)]) $ \(fg, lbl, ln) => do
    done <- probeSimplify targetAppleM6 (moduleOf 0 [] [] [fg])
    let [out] = done.simplified.fns | _ => Left (Broken (fg.fnName ++ " lost function"))
    expect (fg.fnName ++ " keeps undroppable floating division") True (count out (InstAlu AluEuclidDiv) == 1)
    case runFn 128 done.simplified.fns out [int 7, int 0] emptyHeap of
      OutCrashed CrashDivisionByZero (MkLoc l k 1) _ =>
        expect (fg.fnName ++ " keeps crash site") (lbl, ln) (l, k)
      _ => Left (Broken (fg.fnName ++ " lost eager division-by-zero crash"))

splitAndPermissionControls : Tested ()
splitAndPermissionControls = do
  -- 1. Non-commutative equal-typed scalar split + untouched helper
  let splitEntry = MkFnGraph (idAt 0) "split_entry" i64 0
        [ bindNode 2 (TSum 0) 0 [0, 1] (InstCon 0 0 FreshCell)
        , (mkStmtNode 3 i64 0 [2] (InstCall (idAt 1)) {result = Refl}).node
        , (mkStmtNode 4 i64 0 [] (InstCall (idAt 2)) {result = Refl}).node
        , alu 5 i64 AluAdd [3, 4]
        , (mkTermNode 6 0 [5] InstReturn).node ]
        [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64 Borrow, MkBlockArg 1 i64 Borrow] [] [2, 3, 4] 6]
      splitWorker = MkFnGraph (idAt 1) "split_worker" i64 0
        [ bindNode 1 i64 0 [0] (InstField 0 0 0)
        , bindNode 2 i64 0 [0] (InstField 0 0 1)
        , alu 3 i64 AluSub [1, 2]
        , (mkTermNode 4 0 [3] InstReturn).node ]
        [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) Borrow] [] [1, 2] 4]
      splitHelper = MkFnGraph (idAt 2) "split_helper" i64 0
        [ lit 0 1
        , (mkTermNode 1 0 [0] InstReturn).node ]
        [MkRegionNode 0 Nothing RgnFnBody [] [] [] 1]
  spDone <- probeSimplify targetAppleM6 (moduleOf (idAt 0) [(0, [[i64, i64]])] [] [splitEntry, splitWorker, splitHelper])
  expect "scalar split applied once" True
    (spDone.splitStats.paramsSplit == 1 && spDone.splitStats.callsRewritten == 1)
  spRes1 <- map fst (evalFn spDone.simplified "split_entry" [int 10, int 3] emptyHeap)
  expect "split_entry(10,3)" (int 8) spRes1
  spRes2 <- map fst (evalFn spDone.simplified "split_entry" [int 3, int 10] emptyHeap)
  expect "split_entry(3,10)" (int (-6)) spRes2
  -- 2. Unused call to crashing callee (must stay observable)
  let crashCaller = MkFnGraph (idAt 0) "crash_caller" i64 0
        [ (mkStmtNode 0 TUnit 0 [] (InstCall (idAt 1)) {result = Refl}).node
        , lit 1 7
        , (mkTermNode 2 0 [1] InstReturn).node ]
        [MkRegionNode 0 Nothing RgnFnBody [] [] [0] 2]
      crashCallee = MkFnGraph (idAt 1) "crash_callee" TUnit 0
        [ mkConstNode 0 0 (CStr "hit")
        , bindNode 1 TUnit 0 [0] (InstExtCall (BuiltinCall SymIoPutStr))
        , (mkTermNode 2 0 [] (InstCrash CrashPremiseFalse (MkLoc "perm" 9 1))).node ]
        [MkRegionNode 0 Nothing RgnFnBody [] [] [1] 2]
  crDone <- probeSimplify targetAppleM6 (moduleOf (idAt 0) [] [] [crashCaller, crashCallee])
  let Just outCrashCaller = find (\f => f.fnName == "crash_caller") crDone.simplified.fns
        | Nothing => Left (Broken "missing crash_caller")
  expect "unused crashing call retained" True (count outCrashCaller (InstCall (idAt 1)) == 1)
  case runFn 128 crDone.simplified.fns outCrashCaller [] emptyHeap of
    OutCrashed CrashPremiseFalse (MkLoc "perm" 9 1) h =>
      expect "crash_callee stdout" ["hit"] (heapStdout h)
    _ => Left (Broken "unused crashing call lost crash or location")
  -- 3. Impure call mutable-read barrier
  let barCaller = MkFnGraph (idAt 0) "barrier_caller" i64 0
        [ bindNode 1 (TIORef i64) 0 [0] (InstAlloc AllocIORef)
        , bindNode 2 i64 0 [1] InstLoad
        , (mkStmtNode 3 TUnit 0 [1] (InstCall (idAt 1)) {result = Refl}).node
        , bindNode 4 i64 0 [1] InstLoad
        , alu 5 i64 AluAdd [2, 4]
        , (mkTermNode 6 0 [5] InstReturn).node ]
        [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64 Borrow] [] [1, 2, 3, 4] 6]
      barBump = MkFnGraph (idAt 1) "barrier_bump" TUnit 0
        [ bindNode 1 i64 0 [0] InstLoad
        , lit 2 5
        , alu 3 i64 AluAdd [1, 2]
        , bindNode 4 TUnit 0 [0, 3] InstStore
        , (mkTermNode 5 0 [4] InstReturn).node ]
        [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TIORef i64) Borrow] [] [1, 4] 5]
  brDone <- probeSimplify targetAppleM6 (moduleOf (idAt 0) [] [] [barCaller, barBump])
  let Just outBarCaller = find (\f => f.fnName == "barrier_caller") brDone.simplified.fns
        | Nothing => Left (Broken "missing barrier_caller")
  expect "impure call separates mutable loads" True (count outBarCaller InstLoad == 2)
  brRes <- map fst (evalFn brDone.simplified "barrier_caller" [int 10] emptyHeap)
  expect "barrier_caller(10)" (int 25) brRes

export
runScalarSuite : Tested (List String)
runScalarSuite = for [("rounding",rounding), ("algebra",algebra), ("strength",strength),
                      ("choices",choices), ("memory",memory), ("strict",strict),
                      ("shared-discard", sharedDiscard),
                      ("split-perms-barriers", splitAndPermissionControls),
                      ("strict-rewrites", strictRewriteControls)] $ \(label,result) =>
  ("PASS: " ++ label) <$ result
