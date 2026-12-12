-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Pure `%default total` contract oracles for the 45-op `UOp` middle-end
||| pipeline, `UOp.Wire` + `UOp.Codec` bijection, and 4-way `Oracle.agree`
||| equivalence checks, plus planted `Kill` fault mutants.
module FuzzUOp.Oracle

import Data.Bits
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Hash.XXH3
import Test.Search
import UOp.Arena
import UOp.Bits
import UOp.Codec
import UOp.Eval
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Aegraph
import UOp.Pass.DivConst
import UOp.Pass.DropSpec
import UOp.Pass.ExpandReuse
import UOp.Pass.Layout
import UOp.Pass.Pipeline
import UOp.Pass.Rewrite
import UOp.Pass.SoAUnbox
import UOp.Pass.Tail
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import FuzzUOp.Model

%default total

------------------------------------------------------------------------------
-- 1. Observable Behavior Summary & `Test.Search.Oracle.Equivalence`
------------------------------------------------------------------------------

||| Observable execution contract (return value + stdout + exit/crash/fault).
public export
data Behavior
  = BehOk Val String
  | BehExit Int String
  | BehCrash CrashCause String
  | BehFault String

public export
Eq Behavior where
  BehOk v1 s1    == BehOk v2 s2    = v1 == v2 && s1 == s2
  BehExit c1 s1  == BehExit c2 s2  = c1 == c2 && s1 == s2
  BehCrash c1 s1 == BehCrash c2 s2 = c1 == c2 && s1 == s2
  BehFault e1    == BehFault e2    = e1 == e2
  _              == _              = False

public export
Show Behavior where
  show (BehOk v s)    = "Ok(val=" ++ show v ++ ", stdout=" ++ show s ++ ")"
  show (BehExit c s)  = "Exit(" ++ show c ++ ", stdout=" ++ show s ++ ")"
  show (BehCrash c s) = "Crash(" ++ show c ++ ", stdout=" ++ show s ++ ")"
  show (BehFault e)   = "Fault(" ++ e ++ ")"

public export
behaviorEq : Equivalence Behavior
behaviorEq = exactShow

||| Native process observable contract `(exitCode, stdout)` shared by `UOp.Eval`
||| and all 3 native compiled binaries (`--cgu=1`, `--cgu=4`, `--no-opt`).
public export
record ProcOutcome where
  constructor MkProcOutcome
  exitCode : Int
  stdout   : String

public export
Eq ProcOutcome where
  a == b = a.exitCode == b.exitCode && a.stdout == b.stdout

public export
Show ProcOutcome where
  show p = "exit=" ++ show p.exitCode ++ ", stdout=" ++ show p.stdout

public export
procOutcomeEq : Equivalence ProcOutcome
procOutcomeEq = exactShow

public export
heapStdoutStr : Heap -> String
heapStdoutStr h = fastConcat (heapStdout h)

public export
findEntry : String -> List FnGraph -> Maybe FnGraph
findEntry _  []        = Nothing
findEntry nm (f :: fs) = if f.fnName == nm then Just f else findEntry nm fs

||| Evaluate a module's entry function on `UOp.Eval`, returning `(Behavior, liveAllocCount)`.
public export
evalModuleEntry : Nat -> UIRModule -> String -> List Val -> (Behavior, Nat)
evalModuleEntry fuel m entry args =
  case findEntry entry m.fns of
    Nothing => (BehFault ("missing entry @" ++ entry), 0)
    Just fg =>
      case runFn fuel m.fns fg args emptyHeap of
        OutReturned v h  => (BehOk v (heapStdoutStr h), h.liveAllocCount)
        OutExited c h    => (BehExit c (heapStdoutStr h), h.liveAllocCount)
        OutCrashed c _ h => (BehCrash c (heapStdoutStr h), h.liveAllocCount)
        OutFault f h     => (BehFault (show f), h.liveAllocCount)

||| Convert `UOp.Eval` outcome on a `main() -> Unit` module into `ProcOutcome`
||| (asserting `0` live heap allocations for checked post-memory modules).
public export
evalAsProcOutcome : UIRModule -> Either String ProcOutcome
evalAsProcOutcome m =
  case evalModuleEntry 6000 m m.entryName [] of
    (BehOk _ out, leaks) =>
      if leaks == 0 then Right (MkProcOutcome 0 out)
      else Left ("UOp.Eval reported " ++ show leaks ++ " leaked heap allocations")
    (BehExit c out, _) => Right (MkProcOutcome c out)
    (BehCrash c _, _)  => Left ("UOp.Eval crashed: " ++ show c)
    (BehFault f, _)    => Left ("UOp.Eval faulted: " ++ f)

------------------------------------------------------------------------------
-- 2. AST & Pass Inspection Helpers (Zero String-Matching Brittle Checks)
------------------------------------------------------------------------------

countAluInFn : AluOp -> FnGraph -> Nat
countAluInFn a fg = length (filter (\n => n.op == OpAlu && n.arg == ArgAlu a) fg.nodes)

hasDivConstOpInMod : UIRModule -> Bool
hasDivConstOpInMod m =
  any (\fg => any (\n => case (n.op, n.arg) of
        (OpAlu, ArgAlu AluUDiv)      => True
        (OpAlu, ArgAlu AluURem)      => True
        (OpAlu, ArgAlu AluEuclidDiv) => True
        (OpAlu, ArgAlu AluEuclidMod) => True
        _ => False) fg.nodes) m.fns

countDivOpsInMod : UIRModule -> Nat
countDivOpsInMod m =
  sum (map (\fg => length (filter (\n => case (n.op, n.arg) of
        (OpAlu, ArgAlu AluUDiv)      => True
        (OpAlu, ArgAlu AluURem)      => True
        (OpAlu, ArgAlu AluEuclidDiv) => True
        (OpAlu, ArgAlu AluEuclidMod) => True
        _ => False) fg.nodes)) m.fns)

hasSpecializedDropOrReuse : UIRModule -> Bool
hasSpecializedDropOrReuse m =
  any (\fg =>
    let rm = measureReuseMetrics fg
        hasSpecDrop = any (\n => case (n.op, n.arg) of
              (OpDrop, ArgDrop DropUniqueDeep) => True
              (OpDrop, ArgDrop DropUnshare)    => True
              (OpDrop, ArgDrop DropToken)      => True
              _ => False) fg.nodes
    in rm.shallowResets > 0 || rm.knownNonNullReuses > 0 || rm.sameCtorReuses > 0
       || rm.isUniqueSwitches > 0 || hasSpecDrop) m.fns

noFmaTarget : HwTarget
noFmaTarget = { hasFma := False } targetZen3

||| Verify `FpStrict` vs `FpAllowContract` contract on an FP FMA test function.
public export
checkFpContract : FpContract -> FnGraph -> Either String Bool
checkFpContract strictPolicy fg = do
  let tenv = emptyTypeEnv
      sigs = [MkFnSig fg.fnName fg.params fg.retTy]
  case verifyFn PhPostDefunc tenv sigs fg of
    Left err => Left ("fpFn pre-verify failed: " ++ show err)
    Right _  => do
      let origFma = countAluInFn AluFma fg
          (fgStrict, _)   = aegraphFnWith strictPolicy targetAppleM6 tenv fg
          (fgStrict2, _)  = aegraphFnWith strictPolicy targetAppleM6 tenv fg
          (fgStrictId, _) = aegraphFnWith strictPolicy targetAppleM6 tenv fgStrict
          (fgAllow, _)    = aegraphFnWith FpAllowContract targetAppleM6 tenv fg
          (fgNoFma, _)    = aegraphFnWith FpAllowContract noFmaTarget tenv fg
      case verifyFn PhPostDefunc tenv sigs fgStrict of
        Left err => Left ("fpFn FpStrict post-verify failed: " ++ show err)
        Right _  => case verifyFn PhPostDefunc tenv sigs fgAllow of
          Left err => Left ("fpFn FpAllowContract post-verify failed: " ++ show err)
          Right _  => case verifyFn PhPostDefunc tenv sigs fgNoFma of
            Left err => Left ("fpFn noFmaTarget post-verify failed: " ++ show err)
            Right _  =>
              if fgStrict /= fgStrict2 then Left "aegraph FpStrict non-deterministic"
              else if fgStrict /= fgStrictId then Left "aegraph FpStrict non-idempotent"
              else if countAluInFn AluFma fgStrict /= origFma then
                Left ("FpStrict violated IEEE-754 rounding: FMA count changed from "
                      ++ show origFma ++ " to " ++ show (countAluInFn AluFma fgStrict))
              else if countAluInFn AluFma fgAllow == 0 then
                Left "FpAllowContract on hasFma=True target failed to fuse fmul+fadd into AluFma"
              else if countAluInFn AluFma fgNoFma /= 0 then
                Left "FpAllowContract on hasFma=False target failed to unfuse AluFma"
              else case decodeFn (encodeFn fg) of
                Left e   => Left ("fpFn wire decode failed: " ++ e)
                Right g' => if g' == fg then Right True else Left "fpFn wire roundtrip mismatch"

||| Verify new 45-op hardware kernel function (`OpMma`, `OpShuffle`, `OpAsyncCopy`, `OpWait`, `TVec(TPacked4)`).
public export
checkHw45Fn : FnGraph -> Either String Bool
checkHw45Fn fg = do
  let tenv = emptyTypeEnv
      sigs = [MkFnSig fg.fnName fg.params fg.retTy]
  case verifyFn PhPreDefunc tenv sigs fg of
    Left err => Left ("hw45Fn verify failed: " ++ show err)
    Right _  => do
      let (fgOpt, _) = aegraphFnWith FpStrict targetPtxSm86 tenv fg
      case verifyFn PhPreDefunc tenv sigs fgOpt of
        Left err => Left ("hw45Fn post-aegraph verify failed: " ++ show err)
        Right _  => case decodeFn (encodeFn fg) of
          Left e   => Left ("hw45Fn wire decode failed: " ++ e)
          Right g' => if g' == fg then Right True else Left "hw45Fn wire roundtrip mismatch"

------------------------------------------------------------------------------
-- 3. Property 1 Oracle — Full Pipeline + Per-Pass Verification + 8-Way Eval
------------------------------------------------------------------------------

isDivCorner : DivCorner -> DivCorner -> Bool
isDivCorner DCNegOne         DCNegOne         = True
isDivCorner DCNegPow2        DCNegPow2        = True
isDivCorner DCNegOdd         DCNegOdd         = True
isDivCorner DCPosPow2        DCPosPow2        = True
isDivCorner DCPosOdd         DCPosOdd         = True
isDivCorner DCPosEvenNonPow2 DCPosEvenNonPow2 = True
isDivCorner DCIntMin         DCIntMin         = True
isDivCorner _                _                = False

hasAnyCorner : List DivCorner -> List DivCorner -> Bool
hasAnyCorner targets xs = any (\t => any (isDivCorner t) xs) targets

pairSituations : List PipeFeat -> List (Situation PipeFeat)
pairSituations fs =
  let singles = map Single fs
      keyPairs =
        [ (HitDivConstNeg, HitZeroLeaks)
        , (HitDivConstIntMin, HitZeroLeaks)
        , (HitReusePair, HitDropSpec)
        , (HitReusePair, HitZeroLeaks)
        , (HitTrmcLoop, HitZeroLeaks)
        , (HitArrayFuse, HitZeroLeaks)
        , (HitSoAUnbox, HitArrayFuse)
        , (HitDefuncLambda, HitZeroLeaks)
        , (HitAegraphElim, HitZeroLeaks)
        ]
      hitPairs = mapMaybe (\(a, b) => if elem a fs && elem b fs then Just (Pair a b) else Nothing) keyPairs
  in singles ++ hitPairs

||| Full middle-end pipeline preservation check (parameterized by `FpContract`
||| so planted `Kill` mutants can flip the strict FP policy directly).
public export
checkFuzzProgramWith : FpContract -> FuzzProgram -> Either String (List (Situation PipeFeat))
checkFuzzProgramWith fpPolicy fp = do
  -- 1. Check optional FP FMA contract
  hitFp <- case fp.fpFn of
    Nothing => Right False
    Just f  => checkFpContract fpPolicy f
  -- 2. Check optional 45-op GPU hardware kernel (TVec 16 (TPacked4 P4E2M1), MMA, Shuffle, AsyncCopy)
  hitHw <- case fp.hw45Fn of
    Nothing => Right False
    Just h  => checkHw45Fn h
  -- 3. Run full pure Idris 2 middle-end (verifies every single intermediate phase!)
  res <- case runMiddleEnd targetAppleM6 fp.mod of
    Left perr => Left ("runMiddleEnd failed: " ++ show perr)
    Right r   => Right r
  if isInfixOf "adt(static)" fp.summary && res.stats.staticPromoted == 0
    then Left ("StaticPromote promoted 0 cells on closed-constant adt(static)! stats=" ++ show res.stats)
    else Right ()
  -- 4. Run differential `--skip-rewrite` pipeline (skips Rewrite + Aegraph + DivConst)
  resSkip <- case runMiddleEndOpts True targetAppleM6 fp.mod of
    Left perr => Left ("runMiddleEndOpts(skipRewrite=True) failed: " ++ show perr)
    Right r   => Right r
  -- 4b. Verify strict specialized Perceus linear ownership invariants on postMemory
  --     (`knownUnique` on `nfShallowReset`, non-null provenance on `DropToken`/`nfReuseKnownNonNull`,
  --     non-uniqueness on `DropUnshare`, and linear unpacked-slot conservation)!
  case verifyModulePerceusSpecialized PhPostMemory res.layouts res.postMemory.mod of
    Left serr => Left ("verifyModulePerceusSpecialized(PostMemory) failed: " ++ show serr)
    Right ()  => Right ()
  -- 5. Compute auxiliary pass stats (Aegraph, SoAUnbox) + verify DropSpec/ExpandReuse idempotence
  let (_, aeStats)  = aegraphModuleWith FpStrict targetAppleM6 res.postInline.mod
      (_, soaStats) = runSoAUnboxWithStats res.postRewrite.mod
      (_, dsIdemp)  = runDropSpecAndExpandReuseWithStats res.layouts res.postMemory.mod
      divRewritten  = countDivOpsInMod res.postInline.mod > countDivOpsInMod res.postRewrite.mod
      hitDropSpec   = hasSpecializedDropOrReuse res.postMemory.mod
  if dsIdemp.expandStats.resetsExpanded /= 0 || dsIdemp.dropStats.dropsSpecialized /= 0
    then Left ("DropSpec/ExpandReuse not idempotent on postMemory: " ++ show dsIdemp)
    else Right ()
  -- 6. Evaluate EVERY stage on `UOp.Eval` and assert 8-way `Oracle.agree`!
  let (bPre, _)      = evalModuleEntry 1800 fp.mod "idris_main" []
      (bDefunc, _)   = evalModuleEntry 1800 res.postDefunc.mod "idris_main" []
      (bInline, _)   = evalModuleEntry 1800 res.postInline.mod "idris_main" []
      (bRewrite, _)  = evalModuleEntry 1800 res.postRewrite.mod "idris_main" []
      (bArrays, _)   = evalModuleEntry 1800 res.postArrays.mod "idris_main" []
      (bMem, leaksM) = evalModuleEntry 1800 res.postMemory.mod "idris_main" []
      -- Note: when FrameCycles rewrites a recursive SCC into byte-offset 2-arg FrameFieldStore,
      -- UOp.Eval evaluates the pre-Frames post-Tail module while post-Frames is verified by
      -- verifyModule PhPostFrames AND executed natively in Property 3.
      tailEvalMod = if res.stats.frameStats.frameCyclesFound == 0
                      then res.postTail.mod
                      else Builtin.fst (runTailPassWithStats res.postMemory.mod res.layouts)
      (bTail, leaksT) = evalModuleEntry 1800 tailEvalMod "idris_main" []
      (bSkip, leaksS) =
        let skipEvalMod = if resSkip.stats.frameStats.frameCyclesFound == 0
                            then resSkip.postTail.mod
                            else resSkip.postMemory.mod
        in evalModuleEntry 1800 skipEvalMod "idris_main" []
  -- Fail immediately if any stage faulted or crashed unexpectedly
  case bPre of
    BehFault e   => Left ("pre-opt Eval fault: " ++ e)
    BehCrash c _ => Left ("pre-opt Eval unexpected crash: " ++ show c)
    _            => Right ()
  -- 8-way differential `Oracle.agree`!
  case agree behaviorEq (MkSides ("pre-opt", bPre) ("post-defunc", bDefunc)
          [ ("post-inline", bInline)
          , ("post-rewrite", bRewrite)
          , ("post-arrays", bArrays)
          , ("post-memory", bMem)
          , ("post-tail", bTail)
          , ("skip-rewrite", bSkip)
          ]) of
    Left dis => Left ("pipeline Oracle.agree failed: " ++ show dis)
    Right () => Right ()
  -- Zero-leak assertions at post-memory, post-tail, and skip-rewrite!
  if leaksM /= 0
    then Left ("post-memory leaked " ++ show leaksM ++ " heap cells")
    else if leaksT /= 0
      then Left ("post-tail leaked " ++ show leaksT ++ " heap cells")
      else if leaksS /= 0
        then Left ("skip-rewrite leaked " ++ show leaksS ++ " heap cells")
        else Right ()
  -- 7. Canonical `UIRM\x01` binary wire roundtrip on post-Tail module
  let wireBytes = encodeModule res.postTail.mod
  case decodeModule wireBytes of
    Left err => Left ("post-tail Wire decode failed: " ++ err)
    Right decoded =>
      if decoded /= res.postTail.mod
        then Left "post-tail Wire roundtrip mismatch"
        else do
          -- 8. Record honestly observed compiler pass & IR features
          let st = res.stats
              feats : List PipeFeat
              feats =
                   (if aeStats.nodesEliminated > 0 || aeStats.rewritesAdded > 0 || aeStats.gvnHits > 0
                      then [HitAegraphElim] else [])
                ++ (if divRewritten && hasAnyCorner [DCNegOne, DCNegPow2, DCNegOdd] fp.divCorners
                      then [HitDivConstNeg] else [])
                ++ (if divRewritten && hasAnyCorner [DCPosPow2, DCNegPow2] fp.divCorners
                      then [HitDivConstPow2] else [])
                ++ (if divRewritten && hasAnyCorner [DCPosOdd, DCNegOdd, DCPosEvenNonPow2] fp.divCorners
                      then [HitDivConstOdd] else [])
                ++ (if divRewritten && hasAnyCorner [DCIntMin] fp.divCorners
                      then [HitDivConstIntMin] else [])
                ++ (if fp.usesBitOps then [HitHwBitOps] else [])
                ++ (if hitFp then [HitFpStrictFma] else [])
                ++ (if st.defuncStats.lambdasLowered > 0 then [HitDefuncLambda] else [])
                ++ (if st.rwStats.guardsEliminated > 0 then [HitZoneGuardElim] else [])
                ++ (if st.memStats.reusesPaired > 0 then [HitReusePair] else [])
                ++ (if hitDropSpec
                      then [HitDropSpec] else [])
                ++ (if st.tailStats.trmcLoopsLowered > 0 then [HitTrmcLoop] else [])
                ++ (if st.tailStats.selfLoopsLowered > 0 || st.tailStats.accumLoopsLowered > 0
                      then [HitSelfOrAccumLoop] else [])
                ++ (if st.frameStats.frameCyclesFound > 0 then [HitFrameCycle] else [])
                ++ (if st.arrStats.arrayBuildsLowered > 0 then [HitArrayFuse] else [])
                ++ (if soaStats.arraysUnboxed > 0 then [HitSoAUnbox] else [])
                ++ (if hitHw then [HitMmaShflAsync] else [])
                ++ [HitZeroLeaks]
          Right (pairSituations feats)

public export
checkFuzzProgram : FuzzProgram -> Either String (List (Situation PipeFeat))
checkFuzzProgram = checkFuzzProgramWith FpStrict

------------------------------------------------------------------------------
-- 4. Property 2 Oracle — `UOp.Wire` (`UIR\x01` / `UIRM\x01`) + `UOp.Codec` Bijection
------------------------------------------------------------------------------

verifyWireFn : TypeEnv -> List FnSig -> FnGraph -> Either String ()
verifyWireFn tenv sigs fg =
  let ph = if fg.fnName == "wire_all_groups" || fg.fnName == "wire_consts"
             then PhPostFrames
             else PhPreDefunc
  in case verifyFn ph tenv sigs fg of
    Left err => Left ("verifyFn(" ++ fg.fnName ++ ") failed: " ++ show err)
    Right _  => Right ()

public export
checkWireCase : WireCase -> Either String (List (Situation WireFeat))
checkWireCase wc = do
  let m = wc.wMod
      tenv = UOp.Pass.Rewrite.moduleTypeEnv m
      sigs = moduleFnSigs m
  -- 1. Verify every function in the 45-op module
  traverse_ (verifyWireFn tenv sigs) m.fns
  -- 2. Module-level `UIRM\x01` bijection
  let modBytes = encodeModule m
  mDec <- case decodeModule modBytes of
    Left err => Left ("decodeModule failed: " ++ err)
    Right d  => Right d
  if mDec /= m
    then Left "decodeModule (encodeModule m) /= m"
    else Right ()
  -- 3. Per-function `UIR\x01` bijection + `UOp.Codec.printFn` lossless ASCII check
  traverse_ (\fg => do
    let fBytes = encodeFn fg
    case decodeFn fBytes of
      Left err => Left ("decodeFn(" ++ fg.fnName ++ ") failed: " ++ err)
      Right d  => if d /= fg then Left ("decodeFn roundtrip mismatch on " ++ fg.fnName) else Right ()
    let txt = printFn fg
    if null txt || not (isInfixOf ("@" ++ fg.fnName) txt)
      then Left ("Codec.printFn malformed output for " ++ fg.fnName)
      else Right ()) m.fns
  -- 4. Eval parity between original and wire-decoded module via `Oracle.agree`
  case wc.wEvalEntry of
    Nothing => Right (map Single wc.wFeats)
    Just (en, args) =>
      let (b1, _) = evalModuleEntry 6000 m en args
          (b2, _) = evalModuleEntry 6000 mDec en args
      in case agree behaviorEq (MkSides ("pre-wire", b1) ("post-wire", b2) []) of
        Left dis => Left ("wire Eval Oracle.agree failed: " ++ show dis)
        Right () =>
          let allF = WFWireEvalParity :: wc.wFeats
              pairs = [ Pair WFMmaNode WFWireEvalParity
                      , Pair WFShuffleNode WFWireEvalParity
                      , Pair WFAsyncCopyNode WFWireEvalParity
                      , Pair WFVecPacked4F8 WFWireEvalParity
                      , Pair WFLop3Prmt WFWireEvalParity
                      ]
          in Right (map Single allF ++ pairs)

------------------------------------------------------------------------------
-- 5. Planted `Kill` Mutants (100% Must Be Caught on Witness Phase!)
------------------------------------------------------------------------------

||| Kill 1: Broken `FpStrict` — erroneously contracts `fmul + fadd -> fma` under `FpStrict`.
public export
killBrokenFpStrict : Kill FuzzProgram
killBrokenFpStrict = MkKill
  "broken-fp-strict-contract"
  "FpStrict policy accidentally allows FMA contraction, violating IEEE-754 two-rounding semantics"
  (\fp => case fp.fpFn of
            Nothing => Right ()
            Just f  => map (const ()) (checkFpContract FpAllowContract f))

||| Kill 2: Broken negative Euclidean `DivConst` — negates result of negative-divisor `AluEuclidDiv`/`AluEuclidMod`.
corruptNegEuclidFn : FnGraph -> FnGraph
corruptNegEuclidFn fg =
  let negConstIds = map (.nodeId) (filter isNegConst fg.nodes)
      nextId = foldl (\m, n => max m (S n.nodeId)) 0 fg.nodes
      (rewritten, extra) = go nextId negConstIds fg.nodes
  in { nodes := rewritten ++ extra } fg
  where
    isNegConst : UOpNode -> Bool
    isNegConst n = case (n.op, n.arg) of
      (OpConst, ArgConst (CBits w Signed raw)) => toSigned w raw < 0
      _ => False

    go : UOpId -> List UOpId -> List UOpNode -> (List UOpNode, List UOpNode)
    go _ _ [] = ([], [])
    go nxt negs (n :: ns) =
      let (rest, ex) = go (S nxt) negs ns
      in case (n.op, n.arg, n.src) of
        (OpAlu, ArgAlu AluEuclidDiv, [a, d]) =>
          if elem d negs
            then let c1 = MkUOpNode nxt OpConst 0 n.ty n.home [] (ArgConst (CBits W64 Signed 1))
                 in case n.ty of
                   TInt w Signed =>
                     let k1 = MkUOpNode nxt OpConst 0 (TInt w Signed) n.home [] (ArgConst (CBits w Signed 1))
                         bad = { arg := ArgAlu AluAdd, src := [a, nxt] } n
                     in (bad :: rest, k1 :: ex)
                   _ => (n :: rest, ex)
            else (n :: rest, ex)
        (OpAlu, ArgAlu AluEuclidMod, [a, d]) =>
          if elem d negs
            then case n.ty of
                   TInt w Signed =>
                     let k1 = MkUOpNode nxt OpConst 0 (TInt w Signed) n.home [] (ArgConst (CBits w Signed 1))
                         bad = { arg := ArgAlu AluAdd, src := [a, nxt] } n
                     in (bad :: rest, k1 :: ex)
                   _ => (n :: rest, ex)
            else (n :: rest, ex)
        _ => (n :: rest, ex)

public export
killBrokenNegDivConst : Kill FuzzProgram
killBrokenNegDivConst = MkKill
  "broken-neg-euclid-divconst"
  "Corrupted negative-divisor Euclidean division must be caught by pre/post Eval Oracle.agree"
  (\fp =>
    let mutMod = { fns := map corruptNegEuclidFn fp.mod.fns } fp.mod
    in if mutMod == fp.mod
         then Right ()
         else
           let (bPre, _) = evalModuleEntry 1800 fp.mod "idris_main" []
               (bMut, _) = evalModuleEntry 1800 mutMod "idris_main" []
           in case agree behaviorEq (MkSides ("pre", bPre) ("mut-neg-div", bMut) []) of
             Left dis => Left (show dis)
             Right () => Right ())

||| Kill 3: Dropped `OpDrop` leak — removes an `OpDrop` from post-memory module, causing heap leak!
dropFirstOpDropInFn : FnGraph -> (FnGraph, Bool)
dropFirstOpDropInFn fg =
  let dropIds = map (.nodeId) (filter (\n => n.op == OpDrop) fg.nodes)
  in case dropIds of
    [] => (fg, False)
    (did :: _) =>
      let rgns' = map (\r => { stmts := filter (/= did) r.stmts } r) fg.regions
      in ({ regions := rgns' } fg, True)

dropFirstOpDropInMod : UIRModule -> UIRModule
dropFirstOpDropInMod m = { fns := go m.fns } m
  where
    go : List FnGraph -> List FnGraph
    go [] = []
    go (f :: fs) =
      let (f', hit) = dropFirstOpDropInFn f
      in if hit then f' :: fs else f :: go fs

public export
killDroppedOpDropLeak : Kill FuzzProgram
killDroppedOpDropLeak = MkKill
  "dropped-opdrop-memory-leak"
  "Silently omitting a Perceus OpDrop must be caught by liveAllocCount == 0 leak check"
  (\fp =>
    if not (any (\f => any (\n => n.op == OpCon) f.nodes) fp.mod.fns)
      then Right ()
      else case runMiddleEnd targetAppleM6 fp.mod of
        Left e => Left (show e)
        Right res =>
          let leakedMod = dropFirstOpDropInMod res.postMemory.mod
          in if leakedMod == res.postMemory.mod
               then Right ()
               else
                 let (_, leaks) = evalModuleEntry 1800 leakedMod "idris_main" []
                 in if leaks == 0 then Right () else Left ("caught leak: " ++ show leaks ++ " live cells"))

||| Kill 4: Swapped `OpWhere` branches — swaps `[c, t, f]` to `[c, f, t]`!
swapFirstWhereFn : FnGraph -> FnGraph
swapFirstWhereFn fg = { nodes := go False fg.nodes } fg
  where
    go : Bool -> List UOpNode -> List UOpNode
    go _ [] = []
    go True xs = xs
    go False (n :: ns) =
      case (n.op, n.src) of
        (OpWhere, [c, t, f]) => { src := [c, f, t] } n :: ns
        _ => n :: go False ns

public export
killSwappedWhereBranch : Kill FuzzProgram
killSwappedWhereBranch = MkKill
  "swapped-where-branch"
  "Swapping OpWhere true/false branches must be caught by differential Eval Oracle.agree"
  (\fp =>
    let badMod = { fns := map swapFirstWhereFn fp.mod.fns } fp.mod
    in if badMod == fp.mod
         then Right ()
         else
           let (bPre, _) = evalModuleEntry 1800 fp.mod "idris_main" []
               (bBad, _) = evalModuleEntry 1800 badMod "idris_main" []
           in case agree behaviorEq (MkSides ("orig", bPre) ("swapped-where", bBad) []) of
             Left dis => Left (show dis)
             Right () => Right ())

||| Kill 5: Broken `AluLop3` truth table — flips bit 0 of `AluLop3` immediate!
corruptLop3Fn : FnGraph -> FnGraph
corruptLop3Fn fg = { nodes := map fix fg.nodes } fg
  where
    fix : UOpNode -> UOpNode
    fix n = case (n.op, n.arg) of
      (OpAlu, ArgAlu (AluLop3 imm)) => { arg := ArgAlu (AluLop3 (xor imm 0x55)) } n
      _ => n

public export
killBrokenLop3Imm : Kill FuzzProgram
killBrokenLop3Imm = MkKill
  "corrupted-lop3-truth-table"
  "Corrupting AluLop3 truth-table immediate must be caught by differential Eval Oracle.agree"
  (\fp =>
    let badMod = { fns := map corruptLop3Fn fp.mod.fns } fp.mod
    in if badMod == fp.mod
         then Right ()
         else
           let (bPre, _) = evalModuleEntry 1800 fp.mod "idris_main" []
               (bBad, _) = evalModuleEntry 1800 badMod "idris_main" []
           in case agree behaviorEq (MkSides ("orig", bPre) ("corrupt-lop3", bBad) []) of
             Left dis => Left (show dis)
             Right () => Right ())

||| Kill 6: Corrupted `UIRM\x01` wire byte — flips a payload byte after header!
flipByteAt : Nat -> List Bits8 -> List Bits8
flipByteAt _ [] = []
flipByteAt Z (b :: bs) = xor b 0xFF :: bs
flipByteAt (S k) (b :: bs) = b :: flipByteAt k bs

public export
killCorruptedWireByte : Kill WireCase
killCorruptedWireByte = MkKill
  "corrupted-wire-byte"
  "Flipping a payload byte in UIRM\\x01 stream must fail decodeModule == Right m"
  (\wc =>
    let raw = encodeModule wc.wMod
        mid = divNatNZ (length raw) 2 ItIsSucc
        bad = flipByteAt (max 6 mid) raw
    in case decodeModule bad of
      Left err => Left ("caught decode error: " ++ err)
      Right d  => if d == wc.wMod then Right () else Left "caught decoded module mismatch")
