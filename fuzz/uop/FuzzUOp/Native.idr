-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Property 3: End-to-end 4-way native differential oracle comparing
||| `UOp.Eval` against native ARM64 binaries compiled via `idris-llvm` under
||| `--checked --cgu=1`, `--checked --cgu=4`, and `--checked --no-opt` using
||| `Test.Search.Oracle.agree`, deterministic Witness steering, independent
||| rotating Good-Turing risk bounds, replay tokens, and planted `Kill` checks.
module FuzzUOp.Native

import Control.ANSI
import Data.Bits
import Data.Buffer
import Data.Either
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import System
import System.Clock
import System.Directory
import System.Escape
import System.File
import System.File.Buffer
import Test.Search
import Test.Search.Golden
import UOp.Arena
import UOp.Eval
import UOp.Op
import UOp.Pass.Pipeline
import UOp.Pass.Tail
import UOp.TargetProofs
import UOp.Wire
import FuzzUOp.Model
import FuzzUOp.Gen
import FuzzUOp.Oracle

%default covering

------------------------------------------------------------------------------
-- 1. Repo Root & Scratch Directory Management
------------------------------------------------------------------------------

parentDir : String -> Maybe String
parentDir p =
  let rev = dropWhile (== '/') (reverse (unpack p))
  in case break (== '/') rev of
       (_, [])        => Nothing
       (_, _ :: rest) =>
         let up = pack (reverse rest)
         in Just (if up == "" then "/" else up)

findRepoRoot : Nat -> String -> IO (Maybe String)
findRepoRoot Z _ = pure Nothing
findRepoRoot (S k) dir = do
  ok <- exists (dir ++ "/compiler/uop/build/exec/idris-llvm")
  if ok
    then pure (Just dir)
    else case parentDir dir of
      Nothing => pure Nothing
      Just up => if up == dir then pure Nothing else findRepoRoot k up

discoverIdrisLlvmBin : IO (Either String (String, String))
discoverIdrisLlvmBin = do
  Just cwd <- currentDir | Nothing => pure (Left "cannot determine current working directory")
  Just root <- findRepoRoot 8 cwd
    | Nothing => pure (Left ("cannot locate compiler/uop/build/exec/idris-llvm from " ++ cwd))
  pure (Right (root, root ++ "/compiler/uop/build/exec/idris-llvm"))

writeBytes : String -> List Bits8 -> IO (Either String ())
writeBytes path bs = do
  let len = cast {to = Int} (length bs)
  Just buf <- newBuffer len
    | Nothing => pure (Left ("cannot allocate " ++ show len ++ " bytes for " ++ path))
  fill 0 bs buf
  Right () <- writeBufferToFile path buf len
    | Left (err, _) => pure (Left ("writeBufferToFile(" ++ path ++ "): " ++ show err))
  pure (Right ())
  where
    fill : Int -> List Bits8 -> Buffer -> IO ()
    fill _ [] _ = pure ()
    fill i (b :: rest) buf = setBits8 buf i b >> fill (i + 1) rest buf

readOrEmpty : String -> IO String
readOrEmpty p = do
  Right txt <- readFile p | Left _ => pure ""
  pure txt

------------------------------------------------------------------------------
-- 2. Compiling & Running 3 Native Variants + 4-Way `Oracle.agree`
------------------------------------------------------------------------------

compileAndRunVariant : String -> String -> String -> String -> List String -> IO (Either String ProcOutcome)
compileAndRunVariant binPath uirmPath workDir tag flags = do
  let exePath = workDir ++ "/prog_" ++ tag
      cErr    = workDir ++ "/compile_" ++ tag ++ ".err"
      rOut    = workDir ++ "/run_" ++ tag ++ ".out"
      rErr    = workDir ++ "/run_" ++ tag ++ ".err"
      cmdComp = fastConcat (intersperse " "
                  (escapeArg binPath :: flags ++ ["--verify", "--emit=exe", "-o", escapeArg exePath, escapeArg uirmPath]))
                ++ " > /dev/null 2> " ++ escapeArg cErr
  rcComp <- system cmdComp
  if rcComp /= 0
    then do
      errTxt <- trim <$> readOrEmpty cErr
      pure (Left ("idris-llvm (" ++ tag ++ ") failed (rc=" ++ show rcComp ++ "): " ++ errTxt))
    else do
      let cmdRun = "perl -e 'alarm 15; exec @ARGV' " ++ escapeArg exePath
                   ++ " > " ++ escapeArg rOut ++ " 2> " ++ escapeArg rErr
      rcRun <- system cmdRun
      outTxt <- readOrEmpty rOut
      errTxt <- trim <$> readOrEmpty rErr
      if rcRun /= 0
        then pure (Left ("native (" ++ tag ++ ") exited rc=" ++ show rcRun
                         ++ (if errTxt == "" then "" else ", stderr=" ++ errTxt)
                         ++ ", stdout=" ++ show outTxt))
        else pure (Right (MkProcOutcome rcRun outTxt))

public export
nativeSituations : List (Situation NativeFeat)
nativeSituations =
  [ Single NFDivConstScalar
  , Single NFHwBitOps
  , Single NFAdtReuseDrop
  , Single NFClosureDefunc
  , Single NFTrmcAndLoops
  , Single NFArrayFuseRange
  , Single NFSoAUnbox
  , Single NFFrameCycle
  , Pair NFDivConstScalar NFAdtReuseDrop
  , Pair NFTrmcAndLoops NFArrayFuseRange
  ]

||| Check one `NativeCase` end-to-end across all 4 independent oracles:
|||   1. `UOp.Eval` (checked heap, 0 leaks)
|||   2. `idris-llvm --checked --cgu=1` (single-CGU O3+LTO ARM64 binary)
|||   3. `idris-llvm --checked --cgu=4` (4-shard multi-CGU ThinLTO ARM64 binary)
|||   4. `idris-llvm --checked --no-opt` (unoptimized O0 ARM64 binary)
checkNativeCaseIO : String -> String -> Nat -> Bool -> NativeCase -> IO (Either String (List (Situation NativeFeat)))
checkNativeCaseIO binPath workDir idx mutateCgu4 nc = do
  -- 1. Run pure Idris 2 middle-end and serialize to `UIRM\x01`
  case compileMiddleEndToUirm targetAppleM6 nc.nMod of
    Left perr => pure (Left ("middle-end failed: " ++ show perr))
    Right (uirmBytes, pipeRes) => do
      -- 2. Side 1: `UOp.Eval` reference oracle (asserting 0 leaks!)
      let evalMod = if pipeRes.stats.frameStats.frameCyclesFound == 0
                      then pipeRes.postTail.mod
                      else Builtin.fst (runTailPassWithStats pipeRes.postMemory.mod pipeRes.layouts)
      case evalAsProcOutcome evalMod of
        Left eErr => pure (Left eErr)
        Right oEval => do
          let caseDir  = workDir ++ "/c" ++ show idx
              uirmPath = caseDir ++ "/mod.uirm"
          ignore (system ("mkdir -p " ++ escapeArg caseDir))
          Right () <- writeBytes uirmPath uirmBytes
            | Left wErr => pure (Left wErr)
          -- 3. Sides 2, 3, 4: Compile & execute 3 native ARM64 checked binaries!
          r1 <- compileAndRunVariant binPath uirmPath caseDir "cgu1"  ["--tool-processes=1", "--checked", "--cgu=1"]
          r4 <- compileAndRunVariant binPath uirmPath caseDir "cgu4"  ["--tool-processes=4", "--checked", "--cgu=4"]
          r0 <- compileAndRunVariant binPath uirmPath caseDir "noopt" ["--tool-processes=1", "--checked", "--no-opt"]
          ignore (system ("rm -rf " ++ escapeArg caseDir))
          case (r1, r4, r0) of
            (Left e, _, _) => pure (Left e)
            (_, Left e, _) => pure (Left e)
            (_, _, Left e) => pure (Left e)
            (Right o1, Right o4Raw, Right o0) => do
              let o4 = if mutateCgu4
                         then { stdout := o4Raw.stdout ++ "CORRUPTED" } o4Raw
                         else o4Raw
              -- 4. Exact 4-way `Test.Search.Oracle.agree`!
              case agree procOutcomeEq (MkSides
                      ("UOp.Eval", oEval)
                      ("native --checked --cgu=1", o1)
                      [ ("native --checked --cgu=4", o4)
                      , ("native --checked --no-opt", o0)
                      ]) of
                Left dis => pure (Left ("4-way Oracle.agree failed: " ++ show dis))
                Right () =>
                  let singles = map Single nc.nFeats
                      pairs =
                        (if elem NFDivConstScalar nc.nFeats && elem NFAdtReuseDrop nc.nFeats
                           then [Pair NFDivConstScalar NFAdtReuseDrop] else [])
                        ++ (if elem NFTrmcAndLoops nc.nFeats && elem NFArrayFuseRange nc.nFeats
                              then [Pair NFTrmcAndLoops NFArrayFuseRange] else [])
                  in pure (Right (singles ++ pairs))

------------------------------------------------------------------------------
-- 3. Witness + Steered + Independent Rotating + Kill Runner (Test.Search CLI)
------------------------------------------------------------------------------

nameMatches : SearchOptions -> String -> Bool
nameMatches opts nm =
  let onlyOk   = null opts.onlyNames || any (`isInfixOf` nm) opts.onlyNames
      exceptOk = all (not . (`isInfixOf` nm)) opts.exceptNames
  in onlyOk && exceptOk

maybeColor : Bool -> Color -> String -> String
maybeColor True  c s = show (colored c s)
maybeColor False _ s = s

printLine : SearchOptions -> Clock Duration -> String -> String -> String -> IO ()
printLine opts dur name status detail =
  let suffix = if null detail then "" else " (" ++ detail ++ ")"
  in if opts.timing
       then putStrLn (name ++ ": " ++ status ++ suffix ++ "  [" ++ showTime 2 3 dur ++ "]")
       else putStrLn (name ++ ": " ++ status ++ suffix)

rotateList : Nat -> List a -> List a
rotateList _ [] = []
rotateList k xs@(_ :: rest) =
  let shift = modNatNZ k (S (length rest)) ItIsSucc
  in drop shift xs ++ take shift xs

runNativeFloor : String -> String -> Seed LabelStream -> Nat -> Nat
              -> Tally Witness NativeFeat
              -> IO (Either (String, NativeCase, Tape) (Tally Witness NativeFeat))
runNativeFloor _ _ _ _ Z t = pure (Right t)
runNativeFloor bin workDir sd idx (S left) t = do
  let (nc, tp) = generateWith (genNativeCase Nothing) (caseSeed sd idx)
  res <- checkNativeCaseIO bin workDir idx False nc
  case res of
    Left err => pure (Left (err, nc, tp))
    Right notes => runNativeFloor bin workDir sd (S idx) left (addCase notes t)

runNativeSteered : String -> String -> Seed LabelStream -> Nat -> Nat
                -> Tally Witness NativeFeat
                -> IO (Either (String, NativeCase, Tape) (Tally Witness NativeFeat))
runNativeSteered _ _ _ _ Z t = pure (Right t)
runNativeSteered bin workDir sd idx (S left) t = do
  let miss = unreached nativeSituations t
  if null miss
    then pure (Right t)
    else do
      let g = genNativeCase (pendingFrom (rotateList idx miss))
          (nc, tp) = generateWith g (caseSeed sd idx)
      res <- checkNativeCaseIO bin workDir (1000 + idx) False nc
      case res of
        Left err => pure (Left (err, nc, tp))
        Right notes => runNativeSteered bin workDir sd (S idx) left (addCase notes t)

runNativeIndep : String -> String -> Seed RunStream -> Nat -> Nat
              -> Tally Independent NativeFeat
              -> IO (Either (String, NativeCase, Tape) (Tally Independent NativeFeat))
runNativeIndep _ _ _ _ Z t = pure (Right t)
runNativeIndep bin workDir sd idx (S left) t = do
  let (nc, tp) = generateWith (genNativeCase Nothing) (caseSeed sd idx)
  res <- checkNativeCaseIO bin workDir (2000 + idx) False nc
  case res of
    Left err => pure (Left (err, nc, tp))
    Right notes => runNativeIndep bin workDir sd (S idx) left (addCase notes t)

||| Run Property 3 (`uop-native-4way-diff`) under parsed `SearchOptions`,
||| returning a `Test.Golden.Summary` merged with pure properties in `Main`.
public export
runNativeDifferential : SearchOptions -> IO Summary
runNativeDifferential opts =
  let propName = "uop-native-4way-diff"
  in if not (nameMatches opts propName)
       then pure initSummary
       else do
         start <- clockTime UTC
         Right (root, binPath) <- discoverIdrisLlvmBin
           | Left err => do
               end <- clockTime UTC
               printLine opts (timeDifference end start) propName (maybeColor opts.color BrightRed "FAILURE") "explore-native"
               putStrLn ("  " ++ err)
               pure (MkSummary [] [propName])
         let workDir = root ++ "/fuzz/uop/build/native-scratch"
         ignore (system ("rm -rf " ++ escapeArg workDir ++ " && mkdir -p " ++ escapeArg workDir))
         res <- runBody propName binPath workDir opts
         ignore (system ("rm -rf " ++ escapeArg workDir))
         end <- clockTime UTC
         let dur = timeDifference end start
         case res of
           Right detail => do
             printLine opts dur propName (maybeColor opts.color BrightGreen "success") detail
             pure (MkSummary [propName] [])
           Left err => do
             printLine opts dur propName (maybeColor opts.color BrightRed "FAILURE") "explore-native"
             putStrLn ("  " ++ err)
             pure (MkSummary [] [propName])
  where
    runBody : String -> String -> String -> SearchOptions -> IO (Either String String)
    runBody propName binPath workDir opts = case opts.replay of
      Just tok => case replayToken (genNativeCase Nothing) tok of
        Nothing => pure (Left ("invalid replay token: " ++ show tok))
        Just (nc, _) => do
          r <- checkNativeCaseIO binPath workDir 0 False nc
          pure $ case r of
            Left err => Left ("[replay] " ++ err ++ "\n  case: " ++ show nc ++ "\n  replay: " ++ show tok)
            Right _  => Right "explore-native: witness=1, indep=0, replayed OK"
      Nothing => case opts.fuzzCases of
        Just k => do
          let sd = fuzzSeed (rotatingSeed opts.seed (floorSeed propName))
          r <- runNativeIndep binPath workDir sd 0 k emptyTally
          pure $ case r of
            Left (err, nc, tp) => Left ("[fuzz] " ++ err ++ "\n  case: " ++ show nc ++ "\n  replay: " ++ show (encodeToken tp))
            Right indT =>
              let res = residualOf indT
              in Right ("explore-native: witness=0, indep=" ++ show indT.cases ++ ", fuzz " ++ show res.risk)
        Nothing => do
          let flSeed = floorSeed propName
          rFloor <- runNativeFloor binPath workDir flSeed 0 4 emptyTally
          case rFloor of
            Left (err, nc, tp) => pure (Left ("[floor] " ++ err ++ "\n  case: " ++ show nc ++ "\n  replay: " ++ show (encodeToken tp)))
            Right witF => do
              rSteer <- runNativeSteered binPath workDir (steeredSeed flSeed) 0 12 witF
              case rSteer of
                Left (err, nc, tp) => pure (Left ("[steered] " ++ err ++ "\n  case: " ++ show nc ++ "\n  replay: " ++ show (encodeToken tp)))
                Right witAll => do
                  let miss = unreached nativeSituations witAll
                  if not (null miss)
                    then pure (Left ("unreached native witness situations: " ++ fastConcat (intersperse ", " (map show miss))))
                    else do
                      -- Rotating independent sample
                      let rotSeed = rotatingSeed opts.seed flSeed
                      rInd <- runNativeIndep binPath workDir rotSeed 0 10 emptyTally
                      case rInd of
                        Left (err, nc, tp) => pure (Left ("[rotating] " ++ err ++ "\n  case: " ++ show nc ++ "\n  replay: " ++ show (encodeToken tp)))
                        Right indT => do
                          -- Witness-only planted Kill check when `--check-kills` is active
                          killOk <- if opts.checkKills
                            then do
                              let (nc0, _) = generateWith (genNativeCase Nothing) (caseSeed flSeed 0)
                              rk <- checkNativeCaseIO binPath workDir 9999 True nc0
                              pure $ case rk of
                                Left _  => Right ", kills=1/1"
                                Right _ => Left "SURVIVED native-cgu4-stdout-corrupt (4-way Oracle.agree failed to catch corrupted --cgu=4 output)"
                            else pure (Right "")
                          pure $ case killOk of
                            Left kErr => Left kErr
                            Right kNote =>
                              let res = residualOf indT
                              in Right ("explore-native: witness=" ++ show witAll.cases
                                        ++ ", indep=" ++ show indT.cases
                                        ++ ", " ++ show res.risk ++ kNote)
