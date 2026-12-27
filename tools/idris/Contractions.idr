-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Contractions

import Data.List
import Data.List1
import Data.Maybe
import Data.String
import System
import System.Escape
import System.File

%default covering

timing : List String -> Bool
timing [] = True
timing (key :: raw :: rest) =
  let Just n = parsePositive {a = Integer} raw | Nothing => False
  in all isDigit (unpack raw) && (key == "--warmups" || (key == "--runs" && n > 0)) && timing rest
timing _ = False

exec : List String -> IO ()
exec argv = do
  status <- System.runProcessingOutput putStr (escapeCmd argv)
  unless (status == 0) $ die ("contractions failed (" ++ show status ++ ") " ++ escapeCmd argv)

table : Nat -> String -> IO (List (List String))
table width path = do
  Right text <- readFile path | Left err => die (path ++ " " ++ show err)
  let (_ :: rows@(_ :: _)) = map (forget . split (== '\t')) (lines text)
    | _ => die ("empty table " ++ path)
  unless (all ((== width) . length) rows) $ die ("incomplete rows in " ++ path)
  pure rows

col : Nat -> List String -> String
col n row = fromMaybe "" (head' (drop n row))

positive : String -> Bool
positive s = all isDigit (unpack s) && maybe False (> 0) (parsePositive {a = Integer} s)

option : String -> String -> List String -> String
option key def (k :: v :: rest) = option key (if k == key then v else def) rest
option _ def _ = def

-- Check the persisted measurements independently of the process exit code.
export
verifyReports : String -> List String -> IO ()
verifyReports dir args = do
  live <- table 24 (dir ++ "/manifest.tsv")
  unrun <- table 24 (dir ++ "/emit-only.tsv")
  rows <- table 46 (dir ++ "/results.tsv")
  sustained <- table 24 (dir ++ "/sustained.tsv")
  let runs = option "--runs" "50" args
      warm = option "--warmups" "10" args
      expected = map (\r => (col 0 r, col 1 r, col 4 r)) live
      actual = map (\r => (col 1 r, col 3 r, col 6 r)) rows
      empty = length (filter ((== "EMPTY") . col 24) rows)
  unless (length (nub (map (col 0) live)) == length live && sort expected == sort actual &&
          empty < length live && all ((== "emit_only") . col 1) unrun &&
          sort (map (col 0) unrun) == [ "metal_apple" ++ family ++ row | family <- ["10", "11"],
            row <- ["_coop_dense_256x2816x2816_f16_f32", "_simd_dense_256x2816x2816_bf16_f32"] ]) $
    die "incomplete contraction results"
  for_ rows $ \r => do
    let ok = if col 6 r == "0"
               then col 24 r == "EMPTY" && all (\n => col n r == "0") [26,27,28,29,30,31,41]
               else col 24 r == "PASS" && map (\n => col n r) [26,27,28] == [warm,runs,runs] &&
                    positive (col 41 r) && positive (col 30 r) && col 30 r == col 31 r
    unless (ok && col 29 r == "0" && col 40 r == "0") $ die ("invalid measurement " ++ col 1 r)
  let contracts = ["f32", "bf16", "fp16_f32acc", "bf16_via_fp16"]
  unless (map (col 0) sustained == replicate 4 "forward" ++ replicate 4 "reversed" &&
          map (col 1) sustained == contracts ++ reverse contracts &&
          all (\r => take 7 (drop 3 r) == ["PASS","1","14","14","0","14","14"] && positive (col 22 r)) sustained) $
    die "incomplete sustained measurements"
  putStrLn ("Measured " ++ show (length live `minus` empty) ++ ", empty " ++ show empty ++
            ", Apple10 and Apple11 unrun " ++ show (length unrun) ++ ", sustained 8/8")

export
run : List String -> List String -> IO Bool
run seed args = do
  unless (timing args) $ die "usage: ./dev contractions [--warmups N] [--runs N]"
  Just pins <- getEnv "IDRIS_LLVM_CONTRACTION_PINS" | Nothing => die "supply independent manifest rows with GPUP digests"
  Just runtime <- getEnv "IDRIS_LLVM_RUNTIME_DIR" | Nothing => die "supply the matching device runtime"
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "use ./dev"
  Just work <- getEnv "IDRIS_LLVM_WORK" | Nothing => die "use ./dev"
  Just clock <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "missing timeout"
  (sdk, 0) <- System.Escaped.run [clock, "15", "xcrun", "--sdk", "macosx", "--show-sdk-path"]
    | _ => die "contractions requires the macOS SDK and a Metal device"
  let here = root ++ "/workloads/metal_contractions"
      llvm = root ++ "/.toolchain/llvm"
      bin = llvm ++ "/bin/"
      lib = llvm ++ "/lib/"
      target = ["-isysroot", trim sdk, "-mmacosx-version-min=15.0"]
      runner = work ++ "/runner"
  exec (seed ++ ["--build-dir",work ++ "/ttc","--output-dir",work ++ "/bin",
                 "--build",here ++ "/metal-contractions.ipkg"])
  exec ([clock,"120",bin ++ "clang++"] ++ target ++
        ["-O2","-std=c++26","-fobjc-arc","-Wall","-Wextra","-Werror","-UNDEBUG",
         "-ffp-contract=off",here ++ "/runner.mm","-fuse-ld=lld","-nostdlib++",
         runtime ++ "/libidris_ml_metal.a",runtime ++ "/libidris_rt.a",
         root ++ "/.toolchain/sysroot/usr/lib/libgmp.a",lib ++ "libc++.a",lib ++ "libc++abi.a",
         "-framework","Metal","-framework","Foundation","-lobjc","-o",runner])
  (path, 0) <- System.Escaped.run [clock,"15","mktemp","-d",root ++ "/build/contractions.XXXXXXXX"]
    | _ => die "cannot create output directory"
  let out = trim path
      manifest = out ++ "/manifest.tsv"
      results = out ++ "/results.tsv"
  putStrLn ("Artifacts in " ++ out)
  exec [clock,"120",work ++ "/bin/EmitContractions",out]
  exec ([clock,"900",runner,manifest,"current",pins,"--strict","--tsv-out",results,
         "--sustained-14",out ++ "/sustained.tsv"] ++ args)
  verifyReports out args
  pure True
