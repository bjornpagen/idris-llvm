-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Contractions

import Data.List
import Data.List1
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

-- Failure to write a complete report must not leave a successful measurement.
names : Nat -> String -> IO (List String)
names column path = do
  Right text <- readFile path | Left err => die (path ++ " " ++ show err)
  let (_ :: rows@(_ :: _)) = lines text | _ => die ("empty table " ++ path)
  for rows $ \row => case drop column (forget (split (== '\t') row)) of
    name :: _ => pure name
    _ => die ("missing workload name in " ++ path)

export
run : List String -> List String -> IO Bool
run seed args = do
  unless (timing args) $ die "usage: ./dev contractions [--warmups N] [--runs N]"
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
      obj = work ++ "/runner.o"
      archive = work ++ "/libcontractions.a"
      runner = work ++ "/runner"
  exec (seed ++ ["--build-dir",work ++ "/ttc","--output-dir",work ++ "/bin",
                 "--build",here ++ "/metal-contractions.ipkg"])
  exec ([clock,"120",bin ++ "clang++"] ++ target ++
        ["-O2","-std=c++20","-fobjc-arc","-Wall","-Wextra","-Werror","-UNDEBUG",
         "-ffp-contract=off","-c",here ++ "/runner.mm","-o",obj])
  exec [clock,"15",bin ++ "llvm-ar","rcsD",archive,obj]
  exec ([clock,"30",bin ++ "clang"] ++ target ++
        ["-fuse-ld=lld","-Wl,-u,_main",archive,lib ++ "libc++.a",lib ++ "libc++abi.a",
         "-framework","Metal","-framework","Foundation","-lobjc","-o",runner])
  (path, 0) <- System.Escaped.run [clock,"15","mktemp","-d",root ++ "/build/contractions.XXXXXXXX"]
    | _ => die "cannot create output directory"
  let out = trim path
      manifest = out ++ "/manifest.tsv"
      results = out ++ "/results.tsv"
  putStrLn ("Artifacts in " ++ out)
  exec [clock,"120",work ++ "/bin/EmitContractions",out]
  expected <- names 0 manifest
  exec ([clock,"900",runner,manifest,"current","--strict","--tsv-out",results,
         "--sustained-14",out ++ "/sustained.tsv"] ++ args)
  actual <- names 1 results
  unless (sort expected == sort actual) $ die "incomplete contraction results"
  pure True
