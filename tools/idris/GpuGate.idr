-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module GpuGate

import Array.Gpu
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Platform
import System
import System.Escape
import System.File

%default total

failure : String -> IO Bool
failure msg = do ignore (fPutStrLn stderr msg); pure False

-- A comment can contain an entire example kernel.
data Context = Code | Line | Block

clean : Context -> List Char -> List Char -> Either String String
clean Block acc [] = Left "unterminated PTX comment"
clean _ acc [] = Right (pack (reverse acc))
clean Code acc ('/' :: '/' :: xs) = clean Line acc xs
clean Code acc ('/' :: '*' :: xs) = clean Block (' ' :: acc) xs
clean Block acc ('*' :: '/' :: xs) = clean Code acc xs
clean Line acc ('\n' :: xs) = clean Code ('\n' :: acc) xs
clean Code acc (x :: xs) = clean Code (x :: acc) xs
clean c acc (_ :: xs) = clean c acc xs

balanced : List Char -> List Char -> Bool
balanced stack [] = null stack
balanced stack ('{' :: xs) = balanced ('}' :: stack) xs
balanced stack ('(' :: xs) = balanced (')' :: stack) xs
balanced stack ('[' :: xs) = balanced (']' :: stack) xs
balanced stack (c :: xs) =
  if elem c ['}',')',']'] then case stack of
    x :: rest => c == x && balanced rest xs
    _ => False
  else c /= '"' && c /= '\0' && balanced stack xs

bounds : List String -> Bool
bounds dims =
  let parts = map trim (forget (split (== ',') (unwords dims)))
      Just axes = traverse (parsePositive {a = Integer}) parts | Nothing => False
  in all (\s => not (s == "") && all isDigit (unpack s)) parts &&
     length axes <= 3 && all (> 0) axes && product axes <= 1024 &&
     (case axes of [_,_,z] => z <= 64; _ => True)

-- Diagnostics can reject an instruction but never select the assembler target.
inspectPtx : PtxTier -> String -> String -> Either String ()
inspectPtx tier entry source = do
  text <- clean Code [] (unpack source)
  let rows = filter (not . null) (map words (lines text))
      tokens = concat rows
      count = \k => length (filter (== k) tokens)
  ([".version", isa] :: [".target", arch] :: [".address_size","64"] :: _) <- pure rows
    | _ => Left "missing canonical PTX header"
  unless (ptxArch tier == arch && ptxIsa tier == isa) $ Left "PTX profile disagrees with plan"
  unless (all (\key => count key == 1) [".version",".target",".address_size"]) $
    Left "unsupported or ambiguous PTX profile"
  unless (any (isPrefixOf (".visible .entry " ++ entry ++ "(") . trim) (lines text) &&
          count ".entry" > 0 && isInfixOf "{" text && balanced [] (unpack text)) $
    Left "missing .entry, quoted text or malformed PTX delimiters"
  when (isInfixOf ".local" text) $ Left "PTX uses local memory"
  let req = map (drop 1) (filter (isPrefixOf [".reqntid"]) rows)
  unless (length req == count ".entry" && length req == count ".reqntid" &&
          count ".maxntid" == 0 && all bounds req) $ Left "invalid .reqntid"
  when (tier == PtxSm86 && isInfixOf "cp.async.bulk" text) $ Left "TMA on sm_86"
  when (tier == PtxSm86 && isInfixOf "tcgen05" text) $ Left ("tcgen05 on " ++ arch)
  Right ()

selfTest : Bool
selfTest =
  let body = ".visible .entry f()\n.reqntid 32, 1, 1\n{ ret; }\n"
      hdr = ".version 8.0\n.target sm_86\n.address_size 64\n"
      ok = hdr ++ body
      invalid = [ "", hdr, hdr ++ "// " ++ body, hdr ++ hdr ++ body
                , ".version 8.7\n.target sm_86\n.address_size 64\n" ++ body
                , ".version 8.0\n.target sm_999bogus\n.address_size 64\n" ++ body
                , ok ++ ".local", ok ++ ".target sm_86", ok ++ "}", ok ++ "/*"
                , ok ++ "tcgen05", ok ++ "cp.async.bulk", ok ++ "x .maxntid 32"
                , ok ++ ".reqntid 32", hdr ++ ".entry f()\n.reqntid 1,1,65\n{}"
                , hdr ++ ".entry f()\n.reqntid 1025\n{}" ]
      check = inspectPtx PtxSm86 "f"
  in check ok == Right () && all (\s => case check s of Left _ => True; _ => False) invalid

export
covering
lintPtx : String -> String -> IO Bool
lintPtx arch entry = do
  Just tier <- pure (find (\t => ptxArch t == arch) allPtxTiers)
    | Nothing => failure "unknown PTX tier"
  Right text <- readFile "/dev/fd/0" | Left err => failure (show err)
  Right () <- pure (inspectPtx tier entry text) | Left err => failure err
  pure True

covering
invoke : String -> List String -> IO Bool
invoke timeout args = do
  (out, status) <- System.Escaped.run (timeout :: "-k" :: "2" :: "90" :: args)
  putStr out
  pure (status == 0)

export
covering
run : List String -> IO Bool
run ["--self-test"] = if selfTest then putStrLn "GPU profile and launch mutations passed" *> pure True
                       else failure "GPU parser accepted a mutation or rejected a valid source"
run ["--plan", plan, "--expect-plan", digest] = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => failure "missing IDRIS_LLVM_ROOT"
  Just timeout <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => failure "missing IDRIS_LLVM_TIMEOUT"
  Just work <- getEnv "IDRIS_LLVM_WORK" | Nothing => failure "use ./dev"
  Just runtime <- getEnv "IDRIS_LLVM_RUNTIME_DIR" | Nothing => failure "missing IDRIS_LLVM_RUNTIME_DIR"
  let tools = root ++ "/.toolchain"
      llvm = tools ++ "/llvm"
      ml = root ++ "/packages/device-hosts/Ml/"
      probe = work ++ "/gpu-probe"
  host <- Platform.target tools
  let extra = case host.platform of
        Apple _ => ["-fobjc-arc",ml ++ "MetalSession.mm","-framework","Foundation","-framework","Metal","-lobjc"]
        _ => ["-pthread","-lm"]
  True <- invoke timeout (["env","-u","LIBRARY_PATH","-u","CPATH",llvm ++ "/bin/clang++",
      "--target=" ++ host.triple,"-std=c++26","-fno-exceptions","-fno-rtti","-Wall","-Wextra","-Werror",
      "-D_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_EXTENSIVE","-fuse-ld=lld","-nostdlib++"] ++
      baseline host.platform ++ ["-O3","-UNDEBUG","-ffp-contract=off",ml ++ "Plan.cc",
                                 "-x","c++",root ++ "/tools/idris/MetalProbe.m","-x","none"] ++
      extra ++ [runtime ++ "/libidris_rt.a",tools ++ "/sysroot/usr/lib/libgmp.a",llvm ++ "/lib/libc++.a",
                llvm ++ "/lib/libc++abi.a","-o",probe])
    | False => failure "GPUPlan probe build failed"
  invoke timeout [probe,plan,digest]
run _ = failure "expected gpu-check --plan FILE --expect-plan HEX or gpu-check --self-test"
