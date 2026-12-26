-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module GpuGate

import Array.Gpu
import Data.Buffer
import Data.Either
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import System
import System.Directory
import System.Escape
import System.File
import System.File.Buffer

%default total

-- Preserve the exact PTX that passed the profile and launch checks.
Artifact : Type
Artifact = Either (String, String, String) (String, String)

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
bounds (key :: dims) =
  if elem key [".maxntid", ".reqntid"] then
    let parts = map trim (forget (split (== ',') (unwords dims)))
        Just axes = traverse (parsePositive {a = Integer}) parts | Nothing => False
    in all (\s => not (s == "") && all isDigit (unpack s)) parts &&
       length axes <= 3 && all (> 0) axes && product axes <= 1024 &&
       (case axes of [_,_,z] => z <= 64; _ => True)
  else True
bounds [] = True

-- Each architecture has one admitted assembler dialect.
target : String -> Either String String
target source = do
  text <- clean Code [] (unpack source)
  let rows = filter (not . null) (map words (lines text))
      tokens = concat rows
      count = \k => length (filter (== k) tokens)
  ([".version", isa] :: [".target", arch] :: [".address_size","64"] :: _) <- pure rows
    | _ => Left "missing canonical PTX header"
  let Just tier = find (\t => ptxArch t == arch && ptxIsa t == isa) allPtxTiers
        | Nothing => Left "unsupported or ambiguous PTX profile"
  unless (all (\key => count key == 1) [".version",".target",".address_size"]) $
    Left "unsupported or ambiguous PTX profile"
  unless (count ".entry" > 0 && isInfixOf "{" text && balanced [] (unpack text)) $
    Left "missing .entry, quoted text or malformed PTX delimiters"
  when (isInfixOf ".local" text) $ Left "PTX uses local memory"
  let req = filter (isPrefixOf [".reqntid"]) rows
  unless (length req == count ".entry" && length req == count ".reqntid" &&
          count ".maxntid" == 0 && all bounds req) $ Left "invalid .reqntid"
  when (tier == PtxSm86 && isInfixOf "cp.async.bulk" text) $ Left "TMA on sm_86"
  when (tier == PtxSm86 && isInfixOf "tcgen05" text) $ Left ("tcgen05 on " ++ arch)
  Right arch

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
  in target ok == Right "sm_86" && all (\s => case target s of Left _ => True; _ => False) invalid

covering
load : String -> IO (Either String Artifact)
load path = do
  Right text <- readFile path | Left err => pure (Left (path ++ ": " ++ show err))
  if isSuffixOf ".metal" path
    then case lines text of
      hdr :: _ => case find (\p => hdr == "// " ++ show p) allGpuProfiles of
        Just (ProfMetal tier) =>
          if tier == MetalM2 && (isInfixOf "metal_tensor" text || isInfixOf "mpp::" text)
            then pure (Left "M2 cannot authorize cooperative tensors")
            else pure (Right (Right (path, show (ProfMetal tier))))
        _ => pure (Left "missing explicit Metal profile")
      [] => pure (Left "missing explicit Metal profile")
    else if isSuffixOf ".ptx" path
      then case target text of
        Left err => pure (Left (path ++ ": " ++ err))
        Right arch => pure (Right (Left (path, arch, text)))
      else pure (Left ("expected .metal or .ptx: " ++ path))

covering
invoke : String -> List String -> IO Bool
invoke timeout args = do
  (out, status) <- System.Escaped.run (timeout :: "-k" :: "2" :: "90" :: args)
  putStr out
  pure (status == 0)

covering
image : String -> List Bits8 -> IO Bool
image path magic = do
  Right buf <- createBufferFromFile path | Left _ => pure False
  if !(rawSize buf) <= 64 then pure False else do
    prefixBytes <- traverse (getBits8 buf) [0,1,2,3]
    pure (prefixBytes == magic)

covering
ptx : String -> String -> Bool -> List (String, String, String) -> IO Bool
ptx _ _ _ [] = pure True
ptx timeout dir keep files = do
  (banner, 0) <- System.Escaped.run [timeout, "15", "ptxas", "--version"]
    | _ => failure "BLOCKED: ptxas unavailable, no assembled image"
  if not (isInfixOf "ptxas" banner) then failure "invalid assembler identity" else
    all id <$> for (zip [1..length files] files) (\(i, (path, arch, text)) => do
      let src = dir ++ "/" ++ show i ++ ".ptx"
          out = src ++ ".cubin"
      Right () <- writeFile src text | Left err => failure (show err)
      (log, status) <- System.run (escapeCmd [timeout, "-k", "2", "90", "ptxas", "-arch=" ++ arch,
        "-v", "--fmad=false", "--warn-on-spills", "--warning-as-error", "-o", out, src] ++ " 2>&1")
      putStr log
      let recordLog : IO (Either FileError ())
          recordLog = if keep then writeFile (src ++ ".log") log else removeFile src
      Right () <- recordLog | Left err => failure (show err)
      True <- pure (status == 0) | False => failure (path ++ ": assembly failed")
      True <- image out [127,69,76,70] | False => failure (path ++ ": missing ELF cubin")
      unless keep $ ignore (removeFile out)
      putStrLn (path ++ " assembled for " ++ arch ++ if keep then " in " ++ out else "")
      pure True)
resources : String -> Bool
resources row = case words row of
  [_, width, threads, bytes, limit] =>
    case traverse (parsePositive {a = Integer}) [width, threads, bytes, limit] of
      Just [32, n, used, available] => n >= 256 && used <= min 32768 available
      _ => False
  _ => False

covering
metal : String -> String -> String -> List (String, String) -> IO Bool
metal _ _ _ [] = pure True
metal timeout root dir files = do
  (sdk, 0) <- System.Escaped.run [timeout, "15", "xcrun", "--sdk", "macosx", "--show-sdk-path"]
    | _ => failure "Metal inspection requires a macOS SDK"
  let probe = dir ++ "/probe"
  True <- invoke timeout ["env", "-u", "LIBRARY_PATH", "-u", "CPATH",
    root ++ "/.toolchain/llvm/bin/clang", "-isysroot", trim sdk, "-mmacosx-version-min=15.0",
    "-fuse-ld=lld", "-fobjc-arc", "-Wall", "-Wextra", "-Werror",
    root ++ "/tools/idris/MetalProbe.m", "-framework", "Metal", "-o", probe]
    | False => failure "Metal probe build failed"
  let compiler = ["xcrun", "--sdk", "macosx", "metal"]
  (_, offline) <- System.run (escapeCmd (timeout :: "15" :: compiler ++ ["--version"]) ++ " 2>&1")
  True <- pure (offline == 0) | False => failure "BLOCKED: offline Metal compiler unavailable"
  putStrLn "Metal kernel SIMD max_threads static_bytes device_limit"
  all id <$> for (zip [1..length files] files) (\(i, (path, profile)) => do
    let air = dir ++ "/" ++ show i ++ ".air"
    True <- invoke timeout (compiler ++ ["-std=metal4.0", "-fno-fast-math", "-Werror", "-c", path, "-o", air])
      | False => failure (path ++ ": Metal compilation failed")
    True <- image air [222,192,23,11] | False => failure (path ++ ": missing AIR image")
    ignore (removeFile air)
    (out, status) <- System.Escaped.run [timeout, "90", probe, path, profile]
    putStrLn path
    putStr out
    if status == 0 && not (null (lines out)) && all resources (lines out)
      then pure True
      else failure (path ++ ": expected compute kernels with SIMD 32, >=256 threads and <=32 KiB static threadgroup memory"))

export
covering
run : List String -> IO Bool
run ["--self-test"] = if selfTest then putStrLn "GPU profile and launch mutations passed" *> pure True
                       else failure "GPU parser accepted a mutation or rejected a valid source"
run args = do
  let (save, paths) = case args of
        "--ptx-out" :: d :: fs => (Just d, fs)
        _ => (Nothing, args)
  False <- pure (null paths) | True => failure "supply emitted .ptx or .metal files"
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => failure "missing IDRIS_LLVM_ROOT"
  Just timeout <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => failure "missing IDRIS_LLVM_TIMEOUT"
  Right files <- sequence <$> traverse (\p => load (if isPrefixOf "-" p then "./" ++ p else p)) paths | Left err => failure err
  let (nv, apple) = partitionEithers files
  False <- pure (isJust save && not (null apple)) | True => failure "expected PTX-only inputs for --ptx-out"
  (dir, 0) <- case save of
    Nothing => do tmp <- fromMaybe "/tmp" <$> getEnv "TMPDIR"
                  map (mapFst trim) (System.Escaped.run ["mktemp", "-d", tmp ++ "/gpu.XXXXXXXX"])
    Just d => do Right () <- createDir d | Left _ => pure (d, 1)
                 pure (if isPrefixOf "-" d then "./" ++ d else d, 0)
    | _ => failure "expected a fresh GPU working directory"
  p <- ptx timeout dir (isJust save) nv
  m <- metal timeout root dir apple
  unless (isJust save) $ do ignore (removeFile (dir ++ "/probe")); removeDir dir
  pure (p && m)
