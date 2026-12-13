-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module GpuGate

import Data.List
import Data.List1
import Data.String
import System
import System.Directory
import System.Escape
import System.File

%default total

data Artifact = PTX String String | Metal String String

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

balanced : Nat -> List Char -> Bool
balanced n [] = n == 0
balanced n ('{' :: xs) = balanced (S n) xs
balanced Z ('}' :: xs) = False
balanced (S n) ('}' :: xs) = balanced n xs
balanced n (_ :: xs) = balanced n xs

bounds : List String -> Bool
bounds (".maxntid" :: dims) =
  let parts = forget (split (== ',') (concat dims))
      Just axes = traverse (parsePositive {a = Integer}) parts | Nothing => False
      size = product axes
  in length axes <= 3 && size > 0 && size <= 1024 && mod size 32 == 0
bounds _ = True

version : List String -> Bool
version [".version", v] = case forget (split (== '.') v) of
  [a, b] => a /= "" && b /= "" && all isDigit (unpack (a ++ b))
  _ => False
version _ = False

target : String -> Either String String
target source = do
  text <- clean Code [] (unpack source)
  let rows = map words (lines text)
  arch <- case mapMaybe readArch rows of
    [a] => Right a
    _ => Left "expected one .target sm_<arch>"
  unless (any version rows && elem [".address_size", "64"] rows) $
    Left "expected .version and .address_size 64"
  unless (elem ".entry" (concat rows) && isInfixOf "{" text && balanced 0 (unpack text)) $
    Left "missing .entry or unbalanced PTX braces"
  when (isInfixOf ".local" text) $ Left "PTX uses local memory"
  unless (all bounds rows) $ Left "invalid .maxntid"
  when (arch == "sm_86" && isInfixOf "cp.async.bulk.tensor" text) $ Left "TMA on sm_86"
  when (elem arch ["sm_86", "sm_120a"] && isInfixOf "tcgen05" text) $ Left ("tcgen05 on " ++ arch)
  Right arch
  where
    readArch : List String -> Maybe String
    readArch [".target", a] = case unpack a of
      's' :: 'm' :: '_' :: d :: xs => if isDigit d && all isAlphaNum xs then Just a else Nothing
      _ => Nothing
    readArch _ = Nothing

covering
load : String -> IO (Either String Artifact)
load path = do
  Right text <- readFile path | Left err => pure (Left (path ++ ": " ++ show err))
  if isSuffixOf ".metal" path
    then pure (Right (Metal path (if isInfixOf "<metal_tensor>" text then "4.0" else "3.2")))
    else if isSuffixOf ".ptx" path
      then case target text of
        Left err => pure (Left (path ++ ": " ++ err))
        Right arch => pure (Right (PTX path arch))
      else pure (Left ("expected .metal or .ptx: " ++ path))

-- Native tools receive separate arguments and write only to this invocation's directory.
covering
invoke : String -> List String -> IO Bool
invoke timeout args = do
  (out, status) <- System.Escaped.run (timeout :: "90" :: args)
  putStr out
  pure (status == 0)

covering
ptx : String -> String -> List (String, String) -> IO Bool
ptx _ _ [] = pure True
ptx timeout dir files = do
  traverse_ (\(path, arch) => putStrLn (path ++ " PTX source checked " ++ arch)) files
  (_, 0) <- System.run "command -v ptxas"
    | _ => do putStrLn "ptxas unavailable. Assembly and spill diagnostics skipped."; pure True
  all id <$> traverse (\(path, arch) => invoke timeout ["ptxas", "-arch=" ++ arch, "-v",
    "--warn-on-spills", "--Werror", "-o", dir ++ "/out.cubin", path]) files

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
  when (offline /= 0) (putStrLn "Offline Metal compiler unavailable. -Werror skipped.")
  putStrLn "Metal kernel SIMD max_threads static_bytes device_limit"
  all id <$> for files (\(path, version) => do
    True <- (if offline == 0
      then invoke timeout (compiler ++ ["-std=metal" ++ version, "-Werror", "-c", path, "-o", dir ++ "/out.air"])
      else pure True)
      | False => failure (path ++ ": Metal compilation failed")
    (out, status) <- System.Escaped.run [timeout, "90", probe, path, version]
    putStrLn path
    putStr out
    if status == 0 && not (null (lines out)) && all resources (lines out)
      then pure True
      else failure (path ++ ": expected compute kernels with SIMD 32, >=256 threads and <=32 KiB static threadgroup memory"))

export
covering
run : List String -> IO Bool
run [] = failure "supply emitted .ptx or .metal files"
run paths = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => failure "missing IDRIS_LLVM_ROOT"
  Just timeout <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => failure "missing IDRIS_LLVM_TIMEOUT"
  Right files <- sequence <$> traverse (\p => load (if isPrefixOf "-" p then "./" ++ p else p)) paths | Left err => failure err
  (tmp, 0) <- System.run "mktemp -d" | _ => failure "cannot create GPU working directory"
  let dir = trim tmp
  let (nv, apple) = foldr groupFiles ([], []) files
  p <- ptx timeout dir nv
  m <- metal timeout root dir apple
  traverse_ (\name => ignore (removeFile (dir ++ "/" ++ name))) ["probe", "out.air", "out.cubin"]
  removeDir dir
  pure (p && m)
  where
    groupFiles : Artifact -> (List (String, String), List (String, String)) ->
                             (List (String, String), List (String, String))
    groupFiles (PTX f a) (ps, ms) = ((f, a) :: ps, ms)
    groupFiles (Metal f v) (ps, ms) = (ps, (f, v) :: ms)
