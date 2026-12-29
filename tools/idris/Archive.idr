-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Archive

import Data.List
import Data.SortedSet as Set
import Data.String
import Platform
import System
import System.File

%default total

public export
data Build = Release | Checked

export
suffix : Build -> String
suffix Release = ""
suffix Checked = "_checked"

export
members : Build -> List String
members build =
  ["idris_rt" ++ suffix build ++ ".o", "idris_rt" ++ suffix build ++ "_entry.o", "idris_rt_shard.o",
   "idris_rt_reactor_native.o", "cpu.c.o", "Snmalloc.cc.o", "Simd.cc.o", "simdutf.cpp.o"]

-- What a program asks for. No member refers to these, so only this list
-- shows that the entry, the shard pool and the reactor are the right objects.
requested : Build -> List String
requested build = ["idris_rt_start" ++ suffix build, "idris_rt_shard_open", "idris_rt_reactor_start"]

-- Names the library must define itself. The C library has the two C++
-- registration functions, and each program brings its own built facts.
ours : String -> Bool
ours name =
  not (elem name ["__cxa_atexit", "__cxa_finalize", "idris_rt_program_built"]) &&
  (name == "__dynamic_cast" ||
   any (\start => isPrefixOf start name)
       ["idris_", "_Z", "__cxa_", "__cxxabi", "__gxx_", "__gcc_personality", "_Unwind_"])

-- The checked library alone keeps a live count. Shards return their allocator
-- leases explicitly, so a libc teardown hook would compete with that return.
banned : Build -> String -> Bool
banned Release name = name == "_malloc_thread_cleanup" || isInfixOf "cells_held" (toLower name)
banned Checked name = name == "_malloc_thread_cleanup"

record Symbol where
  constructor Named
  row, kind, name : String

symbols : Platform -> String -> List Symbol
symbols p = mapMaybe (\row => parse row (reverse (words row))) . lines
  where
    bare : Platform -> String -> String
    bare (Apple _) raw = if isPrefixOf "_" raw then substr 1 (length raw) raw else raw
    bare _ raw = raw

    parse : String -> List String -> Maybe Symbol
    parse row (raw :: kind :: _) = Just (Named row kind (bare p raw))
    parse _ _ = Nothing

names : (String -> Bool) -> List Symbol -> SortedSet String
names want = Set.fromList . map (.name) . filter (want . (.kind))

undefined, visible : String -> Bool
undefined kind = elem kind ["U", "w", "v"]
visible kind = kind /= "U" && toUpper kind == kind

elfSections : List String
elfSections = [".init_array", ".fini_array", ".ctors", ".dtors", ".preinit_array", ".tdata", ".tbss"]

-- The object format, and its sections for thread-local variables and for
-- code that runs before or after main.
format : Platform -> (String, List String)
format (Apple _) = ("mach-o arm64", ["__mod_init_func", "__mod_term_func", "__init_offsets",
                                     "__thread_vars", "__thread_data", "__thread_bss"])
format LinuxX64 = ("elf64-x86-64", elfSections)
format LinuxArm4 = ("elf64-littleaarch64", elfSections)
format LinuxArm16 = ("elf64-littleaarch64", elfSections)

sections : Platform -> String -> List String -> List String
sections _ _ [] = []
sections p member (row :: rest) =
  if isInfixOf "file format " row
    then (if isSuffixOf (fst (format p)) row then [] else [row]) ++ sections p row rest
    else map ((member ++ " ") ++) (filter bad (take 1 (drop 1 (words row)))) ++ sections p member rest
  where
    bad : String -> Bool
    bad name = any (\s => name == s || isPrefixOf (s ++ ".") name) (snd (format p))

-- The same two facts in a module's text, where they have no section yet.
globals : String -> Maybe String
globals row = case words row of
  name :: rest => if isPrefixOf "@llvm.global_" name || isPrefixOf "@" name &&
      any (isPrefixOf "thread_local") (takeWhile (\w => w /= "global" && w /= "constant") rest)
    then Just name else Nothing
  [] => Nothing

export
covering
tool : String -> List String -> IO String
tool name args = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
  Just timeout <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "missing IDRIS_LLVM_TIMEOUT"
  (out, 0) <- System.Escaped.run ([timeout, "60", "env", "LC_ALL=C", root ++ "/.toolchain/llvm/bin/" ++ name] ++ args)
    | (text, status) => die (name ++ " exited " ++ show status ++ ": " ++ unwords args ++ "\n" ++ text)
  pure out

-- What is wrong with the files in one runtime directory. Programs link the
-- machine code of a library's members, and release programs also link the
-- module idris_rt.thin.o in place of the member compiled from it.
export
covering
faults : Platform -> String -> IO (List String)
faults p dir = do
  let thin = dir ++ "/idris_rt.thin.o"
  inline <- symbols p <$> tool "llvm-nm" ["--print-file-name", thin]
  early <- mapMaybe globals . lines <$> tool "opt" ["-S", thin, "-o", "-"]
  (own, release) <- library Release inline
  (_, checked) <- library Checked []
  let core = names visible (filter (isInfixOf ":idris_rt.o: " . (.row)) own)
      stale = Set.toList (difference core (names visible inline))
      wasm = dir ++ "/wasm64-unknown-unknown/libidris_rt.a"
  wasmFaults <- if !(exists wasm)
                  then do
                    wListed <- lines <$> tool "llvm-ar" ["t", wasm]
                    wHeaders <- lines <$> tool "llvm-objdump" ["--section-headers", wasm]
                    let badHdr = filter (\r => isInfixOf "file format " r && not (isInfixOf "wasm" (toLower r))) wHeaders
                    pure (map ((wasm ++ ": ") ++)
                      ((if null wListed then ["empty archive"] else []) ++ badHdr))
                  else pure []
  pure (release ++ checked ++ wasmFaults ++ map ("idris_rt.thin.o: " ++) (early ++ map ("no " ++) stale))
  where
    covering
    library : Build -> List Symbol -> IO (List Symbol, List String)
    library build inline = do
      let path = dir ++ "/libidris_rt" ++ suffix build ++ ".a"
      listed <- lines <$> tool "llvm-ar" ["t", path]
      own <- symbols p <$> tool "llvm-nm" ["--no-llvm-bc", "--print-file-name", path]
      headers <- lines <$> tool "llvm-objdump" ["--section-headers", path]
      let linked = own ++ inline
          asked = union (Set.fromList (requested build)) (names undefined linked)
          missing = filter ours (Set.toList (difference asked (names visible own)))
          extra = filter (banned build) (Set.toList (names (not . undefined) linked))
      pure (own, map ((path ++ ": ") ++)
        (map ("no member " ++) (members build \\ listed) ++ map ("extra member " ++) (listed \\ members build) ++
         map ("no " ++) missing ++ extra ++ sections p "" headers))

export
covering
check : List String -> IO Bool
check ["wrapper", path] = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
  let dir = pack (reverse (drop 1 (dropWhile (/= '/') (reverse (unpack path)))))
  found <- faults !((.platform) <$> target (root ++ "/.toolchain")) dir
  when (null found) (putStrLn (dir ++ ": runtime libraries checked"))
  traverse_ (putStrLn . ("invalid runtime: " ++)) found
  pure (null found)
check _ = do putStrLn "archive-check wrapper RUNTIME_DIR/libidris_rt.a"; pure False
