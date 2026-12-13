-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Archive

import Data.List
import Data.SortedSet as Set
import Data.String
import Platform
import System

%default total

data Format = ELF | MachO

format : Platform -> Format
format (Apple _) = MachO
format _ = ELF

-- Only the C library's two registration functions are external C++ ABI names
-- that the runtime may use. A definition in another archive member is local.
cxx : String -> Bool
cxx name =
  not (elem name ["__cxa_atexit", "__cxa_finalize"]) &&
  (name == "__dynamic_cast" ||
   any (\start => isPrefixOf start name)
       ["_Z", "__cxa_", "__cxxabi", "__gxx_", "__gcc_personality", "_Unwind_"])

record Symbols where
  constructor Names
  defined, unresolved : SortedSet String

symbol : Format -> Symbols -> String -> Symbols
symbol fmt acc line = case reverse (words line) of
  raw :: kind :: _ =>
    let name = case (fmt, unpack raw) of
          (MachO, '_' :: cs) => pack cs
          _ => raw
    in if elem kind ["U", "w", "v"]
          then { unresolved $= Set.insert name } acc
          else { defined $= Set.insert name } acc
  _ => acc

-- The checked archive alone keeps a live count. Shards return their allocator
-- leases explicitly, so a libc teardown hook would compete with that return.
badDefinition : String -> Bool
badDefinition name = name == "_malloc_thread_cleanup" ||
  any (\part => isInfixOf part name) ["cellsHeld", "idris_rt_cells_held", "CELLS_HELD"]

forbidden : Format -> List String
forbidden ELF = [".init_array", ".fini_array", ".ctors", ".dtors", ".preinit_array", ".tdata", ".tbss"]
forbidden MachO = ["__mod_init_func", "__mod_term_func", "__init_offsets",
                   "__thread_vars", "__thread_data", "__thread_bss"]

sections : Format -> String -> List String -> List String
sections _ _ [] = []
sections fmt member (row :: rest) =
  if isInfixOf "file format " row then sections fmt (trim row) rest
  else case words row of
    idx :: name :: size :: _ =>
      if all isDigit (unpack idx) &&
         any (\s => name == s || isPrefixOf (s ++ ".") name) (forbidden fmt)
        then (member ++ " " ++ name) :: sections fmt member rest
        else sections fmt member rest
    _ => sections fmt member rest

covering
inspect : String -> String -> Format -> String -> IO Bool
inspect bin timeout fmt path = do
  -- Embedded bitcode and native code can expose different definitions.
  -- Each link must resolve its references entirely within its own view.
  Just native <- view ["--no-llvm-bc"] | Nothing => pure False
  Just bitcode <- view [] | Nothing => pure False
  Just headers <- readTool "llvm-objdump" ["--section-headers"] | Nothing => pure False
  let rejected = nub (native ++ bitcode) ++ sections fmt "" (lines headers)
  when (null rejected) (putStrLn (path ++ ": runtime archive checked"))
  traverse_ (\reason => putStrLn (path ++ ": invalid archive: " ++ reason)) rejected
  pure (null rejected)
  where
    covering
    readTool : String -> List String -> IO (Maybe String)
    readTool tool flags = do
      (out, 0) <- System.Escaped.run ([timeout, "60", "env", "LC_ALL=C", bin ++ tool] ++ flags ++ [path])
        | _ => do putStrLn (tool ++ " failed on " ++ path); pure Nothing
      pure (Just out)

    covering
    view : List String -> IO (Maybe (List String))
    view flags = do
      let nm = readTool "llvm-nm" . (("--print-file-name" :: flags) ++)
      Just visible <- nm ["--extern-only"] | Nothing => pure Nothing
      -- The counter prohibition includes definitions private to one member.
      Just definitions <- nm ["--defined-only"] | Nothing => pure Nothing
      let scan = foldl (symbol fmt) (Names Set.empty Set.empty) . lines
          names = scan visible
          missing = if Set.contains "idris_rt_start" names.defined then [] else ["no idris_rt_start"]
          external = filter (\s => cxx s && not (Set.contains s names.defined)) (Set.toList names.unresolved)
          invalid = filter badDefinition (Set.toList (scan definitions).defined)
      pure (Just (missing ++ external ++ invalid))

export
covering
check : List String -> IO Bool
check [mode, path] = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
  Just timeout <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "missing IDRIS_LLVM_TIMEOUT"
  let tc = root ++ "/.toolchain"
  fmt <- case mode of
    "wrapper" => do host <- target tc; pure (format host.platform)
    "elf" => pure ELF
    "macho" => pure MachO
    _ => die "expected wrapper, elf or macho"
  inspect (tc ++ "/llvm/bin/") timeout fmt path
check _ = do putStrLn "archive-check (wrapper|elf|macho) ARCHIVE"; pure False
