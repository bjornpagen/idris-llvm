-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module ArchiveTest

import Data.List
import Data.String
import Platform
import System
import System.File

%default total

data Sample = Clean | External | Constructor | Destructor | Blind | Local | Teardown
            | PrivateEntry | PrivateNew | PublicNew | WithNew | PrivateCounter
data Layout = Plain | Carried | Mixed Sample

-- Only the unresolved ABI symbol matters. The fixture needs no C++ library.
source : Sample -> String
source sample = entry sample ++ body sample
  where
    start, provider : String
    start = "int idris_rt_start(void) { return 0; }\n"
    provider = "void *_Znwm(unsigned long n) { return 0; }"

    entry : Sample -> String
    entry Blind = ""
    entry PrivateEntry = "__attribute__((used)) static " ++ start
    entry PrivateNew = ""
    entry PublicNew = ""
    entry _ = start

    body : Sample -> String
    body Clean = ""
    body External = "extern void *_Znwm(unsigned long); void *cell(void) { return _Znwm(4); }"
    body Constructor = "extern void init(void); __attribute__((constructor)) static void start(void) { init(); }"
    body Destructor = "extern void done(void); __attribute__((destructor)) static void end(void) { done(); }"
    body Local = "static _Thread_local int depth; int deeper(void) { return ++depth; }"
    body Teardown = "void _malloc_thread_cleanup(void) {}"
    body Blind = "int other(void) { return 0; }"
    body PrivateEntry = ""
    body PrivateNew = "__attribute__((used)) static " ++ provider
    body PublicNew = provider
    body WithNew = provider
    body PrivateCounter = "__attribute__((used)) static int CELLS_HELD;"

record Tools where
  constructor Setup
  bin, timeout, cli, dir : String

covering
invoke : Tools -> String -> List String -> IO ()
invoke tools name args = do
  (output, 0) <- System.Escaped.run ([tools.timeout, "60", tools.bin ++ name] ++ args)
    | (text, status) => die (name ++ " exited " ++ show status ++ "\n" ++ text)
  pure ()

covering
member : Tools -> String -> String -> Layout -> Sample -> IO ()
member t triple label layout sample = do
  let out = t.dir ++ "/" ++ label ++ ".o"
      apple = isInfixOf "-apple-" triple
      args = ["--target=" ++ triple, "-O2", "-c"]
      carry = if apple then ["-fembed-bitcode=all"] else ["-flto=full", "-ffat-lto-objects"]
  case layout of
    Plain => compile sample args out
    Carried => compile sample (args ++ carry) out
    Mixed other => do
      let section = if apple then "__LLVM,__bitcode" else ".llvm.lto"
      let native = t.dir ++ "/native.o"
      let bc = t.dir ++ "/other.bc"
      compile sample args native
      compile other ("-emit-llvm" :: args) bc
      invoke t "llvm-objcopy" ["--add-section", section ++ "=" ++ bc, native, out]
  where
    covering
    compile : Sample -> List String -> String -> IO ()
    compile s opts out = do
      let file = t.dir ++ "/sample.c"
      Right () <- writeFile file (source s ++ "\n") | Left err => die (show err)
      invoke t "clang" (opts ++ [file, "-o", out])

data Verdict = Accept | Reject String

covering
verdict : Tools -> String -> String -> String -> Verdict -> IO Bool
verdict t label mode path expected = do
  (report, status) <- System.Escaped.run [t.timeout, "120", t.cli, "archive-check", mode, path]
  let (code, description, named) = case expected of
        Accept => (0, "", True)
        Reject s => (1, ", naming " ++ s, isInfixOf s report)
  if status == code && named
    then do putStrLn (label ++ ": exit " ++ show status ++ description); pure True
    else do putStrLn (label ++ ": got " ++ show status ++ ", expected " ++ show code ++ description)
            putStr report
            pure False

covering
archive : Tools -> String -> String -> List String -> Verdict -> IO Bool
archive t label mode members expected = do
  let path = t.dir ++ "/" ++ label ++ ".a"
  invoke t "llvm-ar" (["rcs", path] ++ map (\m => t.dir ++ "/" ++ m ++ ".o") members)
  verdict t label mode path expected

Row : Type
Row = (String, Layout, Sample, Verdict)

hostRows : List Row
hostRows =
  [ ("clean", Plain, Clean, Accept)
  , ("cxx", Plain, External, Reject "_Znwm")
  , ("ctor", Plain, Constructor, Reject "ctor.o")
  , ("dtor", Plain, Destructor, Reject "dtor.o")
  , ("blind", Plain, Blind, Reject "idris_rt_start")
  , ("tls", Plain, Local, Reject "tls.o")
  , ("teardown", Plain, Teardown, Reject "_malloc_thread_cleanup") ]

formatRows : String -> String -> String -> List Row
formatRows ctor dtor tls =
  [ ("clean", Plain, Clean, Accept)
  , ("cxx", Plain, External, Reject "_Znwm")
  , ("ctor", Plain, Constructor, Reject ctor)
  , ("dtor", Plain, Destructor, Reject dtor)
  , ("carried-clean", Carried, Clean, Accept)
  , ("carried-cxx", Carried, External, Reject "_Znwm")
  , ("carried-ctor", Carried, Constructor, Reject ctor)
  , ("native-cxx-bitcode-clean", Mixed Clean, External, Reject "_Znwm")
  , ("native-clean-bitcode-cxx", Mixed External, Clean, Reject "_Znwm")
  , ("private-entry", Plain, PrivateEntry, Reject "idris_rt_start")
  , ("private-counter", Plain, PrivateCounter, Reject "CELLS_HELD")
  , ("missing-native-entry", Mixed Clean, Blind, Reject "idris_rt_start")
  , ("missing-bitcode-entry", Mixed Blind, Clean, Reject "idris_rt_start")
  , ("native-needs-new", Mixed WithNew, External, Reject "_Znwm")
  , ("bitcode-needs-new", Mixed External, WithNew, Reject "_Znwm")
  , ("tls", Plain, Local, Reject tls)
  , ("teardown", Plain, Teardown, Reject "_malloc_thread_cleanup") ]

covering
cases : Tools -> String -> String -> List Row -> IO Bool
cases t mode triple rows = do
  oks <- for rows $ \(name, layout, sample, expected) => do
    let label = if mode == "wrapper" then name else mode ++ "-" ++ name
    member t triple label layout sample
    archive t label mode [label] expected
  pure (all id oks)

export
covering
run : List String -> IO Bool
run [runtime] = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => die "missing IDRIS_LLVM_ROOT"
  Just timeout <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => die "missing IDRIS_LLVM_TIMEOUT"
  Just tool <- getEnv "IDRIS_LLVM_TOOL" | Nothing => die "missing IDRIS_LLVM_TOOL"
  let tc = root ++ "/.toolchain"
  host <- target tc
  (tmp, 0) <- System.run "mktemp -d" | _ => die "cannot create archive test directory"
  let t = Setup (tc ++ "/llvm/bin/") timeout tool (trim tmp)
  real <- verdict t "runtime" "wrapper" runtime Accept
  localChecks <- cases t "wrapper" host.triple hostRows
  elf <- cases t "elf" "x86_64-unknown-linux-musl" (formatRows ".init_array" ".fini_array" ".tbss")
  macho <- cases t "macho" "x86_64-apple-macosx14.0" (formatRows "__mod_init_func" "__mod_init_func" "__thread_bss")
  wrong <- archive t "macho-as-elf" "elf" ["macho-cxx"] (Reject "idris_rt_start")
  arm <- cases t "macho" "arm64-apple-macosx14.0" [("arm64-embedded", Carried, Clean, Accept)]
  pair <- archive t "clean-then-cxx" "wrapper" ["clean", "cxx"] (Reject "_Znwm")
  member t host.triple "private" Plain PrivateNew
  member t host.triple "public" Plain PublicNew
  hidden <- archive t "private-provider" "wrapper" ["private", "cxx"] (Reject "_Znwm")
  visible <- archive t "public-provider" "wrapper" ["public", "cxx"] Accept
  empty <- archive t "empty" "wrapper" [] (Reject "idris_rt_start")
  (_, status) <- System.Escaped.run ["rm", "-rf", t.dir]
  pure (status == 0 && real && localChecks && elf && macho && wrong && arm && pair && hidden && visible && empty)
run _ = do putStrLn "archive-test RUNTIME_ARCHIVE"; pure False
