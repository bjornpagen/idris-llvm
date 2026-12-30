-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module ArchiveTest

import Archive
import Data.Buffer
import Data.List
import Data.String
import Platform
import System
import System.File
import System.File.Buffer

%default total

-- One library of a sound runtime with members taken out and with members of
-- this C source put in, and source added to the thin module. The check has
-- to name every fault expected here, and find none where none is.
record Trial where
  constructor Change
  build : Build
  out : List String
  new : List (String, String)
  thin : String
  expected : List String

-- The smallest runtime that has every member and every name asked of it.
source : String -> String
source "idris_rt.o" = "void idris_rt_launch(void) {}"
source "idris_rt_entry.o" = "void idris_rt_launch(void); void idris_rt_start(void) { idris_rt_launch(); }"
source "idris_rt_checked.o" = "int CELLS_HELD; void idris_rt_launch_checked(void) {}"
source "idris_rt_checked_entry.o" =
  "void idris_rt_launch_checked(void); void idris_rt_start_checked(void) { idris_rt_launch_checked(); }"
source "idris_rt_shard.o" = "void idris_rt_shard_open(void) {}"
source "idris_rt_reactor_native.o" = "void idris_rt_reactor_start(void) {}"
source _ = "typedef int nothing;"

local, startup, teardown, external, provider, counter : String
local = "static _Thread_local int depth; int deeper(void) { return ++depth; }"
startup = "extern void init(void); __attribute__((constructor)) static void start(void) { init(); }"
teardown = "extern void done(void); __attribute__((destructor)) static void end(void) { done(); }"
external = "extern void *_Znwm(unsigned long); void *cell(void) { return _Znwm(4); }"
provider = "void *_Znwm(unsigned long n) { return 0; }"
counter = "__attribute__((used)) static int CELLS_HELD;"

trials : List Trial
trials = Change Release [] [] "" [] :: concatMap both [Release, Checked] ++
  [ Change Release [] [("cpu.c.o", counter), ("idris_rt.o", source "idris_rt.o" ++ " void idris_rt_later(void) {}")] ""
      ["CELLS_HELD", "thin.o: no idris_rt_later"]
  , Change Release [] [] (local ++ startup ++ external) ["thin.o: @depth", "thin.o: @llvm.global_ctors", "no _Znwm"]
  , Change Release [] [] (teardown ++ counter) ["thin.o: @llvm.global_", "CELLS_HELD"] ]
  where
    both : Build -> List Trial
    both b =
      [ Change b (members b) [] "" (map ("no member " ++) (members b))
      , Change b []
          [ ("extra.o", source ""), ("idris_rt_shard.o", source ""), ("Simd.cc.o", local), ("cpu.c.o", startup)
          , ("Snmalloc.cc.o", teardown), ("simdutf.cpp.o", "void _malloc_thread_cleanup(void) {}")
          , ("idris_rt" ++ suffix b ++ "_entry.o",
             "__attribute__((used)) static void idris_rt_start" ++ suffix b ++ "(void) {}") ] ""
          [ "extra member extra.o", "no idris_rt_shard_open", "(Simd.cc.o)", "(cpu.c.o)", "(Snmalloc.cc.o)"
          , "_malloc_thread_cleanup", "no idris_rt_start" ++ suffix b ]
      , Change b [] [("Simd.cc.o", external), ("cpu.c.o", "__attribute__((used)) static " ++ provider)] "" ["no _Znwm"]
      , Change b [] [("Simd.cc.o", external), ("cpu.c.o", provider)] "" [] ]

covering
compile : String -> List String -> String -> String -> IO ()
compile triple flags out text = do
  Right () <- writeFile (out ++ ".c") text | Left err => die (show err)
  ignore (tool "clang" (["--target=" ++ triple, "-O2", "-c", out ++ ".c", "-o", out] ++ flags))

covering
archive : String -> Build -> List String -> IO ()
archive dir build files = do
  let path = dir ++ "/libidris_rt" ++ suffix build ++ ".a"
  (_, 0) <- System.Escaped.run ["rm", "-f", path] | _ => die ("cannot remove " ++ path)
  ignore (tool "llvm-ar" (["rcs", path] ++ map ((dir ++ "/") ++) files))

covering
attempt : String -> Platform -> String -> Trial -> IO Bool
attempt dir p triple trial = do
  for_ trial.new $ \(m, text) => compile triple [] (dir ++ "/new/" ++ m) text
  archive dir trial.build ((members trial.build \\ (trial.out ++ map fst trial.new)) ++ map (("new/" ++) . fst) trial.new)
  compile triple ["-emit-llvm"] (dir ++ "/idris_rt.thin.o") (source "idris_rt.o" ++ trial.thin)
  found <- faults p dir
  archive dir trial.build (members trial.build)
  let good = null found == null trial.expected && all (\reason => any (isInfixOf reason) found) trial.expected
  unless good (putStrLn (triple ++ ": expected " ++ show trial.expected ++ ", got " ++ show found))
  pure good

encodeText : String -> List Bits8
encodeText s =
  let bs = map (cast . ord) (unpack s)
  in cast (length bs) :: bs

-- Minimal valid R2I v6 SealedRuntime descriptor naming one symbol.
sampleR2i : String -> String -> List Bits8
sampleR2i triple sym =
  [0x52, 0x32, 0x49, 0x06, 1]
  ++ encodeText triple
  ++ encodeText (pack (replicate 64 '0'))
  ++ encodeText "idris_rt.thin.o"
  ++ encodeText "Idris.Runtime"
  ++ [1] -- op_count = 1
  ++ encodeText "launch"
  ++ encodeText sym
  ++ [1, 0, 0, 0, 0, 0, 0, 0] -- entry=Direct, ret=Unit, ops=0, eff=0, mem=0, alloc=0, frame=(0,0)
  ++ [0, 0] -- reactor=0, helpers=0

covering
writeBytes : String -> List Bits8 -> IO ()
writeBytes path bs = do
  let n = cast {to = Int} (length bs)
  Just buf <- newBuffer n | Nothing => die ("cannot allocate buffer for " ++ path)
  for_ (zip [0 .. n - 1] bs) $ \(i, b) => setBits8 buf i b
  Right () <- writeBufferToFile path buf n | Left _ => die ("cannot write " ++ path)
  pure ()

covering
suite : String -> Platform -> String -> IO (List Bool)
suite dir p triple = do
  for_ (union (members Release) (members Checked)) $ \m => compile triple [] (dir ++ "/" ++ m) (source m)
  for_ [Release, Checked] $ \b => archive dir b (members b)
  writeBytes (dir ++ "/idris_rt.r2i") (sampleR2i triple "idris_rt_launch")
  base <- for trials (attempt dir p triple)
  writeBytes (dir ++ "/idris_rt.r2i") [0x52, 0x32, 0x49, 0x05]
  badMagic <- faults p dir
  writeBytes (dir ++ "/idris_rt.r2i") (sampleR2i triple "idris_rt_ghost")
  missingSym <- faults p dir
  writeBytes (dir ++ "/idris_rt.r2i") (sampleR2i triple "idris_rt_launch")
  let okMagic = any (isInfixOf "bad R2I v6 magic") badMagic
      okSym = any (isInfixOf "missing symbol idris_rt_ghost") missingSym
  unless okMagic (putStrLn (triple ++ ": expected bad R2I v6 magic, got " ++ show badMagic))
  unless okSym (putStrLn (triple ++ ": expected missing symbol idris_rt_ghost, got " ++ show missingSym))
  pure (base ++ [okMagic, okSym])

export
covering
run : List String -> IO Bool
run [runtime] = do
  real <- Archive.check ["wrapper", runtime]
  (tmp, 0) <- System.run "mktemp -d" | _ => die "cannot create archive test directory"
  let dir = trim tmp
  (_, 0) <- System.Escaped.run ["mkdir", dir ++ "/new"] | _ => die "cannot create archive test directory"
  elf <- suite dir LinuxX64 "x86_64-unknown-linux-gnu"
  macho <- suite dir (Apple "14.0") "arm64-apple-macosx14.0"
  foreign <- faults LinuxX64 dir
  (_, status) <- System.Escaped.run ["rm", "-rf", dir]
  let good = real && all id (elf ++ macho) && any (isInfixOf "file format mach-o") foreign && status == 0
  putStrLn ("runtime archive contracts: " ++ show (length (elf ++ macho)) ++ " runtimes, " ++ (if good then "passed" else "failed"))
  pure good
run _ = do putStrLn "archive-test RUNTIME_ARCHIVE"; pure False
