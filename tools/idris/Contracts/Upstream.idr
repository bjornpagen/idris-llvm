-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Contracts.Upstream

import Contracts.Process
import Data.Maybe
import Data.String
import Platform
import System
import System.File

%default total

data Native = Direct | Reload | Fold | Reads
export
data Probe
  = LLVM String Native String
  | SnmallocSource (List (String, String -> Bool)) String
  | SnmallocTid String
  | DarwinStackClash String
  | SimdutfConstexpr String
  | SnmallocArmYield

-- The directory is the public filter. Each probe checks a pinned native tool.
export
probe : String -> Maybe Probe
probe name = lookup name (map (\(k,p) => ("upstream-" ++ k, p)) cases)
  where
    cases : List (String, Probe)
    cases =
      [ ("aarch64-callee-pop-reserved-area",LLVM "157-aarch64-callee-pop-reserved-area/callee-pop-reserved-area.ll"
          Direct "the caller's slot holds what it stored")
      , ("aarch64-sibcall-callee-pop",LLVM "30-aarch64-sibcall-callee-pop/stack-args-sibcall.ll"
          Direct "the stack pointer is where the caller left it")
      , ("aarch64-tailcc-callee-pop-reload",LLVM "174-aarch64-tailcc-callee-pop-reload/tailcc-callee-pop-reload.ll"
          Reload "reloaded pointer survived callee-pop tailcc call")
      , ("constant-fold-fp-arguments",LLVM "121-constant-fold-fp-arguments/fp-fold.ll"
          Fold "no crash, and the call stays unfolded as the flag asks")
      , ("function-attrs-argument-modref",LLVM "161-function-attrs-argument-modref/reads.ll"
          Reads "reads: fixed (it reads argument memory and writes none)")
      , ("snmalloc-allocator-creation-failure", SnmallocSource
          [ ("mem/check_init.h", isInfixOf "typename Failure")
          , ("mem/corealloc.h", \txt =>
              let tail = dropWhile (not . isInfixOf "class ConstructAllocator") (lines txt)
              in not (any (isInfixOf "Pal::error") tail)) ]
          "a refused allocator: the operation's failure")
      , ("snmalloc-buddy-iterative", SnmallocSource
          [ ("backend_helpers/buddy.h", \txt =>
              not (isInfixOf "remove_block(size * 2)" txt) && not (isInfixOf "return add_block(addr, size)" txt)) ]
          "buddy: add and remove descend and split in loops")
      , ("snmalloc-pagemap-sanity-checks", SnmallocSource
          [ ("ds/pagemap.h", isInfixOf "mitigations(sanity_checks)") ]
          "pagemap: the fast path's range test is gated by sanity checks")
      , ("snmalloc-small-alloc-slow-path", SnmallocSource
          [ ("mem/corealloc.h", \txt =>
              isInfixOf "SNMALLOC_SLOW_PATH void* small_alloc_slow(" txt &&
              isInfixOf "return small_alloc_slow<Conts, CheckInit>(sizeclass, size);" txt) ]
          "small_alloc: an empty free list is one out-of-line call")
      , ("snmalloc-debug-thread-identity", SnmallocTid "snmalloc assertions use the supplied thread identity")
      , ("darwin-stack-clash", DarwinStackClash "arm64-apple-macosx14.0: a 64 KiB frame is probed a page at a time")
      , ("simdutf-constexpr-implementation", SimdutfConstexpr "constant: compiles, made at no startup, and called directly")
      , ("snmalloc-arm-yield-intrinsic", SnmallocArmYield) ]

%default covering

-- Use the attribute group attached to @reads, never one on a neighbour.
readOnly : String -> Bool
readOnly ir = fromMaybe False $ do
  [row] <- pure (filter (isPrefixOf "define i64 @reads(") (lines ir)) | _ => Nothing
  "{" :: tag :: _ <- pure (reverse (words row)) | _ => Nothing
  guard (isPrefixOf "#" tag)
  pure (any (\l => isPrefixOf ("attributes " ++ tag ++ " = {") l && isInfixOf "memory(argmem: read)" l) (lines ir))

native : Budget -> String -> String -> String -> Native -> IO (Either Outcome ())
native budget tc input tmp check = do
  t <- target tc
  let bin = tc ++ "/llvm/bin/"
      triple = t.triple
      prog = tmp ++ "/prog"
      obj = tmp ++ "/probe.o"
      clang = [bin ++ "clang","--target=" ++ triple]
      steps = case check of
        Fold => [[bin ++ "opt","--disable-fp-call-folding","-passes=early-cse",input,"-S","-o","-"]]
        Reads => [[bin ++ "opt","-passes=function-attrs","-S",input,"-o","-"]]
        Direct => [clang ++ ["-Wno-override-module","-O3",input,"-o",prog],[prog]]
        Reload => [[bin ++ "llc","-mtriple=" ++ triple,"-O3",input,"-filetype=obj","-o",obj],
                   clang ++ [obj,"-o",prog],[prog]]
  go steps
  where
    go : List (List String) -> IO (Either Outcome ())
    go [] = pure (Right ())
    go (cmd :: rest) = do
      Right r <- invoke budget "LLVM" tmp "/dev/null" (tmp ++ "/out") (tmp ++ "/err") cmd | Left e => pure (Left e)
      0 <- pure r.status | n => pure (Left (Failed (show cmd ++ " exit " ++ show n ++ " " ++ !(diagnostic r))))
      out <- text r.output
      let valid = case check of
            Fold => any (\l => not (isPrefixOf ";" (trim l)) && isInfixOf "call i32 @classify(" l) (lines out)
            Reads => readOnly out
            _ => True
      if valid then go rest else pure (Left (Failed (show cmd ++ " produced unexpected IR " ++ out)))

runOk : Budget -> String -> String -> List String -> IO (Either Outcome String)
runOk budget label tmp cmd = do
  Right r <- invoke budget label tmp "/dev/null" (tmp ++ "/out") (tmp ++ "/err") cmd | Left e => pure (Left e)
  0 <- pure r.status | n => pure (Left (Failed (label ++ " exit " ++ show n ++ " " ++ !(diagnostic r))))
  Right <$> text r.output

runSnmallocArmYield : Budget -> String -> String -> IO (Either Outcome String)
runSnmallocArmYield budget tc tmp = do
  let bin = tc ++ "/llvm/bin/"
  Right _ <- runOk budget "setup" tmp
    ["sh", "-c", "mkdir -p libc/gnu libc/bits && printf '#define __WORDSIZE 64\\n' > libc/bits/wordsize.h && : > libc/gnu/stubs-32.h && printf '#include <snmalloc/aal/aal.h>\\nvoid spin() { snmalloc::Aal::pause(); }\\n' > spin.cc"]
    | Left e => pure (Left e)
  Right archRaw <- runOk budget "uname" tmp ["uname", "-m"] | Left e => pure (Left e)
  Right cfgRaw <- runOk budget "find config_site" tmp
    ["sh", "-c", "dirname \"$(find \"$1\" -name __config_site | head -n 1)\"", "_", tc ++ "/llvm/include"]
    | Left e => pure (Left e)
  let libc = "/usr/include/" ++ trim archRaw ++ "-linux-gnu"
      cfgDir = trim cfgRaw
      probeOne : String -> IO (Either Outcome String)
      probeOne tgt = do
        Right r <- invoke budget tgt tmp "/dev/null" (tmp ++ "/sy.out") (tmp ++ "/sy.err")
                     [bin ++ "clang++", "--target=" ++ tgt, "-std=c++20", "-O2", "-fno-exceptions", "-fno-rtti",
                      "-isystem", cfgDir, "-isystem", tmp ++ "/libc", "-isystem", libc,
                      "-DSNMALLOC_USE_SELF_VENDORED_STL", "-I", tc ++ "/snmalloc/src/src",
                      "-emit-llvm", "-S", "-o", tmp ++ "/spin.ll", tmp ++ "/spin.cc"]
          | Left e => pure (Left e)
        case r.status of
          0 => do
            ll <- text (tmp ++ "/spin.ll")
            pure $ Right $ tgt ++ ": " ++
              (if isInfixOf "asm sideeffect" ll then "pause is inline assembly"
               else if isInfixOf "llvm.aarch64.hint" ll then "pause is the compiler's intrinsic"
               else "pause is neither the intrinsic nor assembly")
          _ => pure (Right (tgt ++ ": does not compile"))
  Right l1 <- probeOne "arm64-apple-macosx14.0" | Left e => pure (Left e)
  Right l2 <- probeOne "aarch64-linux-gnu" | Left e => pure (Left e)
  pure (Right (unlines [l1, l2]))

export
verify : String -> Budget -> String -> String -> Probe -> IO Outcome
verify root limit dir tmp test = do
  tc <- fromMaybe (root ++ "/.toolchain") <$> getEnv "IDRIS_LLVM_TOOLCHAIN"
  let bounded = \n => { seconds := min n limit.seconds } limit
      bin = tc ++ "/llvm/bin/"
  actual <- case test of
    LLVM src mode msg => map (map (const (msg ++ "\n"))) (native (bounded 30) tc (root ++ "/upstream/" ++ src) tmp mode)
    SnmallocSource checks msg => do
      let base = tc ++ "/snmalloc/src/src/snmalloc/"
      oks <- for checks $ \(rel, pred) => do
        let p = base ++ rel
        if !(exists p) then pred <$> text p else pure False
      pure (if all id oks then Right (msg ++ "\n") else Left (Failed ("snmalloc source check failed: " ++ msg)))
    SnmallocTid msg => do
      let src = tmp ++ "/identity.cc"
          exe = tmp ++ "/identity"
      Right () <- writeFile src (unlines
        [ "#define SNMALLOC_DEBUG_THREAD_ID() 8128"
        , "#include <snmalloc/ds_core/tid.h>"
        , "int main() { return snmalloc::debug_get_tid() != 8128; }" ]) | Left err => pure (Left (Failed (show err)))
      t <- target tc
      Right _ <- runOk (bounded 30) "clang tid" tmp
        [bin ++ "clang", "--target=" ++ t.triple, "-std=c++26", "-DSNMALLOC_USE_SELF_VENDORED_STL",
         "-I" ++ tc ++ "/snmalloc/src/src", "-UNDEBUG", src, "-o", exe] | Left e => pure (Left e)
      map (map (const (msg ++ "\n"))) (runOk (bounded 30) "run tid" tmp [exe])
    DarwinStackClash msg => do
      let asm = tmp ++ "/large-frame.s"
      Right _ <- runOk (bounded 30) "darwin stack-clash" tmp
        [bin ++ "clang", "--target=arm64-apple-macosx14.0", "-fstack-clash-protection", "-Werror", "-O2", "-S",
         root ++ "/upstream/86-darwin-stack-clash/large-frame.c", "-o", asm] | Left e => pure (Left e)
      txt <- text asm
      let probed = any (\l => isInfixOf "ldr" l && isInfixOf "xzr, [sp]" l) (lines txt)
      pure (if probed then Right (msg ++ "\n") else Left (Failed "64 KiB frame allocated with no probe"))
    SimdutfConstexpr msg => do
      t <- target tc
      let ll = tmp ++ "/constant.ll"
      Right _ <- runOk (bounded 30) "simdutf constexpr" tmp
        [bin ++ "clang++", "--target=" ++ t.triple, "-std=c++20", "-O2", "-S", "-emit-llvm",
         "-DSIMDUTF_IMPLEMENTATION_FALLBACK=1", "-I" ++ tc ++ "/simdutf/src/include",
         "-I" ++ tc ++ "/simdutf/src/src", root ++ "/upstream/98-simdutf-constexpr-implementation/constant.cc",
         "-o", ll] | Left e => pure (Left e)
      txt <- text ll
      let hasCtor = isInfixOf "llvm.global_ctors" txt
          hasDirect = any (\l => isInfixOf "call " l && isInfixOf "@" l && isInfixOf "count_utf8" l) (lines txt)
      pure $ if hasCtor then Left (Failed "constant made at startup (llvm.global_ctors)")
             else if hasDirect then Right (msg ++ "\n")
             else Left (Failed "count_utf8 call is not direct")
    SnmallocArmYield => runSnmallocArmYield (bounded 30) tc tmp
  Right output <- pure actual | Left e => pure e
  expected <- text (dir ++ "/expected")
  pure (if output == expected then Passed "" else Failed ("expected " ++ show expected ++ ", observed " ++ show output))
