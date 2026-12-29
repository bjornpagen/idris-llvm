-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Contracts.Upstream

import Contracts.Process
import Data.List1
import Data.Maybe
import Data.String
import Platform
import System
import System.File

%default total

data Check = Accept | Quiet String | Reject (List1 String) | Twice String | SameCause | Execute
data Native = Direct | Reload | Fold | Reads
export
data Probe
  = Stock String Nat (List1 (String, Check))
  | LLVM String Native String
  | SnmallocSource (List (String, String -> Bool)) String
  | SnmallocTid String
  | DarwinStackClash String
  | SimdutfConstexpr String
  | ChezWrap String String
  | LauncherExec String

-- The directory is the public filter. Each entry names its input, oracle
-- and limit explicitly. No shell stdout can turn a broken tool into a pass.
export
probe : String -> Maybe Probe
probe name = lookup name (map (\(k,p) => ("upstream-" ++ k, p)) cases)
  where
    stock : Nat -> String -> Nat -> List1 (String, Check) -> (String, Probe)
    stock n k seconds checks = (k, Stock ("upstream/" ++ show n ++ "-" ++ k) seconds checks)
    cases : List (String, Probe)
    cases =
      [ stock 117 "case-scrutinee-postponed-constraints" 30
          (("Bind",Accept) ::: [("Literal",Reject ("Can't infer type for case scrutinee" ::: []))])
      , stock 108 "case-split-pattern-fragment" 30 (("Update",Accept) ::: [("Hint",Accept),("Default",Accept)])
      , stock 105 "case-tree-fallthrough-copies" 20 (("Fallthrough",Accept) ::: [])
      , stock 118 "clause-metavariable-pruning" 30 (("Tuple",Accept) ::: [("Scrutinee",Accept),
          ("Escape",Reject ("Can't solve constraint between: Vect n Nat and ?b" ::: []))])
      , stock 110 "coverage-erased-index-first" 30 (("Marker",Accept) ::: [("Contracts",Accept),("CaseBlock",Accept)])
      , stock 111 "coverage-nested-empty-type" 30 (("CaseBlock",Accept) ::: [("Clause",Accept),("Joint",Accept),
          ("Missing",Reject ("below (S _) _" ::: ["upToOne (MkHead Nothing (_ :: _)) _"]))])
      , stock 104 "coverage-repeated-split" 30 (("Covering",Accept) ::: [])
      , stock 107 "delayed-case-expected-type" 30 (("Lambda",Execute) ::: [])
      , stock 109 "delayed-retry-doubling" 20 (("Retry",Reject ("Mismatch between: v Nat and Type -> Type" ::: [])) ::: [])
      , stock 112 "do-local-definition-scope" 30 (("Local",Accept) ::: [("Shadow",Quiet "shadowing"),
          ("Bound",Twice "Mismatch between: S ?len and n")])
      , stock 96 "effectful-argument-inline" 30 (("Bug",Execute) ::: [("Eager",Execute)])
      , stock 131 "idris-eta-expansion-repeats-arguments" 30 (("Partial",Execute) ::: [])
      , ("idris-list-foldmap-left", Stock "tests/prelude-concat-copies-each-piece-once" 30 (("Main",Execute) ::: []))
      , stock 151 "idris-toplevel-value-reevaluated" 30 (("Value",Execute) ::: [])
      , stock 114 "let-delayed-elaborator-dropped" 30 (("Let",Accept) ::: [("NoneFits",SameCause)])
      , stock 116 "record-update-variable-type" 30 (("Catchall",Accept) ::: [("Change",Accept)])
      , stock 115 "size-change-as-pattern-doubling" 30 (("Binds",Accept) ::: [("Machine",Accept)])
      , stock 106 "size-change-call-paths" 20 (("Paths",Accept) ::: [])
      , stock 128 "termination-closure" 20 (("Reach",Accept) ::: [])
      , stock 113 "type-implicit-binding-order" 30 (("Matched",Accept) ::: [("Generalised",Accept),
          ("Unmatched",Reject ("Can't solve constraint between: rev as and ?xs ++ ?ys" ::: []))])
      , ("aarch64-callee-pop-reserved-area",LLVM "157-aarch64-callee-pop-reserved-area/callee-pop-reserved-area.ll"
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
      , ("chez-int-wrap-fixnum", ChezWrap "upstream/120-chez-int-wrap-fixnum"
          "Wrap: every result at every width is the one the unpatched support gives")
      , ("idris-launcher-exec", LauncherExec "Pid: the program is the process its caller started") ]

observe : Check -> Int -> String -> Maybe String
observe Accept 0 _ = Just "accepted\n"
observe (Quiet needle) 0 out = if isInfixOf needle out then Nothing else Just "accepted\n"
observe (Reject messages) 1 out = if all (\s => isInfixOf s out) messages then Just "exit 1\n" else Nothing
observe (Twice s) 1 out = if count (isInfixOf s) (lines out) == 2 then Just "exit 1\n" else Nothing
observe SameCause 1 out = do
  let rows = filter (isPrefixOf "Error: ") (lines out)
  [x] <- pure (causes "inLet" rows) | _ => Nothing
  [y] <- pure (causes "onRight" rows) | _ => Nothing
  if x == y && x /= "" then Just "exit 1\n" else Nothing
  where
    causes : String -> List String -> List String
    causes n xs = let pat = " right hand side of " ++ n ++ ". " in
      nub (mapMaybe (\s => if isInfixOf pat s then Just (snd $ break (== '.') s) else Nothing) xs)
observe Execute 0 out = Just ("exit 0\n" ++ unlines (map ("  | " ++) (lines out)))
observe _ _ _ = Nothing

%default covering

stockCases : Budget -> String -> String -> List String -> List (String, Check) -> IO (Either Outcome String)
stockCases _ _ _ _ [] = pure (Right "")
stockCases budget dir tmp argv ((name, rule) :: rest) = do
  let file = name ++ ".idr"
      flags = case rule of Execute => ["--exec","main"]; _ => ["--check"]
  Right () <- copyFile (dir ++ "/" ++ file) (tmp ++ "/" ++ file) | Left _ => pure (Left (Failed file))
  Right r <- invoke budget name tmp "/dev/null" (tmp ++ "/out") (tmp ++ "/err") (argv ++ flags ++ [file])
    | Left e => pure (Left e)
  out <- (++) <$> text r.output <*> text r.errors
  let Just seen = observe rule r.status out
        | Nothing => pure (Left (Failed (name ++ " exit " ++ show r.status ++ " " ++ out)))
  map (map ((name ++ ": " ++ seen) ++)) (stockCases budget dir tmp argv rest)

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

runChezProbe : Budget -> String -> String -> String -> String -> IO (Either Outcome String)
runChezProbe budget tc dir tmp mode = do
  path <- fromMaybe "" <$> getEnv "PATH"
  let chez = tc ++ "/chez/bin"
      argv = ["env"] ++ concatMap (\s => ["-u", "IDRIS2_" ++ s]) ["PREFIX", "PATH", "PACKAGE_PATH", "DATA", "LIBS"] ++
             ["PATH=" ++ chez ++ ":" ++ path, "CHEZ=" ++ chez ++ "/scheme", tc ++ "/idris2/bin/idris2"]
  case mode of
    "wrap" => do
      Right () <- copyFile (dir ++ "/Wrap.idr") (tmp ++ "/Wrap.idr") | Left _ => pure (Left (Failed "Wrap.idr"))
      Right out <- runOk budget "Wrap.idr" tmp (argv ++ ["--exec", "main", "Wrap.idr"]) | Left e => pure (Left e)
      want <- text (dir ++ "/Wrap.out")
      pure (if out == want then Right "" else Left (Failed ("Wrap mismatch: " ++ out)))
    _ => do
      Right () <- copyFile (dir ++ "/Pid.idr") (tmp ++ "/Pid.idr") | Left _ => pure (Left (Failed "Pid.idr"))
      Right _ <- runOk budget "Pid.idr" tmp (argv ++ ["-o", "idris2", "Pid.idr"]) | Left e => pure (Left e)
      let boot = tmp ++ "/build/exec/bootstrap"
      Right _ <- runOk budget "cp bootstrap" tmp ["cp", tc ++ "/idris2/bin/idris2", boot] | Left e => pure (Left e)
      let checkLauncher : String -> IO (Either Outcome ())
          checkLauncher launcher = do
            Right out <- runOk budget launcher tmp ["sh", "-c", "echo \"$$\"; exec \"$1\"", "sh", launcher]
              | Left e => pure (Left e)
            case lines out of
              [p1, p2] => if p1 == p2 && isJust (parsePositive {a=Nat} p1)
                            then pure (Right ())
                            else pure (Left (Failed ("Pid mismatch for " ++ launcher ++ ": " ++ out)))
              _ => pure (Left (Failed ("Pid mismatch for " ++ launcher ++ ": " ++ out)))
      Right () <- checkLauncher boot | Left e => pure (Left e)
      map (map (const "")) (checkLauncher (tmp ++ "/build/exec/idris2"))

export
verify : String -> Budget -> String -> String -> Probe -> IO Outcome
verify root limit dir tmp test = do
  tc <- fromMaybe (root ++ "/.toolchain") <$> getEnv "IDRIS_LLVM_TOOLCHAIN"
  let bounded = \n => { seconds := min n limit.seconds } limit
      bin = tc ++ "/llvm/bin/"
  actual <- case test of
    Stock src n cases => do
      path <- fromMaybe "" <$> getEnv "PATH"
      let chez = tc ++ "/chez/bin"
          argv = ["env"] ++ concatMap (\s => ["-u","IDRIS2_" ++ s]) ["PREFIX","PATH","PACKAGE_PATH","DATA","LIBS"] ++
                 ["PATH=" ++ chez ++ ":" ++ path,"CHEZ=" ++ chez ++ "/scheme",tc ++ "/idris2/bin/idris2"]
      stockCases (bounded n) (root ++ "/" ++ src) tmp argv (forget cases)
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
    ChezWrap src msg => map (map (const (msg ++ "\n"))) (runChezProbe (bounded 30) tc (root ++ "/" ++ src) tmp "wrap")
    LauncherExec msg => map (map (const (msg ++ "\n"))) (runChezProbe (bounded 30) tc (root ++ "/upstream/136-idris-launcher-exec") tmp "pid")
  Right output <- pure actual | Left e => pure e
  expected <- text (dir ++ "/expected")
  pure (if output == expected then Passed "" else Failed ("expected " ++ show expected ++ ", observed " ++ show output))
