-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed driver for runtime, property, shard, packet-boundary, ordered-admission,
||| and idris2ts contract checks (replaces tools/prop/prop.sh and 16 run scripts).
module RuntimeTest

import Contracts.Check
import Contracts.Process
import Data.List
import Data.List1
import Data.Maybe
import Data.String
import Platform
import System
import System.Directory
import System.Escape
import System.File

%default covering

record Env where
  constructor MkEnv
  root, tc, triple, llvmBin, sysroot : String
  platform : Platform
  compiler, packages, runtimeDir, dir, timer : String

fail : String -> IO Bool
fail msg = do
  ignore (fPutStrLn stderr ("runtime-test: " ++ msg))
  pure False

unsupported : String -> IO Bool
unsupported msg = do
  putStrLn msg
  exitWith (ExitFailure 77)

writeStr : String -> String -> IO ()
writeStr path txt = do
  Right () <- writeFile path txt | Left err => die (path ++ ": " ++ show err)
  pure ()

prefixLines : String -> String -> String
prefixLines _ "" = ""
prefixLines pfx txt = unlines (map (pfx ++) (lines txt))

baseName : String -> String
baseName p = Data.List1.last (split (== '/') p)

runStep : Budget -> String -> String -> String -> List String -> IO (Either String Step)
runStep budget label cwd tmp args = do
  Right r <- invoke budget label cwd "/dev/null" (tmp ++ "/step.out") (tmp ++ "/step.err") args
    | Left e => pure (Left (snd (report e)))
  pure (Right r)

runChecked : Budget -> String -> String -> String -> List String -> IO Bool
runChecked budget label cwd tmp args = do
  Right r <- runStep budget label cwd tmp args | Left e => fail e
  if r.status == 0
    then pure True
    else fail (label ++ " exit " ++ show r.status ++ ": " ++ !(diagnostic r))

findSingle : String -> (String -> Bool) -> IO (Maybe String)
findSingle dir pred = do
  Right entries <- listDir dir | Left _ => pure Nothing
  case filter pred entries of
    [one] => pure (Just (dir ++ "/" ++ one))
    _ => pure Nothing

-- Exact mirror of build_program / runtime_compile in tools/testutils.sh.
buildProgram : Budget -> Env -> String -> String -> String -> List String -> IO Bool
buildProgram budget env tmp srcFile outFile extras = do
  srcText <- text srcFile
  let checked = not (any (isPrefixOf "#include \"shipped.h\"") (lines srcText))
      suffix = if checked then "_checked" else ""
  archive <- fromMaybe (env.runtimeDir ++ "/libidris_rt" ++ suffix ++ ".a") <$> getEnv "IDRIS_RT_TEST_ARCHIVE"
  True <- exists archive | False => fail ("no runtime archive (" ++ archive ++ ")")
  let common =
        ["--target=" ++ env.triple, "-O2", "-Wall", "-Wextra", "-Werror", "-UNDEBUG",
         "-D_DEFAULT_SOURCE", "-D_DARWIN_C_SOURCE"]
        ++ (if checked then ["-DIDRIS_RT_CHECKED=1"] else [])
        ++ ["-DIDRIS_RT_THREADS=One", "-I" ++ env.root ++ "/tools/prop",
            "-I" ++ env.root ++ "/runtime", "-I" ++ env.root ++ "/runtime/Tables",
            "-isystem", env.sysroot ++ "/usr/include"]
      compileExtra : String -> IO (Maybe String)
      compileExtra inp =
        if isSuffixOf ".cc" inp
          then do
            let obj = tmp ++ "/" ++ baseName inp ++ ".o"
            ok <- runChecked budget ("compile " ++ inp) tmp tmp
                    ([env.llvmBin ++ "/clang++"] ++ common ++ ["-std=c++26", "-Wold-style-cast", "-c", inp, "-o", obj])
            pure (if ok then Just obj else Nothing)
          else pure (Just inp)
  mInputs <- traverse compileExtra extras
  let Just inputs = sequence mInputs | Nothing => pure False
      compilerCmd =
        if isSuffixOf ".c" srcFile
          then [env.llvmBin ++ "/clang", "-std=c11"]
          else [env.llvmBin ++ "/clang++", "-std=c++26", "-Wold-style-cast",
                "-isystem", env.tc ++ "/llvm-project/compiler-rt/include"]
  runChecked budget ("compile " ++ srcFile) tmp tmp
    (compilerCmd ++ common ++ ["-o", outFile, srcFile] ++ inputs ++ [archive, env.sysroot ++ "/usr/lib/libgmp.a"])

runProp : Budget -> Env -> String -> String -> String -> Nat -> IO Bool
runProp budget env tmp srcName binName cases = do
  let bin = tmp ++ "/" ++ binName
      src = env.dir ++ "/" ++ srcName
  True <- buildProgram budget env tmp src bin [env.root ++ "/tools/prop/held.cc"] | False => pure False
  Right r1 <- invoke budget binName tmp "/dev/null" (tmp ++ "/p1.out") (tmp ++ "/p1.err")
                [bin, "--cases", show cases, "--report", tmp ++ "/" ++ binName ++ ".report"]
    | Left e => fail (snd (report e))
  putStr !(text r1.output)
  putStrLn (binName ++ ": exit " ++ show r1.status)
  Right r2 <- invoke budget (binName ++ " --mutants") tmp "/dev/null" (tmp ++ "/p2.out") (tmp ++ "/p2.err")
                [bin, "--cases", show cases, "--mutants"]
    | Left e => fail (snd (report e))
  putStr !(text r2.output)
  putStrLn (binName ++ " --mutants: exit " ++ show r2.status)
  pure True

runBinModes : Budget -> String -> String -> String -> String -> List String -> (String -> String) -> IO Bool
runBinModes budget tmp label bin pfx modes errPfx = do
  for_ modes $ \m => do
    let args = if m == "" then [bin] else [bin, m]
        tag = if m == "" then label else label ++ " " ++ m
    Right r <- invoke budget tag tmp "/dev/null" (tmp ++ "/bm.out") (tmp ++ "/bm.err") args
      | Left e => die (snd (report e))
    putStrLn (tag ++ ": exit " ++ show r.status)
    putStr (prefixLines pfx !(text r.output))
    putStr (prefixLines (errPfx m) !(text r.errors))
  pure True

runRuntimeApi : Budget -> Env -> String -> IO Bool
runRuntimeApi budget env tmp = do
  let held = [env.root ++ "/tools/prop/held.cc"]
      rcBin = tmp ++ "/rc"
      hBin = tmp ++ "/handles"
  True <- buildProgram budget env tmp (env.dir ++ "/rc.c") rcBin held | False => pure False
  True <- buildProgram budget env tmp (env.dir ++ "/handles.c") hBin held | False => pure False
  _ <- runBinModes budget tmp "rc" rcBin "" ["", "leak", "crash"] (const "  stderr | ")
  Right (hRc, hOut) <- invokeMerged budget "handles" tmp (tmp ++ "/handles.out") [hBin]
    | Left e => fail (snd (report e))
  putStrLn ("handles: exit " ++ show hRc)
  putStr !(text hOut)
  pure True

runRuntimeChecked : Budget -> Env -> String -> IO Bool
runRuntimeChecked budget env tmp = do
  let bin = tmp ++ "/checked"
  True <- buildProgram budget env tmp (env.dir ++ "/checked.c") bin [] | False => pure False
  runBinModes budget tmp "checked" bin "  stdout | "
    ["held", "twice", "holder", "leak", "claimed", "claimed-token", "claimed-maybe", "single", "static", "static-token"]
    (const "  stderr | ")

runBigCell : Budget -> Env -> String -> IO Bool
runBigCell budget env tmp = do
  let bin = tmp ++ "/cell"
  True <- buildProgram budget env tmp (env.dir ++ "/cell.c") bin [env.root ++ "/tools/prop/held.cc"] | False => pure False
  Right r <- invoke budget "cell" tmp "/dev/null" (tmp ++ "/cell.out") (tmp ++ "/cell.err") [bin]
    | Left e => fail (snd (report e))
  putStr !(text r.output)
  putStrLn ("cell: exit " ++ show r.status)
  pure True

runBigPastGmp : Budget -> Env -> String -> IO Bool
runBigPastGmp budget env tmp = do
  let bin = tmp ++ "/big"
  True <- buildProgram budget env tmp (env.dir ++ "/big.c") bin [] | False => pure False
  for_ ["compare", "add", "sub", "mul", "div", "mod", "xor", "shr"] $ \op => do
    Right r <- invoke budget ("big " ++ op) tmp "/dev/null" (tmp ++ "/b.out") (tmp ++ "/b.err") [bin, op]
      | Left e => die (snd (report e))
    putStrLn (op ++ ": exit " ++ show r.status)
    putStr !(text r.output)
    putStr (prefixLines "  stderr | " !(text r.errors))
  pure True

runHeapRegion : Budget -> Env -> String -> IO Bool
runHeapRegion budget env tmp = do
  let bin = tmp ++ "/region"
  True <- buildProgram budget env tmp (env.dir ++ "/region.c") bin [] | False => pure False
  Right r <- invoke budget "region" tmp "/dev/null" (tmp ++ "/reg.out") (tmp ++ "/reg.err") [bin]
    | Left e => fail (snd (report e))
  putStr !(text r.output)
  putStr (prefixLines "  stderr | " !(text r.errors))
  putStrLn ("region: exit " ++ show r.status)
  pure True

projectRustc : Env -> IO (Either String String)
projectRustc env = do
  let rustProject = env.root ++ "/packages/rust2idris"
  toml <- text (rustProject ++ "/rust-toolchain.toml")
  let pickChan : String -> Maybe String
      pickChan l =
        let s = trim l
        in if isPrefixOf "channel = \"" s && isSuffixOf "\"" s
             then Just (substr 11 (minus (length s) 12) s)
             else Nothing
  let (channel :: _) = mapMaybe pickChan (lines toml)
        | [] => pure (Left "missing channel in rust-toolchain.toml")
  (rawRustc, 0) <- System.Escaped.run
    ["env", "RUSTUP_HOME=" ++ env.tc ++ "/rustup", "RUSTUP_AUTO_INSTALL=0",
     "rustup", "which", "--toolchain", channel, "rustc"]
    | (out, _) => pure (Left ("rustup which failed: " ++ out))
  let rustc = trim rawRustc
  (vv, 0) <- System.Escaped.run [rustc, "-vV"]
    | (out, _) => pure (Left ("rustc -vV failed: " ++ out))
  let rev = mapMaybe (\l => if isPrefixOf "commit-hash: " l then Just (substr 13 (minus (length l) 13) l) else Nothing) (lines vv)
  want <- trim <$> text (rustProject ++ "/rustc-commit")
  case rev of
    [r] => if r == want && r /= "" then pure (Right rustc) else pure (Left "rustc commit mismatch")
    _ => pure (Left "missing commit-hash in rustc -vV")

runRuntimeShard : Budget -> Env -> String -> IO Bool
runRuntimeShard budget env tmp = do
  let idris2 = env.tc ++ "/idris2/bin/idris2"
      cxx = env.tc ++ "/runtimes"
      cxxSite = cxx ++ "/include/" ++ env.triple ++ "/c++/v1"
      abiSrc = tmp ++ "/abi.c"
      b60 = Limit env.timer (min 60 budget.seconds)
      b40 = Limit env.timer (min 40 budget.seconds)
      b20 = Limit env.timer (min 20 budget.seconds)
  cxxLib <- if !(directory (cxx ++ "/lib/" ++ env.triple))
              then pure (cxx ++ "/lib/" ++ env.triple)
              else pure (cxx ++ "/lib")
  True <- runChecked b60 "PartitionProof.idr" tmp tmp
    [idris2, "--source-dir", env.dir, "--build-dir", tmp ++ "/ttc", "--total", "--check", env.dir ++ "/PartitionProof.idr"]
    | False => pure False
  putStrLn "shard-partition-proof: ok"
  writeStr abiSrc "#include \"rust/shard/Pull.h\"\n_Static_assert(sizeof(IdrisRtShardMsg) == 32, \"message ABI\");\n"
  True <- runChecked b20 "shard c11 header" tmp tmp
    [env.llvmBin ++ "/clang", "--target=" ++ env.triple, "-std=c11", "-Wall", "-Wextra", "-Wpedantic",
     "-Werror", "-I" ++ env.root ++ "/runtime", "-fsyntax-only", abiSrc]
    | False => pure False
  putStrLn "shard-c11-header: ok"
  Right rustc <- projectRustc env | Left err => fail err
  True <- runChecked b40 "reactor rlib" tmp tmp
    [rustc, "--edition", "2024", "-Dwarnings", "-O", "-Cpanic=abort", "--crate-name", "reactor",
     "--crate-type", "rlib", env.root ++ "/runtime/rust/reactor/lib.rs", "-o", tmp ++ "/libreactor.rlib"]
    | False => pure False
  True <- runChecked b40 "turn.o" tmp tmp
    [rustc, "--edition", "2024", "-Dwarnings", "-O", "-Cpanic=abort", "--crate-type", "lib",
     "--emit=obj", "--extern", "reactor=" ++ tmp ++ "/libreactor.rlib", env.dir ++ "/turn.rs", "-o", tmp ++ "/turn.o"]
    | False => pure False
  (rawLibDir, 0) <- System.Escaped.run [rustc, "--print", "target-libdir"]
    | _ => fail "rustc --print target-libdir failed"
  Right libEntries <- listDir (trim rawLibDir) | Left err => fail (show err)
  let coreLibs = map ((trim rawLibDir ++ "/") ++) (filter (\n => isPrefixOf "libcore-" n && isSuffixOf ".rlib" n) libEntries)
  False <- pure (null coreLibs) | True => fail "missing libcore-*.rlib"
  let platFlags = case env.platform of
        Apple _ => ["-Wl,-dead_strip"]
        _ => ["-Wl,--gc-sections", "-lpthread", cxxLib ++ "/libunwind.a"]
  oks <- for ["idris_rt", "idris_rt_checked"] $ \lib => do
    let exe = tmp ++ "/shard"
    True <- runChecked b60 ("link shard " ++ lib) tmp tmp
      ([env.llvmBin ++ "/clang++", "--target=" ++ env.triple, "-std=c++23", "-O2", "-UNDEBUG",
        "-Wall", "-Wextra", "-Werror", "-fuse-ld=lld", "-nostdinc++", "-nostdlib++",
        "-isystem", cxxSite, "-isystem", cxx ++ "/include/c++/v1",
        "-I" ++ env.root ++ "/runtime", "-I" ++ env.root ++ "/runtime/Tables",
        "-I" ++ env.sysroot ++ "/usr/include",
        env.dir ++ "/shard.cc", tmp ++ "/turn.o", tmp ++ "/libreactor.rlib"]
       ++ coreLibs ++ [env.runtimeDir ++ "/lib" ++ lib ++ ".a",
        env.sysroot ++ "/usr/lib/libgmp.a", cxxLib ++ "/libc++.a", cxxLib ++ "/libc++abi.a"]
       ++ platFlags ++ ["-o", exe]) | False => pure False
    Right r <- invoke b60 ("run shard " ++ lib) tmp "/dev/null" (tmp ++ "/shard.out") (tmp ++ "/shard.err") [exe]
      | Left e => fail (snd (report e))
    if r.status == 0
      then putStr !(text r.output) $> True
      else fail ("shard " ++ lib ++ " exit " ++ show r.status ++ ": " ++ !(diagnostic r))
  pure (all id oks)

runOrderedAdmission : Budget -> Env -> String -> IO Bool
runOrderedAdmission budget env tmp = do
  Right r <- runStep budget "ordered-admission" tmp tmp ["python3", "-I", env.dir ++ "/check.py"]
    | Left e => fail e
  if r.status == 0
    then putStrLn "each case answers as the contract says" $> True
    else fail (!(text r.output) ++ !(text r.errors))

hostedPrefixOf : String -> String
hostedPrefixOf path = go (unpack path) []
  where
    go : List Char -> List Char -> String
    go [] acc = pack (reverse acc)
    go ('/' :: 'e' :: 'x' :: 'e' :: 'c' :: '/' :: _) acc = pack (reverse acc)
    go (c :: rest) acc = go rest (c :: acc)

runIdris2ts : Budget -> Env -> String -> Bool -> IO Bool
runIdris2ts budget env tmp browser = do
  when browser $ do
    cr <- fromMaybe "" <$> getEnv "CHROMIUM"
    when (cr == "") $ ignore (unsupported "CHROMIUM names no headless browser")
  let from = env.root ++ "/packages/idris2ts"
      pkg = tmp ++ "/packages/idris2ts"
      hosted = hostedPrefixOf env.compiler
      nodeBudget = Limit env.timer (min 240 budget.seconds)
  True <- directory (from ++ "/node_modules")
    | False => unsupported "packages/idris2ts is not installed (pnpm install)"
  True <- runChecked budget "mkdir pkg" tmp tmp ["mkdir", "-p", pkg ++ "/node_modules"] | False => pure False
  True <- runChecked budget "copy pkg" tmp tmp
    ["cp", "-R", from ++ "/src", from ++ "/test", from ++ "/package.json", from ++ "/tsconfig.json", from ++ "/README.md", pkg]
    | False => pure False
  for_ [".bin", "@types", "typescript", "effect"] $ \dep => do
    True <- runChecked budget ("copy " ++ dep) tmp tmp
      ["cp", "-RL", from ++ "/node_modules/" ++ dep, pkg ++ "/node_modules/"]
      | False => die ("failed copying " ++ dep)
    pure ()
  True <- runChecked budget "copy pnpm" tmp tmp
    ["cp", "-RL", from ++ "/node_modules/.pnpm/node_modules/.", pkg ++ "/node_modules/"]
    | False => pure False
  let nodeEnv = ["env", "IDRIS_LLVM_ROOT=" ++ env.root, "IDRIS_LLVM_HOSTED=" ++ hosted, "node"]
  True <- runChecked nodeBudget "tsc" pkg tmp (nodeEnv ++ ["node_modules/typescript/bin/tsc", "-p", "tsconfig.json"])
    | False => pure False
  let suites = if browser then ["browser"] else ["wire.test", "mapper", "wasm"]
  oks <- for suites $ \name => do
    True <- runChecked nodeBudget ("node " ++ name) pkg tmp (nodeEnv ++ ["--test", "test/" ++ name ++ ".mjs"])
      | False => pure False
    putStrLn (name ++ " holds") $> True
  pure (all id oks)

runPacketBoundary : Budget -> Env -> String -> IO Bool
runPacketBoundary budget env tmp = do
  Just stdlib <- findSingle env.packages (isPrefixOf "idris2-")
    | Nothing => fail ("expected one idris2-* dir in " ++ env.packages)
  True <- runChecked budget "copy fixtures" tmp tmp
    ["cp", "-R", env.dir ++ "/A", env.dir ++ "/B", env.dir ++ "/C", env.dir ++ "/invalid", tmp]
    | False => pure False
  let prog = tmp ++ "/prog"
      common = ["-p", "packet-family", "-p", "packet-consumer", "--checked"]
      link = common ++ ["--tool-processes=1", "-o"]
      compile : List String -> IO (Either String Step)
      compile args = runStep budget "idris-llvm" tmp tmp
        ([env.compiler, "--prefix", tmp ++ "/pre", "--package-path", stdlib] ++ args)
      mustCompile : String -> List String -> IO Bool
      mustCompile lbl args = do
        Right r <- compile args | Left e => fail (lbl ++ ": " ++ e)
        if r.status == 0 then pure True else fail (lbl ++ ": exit " ++ show r.status ++ "\n" ++ !(diagnostic r))
  True <- mustCompile "A/packet-family" ["--install-pkg", tmp ++ "/A/packet-family.ipkg"] | False => pure False
  True <- mustCompile "B/packet-consumer" ["--install-pkg", tmp ++ "/B/packet-consumer.ipkg"] | False => pure False
  let result = "[True, False, True]\n"
      controls = [("ListBaseline", result), ("PacketRoundTrip", result), ("RealCopy", "[False, False, True]\n"),
                  ("SameShapeWrongBody", "[]\n[False, True]\n"), ("ErasedFalsePremise", "42\n"),
                  ("LinearDrop", "2\n"), ("UnicodeDistinct", "11\n21\n"),
                  ("SharedOperandTwoUses", unlines (replicate 4 "[True, False]"))]
      mains = ["Main", "Mutations", "Restore"] ++ map fst controls
  oks <- for mains $ \m => do
    let bin = tmp ++ "/" ++ m
    True <- mustCompile m (link ++ [bin, tmp ++ "/C/src/" ++ m ++ ".idr"]) | False => pure False
    Right r <- invoke budget m tmp "/dev/null" (bin ++ ".out") (bin ++ ".err") [bin]
      | Left e => fail (snd (report e))
    True <- pure (r.status == 0 && !(text r.errors) == "") | False => fail (m ++ ": " ++ !(diagnostic r))
    Just want <- pure (lookup m controls) | Nothing => pure True
    if !(text r.output) == want then pure True else fail (m ++ ": unexpected output " ++ !(text r.output))
  True <- pure (all id oks) | False => pure False
  Right spec <- runStep budget "spec.py" tmp tmp ["python3", "-I", env.dir ++ "/spec.py", tmp ++ "/Main.out", tmp ++ "/Mutations.out"]
    | Left e => fail e
  if spec.status == 0 then putStr !(text spec.output) else die !(diagnostic spec)
  putStr !(text (tmp ++ "/Restore.out"))
  True <- mustCompile "CrashingDiscardedArg" (link ++ [prog, tmp ++ "/C/src/CrashingDiscardedArg.idr"])
    | False => pure False
  Right crash <- runStep budget "CrashingDiscardedArg" tmp tmp [prog] | Left e => fail e
  Nothing <- checkCase (tmp ++ "/C/crash") crash | Just msg => fail ("CrashingDiscardedArg: " ++ msg)
  let emits = ("UnicodeDistinct", "llvm", "UnicodeDistinct.ll") ::
              concatMap (\m => [(m, "uir", m ++ ".uir"), (m, "llvm", m ++ ".ll")])
                ["ListBaseline", "PacketRoundTrip", "Main", "RealCopy"]
  emitOks <- for emits $ \(src, kind, out) =>
    mustCompile out (common ++ ["--emit=" ++ kind, "-o", tmp ++ "/" ++ out, tmp ++ "/C/src/" ++ src ++ ".idr"])
  True <- pure (all id emitOks) | False => pure False
  -- The full observation trace does more work than a single list round trip.
  let oracles =
        [ ["compare", tmp ++ "/ListBaseline.uir", tmp ++ "/ListBaseline.ll", tmp ++ "/PacketRoundTrip.uir", tmp ++ "/PacketRoundTrip.ll"]
        , ["require-kept", "RealCopy", tmp ++ "/RealCopy.uir", tmp ++ "/RealCopy.ll", "realCopy"]
        , ["require-elided", "Main", tmp ++ "/Main.uir", tmp ++ "/Main.ll", "forget"]
        , ["require-elided", "PacketRoundTrip", tmp ++ "/PacketRoundTrip.uir", tmp ++ "/PacketRoundTrip.ll", "forget"]
        , ["check-distinct-symbols", tmp ++ "/UnicodeDistinct.ll", "xceb1", "xceb2"] ]
  oOks <- for oracles $ \args =>
    runChecked budget ("oracle.py " ++ concat (take 1 args)) tmp tmp (["python3", "-I", env.dir ++ "/oracle.py"] ++ args)
  True <- pure (all id oOks) | False => pure False
  let constraint = "Can't solve constraint between"
  badOks <- for [("BadSnapshot", RefElaboration, constraint),
                 ("AmbiguousPrivateElim", RefType, "ambiguous sequence realizations"),
                 ("WrongTarget", RefType, "has tag 1, required 0")] $ \(bad, kind, reason) => do
    let dst = tmp ++ "/" ++ bad
    Right br <- compile (link ++ [dst, tmp ++ "/invalid/" ++ bad ++ ".idr"]) | Left e => fail e
    False <- exists dst | True => fail (bad ++ " emitted an executable")
    Passed _ <- pure (refusal kind reason br.status !(diagnostic br))
      | other => fail (bad ++ ": " ++ snd (report other))
    pure True
  when (all id badOks) (putStrLn constraint)
  pure (all id badOks)

runPageSizeMismatch : Budget -> Env -> String -> IO Bool
runPageSizeMismatch budget env tmp = do
  pageTxt <- trim <$> text (env.runtimeDir ++ "/page-size")
  Just page <- pure (parsePositive {a = Int} pageTxt) | Nothing => fail ("invalid runtime page-size: " ++ pageTxt)
  let bin = tmp ++ "/start"
  True <- buildProgram budget env tmp (env.dir ++ "/start.c") bin [] | False => pure False
  let cases : List (Int, Int, String)
      cases = [(1, 1, "the page it was built for"), (1, 2, "half the page"),
               (1, 4, "a quarter of the page"), (2, 1, "twice the page"), (4, 1, "four times the page")]
  for_ cases $ \(sc, ov, desc) => do
    Right r <- invoke budget desc tmp "/dev/null" (tmp ++ "/pm.out") (tmp ++ "/pm.err") [bin, show sc, show ov]
      | Left e => die (snd (report e))
    out <- text r.output
    err <- text r.errors
    let ran = if elem "ran" (lines out) then "the program ran" else "the program did not run"
        wantErr = "start: fatal: the runtime is built for a " ++ show page
                  ++ "-byte page, and this system has a " ++ show (div (page * sc) ov) ++ "-byte page\n"
        said = if err == "" then "nothing on stderr"
               else if err == wantErr then "stderr is the ending that names the page it was built for and the system's"
               else "stderr is not the ending that names both pages"
    putStrLn ("on " ++ desc ++ ": exit " ++ show r.status ++ ", " ++ ran ++ ", " ++ said)
    when (said == "stderr is not the ending that names both pages") (putStr (prefixLines "  | " err))
  pure True

runCommitLimit : Budget -> Env -> String -> IO Bool
runCommitLimit budget env tmp = do
  let bin = tmp ++ "/commit-limit"
      v2 = "30 23 0:26 / /sys/fs/cgroup rw,nosuid,nodev,noexec,relatime shared:4 - cgroup2 cgroup2 rw,nsdelegate"
      hosts = ["above", "past", "unlimited", "container", "v1", "none"]
      files : List (String, String, String)
      files =
        [ ("above", "proc/self/cgroup", "0::/user.slice/app.scope")
        , ("above", "proc/self/mountinfo", v2)
        , ("above", "sys/fs/cgroup/user.slice/memory.max", "268435456")
        , ("above", "sys/fs/cgroup/user.slice/app.scope/memory.max", "max")
        , ("above", "sys/fs/cgroup/user.slice/app.scope/memory.current", "16777216")
        , ("past", "proc/self/cgroup", "0::/app.scope")
        , ("past", "proc/self/mountinfo", v2)
        , ("past", "sys/fs/cgroup/app.scope/memory.max", "1048576")
        , ("past", "sys/fs/cgroup/app.scope/memory.current", "2097152")
        , ("unlimited", "proc/self/cgroup", "0::/user.slice/app.scope")
        , ("unlimited", "proc/self/mountinfo", v2)
        , ("unlimited", "sys/fs/cgroup/user.slice/memory.max", "max")
        , ("unlimited", "sys/fs/cgroup/user.slice/app.scope/memory.max", "max")
        , ("unlimited", "sys/fs/cgroup/user.slice/app.scope/memory.current", "16777216")
        , ("container", "proc/self/cgroup", "0::/docker/abc")
        , ("container", "proc/self/mountinfo", "41 30 0:26 /docker/abc /sys/fs/cgroup ro,nosuid,nodev,noexec,relatime - cgroup2 cgroup2 rw")
        , ("container", "sys/fs/cgroup/memory.max", "134217728")
        , ("container", "sys/fs/cgroup/memory.current", "33554432")
        , ("v1", "proc/self/cgroup", "12:memory:/app")
        , ("v1", "proc/self/mountinfo", "40 30 0:35 / /sys/fs/cgroup/memory rw,nosuid,nodev,noexec,relatime shared:20 - cgroup cgroup rw,memory")
        , ("v1", "sys/fs/cgroup/memory/app/memory.stat", "cache 0\nhierarchical_memory_limit 134217728\nhierarchical_memsw_limit 9223372036854771712")
        , ("v1", "sys/fs/cgroup/memory/app/memory.usage_in_bytes", "33554432")
        , ("none", "proc/self/cgroup", "1:name=systemd:/") ]
  True <- buildProgram budget env tmp (env.dir ++ "/commit-limit.c") bin [] | False => pure False
  for_ files $ \(h, rel, body) => do
    let dst = tmp ++ "/hosts/" ++ h ++ "/" ++ rel
        parent = pack (reverse (dropWhile (/= '/') (reverse (unpack dst))))
    (_, 0) <- System.Escaped.run ["mkdir", "-p", parent] | _ => die ("mkdir -p failed: " ++ parent)
    writeStr dst (body ++ "\n")
  Right r <- invoke budget "commit-limit" tmp "/dev/null" (tmp ++ "/cl.out") (tmp ++ "/cl.err")
                (bin :: map ((tmp ++ "/hosts/") ++) hosts) | Left e => fail (snd (report e))
  putStr !(text r.output)
  putStr (prefixLines "  stderr | " !(text r.errors))
  putStrLn ("commit-limit: exit " ++ show r.status)
  pure True

runRuntimeReactors : Budget -> Env -> String -> IO Bool
runRuntimeReactors budget env tmp = do
  Right rustc <- projectRustc env | Left err => fail err
  True <- runChecked (Limit env.timer (min 40 budget.seconds)) "reactor rlib" tmp tmp
    [rustc, "--edition", "2024", "-Dwarnings", "-O", "--crate-name", "reactor", "--crate-type", "rlib",
     env.root ++ "/runtime/rust/reactor/lib.rs", "-o", tmp ++ "/libreactor.rlib"] | False => pure False
  oks <- for ["idris_rt", "idris_rt_checked"] $ \archive => do
    let probe = tmp ++ "/probe"
    True <- runChecked (Limit env.timer (min 60 budget.seconds)) ("link " ++ archive) tmp tmp
      [rustc, "--edition", "2024", "-Dwarnings", "-O", "-C", "linker=" ++ env.llvmBin ++ "/clang",
       "-C", "link-arg=-fuse-ld=lld", "--extern", "reactor=" ++ tmp ++ "/libreactor.rlib",
       "-C", "link-arg=" ++ env.runtimeDir ++ "/lib" ++ archive ++ ".a",
       "-C", "link-arg=" ++ env.sysroot ++ "/usr/lib/libgmp.a",
       env.dir ++ "/main.rs", "-o", probe] | False => pure False
    Right r <- invoke (Limit env.timer (min 45 budget.seconds)) ("run " ++ archive) tmp "/dev/null"
                  (tmp ++ "/rr.out") (tmp ++ "/rr.err") [probe] | Left e => fail (snd (report e))
    case r.status of
      0 => putStr !(text r.output) $> True
      _ => fail ("reactors " ++ archive ++ " exit " ++ show r.status ++ ": " ++ !(diagnostic r))
  pure (all id oks)

runNoEnvironment : Budget -> Env -> String -> IO Bool
runNoEnvironment budget env tmp = do
  writeStr (tmp ++ "/Main.idr") "module Main\n\nimport Prelude\n\nmain : IO ()\nmain = putStrLn \"hello\"\n"
  let prog = tmp ++ "/prog"
  Right cr <- invoke budget "no-env compile" tmp "/dev/null" (tmp ++ "/ne.out") (tmp ++ "/ne.err")
                ["env", "IDRIS2_PREFIX=/nonexistent", "IDRIS2_PACKAGE_PATH=/nonexistent", "IDRIS2_PATH=/nonexistent",
                 env.compiler, "--prefix", env.packages, "--tool-processes=1", "-o", prog, tmp ++ "/Main.idr"]
    | Left e => fail (snd (report e))
  putStrLn ("compile: exit " ++ show cr.status)
  case cr.status of
    0 => do
      Right rr <- invoke budget "no-env run" tmp "/dev/null" (tmp ++ "/ner.out") (tmp ++ "/ner.err") [prog]
        | Left e => fail (snd (report e))
      putStrLn ("run: exit " ++ show rr.status ++ ", printed " ++ trim !(text rr.output))
      pure True
    _ => do
      putStr (prefixLines "  | " !(text cr.output))
      putStr (prefixLines "  | " !(text cr.errors))
      pure True

runBuilderFramed : Budget -> Env -> String -> IO Bool
runBuilderFramed budget env tmp = do
  for_ ["zen3", "zen4", "zen5"] $ \cpu => do
    Right (rc, out) <- invokeMerged budget ("builder " ++ cpu) tmp (tmp ++ "/bf.out")
                         [env.compiler, "--prefix", env.packages, "--target=" ++ cpu, "--emit=asm",
                          "-o", tmp ++ "/" ++ cpu ++ ".s", env.dir ++ "/Main.idr"]
      | Left e => die (snd (report e))
    putStr !(text out)
    when (rc /= 0) (putStrLn (cpu ++ ": not compiled"))
  pure True

dispatch : String -> Budget -> Env -> String -> IO Bool
dispatch "runtime-bigs" budget env tmp = runProp budget env tmp "bigs.cc" "bigs" 20000
dispatch "runtime-doubles" budget env tmp = runProp budget env tmp "doubles.cc" "doubles" 1000
dispatch "runtime-frame-stack" budget env tmp = runProp budget env tmp "frame-stack.cc" "frame-stack" 2000
dispatch "runtime-strings" budget env tmp = runProp budget env tmp "strings.cc" "strings" 1000
dispatch "runtime-text" budget env tmp = runProp budget env tmp "text.cc" "text" 20000
dispatch "runtime-utf8" budget env tmp = runProp budget env tmp "utf8.cc" "utf8" 1000
dispatch "runtime-api" budget env tmp = runRuntimeApi budget env tmp
dispatch "runtime-checked" budget env tmp = runRuntimeChecked budget env tmp
dispatch "big-cell" budget env tmp = runBigCell budget env tmp
dispatch "big-past-gmp" budget env tmp = runBigPastGmp budget env tmp
dispatch "heap-region" budget env tmp = runHeapRegion budget env tmp
dispatch "runtime-shard" budget env tmp = runRuntimeShard budget env tmp
dispatch "ordered-admission" budget env tmp = runOrderedAdmission budget env tmp
dispatch "idris2ts" budget env tmp = runIdris2ts budget env tmp False
dispatch "idris2ts-browser" budget env tmp = runIdris2ts budget env tmp True
dispatch "packet-boundary" budget env tmp = runPacketBoundary budget env tmp
dispatch "page-size-mismatch" budget env tmp = runPageSizeMismatch budget env tmp
dispatch "runtime-commit-limit" budget env tmp = runCommitLimit budget env tmp
dispatch "runtime-reactors" budget env tmp = runRuntimeReactors budget env tmp
dispatch "no-environment" budget env tmp = runNoEnvironment budget env tmp
dispatch "builder-across-framed-calls" budget env tmp = runBuilderFramed budget env tmp
dispatch name _ _ _ = fail ("unknown runtime test: " ++ name)

export
run : List String -> IO Bool
run [test, compiler, packages, runtimeDir, dir] = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => fail "set IDRIS_LLVM_ROOT"
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => fail "set IDRIS_LLVM_TIMEOUT"
  tc <- fromMaybe (root ++ "/.toolchain") <$> getEnv "IDRIS_LLVM_TOOLCHAIN"
  t <- target tc
  let env = MkEnv root tc t.triple (tc ++ "/llvm/bin") (tc ++ "/sysroot") t.platform compiler packages runtimeDir dir timer
      budget = Limit timer (if isPrefixOf "idris2ts" test then 240 else 30)
  rc <- scratch $ \tmp => do
    ok <- dispatch test budget env tmp
    pure (if ok then 0 else 1)
  pure (rc == 0)
run _ = fail "usage: runtime-test TEST COMPILER PREFIX RUNTIME DIR"
