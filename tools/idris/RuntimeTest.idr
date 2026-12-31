-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Typed driver for runtime, property, shard, ordered-admission,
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
  for_ [ (binName, [bin, "--cases", show cases, "--report", tmp ++ "/" ++ binName ++ ".report"])
       , (binName ++ " --mutants", [bin, "--cases", show cases, "--mutants"]) ] $ \(tag, args) => do
    Right r <- runStep budget tag tmp tmp args | Left e => die e
    putStr !(text r.output)
    putStrLn (tag ++ ": exit " ++ show r.status)
  pure True

runBinModes : Budget -> String -> String -> String -> String -> List String -> (String -> String) -> Bool -> IO Bool
runBinModes budget tmp label bin pfx modes errPfx exitFirst = do
  for_ modes $ \m => do
    let args = if m == "" then [bin] else [bin, m]
        tag = if m == "" then label else (if null label then m else label ++ " " ++ m)
    Right r <- runStep budget tag tmp tmp args | Left e => die e
    when exitFirst (putStrLn (tag ++ ": exit " ++ show r.status))
    putStr (prefixLines pfx !(text r.output))
    putStr (prefixLines (errPfx m) !(text r.errors))
    unless exitFirst (putStrLn (tag ++ ": exit " ++ show r.status))
  pure True

runRuntimeApi : Budget -> Env -> String -> IO Bool
runRuntimeApi budget env tmp = do
  let held = [env.root ++ "/tools/prop/held.cc"]
      rcBin = tmp ++ "/rc"
      hBin = tmp ++ "/handles"
  True <- buildProgram budget env tmp (env.dir ++ "/rc.c") rcBin held | False => pure False
  True <- buildProgram budget env tmp (env.dir ++ "/handles.c") hBin held | False => pure False
  _ <- runBinModes budget tmp "rc" rcBin "" ["", "leak", "crash"] (const "  stderr | ") True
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
    (const "  stderr | ") True

runBigCell : Budget -> Env -> String -> IO Bool
runBigCell budget env tmp = do
  let bin = tmp ++ "/cell"
  True <- buildProgram budget env tmp (env.dir ++ "/cell.c") bin [env.root ++ "/tools/prop/held.cc"] | False => pure False
  runBinModes budget tmp "cell" bin "" [""] (const "") False

runBigPastGmp : Budget -> Env -> String -> IO Bool
runBigPastGmp budget env tmp = do
  let bin = tmp ++ "/big"
  True <- buildProgram budget env tmp (env.dir ++ "/big.c") bin [] | False => pure False
  runBinModes budget tmp "" bin "" ["compare", "add", "sub", "mul", "div", "mod", "xor", "shr"] (const "  stderr | ") True

runHeapRegion : Budget -> Env -> String -> IO Bool
runHeapRegion budget env tmp = do
  let bin = tmp ++ "/region"
  True <- buildProgram budget env tmp (env.dir ++ "/region.c") bin [] | False => pure False
  runBinModes budget tmp "region" bin "" [""] (const "  stderr | ") False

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

buildReactorRlib : Budget -> Env -> String -> List String -> IO (Maybe String)
buildReactorRlib budget env tmp extra = do
  Right rustc <- projectRustc env | Left err => fail err $> Nothing
  ok <- runChecked (Limit env.timer (min 40 budget.seconds)) "reactor rlib" tmp tmp
    ([rustc, "--edition", "2024", "-Dwarnings", "-O"] ++ extra ++
     ["--crate-name", "reactor", "--crate-type", "rlib",
      env.root ++ "/runtime/rust/reactor/lib.rs", "-o", tmp ++ "/libreactor.rlib"])
  pure (if ok then Just rustc else Nothing)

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
  Just rustc <- buildReactorRlib budget env tmp ["-Cpanic=abort"] | Nothing => pure False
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
  for_ ["@types", "typescript", "effect"] $ \dep => do
    True <- runChecked budget ("copy " ++ dep) tmp tmp
      ["cp", "-RL", from ++ "/node_modules/" ++ dep, pkg ++ "/node_modules/"]
      | False => die ("failed copying " ++ dep)
    pure ()
  True <- runChecked budget "copy pnpm" tmp tmp
    ["cp", "-RL", from ++ "/node_modules/.pnpm/node_modules/.", pkg ++ "/node_modules/"]
    | False => pure False
  let tsc = pkg ++ "/node_modules/typescript/bin/tsc"
      nodeEnv = ["env", "IDRIS_LLVM_ROOT=" ++ env.root, "IDRIS_LLVM_HOSTED=" ++ hosted, "TSC=" ++ tsc, "node"]
  True <- runChecked nodeBudget "tsc" pkg tmp (nodeEnv ++ [tsc, "-p", "tsconfig.json"])
    | False => pure False
  let suites = if browser then ["browser"] else ["wire.test", "mapper", "wasm"]
  oks <- for suites $ \name => do
    True <- runChecked nodeBudget ("node " ++ name) pkg tmp (nodeEnv ++ ["--test", "test/" ++ name ++ ".mjs"])
      | False => pure False
    putStrLn (name ++ " holds") $> True
  pure (all id oks)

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
    Right r <- runStep budget desc tmp tmp [bin, show sc, show ov] | Left e => die e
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
      writeHost : String -> String -> String -> IO ()
      writeHost h rel body = do
        let dst = tmp ++ "/hosts/" ++ h ++ "/" ++ rel
            parent = pack (reverse (dropWhile (/= '/') (reverse (unpack dst))))
        (_, 0) <- System.Escaped.run ["mkdir", "-p", parent] | _ => die ("mkdir -p failed: " ++ parent)
        writeStr dst (body ++ "\n")
  True <- buildProgram budget env tmp (env.dir ++ "/commit-limit.c") bin [] | False => pure False
  traverse_ (\(h, rel, body) => writeHost h rel body)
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
  Right r <- runStep budget "commit-limit" tmp tmp (bin :: map ((tmp ++ "/hosts/") ++) hosts) | Left e => fail e
  putStr !(text r.output)
  putStr (prefixLines "  stderr | " !(text r.errors))
  putStrLn ("commit-limit: exit " ++ show r.status)
  pure True

runRuntimeReactors : Budget -> Env -> String -> IO Bool
runRuntimeReactors budget env tmp = do
  Just rustc <- buildReactorRlib budget env tmp [] | Nothing => pure False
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

-- Each Rust result is one the crate's source gives: a deferred -7, a timer's
-- 42 and a cancelled timer; 10 down to 0 summed, and the first two from 11.
runRustImports : Budget -> Env -> String -> IO Bool
runRustImports budget env tmp = do
  Right rustc <- projectRustc env | Left err => fail err
  path <- fromMaybe "" <$> getEnv "PATH"
  let target = env.root ++ "/build/dev/rust2idris/target"
      examples = env.root ++ "/packages/rust2idris/examples/"
      wake = tmp ++ "/wake"
      countdown = tmp ++ "/countdown"
      hosted = ["sh", wake ++ "/upstream/with-package.sh"]
      tools : List String -> List String
      tools = (["env", "RUSTC=" ++ rustc, "RUSTUP_HOME=" ++ env.tc ++ "/rustup", "CARGO_HOME=" ++ env.tc ++ "/cargo",
                "CARGO_NET_OFFLINE=true", "CARGO_TARGET_DIR=" ++ target, "LLVM_BIN=" ++ env.llvmBin,
                "IDRIS_LLVM_RUNTIME_DIR=" ++ env.runtimeDir,
                "PATH=" ++ target ++ "/release:" ++ env.tc ++ "/chez/bin:" ++ path] ++)
      step : String -> List String -> IO Bool
      step label args = runChecked budget label tmp tmp (tools args)
      generate : String -> String -> String -> IO Bool
      generate host manifest out =
        step ("generate " ++ manifest) ["rust2idris", "generate", "--host", host, "--manifest", examples ++ manifest, "--out", out]
      native : String -> String -> IO Bool
      native imports source = step ("compile " ++ source)
        [env.compiler, "--prefix", env.packages, "--tool-processes=1", "--rust-package", imports,
         "--total", "--checked", examples ++ source, "-o", imports ++ ".prog"]
      answer : List String -> IO Bool
      answer args = do
        Right r <- runStep budget "run the imports" tmp tmp (tools args) | Left e => fail e
        putStr !(text r.output)
        if r.status == 0 then pure True else fail ("the imports exit " ++ show r.status ++ ": " ++ !(diagnostic r))
  True <- generate "both" "wake/project/RustImports.toml" wake | False => pure False
  True <- step "compile for Chez" ["cp", examples ++ "wake/Main.idr", tmp] | False => pure False
  True <- step "compile for Chez" (hosted ++ [env.tc ++ "/idris2/bin/idris2", "--cg", "chez", "--total", "-Werror",
                                             "-p", "rust-timers", "-o", "wake-host", "Main.idr"]) | False => pure False
  True <- answer (hosted ++ [tmp ++ "/build/exec/wake-host"]) | False => pure False
  True <- native wake "wake/Main.idr" | False => pure False
  True <- answer [wake ++ ".prog"] | False => pure False
  True <- generate "native" "wake/project/Countdown.toml" countdown | False => pure False
  True <- native countdown "wake/countdown/Main.idr" | False => pure False
  True <- answer [countdown ++ ".prog"] | False => pure False
  True <- generate "chez" "search/project/Finder.toml" (tmp ++ "/finder") | False => pure False
  putStrLn "handles generated" $> True

runRuntimeLimbs : Budget -> Env -> String -> IO Bool
runRuntimeLimbs budget env tmp = do
  Right rustc <- projectRustc env | Left err => fail err
  let src = env.dir ++ "/exhaustive.rs"
      buildBin : String -> List String -> IO Bool
      buildBin out extra =
        runChecked (Limit env.timer (min 60 budget.seconds)) ("rustc " ++ baseName out) tmp tmp
          ([rustc, "--edition", "2024", "-Dwarnings", "-O",
            "-C", "linker=" ++ env.llvmBin ++ "/clang", "-C", "link-arg=-fuse-ld=lld"]
           ++ extra ++ [src, "-o", out])
      hostBin = tmp ++ "/limbs-host"
  True <- buildBin hostBin [] | False => pure False
  Right r <- invoke (Limit env.timer (min 120 budget.seconds)) "run limbs-host" tmp "/dev/null"
               (tmp ++ "/limbs.out") (tmp ++ "/limbs.err") [hostBin]
    | Left e => fail (snd (report e))
  unless (r.status == 0) $ ignore (fail ("limbs-host exit " ++ show r.status ++ ": " ++ !(diagnostic r)))
  if r.status /= 0 then pure False else do
    outText <- text r.output
    case env.platform of
      LinuxX64 => do
        let adxBin = tmp ++ "/limbs-adx"
        True <- buildBin adxBin ["-C", "target-feature=+bmi2,+adx"] | False => pure False
        (_, cpuRc) <- System.Escaped.run ["sh", "-c", "grep -qw bmi2 /proc/cpuinfo && grep -qw adx /proc/cpuinfo"]
        when (cpuRc == 0) $ do
          Right r2 <- invoke (Limit env.timer (min 120 budget.seconds)) "run limbs-adx" tmp "/dev/null"
                        (tmp ++ "/limbs-adx.out") (tmp ++ "/limbs-adx.err") [adxBin]
            | Left e => die (snd (report e))
          unless (r2.status == 0) $ die ("limbs-adx exit " ++ show r2.status ++ ": " ++ !(diagnostic r2))
          adxOut <- text r2.output
          unless (adxOut == outText) $ die "limbs-adx output differed from baseline limbs-host"
        putStr outText $> True
      _ => putStr outText $> True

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
dispatch "runtime-limbs" budget env tmp = runRuntimeLimbs budget env tmp
dispatch "ordered-admission" budget env tmp = runOrderedAdmission budget env tmp
dispatch "idris2ts" budget env tmp = runIdris2ts budget env tmp False
dispatch "idris2ts-browser" budget env tmp = runIdris2ts budget env tmp True
dispatch "page-size-mismatch" budget env tmp = runPageSizeMismatch budget env tmp
dispatch "runtime-commit-limit" budget env tmp = runCommitLimit budget env tmp
dispatch "runtime-reactors" budget env tmp = runRuntimeReactors budget env tmp
dispatch "no-environment" budget env tmp = runNoEnvironment budget env tmp
dispatch "builder-across-framed-calls" budget env tmp = runBuilderFramed budget env tmp
dispatch "rust-imports" budget env tmp = runRustImports budget env tmp
dispatch name _ _ _ = fail ("unknown runtime test: " ++ name)

export
run : List String -> IO Bool
run [test, compiler, packages, runtimeDir, dir] = do
  Just root <- getEnv "IDRIS_LLVM_ROOT" | Nothing => fail "set IDRIS_LLVM_ROOT"
  Just timer <- getEnv "IDRIS_LLVM_TIMEOUT" | Nothing => fail "set IDRIS_LLVM_TIMEOUT"
  tc <- fromMaybe (root ++ "/.toolchain") <$> getEnv "IDRIS_LLVM_TOOLCHAIN"
  t <- target tc
  let env = MkEnv root tc t.triple (tc ++ "/llvm/bin") (tc ++ "/sysroot") t.platform compiler packages runtimeDir dir timer
      budget = Limit timer (if isPrefixOf "idris2ts" test then 240 else if test == "runtime-limbs" || test == "rust-imports" then 180 else 30)
  rc <- scratch $ \tmp => do
    ok <- dispatch test budget env tmp
    pure (if ok then 0 else 1)
  pure (rc == 0)
run _ = fail "usage: runtime-test TEST COMPILER PREFIX RUNTIME DIR"
