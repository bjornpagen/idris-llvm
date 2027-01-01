-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Native

import Data.List
import Data.List1
import Data.String
import Platform
import Archive
import System
import System.Directory
import System.Escape
import System.File

%default covering

public export
Command : Type
Command = List String -> IO ()

record Layout where
  constructor At
  machine : Target
  root, bin, dest, depsArchive, runtimeDir : String
  cargoToml, stackSh, linkCheckC, rust2idris : String
  rustc, cargo, cargoHome, cargoTargetDir : String
  timer : Maybe String
  lockCargo : Bool
  outsideOverride : Maybe String
  command : Command

runCmd : List String -> IO ()
runCmd argv = do
  code <- System.runProcessingOutput putStr (escapeCmd argv)
  unless (code == 0) $ die ("command failed (" ++ show code ++ ") " ++ escapeCmd argv)

parentOf : String -> String
parentOf p = case break (== '/') (reverse (unpack p)) of
  (_, '/' :: rev) => let d = pack (reverse rev) in if d == "" then "/" else d
  _ => "."

-- Cargo intermediates belong to the checkout, outside installed Idris packages.
export
rust2IdrisTarget : String -> String
rust2IdrisTarget root = root ++ "/build/dev/rust2idris/target"

export
buildRust2Idris : String -> String -> Command -> IO String
buildRust2Idris root timer command = do
  (path, 0) <- System.Escaped.run [timer, "30", "sh", "-c",
                 "root=$1; . \"$root/tools/toolchain.sh\" && project_rustc", "rust2idris", root]
    | _ => die "pinned Rust compiler missing or stale; run ./dev bootstrap rust"
  let rustc = trim path
      cargo = parentOf rustc ++ "/cargo"
      cargoHome = root ++ "/.toolchain/cargo"
      targetDir = rust2IdrisTarget root
      manifestPath = root ++ "/packages/rust2idris/Cargo.toml"
  command ["env", "-u", "CARGO_ENCODED_RUSTFLAGS", "-u", "RUSTFLAGS",
           "RUSTC=" ++ rustc, "CARGO_HOME=" ++ cargoHome,
           "CARGO_TARGET_DIR=" ++ targetDir,
           cargo, "build", "--release", "--frozen", "--offline",
           "--manifest-path", manifestPath, "--bin", "rust2idris"]
  pure (targetDir ++ "/release/rust2idris")

layout : String -> String -> String -> Command -> IO Layout
layout root dest timer command = do
  machine <- target (root ++ "/.toolchain")
  (path, 0) <- System.Escaped.run [timer, "30", "sh", "-c",
                 "root=$1; . \"$root/tools/toolchain.sh\" && project_rustc", "runtime", root]
    | _ => die "pinned Rust compiler missing or stale; run ./dev bootstrap rust"
  let rustCompiler = trim path
  pure (At machine root (root ++ "/.toolchain/llvm/bin") dest
           (root ++ "/.toolchain/runtime-libs/lib/libidris_deps.a")
           (root ++ "/runtime")
           (root ++ "/runtime/rust/Cargo.toml")
           (root ++ "/runtime/rust/reactor/stack.sh")
           (root ++ "/runtime/link_check.c")
           (rust2IdrisTarget root ++ "/release/rust2idris")
           rustCompiler (parentOf rustCompiler ++ "/cargo")
           (root ++ "/.toolchain/cargo")
           (root ++ "/build/dev/runtime/rust/cargo")
           (Just timer) True Nothing command)

clang : Layout -> String -> List String
clang c name = [c.bin ++ "/" ++ name, "--target=" ++ c.machine.triple,
                "-ffile-prefix-map=" ++ c.root ++ "=."]

warnings : List String
warnings = words "-Werror -Wall -Wextra -Wpedantic -Wconversion -Wsign-conversion -Wshadow -Wold-style-cast -Wcast-align -Wnull-dereference -Wdouble-promotion -Wformat -Wformat=2 -Werror=format-security -Wimplicit-fallthrough"

write : String -> String -> IO ()
write path value = do
  Right () <- writeFile path value | Left e => die (path ++ ": " ++ show e)
  pure ()

-- The driver checks the executable's ISA after entering the baseline runtime.
program : Platform -> List String
program LinuxX64 = ["-march=x86-64-v3"]
program LinuxArm4 = ["-mcpu=generic"]
program p = baseline p

rustFlags : Platform -> List String
rustFlags (Apple _) = ["-Ctarget-feature=-ssbs", "-Zbranch-protection=bti,pac-ret"]
rustFlags LinuxX64 = ["-Ctarget-feature=+cmpxchg16b"]
rustFlags _ = ["-Ctarget-feature=-outline-atomics"]

rustEnv : Platform -> List String
rustEnv (Apple version) = ["MACOSX_DEPLOYMENT_TARGET=" ++ version]
rustEnv _ = []

darwin : Platform -> Bool
darwin (Apple _) = True
darwin _ = False

attribute : String -> String -> Maybe String
attribute key text = do
  let start = show key ++ "=\""
  term <- find (isPrefixOf start) (words text)
  guard (isSuffixOf "\"" term)
  pure (substr (length start) (minus (length term) (S (length start))) term)

probe : Layout -> String -> List String -> IO (String, List String)
probe c path flags = do
  let prefixArgs = maybe [] (\t => [t, "60"]) c.timer
  (ir, 0) <- System.Escaped.run (prefixArgs ++ clang c "clang" ++ flags ++
                                 ["-O3", "-S", "-emit-llvm", "-o", "-", path])
    | _ => die ("clang CPU probe failed: " ++ show flags)
  Just name <- pure (attribute "target-cpu" ir) | _ => die "clang omitted the CPU"
  let features = maybe [] (forget . split (== ',')) (attribute "target-features" ir)
  pure (name, features)

archive : Layout -> String -> List String -> Maybe String -> IO ()
archive c path objects extra = do
  let file = path ++ ".new"
  c.command ["rm", "-f", file]
  c.command ([c.bin ++ "/llvm-ar", "rcsD", file] ++ objects)
  for_ extra $ \deps => c.command [c.bin ++ "/llvm-ar", "qLsD", file, deps]
  c.command ["mv", file, path]

device : Layout -> List String -> String -> IO String
device c flags source = do
  let cpp = not (isSuffixOf ".c" source)
      objc = isSuffixOf ".mm" source
      path = c.root ++ "/packages/device-hosts/"
      obj = c.dest ++ "/" ++ last (split (== '/') source) ++ ".o"
      std = if cpp then ["-std=c++26", "-fno-exceptions", "-fno-rtti",
                         "-D_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_EXTENSIVE"] else []
  c.command (clang c (if cpp then "clang++" else "clang") ++ warnings ++ baseline c.machine.platform ++
             flags ++ std ++ (if objc then ["-fobjc-arc"] else []) ++
             ["-UNDEBUG", "-ffp-contract=off", "-I" ++ path, "-c", path ++ source, "-o", obj])
  pure obj

export
metal : String -> String -> String -> Command -> IO ()
metal root dest timer command = do
  c <- layout root dest timer command
  unless (darwin c.machine.platform) $ die "Metal requires macOS"
  command ["mkdir", "-p", dest]
  let lib = root ++ "/.toolchain/llvm/lib/"
      metalLib = dest ++ "/libidris_ml_metal.a"
  objects <- traverse (device c ["-O2"]) ["Ml/Runner.mm", "Ml/MetalSession.mm", "Ml/Plan.cc"]
  archive c metalLib objects Nothing
  main <- device c ["-O2"] "Ml/Main.c"
  command (clang c "clang" ++ ["-fuse-ld=mold", "-nostdlib++", main, metalLib, dest ++ "/libidris_rt.a",
           lib ++ "libc++.a", lib ++ "libc++abi.a", "-framework", "Foundation",
           "-framework", "Metal", "-lobjc", "-o", dest ++ "/idris-ml-run"])

record CPU where
  constructor CPUInfo
  name, features, outside : String

cpu : Layout -> IO CPU
cpu c = do
  let p = c.machine.platform
      mac = darwin p
      source = c.dest ++ "/cpu-probe.c"
  write source "void cpu_probe(void) {}\n"
  (name, base) <- probe c source (baseline p)
  (_, isa) <- if baseline p == program p then pure (name, base) else probe c source (program p)
  let features = fastConcat (intersperse "," (filter (\f => not (elem f base)) isa ++ base))
      symbols = if mac then words "bzero memset_pattern16 __sincos_stret __sincosf_stret __exp10 __exp10f" else []
      tls = if mac then words "__thread_vars __thread_data __thread_bss" else [".tdata", ".tbss"]
  for_ [("page-size", [c.machine.page]), ("symbol-prefix", [if mac then "_" else ""]),
        ("baseline-cpu-flags", baseline p), ("baseline-cpu-features", base),
        ("codegen-symbols", ["memcpy", "memset", "memmove"] ++ symbols), ("thread-local-sections", tls)] $
    \(file, values) => write (c.dest ++ "/" ++ file) (unlines values)
  mAmount <- case c.outsideOverride of
               Just v => pure (Just v)
               Nothing => getEnv "OUTSIDE_BYTES"
  case mAmount of
    Nothing => pure (CPUInfo name features "1048576")
    Just amount => do
      Just (S k) <- pure (parsePositive {a = Nat} amount) | _ => die "expected positive OUTSIDE_BYTES"
      pure (CPUInfo name features (show (S k)))

-- Single Rust runtime producer (replaces deleted tools/runtime-rust.sh).
-- Uses explicit paths, unsets CARGO_ENCODED_RUSTFLAGS, preserves --remap-path-prefix,
-- asserts a unique archive per Cargo invocation, records rustc "features" in rust-target,
-- and builds wasm64-unknown-unknown/libidris_rt.a.
buildRustMembers : Layout -> CPU -> IO ()
buildRustMembers c info = do
  let p = c.machine.platform
      dir = c.dest ++ "/rust"
      cargoDir = parentOf c.cargoToml
      ar = c.bin ++ "/llvm-ar"
      wasmOut = c.dest ++ "/wasm64-unknown-unknown"
      rflags = rustFlags p
      nativeRustFlags = "-Dwarnings -Cpanic=abort -Ccodegen-units=1 -Cembed-bitcode=yes --remap-path-prefix="
                        ++ c.root ++ "=. -Ctarget-cpu=" ++ info.name ++ " " ++ unwords rflags
      wasmRustFlags = "-Dwarnings -Ctarget-feature=+simd128,+bulk-memory,+tail-call"
      lockPrefix = if c.lockCargo
                     then "mkdir -p \"$CARGO_TARGET_DIR\"; mkdir \"$CARGO_TARGET_DIR.lock\" 2>/dev/null || { echo 'runtime build in progress' >&2; exit 75; }; trap 'rmdir \"$CARGO_TARGET_DIR.lock\" 2>/dev/null || true' EXIT; "
                     else "mkdir -p \"$CARGO_TARGET_DIR\"; "
      script = unlines
        [ "set -eu"
        , "RUSTC=\"$1\"; CARGO=\"$2\"; CARGO_HOME=\"$3\"; CARGO_TARGET_DIR=\"$4\"; CARGO_DIR=\"$5\""
        , "OUT=\"$6\"; AR=\"$7\"; WASM_OUT=\"$8\"; PAGE=\"$9\"; CPU_NAME=\"${10}\"; RUST_FLAGS=\"${11}\""
        , "NATIVE_RF=\"${12}\"; WASM_RF=\"${13}\"; MAC_VER=\"${14}\""
        , "export RUSTC CARGO_HOME CARGO_TARGET_DIR"
        , "[ -n \"$MAC_VER\" ] && export MACOSX_DEPLOYMENT_TARGET=\"$MAC_VER\""
        , lockPrefix
        , "host=$(\"$RUSTC\" -vV | sed -n 's/^host: //p')"
        , "cd \"$CARGO_DIR\""
        , "archive="
        , "build() {"
        , "  name=$1; shift"
        , "  \"$CARGO\" rustc --release --frozen --message-format=json-render-diagnostics \"$@\" > \"$OUT/cargo.tmp\""
        , "  archive=$(grep -oE \"\\\"[^\\\"]*/lib$name(-[0-9a-f]+)?[.](a|rlib)\\\"\" \"$OUT/cargo.tmp\" | tr -d '\"' | sort -u)"
        , "  rm -f \"$OUT/cargo.tmp\""
        , "  [ -f \"$archive\" ] || { echo \"expected one $name archive, not: $archive\" >&2; exit 1; }"
        , "}"
        , "member() {"
        , "  unit=$(\"$AR\" t \"$archive\" | awk -v name=\"$name-\" 'index($0,name)==1 && /[.]o$/ {print; n++} END {exit n!=1}') || { echo \"expected one $name codegen unit in $archive\" >&2; exit 1; }"
        , "  \"$AR\" p \"$archive\" \"$unit\" > \"$OUT/$1.bc.tmp\""
        , "  mv \"$OUT/$1.bc.tmp\" \"$OUT/$1.bc\""
        , "}"
        , "unset CARGO_ENCODED_RUSTFLAGS"
        , "export RUSTFLAGS=\"$NATIVE_RF\""
        , "native() {"
        , "  module=$1; shift"
        , "  build idris_rt -p idris-rt --target \"$host\" -Zbuild-std=core,alloc -Zbuild-std-features= --crate-type staticlib -- -Clto=fat -Clinker-plugin-lto -Zllvm-module-flag=ThinLTO:u32:1:override \"$@\""
        , "  member \"$module\""
        , "  build idris_rt_entry -p idris-rt-entry --target \"$host\" -Zbuild-std=core -Zbuild-std-features= -- -Clinker-plugin-lto \"$@\""
        , "  member \"${module}_entry\""
        , "}"
        , "native idris_rt"
        , "native idris_rt_checked --cfg idris_rt_checked"
        , "for package in idris-rt-shard idris-rt-reactor-native; do"
        , "  frame="
        , "  [ \"$package\" = idris-rt-reactor-native ] && frame=-Cno-redzone=yes"
        , "  build \"$(printf '%s' \"$package\" | tr - _)\" -p \"$package\" --target \"$host\" -Zbuild-std=core -Zbuild-std-features= -- -Clinker-plugin-lto $frame"
        , "  member \"$name\""
        , "done"
        , "{"
        , "  printf '[\"%s\",{\"page_size_bytes\":%s,\"cpu\":\"%s\"' \"$host\" \"$PAGE\" \"$CPU_NAME\""
        , "  for flag in $RUST_FLAGS; do"
        , "    case \"$flag\" in -Ctarget-feature=*) printf ',\"features\":\"%s\"' \"${flag#*=}\";; esac"
        , "  done"
        , "  printf '}]\\n'"
        , "} > \"$OUT/../rust-target\""
        , "export RUSTFLAGS=\"$WASM_RF\""
        , "build idris_rt -p idris-rt --target wasm64-unknown-unknown -Zbuild-std=core,alloc --crate-type staticlib"
        , "mkdir -p \"$WASM_OUT\""
        , "cp \"$archive\" \"$OUT/wasm64-unknown-unknown.tmp\""
        , "mv \"$OUT/wasm64-unknown-unknown.tmp\" \"$WASM_OUT/libidris_rt.a\""
        ]
      macVer = case p of
                 Apple v => v
                 _ => ""
  c.command ["env", "IDRIS_RT_PAGE_SIZE=" ++ c.machine.page,
             "IDRIS_RT_PROGRAM_CPU_FEATURES=" ++ info.features,
             "IDRIS_RT_OUTSIDE_STACK_BYTES=" ++ info.outside,
             "sh", "-c", script, "_",
             c.rustc, c.cargo, c.cargoHome, c.cargoTargetDir, cargoDir,
             dir, ar, wasmOut, c.machine.page, info.name, unwords rflags,
             nativeRustFlags, wasmRustFlags, macVer]

objects : Layout -> CPU -> IO ()
objects c info = do
  let p = c.machine.platform
      dir = c.dest ++ "/rust"
      thin = c.dest ++ "/idris_rt.thin.o"
  buildRustMembers c info
  c.command [c.bin ++ "/opt", "-passes=verify", "--thinlto-bc", dir ++ "/idris_rt.bc", "-o", thin]
  for_ ["idris_rt", "idris_rt_entry", "idris_rt_checked", "idris_rt_checked_entry",
        "idris_rt_shard", "idris_rt_reactor_native"] $ \member => do
    let path = dir ++ "/" ++ member
        ir = if member == "idris_rt" then thin else path ++ ".bc"
        usage = if member == "idris_rt_reactor_native" && not (darwin p) then ["-fstack-usage"] else []
    c.command (clang c "clang" ++ filter (/= "-UNDEBUG") (nativeFlags p) ++ usage ++
               ["-Wno-override-module", "-x", "ir", "-c", ir, "-o", path ++ ".o"])
  c.command ["sh", c.stackSh, c.bin, dir ++ "/idris_rt_reactor_native.o",
             c.dest ++ "/reactor-stack", if darwin p then "Darwin" else "Linux", "8"]

cpuHeader : Platform -> String
cpuHeader LinuxX64 = "cpu_x86_64.h"
cpuHeader _ = "cpu_aarch64.h"

runtimeLib : Layout -> CPU -> Bool -> IO (String, List String)
runtimeLib c info checked = do
  let p = c.machine.platform
      rt = c.runtimeDir
      dir = c.dest ++ "/rust/"
      name = if checked then "idris_rt_checked" else "idris_rt"
      lib = c.dest ++ "/lib" ++ name ++ ".a"
      cpuObj = c.dest ++ "/" ++ name ++ "/cpu.c.o"
      headers = ["-I" ++ rt, "-I" ++ rt ++ "/Tables", "-DIDRIS_RT_CPU_FEATURES_FILE=" ++ show (cpuHeader p),
                 "-DIDRIS_RT_CHECKED=" ++ (if checked then "1" else "0"),
                 "-DIDRIS_RT_PAGE_SIZE=" ++ c.machine.page, "-DIDRIS_RT_OUTSIDE_STACK_BYTES=" ++ info.outside,
                 "-DIDRIS_RT_PROGRAM_CPU_FEATURES=" ++ show info.features]
  c.command ["mkdir", "-p", c.dest ++ "/" ++ name]
  c.command (clang c "clang" ++ nativeFlags p ++ warnings ++ headers ++
             ["-c", rt ++ "/rust/platform/cpu.c", "-o", cpuObj])
  archive c lib [dir ++ name ++ ".o", dir ++ name ++ "_entry.o", dir ++ "idris_rt_shard.o",
                 dir ++ "idris_rt_reactor_native.o", cpuObj]
          (Just c.depsArchive)
  write (lib ++ ".c-flags") (unlines headers)
  pure (lib, headers)

linkCheck : Layout -> String -> List String -> String -> IO ()
linkCheck c label headers lib = do
  let mac = darwin c.machine.platform
      whole = if mac then ["-Wl,-force_load," ++ lib] else
              ["-Wl,--whole-archive", lib, "-Wl,--no-whole-archive", "--unwindlib=none", "-lpthread"]
      check = c.dest ++ "/idris_rt_link_check_" ++ label
  c.command (clang c "clang" ++ headers ++ ["-fuse-ld=mold", c.linkCheckC] ++ whole ++ ["-o", check])
  c.command [check]

runtimeWith : Layout -> IO ()
runtimeWith c = do
  c.command ["mkdir", "-p", c.dest ++ "/rust"]
  info <- cpu c
  objects c info
  (lib, headers) <- runtimeLib c info False
  (chkLib, chkHeaders) <- runtimeLib c info True
  c.command [c.rust2idris, "seal-runtime", "--target", c.machine.triple,
             "--thin-obj", c.dest ++ "/idris_rt.thin.o", "--extra-archive", lib,
             "--out", c.dest ++ "/idris_rt.r2i", "--llvm-bin", c.bin]
  c.command [c.rust2idris, "seal-runtime", "--target", "wasm64-unknown-unknown",
             "--thin-obj", c.dest ++ "/wasm64-unknown-unknown/libidris_rt.a",
             "--out", c.dest ++ "/wasm64-unknown-unknown/idris_rt.r2i", "--llvm-bin", c.bin]
  linkCheck c "release" headers lib
  linkCheck c "checked" chkHeaders chkLib
  found <- Archive.faultsWith c.timer c.bin c.machine.platform c.dest
  unless (null found) $ do
    traverse_ (putStrLn . ("invalid runtime: " ++)) found
    die "invalid runtime archive"
  putStrLn (c.dest ++ ": runtime libraries checked")
  -- Complete 8-file runtime manifest matching tools/toolchain.sh and bazel/runtime.bzl.
  c.command ["sh", "-c",
    "d=\"$1\"; h=$(command -v sha256sum >/dev/null 2>&1 && echo sha256sum || echo 'shasum -a 256'); " ++
    "(cd \"$d\" && $h libidris_rt.a libidris_rt_checked.a idris_rt.thin.o idris_rt.r2i reactor-stack rust-target wasm64-unknown-unknown/libidris_rt.a wasm64-unknown-unknown/idris_rt.r2i > runtime-manifest.sha256.tmp && mv -f runtime-manifest.sha256.tmp runtime-manifest.sha256)",
    "_", c.dest]

export
runtime : String -> String -> String -> Command -> IO ()
runtime root dest timer command = layout root dest timer command >>= runtimeWith

preludeVersion : String -> IO String
preludeVersion path = do
  Right raw <- readFile path | Left err => die (path ++ ": " ++ show err)
  let pick : String -> Maybe String
      pick line = case words line of
        ("version" :: "=" :: ver :: _) => Just ver
        _ => Nothing
  case mapMaybe pick (lines raw) of
    (v :: _) => pure v
    [] => die ("missing version in " ++ path)

||| Compose one Chez support image from explicit tool/archive paths.
chezSupportWith : Target -> String -> String -> String -> String -> List String -> Command -> IO ()
chezSupportWith machine llvmBin runtimeDir stockSupport outDir providers command = do
  let inputs = stockSupport :: providers
      isMac = darwin machine.platform
      image = if isMac then "libidris2_support.dylib" else "libidris2_support.so"
      syms = [ "idris_rt_reactor_start", "idris_rt_shard_admit", "idris_rt_chez_jobs"
             , "idris_rt_chez_kt128_init", "idris_rt_chez_kt128_update"
             , "idris_rt_chez_kt128_finalize", "idris_rt_chez_kt128_oneshot" ]
      linkArgs =
        if isMac
          then ["-dynamiclib", "-Wl,-install_name,@rpath/" ++ image]
               ++ map (\s => "-Wl,-u,_" ++ s) syms
               ++ concatMap (\a => ["-Xlinker", "-force_load", "-Xlinker", a]) inputs
          else ["-shared", "-Wl,-soname," ++ image, "-Wl,-z,defs,-z,relro,-z,now", "-pthread"]
               ++ map (\s => "-Wl,-u," ++ s) syms
               ++ ["-Wl,--whole-archive"] ++ inputs ++ ["-Wl,--no-whole-archive"]
  command ["mkdir", "-p", outDir]
  (rawStage, 0) <- System.Escaped.run ["mktemp", "-d", outDir ++ "/.link.XXXXXXXX"]
    | _ => die ("cannot create staging directory in " ++ outDir)
  let stage = trim rawStage
      cleanup : IO ()
      cleanup = ignore (System.Escaped.run ["rm", "-rf", stage])
      cmd = [llvmBin ++ "/clang", "--target=" ++ machine.triple, "-fuse-ld=mold"]
            ++ linkArgs ++ [runtimeDir ++ "/libidris_rt.a", "-o", stage ++ "/" ++ image]
  code <- System.runProcessingOutput putStr (escapeCmd cmd)
  unless (code == 0) $ do
    cleanup
    die ("command failed (" ++ show code ++ ") " ++ escapeCmd cmd)
  (mvOut, mvCode) <- System.Escaped.run ["mv", stage ++ "/" ++ image, outDir ++ "/" ++ image]
  cleanup
  unless (mvCode == 0) $ die ("cannot publish " ++ outDir ++ "/" ++ image ++ ": " ++ mvOut)

||| Compose one Chez support image from the stock archive, optional provider
||| archives, and exactly one native runtime archive.
export
chezSupport : String -> String -> String -> List String -> Command -> IO ()
chezSupport root runtimeDir outDir providers command = do
  machine <- target (root ++ "/.toolchain")
  version <- preludeVersion (root ++ "/.toolchain/idris2/src/libs/prelude/prelude.ipkg")
  let stock = root ++ "/.toolchain/idris2/idris2-" ++ version ++ "/lib/libidris2_support.a"
      llvmBin = root ++ "/.toolchain/llvm/bin"
  chezSupportWith machine llvmBin runtimeDir stock outDir providers command

export
runChezSupport : List String -> IO Bool
runChezSupport (outDir :: providers) = do
  root <- case !(getEnv "IDRIS_LLVM_ROOT") of
    Just r => pure r
    Nothing => case !currentDir of
      Just cwd => pure cwd
      Nothing => die "cannot locate working directory"
  runtimeDir <- case !(getEnv "IDRIS_LLVM_RUNTIME_DIR") of
    Just rt => pure rt
    Nothing => case !(getEnv "IDRIS_LLVM_HOSTED") of
      Just h => pure (h ++ "/runtime")
      Nothing => die "run ./dev build"
  chezSupport root runtimeDir outDir providers runCmd
  pure True
runChezSupport [] = do
  ignore (fPutStrLn stderr "usage: ./dev chez-support OUTPUT-DIRECTORY [PROVIDER.a ...]")
  exitWith (ExitFailure 2)

covering
main : IO ()
main = do
  args <- getArgs
  case args of
    [_, "--chez-support", triple, page, outDir, llvmBin, runtimeDir, stockSupport] => do
      machine <- mkTarget triple page
      chezSupportWith machine llvmBin runtimeDir stockSupport outDir [] runCmd
    [_, "--explicit", triple, page, outside, root, outDir, llvmBin,
     rustc, cargo, cargoHome, cargoTargetDir, depsArchive,
     runtimeDir, cargoToml, stackSh, linkCheckC, rust2idris] => do
      machine <- mkTarget triple page
      runtimeWith (At machine root llvmBin outDir depsArchive runtimeDir
                      cargoToml stackSh linkCheckC rust2idris rustc cargo cargoHome
                      cargoTargetDir Nothing False (Just outside) runCmd)
    _ => die "usage: runtime-builder --explicit ... | --chez-support TRIPLE PAGE OUT LLVM_BIN RUNTIME_DIR STOCK_SUPPORT"
