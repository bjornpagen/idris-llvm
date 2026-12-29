-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Native

import Data.List
import Data.List1
import Data.String
import Platform
import Archive
import System
import System.File

%default covering

public export
Command : Type
Command = List String -> IO ()

record Layout where
  constructor At
  machine : Target
  root, bin, dest, timer : String
  command : Command

layout : String -> String -> String -> Command -> IO Layout
layout root dest timer command = do
  machine <- target (root ++ "/.toolchain")
  pure (At machine root (root ++ "/.toolchain/llvm/bin") dest timer command)

clang : Layout -> String -> List String
clang c name = [c.bin ++ "/" ++ name,"--target=" ++ c.machine.triple,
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
rustFlags (Apple _) = ["-Ctarget-feature=-ssbs","-Zbranch-protection=bti,pac-ret"]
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

probe : Layout -> String -> List String -> IO (String,List String)
probe c path flags = do
  (ir,0) <- System.Escaped.run ([c.timer,"60"] ++ clang c "clang" ++ flags ++
                               ["-O3","-S","-emit-llvm","-o","-",path])
    | _ => die ("clang CPU probe failed: " ++ show flags)
  Just name <- pure (attribute "target-cpu" ir) | _ => die "clang omitted the CPU"
  let features = maybe [] (forget . split (== ',')) (attribute "target-features" ir)
  pure (name,features)

-- Adding to an existing archive can leave retired or renamed members in it.
archive : Layout -> String -> List String -> Maybe String -> IO ()
archive c path objects extra = do
  let file = path ++ ".new"
  c.command ["rm","-f",file]
  c.command ([c.bin ++ "/llvm-ar","rcsD",file] ++ objects)
  for_ extra $ \deps => c.command [c.bin ++ "/llvm-ar","qLsD",file,deps]
  c.command ["mv",file,path]

device : Layout -> List String -> String -> IO String
device c flags source = do
  let cpp = not (isSuffixOf ".c" source)
  let objc = isSuffixOf ".mm" source
  let path = c.root ++ "/packages/device-hosts/"
  let obj = c.dest ++ "/" ++ last (split (== '/') source) ++ ".o"
  let std = if cpp then ["-std=c++26","-fno-exceptions","-fno-rtti",
                         "-D_LIBCPP_HARDENING_MODE=_LIBCPP_HARDENING_MODE_EXTENSIVE"] else []
  c.command (clang c (if cpp then "clang++" else "clang") ++ warnings ++ baseline c.machine.platform ++
             flags ++ std ++ (if objc then ["-fobjc-arc"] else []) ++
             ["-UNDEBUG","-ffp-contract=off","-I" ++ path,"-c",path ++ source,"-o",obj])
  pure obj

export
metal : String -> String -> String -> Command -> IO ()
metal root dest timer command = do
  c <- layout root dest timer command
  unless (darwin c.machine.platform) $ die "Metal requires macOS"
  command ["mkdir","-p",dest]
  let lib = root ++ "/.toolchain/llvm/lib/"
  let metalLib = dest ++ "/libidris_ml_metal.a"
  objects <- traverse (device c ["-O2"]) ["Ml/Runner.mm","Ml/MetalSession.mm","Ml/Plan.cc"]
  archive c metalLib objects Nothing
  main <- device c ["-O2"] "Ml/Main.c"
  command (clang c "clang" ++ ["-fuse-ld=lld","-nostdlib++",main,metalLib,dest ++ "/libidris_rt.a",
           root ++ "/.toolchain/sysroot/usr/lib/libgmp.a",lib ++ "libc++.a",
           lib ++ "libc++abi.a","-framework","Foundation","-framework","Metal","-lobjc","-o",
           dest ++ "/idris-ml-run"])

record CPU where
  constructor CPUInfo
  name, features, outside : String

cpu : Layout -> IO CPU
cpu c = do
  let p = c.machine.platform
  let mac = darwin p
  let source = c.dest ++ "/cpu-probe.c"
  write source "void cpu_probe(void) {}\n"
  (name,base) <- probe c source (baseline p)
  (_,isa) <- if baseline p == program p then pure (name,base) else probe c source (program p)
  let features = fastConcat (intersperse "," (filter (\f => not (elem f base)) isa ++ base))
  let symbols = if mac then words "bzero memset_pattern16 __sincos_stret __sincosf_stret __exp10 __exp10f" else []
  let tls = if mac then words "__thread_vars __thread_data __thread_bss" else [".tdata",".tbss"]
  for_ [("page-size",[c.machine.page]),("symbol-prefix",[if mac then "_" else ""]),
        ("baseline-cpu-flags",baseline p),("baseline-cpu-features",base),
        ("codegen-symbols",["memcpy","memset","memmove"] ++ symbols),("thread-local-sections",tls)] $
    \(file,values) => write (c.dest ++ "/" ++ file) (unlines values)
  Just amount <- getEnv "OUTSIDE_BYTES" | Nothing => pure (CPUInfo name features "1048576")
  Just (S k) <- pure (parsePositive {a=Nat} amount) | _ => die "expected positive OUTSIDE_BYTES"
  pure (CPUInfo name features (show (S k)))

objects : Layout -> CPU -> IO ()
objects c info = do
  let p = c.machine.platform
  let dir = c.dest ++ "/rust"
  let thin = c.dest ++ "/idris_rt.thin.o"
  c.command (["env"] ++ rustEnv p ++
    ["IDRIS_RT_PAGE_SIZE=" ++ c.machine.page,"IDRIS_RT_OUTSIDE_STACK_BYTES=" ++ info.outside,
     "IDRIS_RT_PROGRAM_CPU_FEATURES=" ++ info.features,
     "sh","tools/runtime-rust.sh",dir,c.bin ++ "/llvm-ar",
     "-Ctarget-cpu=" ++ info.name] ++ rustFlags p)
  c.command [c.bin ++ "/opt","-passes=verify","--thinlto-bc",dir ++ "/idris_rt.bc","-o",thin]
  for_ ["idris_rt","idris_rt_entry","idris_rt_checked","idris_rt_checked_entry",
        "idris_rt_shard","idris_rt_reactor_native"] $ \member => do
    let path = dir ++ "/" ++ member
    let ir = if member == "idris_rt" then thin else path ++ ".bc"
    let usage = if member == "idris_rt_reactor_native" && not (darwin p) then ["-fstack-usage"] else []
    c.command (clang c "clang" ++ filter (/= "-UNDEBUG") (nativeFlags p) ++ usage ++
               ["-Wno-override-module","-x","ir","-c",ir,"-o",path ++ ".o"])
  c.command ["sh","runtime/rust/reactor/stack.sh",c.bin,dir ++ "/idris_rt_reactor_native.o",
             c.dest ++ "/reactor-stack",if darwin p then "Darwin" else "Linux","8"]

cpuHeader : Platform -> String
cpuHeader LinuxX64 = "cpu_x86_64.h"
cpuHeader _ = "cpu_aarch64.h"

runtimeLib : Layout -> CPU -> Bool -> IO (String,List String)
runtimeLib c info checked = do
  let p = c.machine.platform
  let rt = c.root ++ "/runtime"
  let dir = c.dest ++ "/rust/"
  let name = if checked then "idris_rt_checked" else "idris_rt"
  let lib = c.dest ++ "/lib" ++ name ++ ".a"
  let cpuObj = c.dest ++ "/" ++ name ++ "/cpu.c.o"
  let headers = ["-I" ++ rt,"-I" ++ rt ++ "/Tables","-DIDRIS_RT_CPU_FEATURES_FILE=" ++ show (cpuHeader p),
                 "-DIDRIS_RT_CHECKED=" ++ (if checked then "1" else "0"),
                 "-DIDRIS_RT_PAGE_SIZE=" ++ c.machine.page,"-DIDRIS_RT_OUTSIDE_STACK_BYTES=" ++ info.outside,
                 "-DIDRIS_RT_PROGRAM_CPU_FEATURES=" ++ show info.features]
  c.command ["mkdir","-p",c.dest ++ "/" ++ name]
  c.command (clang c "clang" ++ nativeFlags p ++ warnings ++ headers ++
             ["-c",rt ++ "/rust/platform/cpu.c","-o",cpuObj])
  archive c lib [dir ++ name ++ ".o",dir ++ name ++ "_entry.o",dir ++ "idris_rt_shard.o",
                 dir ++ "idris_rt_reactor_native.o",cpuObj]
          (Just (c.root ++ "/.toolchain/runtime-libs/lib/libidris_deps.a"))
  write (lib ++ ".c-flags") (unlines headers)
  pure (lib,headers)

export
runtime : String -> String -> String -> Command -> IO ()
runtime root dest timer command = do
  c <- layout root dest timer command
  command ["mkdir","-p",dest ++ "/rust"]
  info <- cpu c
  objects c info
  (lib,headers) <- runtimeLib c info False
  ignore (runtimeLib c info True)
  let mac = darwin c.machine.platform
  let whole = if mac then ["-Wl,-force_load," ++ lib] else
              ["-Wl,--whole-archive",lib,"-Wl,--no-whole-archive","--unwindlib=none","-lpthread"]
  let check = dest ++ "/idris_rt_link_check"
  command (clang c "clang" ++ headers ++ ["-fuse-ld=lld","runtime/link_check.c"] ++ whole ++
           [root ++ "/.toolchain/sysroot/usr/lib/libgmp.a","-o",check])
  command [check]
  True <- Archive.check ["wrapper",lib] | False => die "invalid runtime archive"
  c.command ["sh","-c",
    "d=\"$1\"; h=$(command -v sha256sum >/dev/null 2>&1 && echo sha256sum || echo 'shasum -a 256'); " ++
    "(cd \"$d\" && $h libidris_rt.a libidris_rt_checked.a idris_rt.thin.o reactor-stack rust-target > runtime-manifest.sha256.tmp && mv -f runtime-manifest.sha256.tmp runtime-manifest.sha256)",
    "_",dest]
  pure ()
