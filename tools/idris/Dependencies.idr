-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Dependencies

import Data.String
import Platform
import System
import System.File

%default total

snmalloc : Target -> List String
snmalloc t =
  ["-DIDRIS_RT_PAGE_SIZE=" ++ t.page, "-DSNMALLOC_PAGESIZE=" ++ t.page,
   "-DSNMALLOC_MIN_ALLOC_STEP_SIZE=8", "-DSNMALLOC_USE_SELF_VENDORED_STL",
   "-DSNMALLOC_CHECK_CLIENT_MITIGATIONS=pal_enforce_access",
   "-DSNMALLOC_USE_WAIT_ON_ADDRESS=1", "-DSNMALLOC_PLATFORM_HAS_GETENTROPY",
   "-DSNMALLOC_PTHREAD_ATFORK_WORKS"] ++
  case t.platform of
    Apple _ => []
    _ => ["-DSNMALLOC_HAS_LINUX_RANDOM_H", "-DSNMALLOC_HAS_LINUX_FUTEX_H"]

-- The binding and the library must compile the very same single kernel.
-- Its startup feature check is stricter than the host's baseline ISA.
simdutf : Platform -> List String
simdutf p =
  let impl = case p of LinuxX64 => "haswell"; _ => "arm64"
      enabled = \name => "-DSIMDUTF_IMPLEMENTATION_" ++ toUpper name ++
                         (if name == impl then "=1" else "=0") in
  ["-DIDRIS_RT_SIMDUTF_HEADER=\"simdutf/" ++ impl ++ "/implementation.h\"",
   "-DIDRIS_RT_SIMDUTF_CLASS=simdutf::" ++ impl ++ "::implementation",
   "-DSIMDUTF_NO_LIBCXX=1", "-DSIMDUTF_FEATURE_UTF16=0", "-DSIMDUTF_FEATURE_UTF32=0",
   "-DSIMDUTF_FEATURE_ASCII=0", "-DSIMDUTF_FEATURE_LATIN1=0", "-DSIMDUTF_FEATURE_BASE64=0",
   "-DSIMDUTF_FEATURE_DETECT_ENCODING=0"] ++
  map enabled ["icelake","haswell","westmere","arm64","ppc64","rvv","lsx","lasx","fallback"]

warnings : List String
warnings = ["-Wall","-Wextra","-Wpedantic","-Werror","-Wconversion","-Wsign-conversion",
            "-Wshadow","-Wcast-align","-Wnull-dereference","-Wformat=2"]

-- A write pipe lets the child inherit both log streams and see immediate EOF.
invoke : List String -> IO ()
invoke args = do
  let cmd = escapeCmd args
  putStrLn cmd
  Right child <- popen cmd WriteTruncate | Left err => die (show err)
  0 <- pclose child | code => die ("command failed (" ++ show code ++ "): " ++ cmd)
  pure ()

covering
main : IO ()
main = do
  [_,src,tc,ccache] <- getArgs | _ => die "usage: dependencies SOURCES TOOLCHAIN CCACHE"
  t <- target tc
  let llvm = tc ++ "/llvm/bin/"
      utf = tc ++ "/simdutf/src"
      remap = ["-ffile-prefix-map=" ++ tc ++ "/snmalloc/src=snmalloc",
               "-ffile-prefix-map=" ++ utf ++ "=simdutf",
               "-ffile-prefix-map=" ++ src ++ "=runtime-libs"]
      cxx = [ccache, llvm ++ "clang++", "--target=" ++ t.triple, "-std=c++26",
             "-fno-exceptions","-fno-rtti","-fno-threadsafe-statics","-c"] ++ remap ++ nativeFlags t.platform
      simd = cxx ++ ["-isystem", utf ++ "/include", "-isystem", utf ++ "/src"] ++ simdutf t.platform
  invoke (cxx ++ warnings ++ snmalloc t ++ ["-isystem",tc ++ "/snmalloc/src/src",
          src ++ "/Snmalloc.cc","-o","Snmalloc.cc.o"])
  invoke (simd ++ warnings ++ [src ++ "/Simd.cc","-o","Simd.cc.o"])
  invoke (simd ++ [utf ++ "/src/simdutf.cpp","-o","simdutf.cpp.o"])
  invoke [llvm ++ "llvm-ar","rcs","libidris_deps.a","Snmalloc.cc.o","Simd.cc.o","simdutf.cpp.o"]
