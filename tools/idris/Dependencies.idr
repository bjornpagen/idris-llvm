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

buildDeps : Target -> List String -> String -> String -> String -> String -> String -> String -> String -> IO ()
buildDeps t prefixCmd clangxx ar srcDir snSrc utfSrc objDir outArchive = do
  let snObj = objDir ++ "/Snmalloc.cc.o"
      siObj = objDir ++ "/Simd.cc.o"
      utObj = objDir ++ "/simdutf.cpp.o"
      remap = ["-ffile-prefix-map=" ++ snSrc ++ "=snmalloc",
               "-ffile-prefix-map=" ++ utfSrc ++ "=simdutf",
               "-ffile-prefix-map=" ++ srcDir ++ "=runtime-libs"]
      cxx = prefixCmd ++ [clangxx, "--target=" ++ t.triple, "-std=c++26",
             "-fno-exceptions", "-fno-rtti", "-fno-threadsafe-statics", "-c"] ++ remap ++ nativeFlags t.platform
      simd = cxx ++ ["-isystem", utfSrc ++ "/include", "-isystem", utfSrc ++ "/src"] ++ simdutf t.platform
  invoke (cxx ++ warnings ++ snmalloc t ++ ["-isystem", snSrc ++ "/src",
          srcDir ++ "/Snmalloc.cc", "-o", snObj])
  invoke (simd ++ warnings ++ [srcDir ++ "/Simd.cc", "-o", siObj])
  invoke (simd ++ [utfSrc ++ "/src/simdutf.cpp", "-o", utObj])
  invoke [ar, "rcsD", outArchive, snObj, siObj, utObj]

covering
main : IO ()
main = do
  args <- getArgs
  case args of
    [_, src, tc, ccache] => do
      t <- target tc
      let llvm = tc ++ "/llvm/bin/"
      buildDeps t [ccache] (llvm ++ "clang++") (llvm ++ "llvm-ar") src
        (tc ++ "/snmalloc/src") (tc ++ "/simdutf/src") "." "libidris_deps.a"
    [_, "--explicit", triple, page, clangxx, ar, srcDir, snSrc, utfSrc, outArchive] => do
      t <- mkTarget triple page
      let work = outArchive ++ ".work"
      invoke ["rm", "-rf", work]
      invoke ["mkdir", "-p", work]
      buildDeps t [] clangxx ar srcDir snSrc utfSrc work outArchive
      invoke ["rm", "-rf", work]
    _ => die "usage: dependencies SOURCES TOOLCHAIN CCACHE | --explicit TRIPLE PAGE CLANGXX AR SRC SNMALLOC SIMDUTF OUT"
