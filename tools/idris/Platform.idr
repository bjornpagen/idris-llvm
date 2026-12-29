-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Platform

import Data.String
import Data.List
import Data.List1
import Language.JSON
import System
import System.File

%default total

public export
data Platform = Apple String | LinuxX64 | LinuxArm4 | LinuxArm16

public export
record Target where
  constructor MkTarget
  platform : Platform
  triple, page : String

public export
baseline : Platform -> List String
baseline (Apple _) = ["-mcpu=apple-m1+nossbs"]
baseline LinuxX64 = ["-march=x86-64","-mcx16"]
baseline LinuxArm4 = ["-march=armv8-a"]
baseline LinuxArm16 = ["-mcpu=cortex-a76"]

public export
nativeFlags : Platform -> List String
nativeFlags p =
  ["-O3"] ++ baseline p ++ embedded p ++
  ["-fstack-clash-protection","-fno-strict-aliasing","-ffp-contract=off","-UNDEBUG"]
  where
    embedded : Platform -> List String
    embedded (Apple _) = ["-fembed-bitcode=all"]
    embedded _ = ["-fPIC","-flto=full","-ffat-lto-objects","-ffunction-sections","-fdata-sections"]

public export
select : String -> String -> Maybe Platform
select arch page = case (forget (split (== '-') arch),page) of
  (["arm64","apple",os],"16384") =>
    if isPrefixOf "macosx" os && length os > 6
       then Just (Apple (substr 6 (length os) os)) else Nothing
  (["x86_64",_,"linux","gnu"],"4096") => Just LinuxX64
  (["aarch64",_,"linux","gnu"],"4096") => Just LinuxArm4
  (["aarch64",_,"linux","gnu"],"16384") => Just LinuxArm16
  _ => Nothing

export
covering
mkTarget : String -> String -> IO Target
mkTarget arch page = do
  Just p <- pure (select arch page) | _ => die ("unsupported target " ++ arch ++ "/" ++ page)
  pure (MkTarget p arch page)

export
covering
target : String -> IO Target
target toolchain = do
  let path = toolchain ++ "/llvm/provenance.json"
  Right raw <- readFile path | Left err => die (path ++ ": " ++ show err)
  Just (JObject fields) <- pure (Language.JSON.parse raw) | _ => die ("invalid " ++ path)
  Just (JString arch) <- pure (lookup "triple" fields) | _ => die ("no triple in " ++ path)
  Just (JString page) <- pure (lookup "page_size" fields) | _ => die ("no page_size in " ++ path)
  mkTarget arch page
