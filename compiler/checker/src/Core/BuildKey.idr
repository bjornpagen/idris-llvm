-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Canonical content-addressed build identity for checker snapshots and TTC
||| artifacts, computed directly over borrowed `SourceBuf` slices via native
||| RFC 9861 KangarooTwelve (`Hash.KT128`, customization `idris-llvm/ttc-input/v1`).
|||
||| No file modification times, raw directory paths, parser sentinels, or
||| whole-source copies ever enter a `BuildKey`.
module Core.BuildKey

import Core.Context
import Core.Options
import Core.TT
import Data.Bits
import Data.Buffer
import Data.List
import Data.String
import public Hash.KT128
import Idris.Package.Types
import Parser.Unlit
import Typecomb.Core.Cursor

%default total

||| Opaque 32-octet build identity for a checked module snapshot.
export
data BuildKey : Type where
  MkBuildKey : Digest -> BuildKey

public export
Eq BuildKey where
  MkBuildKey a == MkBuildKey b = a == b

public export
Ord BuildKey where
  compare (MkBuildKey a) (MkBuildKey b) = compare a b

public export
Show BuildKey where
  show (MkBuildKey d) = toHex d

export
buildKeyDigest : BuildKey -> Digest
buildKeyDigest (MkBuildKey d) = d

||| Literate classification derived strictly from the source extension.
public export
data LitClass
  = LitPlain
  | LitBird
  | LitMarkdown
  | LitOrg
  | LitLatex
  | LitTypst
  | LitOther

public export
litClassTag : LitClass -> Bits8
litClassTag LitPlain    = 0
litClassTag LitBird     = 1
litClassTag LitMarkdown = 2
litClassTag LitOrg      = 3
litClassTag LitLatex    = 4
litClassTag LitTypst    = 5
litClassTag LitOther    = 6

||| Classify a source path's literate mode without leaking directory names.
public export
classifyLitSource : String -> LitClass
classifyLitSource path =
  case isLitFile path of
    Nothing => LitPlain
    Just _  =>
      if isSuffixOf ".lidr" path then LitBird
      else if isSuffixOf ".md" path || isSuffixOf ".markdown" path || isSuffixOf ".dj" path then LitMarkdown
      else if isSuffixOf ".org" path then LitOrg
      else if isSuffixOf ".tex" path || isSuffixOf ".ltx" path then LitLatex
      else if isSuffixOf ".typ" path then LitTypst
      else LitOther

totalReqByte : TotalReq -> Bits8
totalReqByte PartialOK    = 0
totalReqByte CoveringOnly = 1
totalReqByte Total        = 2

boolByte : Bool -> Bits8
boolByte False = 0
boolByte True  = 1

export
feedString : Hasher s -> String -> IO (Either String ())
feedString h str = do
  let len = stringByteLength str
  updateU64LE h (cast len)
  if len <= 0
    then pure (Right ())
    else do
      Just b <- newBuffer len | Nothing => pure (Left "BuildKey: buffer allocation failed")
      setString b 0 str
      Just sl <- slice b 0 len | Nothing => pure (Left "BuildKey: string slice failed")
      update h sl
      pure (Right ())

feedModuleIdent : Hasher s -> ModuleIdent -> IO (Either String ())
feedModuleIdent h m = do
  let parts = unsafeUnfoldModuleIdent m
  updateU64LE h (cast (length parts))
  go parts
  where
    go : List Ident -> IO (Either String ())
    go [] = pure (Right ())
    go (p :: ps) = do
      Right () <- feedString h p.text | Left err => pure (Left err)
      go ps

export
feedDigest : Hasher s -> Digest -> IO ()
feedDigest h d =
  let (w0, w1, w2, w3) = toWordsLE d in do
    updateU64LE h w0
    updateU64LE h w1
    updateU64LE h w2
    updateU64LE h w3

export
feedSourceBuf : Hasher s -> SourceBuf -> IO (Either String ())
feedSourceBuf h sb = do
  let len = sourceLen sb
  updateU64LE h (cast len)
  if len <= 0
    then pure (Right ())
    else do
      Just sl <- slice (sourceBuffer sb) 0 len | Nothing => pure (Left "BuildKey: source slice failed")
      update h sl
      pure (Right ())

||| Content-addressed KT128 digest of a logical source buffer paired with its path.
||| Fails explicitly on buffer/slice failure (never hashes empty fallback on OOM).
export
hashSourceBuf : String -> SourceBuf -> Core Digest
hashSourceBuf path sb = do
  (res, dig) <- coreLift $ withTtcInput $ \_, h => do
    updateU8 h 0x51
    Right () <- feedString h path | Left err => pure (Left err)
    feedSourceBuf h sb
  case res of
    Left err => throw (InternalError err)
    Right () => pure dig

export
feedOrigin : Hasher s -> Found -> IO (Either String ())
feedOrigin h InBuild = updateU8 h 0x10 $> Right ()
feedOrigin h (InPackage pkg) = do
  updateU8 h 0x11
  Right () <- feedString h pkg.name | Left err => pure (Left err)
  case pkg.version of
    Nothing => updateU8 h 0 $> Right ()
    Just v => do
      updateU8 h 1
      feedString h (show v)
feedOrigin h (InExtraDir dir) = do
  updateU8 h 0x12
  feedString h dir

feedDep : Hasher s -> (Import, Found, Digest) -> IO (Either String ())
feedDep h (dep, origin, key) = do
  Right () <- feedModuleIdent h dep.path | Left err => pure (Left err)
  updateU8 h (boolByte dep.reexport)
  Right () <- feedString h (show dep.nameAs) | Left err => pure (Left err)
  Right () <- feedOrigin h origin | Left err => pure (Left err)
  feedDigest h key
  pure (Right ())

feedDeps : Hasher s -> List (Import, Found, Digest) -> IO (Either String ())
feedDeps _ [] = pure (Right ())
feedDeps h (d :: ds) = do
  Right () <- feedDep h d | Left err => pure (Left err)
  feedDeps h ds

||| Compute the canonical 32-byte KT128 `BuildKey` for a module snapshot by
||| streaming every semantic input directly into `Hash.KT128.withTtcInput`. Of
||| the options, only the session's differ where a module's checking starts
||| (`Core.Options.sessionOptions`). Fails explicitly on buffer/slice failure.
export
computeBuildKey : (ttcFmtVersion : Int) ->
                  Session ->
                  (nativeSourceKey : Maybe String) ->
                  ModuleIdent ->
                  LitClass ->
                  SourceBuf ->
                  List (Import, Found, Digest) ->
                  Core BuildKey
computeBuildKey ttcFmtVersion opts nativeSourceKey modIdent litClass sb deps = do
  (res, dig) <- coreLift $ withTtcInput $ \_, h => do
    -- 0x01: The checker and its format
    updateU8 h 0x01
    updateU64LE h (cast ttcFmtVersion)
    -- 0x02: Structured module identity
    updateU8 h 0x02
    Right () <- feedModuleIdent h modIdent | Left err => pure (Left err)
    -- 0x03: Literate source classification
    updateU8 h 0x03
    updateU8 h (litClassTag litClass)
    -- 0x04: Exact logical source bytes (borrowed directly from SourceBuf)
    updateU8 h 0x04
    Right () <- feedSourceBuf h sb | Left err => pure (Left err)
    -- 0x05: Effective checker options
    updateU8 h 0x05
    updateU8 h (totalReqByte opts.totalReq)
    updateU8 h (boolByte opts.noprelude)
    updateU8 h (boolByte opts.ignoreMissingPkg)
    updateU8 h (boolByte opts.warningsAsErrors)
    updateU8 h (boolByte opts.showShadowingWarning)
    -- 0x06: Verified Rust package binding key
    updateU8 h 0x06
    Right () <- (case nativeSourceKey of
      Nothing => updateU8 h 0 $> Right ()
      Just nk => do
        updateU8 h 1
        feedString h nk) | Left err => pure (Left err)
    -- 0x07: Ordered named direct effective dependencies with distinct origins
    updateU8 h 0x07
    updateU64LE h (cast (length deps))
    feedDeps h deps
  case res of
    Left err => throw (InternalError err)
    Right () => pure (MkBuildKey dig)
