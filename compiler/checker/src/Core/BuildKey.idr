-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Canonical content-addressed build identity for checker snapshots and TTC
||| artifacts, computed directly over borrowed `SourceBuf` slices via native
||| RFC 9861 KangarooTwelve (`Hash.KT128`, customization `idris-llvm/ttc-input/v1`).
|||
||| No file modification times, raw directory paths, parser sentinels, or
||| whole-source copies ever enter a `BuildKey`.
module Core.BuildKey

import Core.Name.Namespace
import Core.Options
import Core.TT
import Data.Bits
import Data.Buffer
import Data.List
import Data.String
import public Hash.KT128
import Parser.Unlit
import Typecomb.Core.Cursor

%default total

||| Schema version of the canonical `BuildKey` byte encoding.
public export
buildKeySchemaVersion : Bits32
buildKeySchemaVersion = 1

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

export
buildKeyFromDigest : Digest -> BuildKey
buildKeyFromDigest = MkBuildKey

export
buildKeyToWordsLE : BuildKey -> (Bits64, Bits64, Bits64, Bits64)
buildKeyToWordsLE (MkBuildKey d) = toWordsLE d

export
buildKeyFromWordsLE : Bits64 -> Bits64 -> Bits64 -> Bits64 -> BuildKey
buildKeyFromWordsLE w0 w1 w2 w3 = MkBuildKey (fromWordsLE w0 w1 w2 w3)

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

||| Tagged identity of one direct dependency resolved for a module snapshot.
public export
data DepKey
  = DepLocal BuildKey
  | DepInstalled Digest
  | DepMissing

public export
Eq DepKey where
  DepLocal a     == DepLocal b     = a == b
  DepInstalled a == DepInstalled b = a == b
  DepMissing     == DepMissing     = True
  _              == _              = False

||| Named direct import edge entering a module's build identity.
public export
record DepKeyEntry where
  constructor MkDepKeyEntry
  depIdent    : ModuleIdent
  depReexport : Bool
  depNameAs   : Namespace
  depKey      : DepKey

||| Semantic compiler/session options that affect elaboration or diagnostics.
public export
record SemanticBuildOpts where
  constructor MkSemanticBuildOpts
  ttcFmtVersion        : Int
  totalReq             : TotalReq
  noprelude            : Bool
  warningsAsErrors     : Bool
  showShadowingWarning : Bool
  lazyActive           : Bool
  unboundImplicits     : Bool
  nfThreshold          : Nat
  prefixProjections    : Bool
  nativeSourceKey      : Maybe String

public export
semanticBuildOpts : Int -> Session -> ElabDirectives -> Maybe String -> SemanticBuildOpts
semanticBuildOpts fmtVer sess elab nativeKey =
  MkSemanticBuildOpts
    fmtVer
    sess.totalReq
    sess.noprelude
    sess.warningsAsErrors
    sess.showShadowingWarning
    elab.lazyActive
    elab.unboundImplicits
    elab.nfThreshold
    elab.prefixRecordProjections
    nativeKey

totalReqByte : TotalReq -> Bits8
totalReqByte PartialOK    = 0
totalReqByte CoveringOnly = 1
totalReqByte Total        = 2

boolByte : Bool -> Bits8
boolByte False = 0
boolByte True  = 1

feedString : Hasher s -> String -> IO ()
feedString h str = do
  let len = stringByteLength str
  updateU64LE h (cast len)
  when (len > 0) $ do
    Just b <- newBuffer len | Nothing => pure ()
    setString b 0 str
    Just sl <- slice b 0 len | Nothing => pure ()
    update h sl

feedDigest : Hasher s -> Digest -> IO ()
feedDigest h d =
  let (w0, w1, w2, w3) = toWordsLE d in do
    updateU64LE h w0
    updateU64LE h w1
    updateU64LE h w2
    updateU64LE h w3

feedSourceBuf : Hasher s -> SourceBuf -> IO Bits64
feedSourceBuf h sb = do
  let len = sourceLen sb
  updateU64LE h (cast len)
  when (len > 0) $ do
    Just sl <- slice (sourceBuffer sb) 0 len | Nothing => pure ()
    update h sl
  pure (cast len)

feedDep : Hasher s -> DepKeyEntry -> IO ()
feedDep h dep = do
  feedString h (show dep.depIdent)
  updateU8 h (boolByte dep.depReexport)
  feedString h (show dep.depNameAs)
  case dep.depKey of
    DepLocal (MkBuildKey d) => do
      updateU8 h 0x10
      feedDigest h d
    DepInstalled d => do
      updateU8 h 0x11
      feedDigest h d
    DepMissing =>
      updateU8 h 0x12

feedDeps : Hasher s -> List DepKeyEntry -> IO ()
feedDeps _ [] = pure ()
feedDeps h (d :: ds) = do
  feedDep h d
  feedDeps h ds

||| Compute the canonical 32-byte KT128 `BuildKey` for a module snapshot by
||| streaming every semantic input directly into `Hash.KT128.withTtcInput`.
||| Returns `(buildKey, logicalSourceBytesHashed)` with zero whole-source copy.
export
computeBuildKey : HasIO io =>
                  SemanticBuildOpts ->
                  ModuleIdent ->
                  LitClass ->
                  SourceBuf ->
                  List DepKeyEntry ->
                  io (BuildKey, Bits64)
computeBuildKey opts modIdent litClass sb deps = liftIO $ do
  (srcBytes, dig) <- withTtcInput $ \_, h => do
    -- 0x01: Format & key schema version
    updateU8 h 0x01
    updateU64LE h (cast opts.ttcFmtVersion)
    updateU32LE h buildKeySchemaVersion
    -- 0x02: Resolved module identity
    updateU8 h 0x02
    feedString h (show modIdent)
    -- 0x03: Literate source classification
    updateU8 h 0x03
    updateU8 h (litClassTag litClass)
    -- 0x04: Exact logical source bytes (borrowed directly from SourceBuf)
    updateU8 h 0x04
    bytes <- feedSourceBuf h sb
    -- 0x05: Effective checker & elaboration options
    updateU8 h 0x05
    updateU8 h (totalReqByte opts.totalReq)
    updateU8 h (boolByte opts.noprelude)
    updateU8 h (boolByte opts.warningsAsErrors)
    updateU8 h (boolByte opts.showShadowingWarning)
    updateU8 h (boolByte opts.lazyActive)
    updateU8 h (boolByte opts.unboundImplicits)
    updateU64LE h (cast opts.nfThreshold)
    updateU8 h (boolByte opts.prefixProjections)
    -- 0x06: External native/host binding source key
    updateU8 h 0x06
    case opts.nativeSourceKey of
      Nothing => updateU8 h 0
      Just nk => do
        updateU8 h 1
        feedString h nk
    -- 0x07: Ordered named direct effective dependencies
    updateU8 h 0x07
    updateU64LE h (cast (length deps))
    feedDeps h deps
    pure bytes
  pure (MkBuildKey dig, srcBytes)

||| Hash a borrowed byte range `[off, off + len)` of a loaded TTC buffer under
||| the `idris-llvm/ttc-input/v1` domain (used for installed TTC-only deps).
export
hashTtcBytes : HasIO io => Buffer -> (off : Int) -> (len : Int) -> io (Maybe Digest)
hashTtcBytes buf off len = liftIO $ do
  Just sl <- slice buf off len | Nothing => pure Nothing
  (_, dig) <- withTtcInput $ \_, h => do
    updateU8 h 0x20
    updateU64LE h (cast len)
    update h sl
  pure (Just dig)
