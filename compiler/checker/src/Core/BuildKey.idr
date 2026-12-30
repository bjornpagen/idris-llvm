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
import public Parser.Unlit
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

||| Classify a source path's literate mode without leaking directory names.
public export
classifyLitSource : String -> LitClass
classifyLitSource path = maybe LitPlain (.litClass) (isLitFile path)

export
feedList : Hasher s -> (a -> IO (Either String ())) -> List a -> IO (Either String ())
feedList h f xs = do
  updateU64LE h (cast (length xs))
  go xs
  where
    go : List a -> IO (Either String ())
    go [] = pure (Right ())
    go (y :: ys) = f y >>= \case { Left err => pure (Left err); Right () => go ys }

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
feedModuleIdent h m = feedList h (\p => feedString h p.text) (unsafeUnfoldModuleIdent m)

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

hashCore : (forall s . Hasher s -> IO (Either String ())) -> Core Digest
hashCore k = do
  (res, dig) <- coreLift (withTtcInput (\_, h => k h))
  either (throw . InternalError) (\() => pure dig) res

export
hashSourceBuf : String -> SourceBuf -> Core Digest
hashSourceBuf path sb = hashCore $ \h => do
  updateU8 h 0x51
  Right () <- feedString h path | Left err => pure (Left err)
  feedSourceBuf h sb

export
feedOrigin : Hasher s -> Found -> IO (Either String ())
feedOrigin h InBuild = updateU8 h 0x10 $> Right ()
feedOrigin h (InPackage pkg) = do
  updateU8 h 0x11
  Right () <- feedString h pkg.name | Left err => pure (Left err)
  maybe (updateU8 h 0 $> Right ()) (\v => updateU8 h 1 *> feedString h (show v)) pkg.version
feedOrigin h (InExtraDir dir) = updateU8 h 0x12 *> feedString h dir

feedDep : Hasher s -> (Import, Found, Digest) -> IO (Either String ())
feedDep h (dep, origin, key) = do
  Right () <- feedModuleIdent h dep.path | Left err => pure (Left err)
  updateU8 h (if dep.reexport then 1 else 0)
  Right () <- feedString h (show dep.nameAs) | Left err => pure (Left err)
  Right () <- feedOrigin h origin | Left err => pure (Left err)
  feedDigest h key
  pure (Right ())

||| Canonical semantic scope governing both TTC build keys and resident reuse.
public export
record TrustScope where
  constructor MkTrustScope
  scopeTtcVersion       : Int
  scopeTotalReq         : TotalReq
  scopeNoPrelude        : Bool
  scopeIgnoreMissingPkg : Bool
  scopeWarningsAsErr    : Bool
  scopeShowShadowing    : Bool
  scopeNativeSourceKey  : Maybe String

totalReqOrd : TotalReq -> Int
totalReqOrd PartialOK    = 0
totalReqOrd CoveringOnly = 1
totalReqOrd Total        = 2

scopeTuple : TrustScope -> (Int, Int, Bool, Bool, Bool, Bool, Maybe String)
scopeTuple a = (a.scopeTtcVersion, totalReqOrd a.scopeTotalReq, a.scopeNoPrelude,
                a.scopeIgnoreMissingPkg, a.scopeWarningsAsErr, a.scopeShowShadowing,
                a.scopeNativeSourceKey)

public export
Eq TrustScope where
  a == b = scopeTuple a == scopeTuple b

public export
Ord TrustScope where
  compare a b = compare (scopeTuple a) (scopeTuple b)

export
trustScopeOf : Int -> Session -> Maybe String -> TrustScope
trustScopeOf ver opts nativeKey =
  MkTrustScope ver opts.totalReq opts.noprelude opts.ignoreMissingPkg
               opts.warningsAsErrors opts.showShadowingWarning nativeKey

||| Feed sections `0x05` (semantic session options) and `0x06` (native source key)
||| from the single canonical `TrustScope`.
export
feedSemanticOptions : Hasher s -> TrustScope -> IO (Either String ())
feedSemanticOptions h scope = do
  -- 0x05: Effective checker options
  updateU8 h 0x05
  updateU8 h (cast (totalReqOrd scope.scopeTotalReq))
  updateU8 h (if scope.scopeNoPrelude then 1 else 0)
  updateU8 h (if scope.scopeIgnoreMissingPkg then 1 else 0)
  updateU8 h (if scope.scopeWarningsAsErr then 1 else 0)
  updateU8 h (if scope.scopeShowShadowing then 1 else 0)
  -- 0x06: Verified Rust package binding key
  updateU8 h 0x06
  case scope.scopeNativeSourceKey of
    Nothing => updateU8 h 0 $> Right ()
    Just nk => do
      updateU8 h 1
      feedString h nk

export
computeBuildKey : (ttcFmtVersion : Int) -> Session -> (nativeSourceKey : Maybe String) ->
                  ModuleIdent -> LitClass -> SourceBuf -> List (Import, Found, Digest) -> Core BuildKey
computeBuildKey ttcFmtVersion opts nativeSourceKey modIdent litClass sb deps = do
  let scope = trustScopeOf ttcFmtVersion opts nativeSourceKey
  MkBuildKey <$> hashCore (\h => do
    updateU8 h 0x01 *> updateU64LE h (cast scope.scopeTtcVersion)
    updateU8 h 0x02
    Right () <- feedModuleIdent h modIdent | Left err => pure (Left err)
    updateU8 h 0x03 *> updateU8 h (litClassTag litClass)
    updateU8 h 0x04
    Right () <- feedSourceBuf h sb | Left err => pure (Left err)
    Right () <- feedSemanticOptions h scope | Left err => pure (Left err)
    updateU8 h 0x07 *> feedList h (feedDep h) deps)
