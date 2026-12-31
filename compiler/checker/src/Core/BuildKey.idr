-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Canonical content-addressed build identity for checker snapshots and TTC
||| artifacts, computed over the borrowed bytes of its `SourceBuf` and what is
||| written before and after them, via native RFC 9861 KangarooTwelve
||| (`Hash.KT128`, customization `idris-llvm/ttc-input/v1`).
|||
||| No file modification times, raw directory paths, parser sentinels, or
||| whole-source copies ever enter a `BuildKey`.
module Core.BuildKey

import Core.Binary.Prims
import Core.Context
import Core.Options
import Core.TTC
import public Hash.KT128
import Idris.Package.Types
import Typecomb.Core.Cursor

%default total

||| Opaque 32-octet build identity for a checked module snapshot.
export
data BuildKey : Type where
  MkBuildKey : Digest -> BuildKey

export
buildKeyDigest : BuildKey -> Digest
buildKeyDigest (MkBuildKey d) = d

putOrigin : {auto b : BinCursor} -> {auto sp : Spelling} -> Found -> Core ()
putOrigin InBuild = tag 0
putOrigin (InPackage pkg) = tag 1 +> pkg.name +> map show pkg.version
putOrigin (InExtraDir dir) = tag 2 +> dir

||| The key of a module checked by this version from this source, under the
||| options that change what is accepted, with these imports as they are keyed.
||| Every part is written with its length, so no two lists of parts are one.
export
computeBuildKey : (ttcFmtVersion : Int) -> Session -> (nativeSourceKey : Maybe String) ->
                  ModuleIdent -> SourceBuf -> List (Import, Found, Digest) -> Core BuildKey
computeBuildKey version opts nativeSourceKey modIdent sb deps = do
  sp <- initSpelling
  before <- writtenBy 128 (\b => do putRawInt version; putModule modIdent; putRawInt (sourceLen sb))
  after <- writtenBy 1024 $ \b => do
    toBuf (opts.totalReq, opts.noprelude, opts.ignoreMissingPkg, opts.warningsAsErrors, opts.showShadowingWarning)
    toBuf nativeSourceKey
    writeCounted (\(dep, origin, key) => do
      putModule dep.path; toBuf dep.reexport; putText (show dep.nameAs); putOrigin origin; putDigest key) deps
  Just parts <- coreLift (sequence <$> traverse (\(buf, len) => slice buf 0 len)
                  [(before.buf, before.used), (sourceBuffer sb, sourceLen sb), (after.buf, after.used)])
    | Nothing => throw (InternalError "BuildKey: slice failed")
  MkBuildKey <$> coreLift (hashTtcSlices parts)
