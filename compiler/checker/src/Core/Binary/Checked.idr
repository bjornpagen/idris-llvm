-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2026 Bjorn Pagen
||| A TTC file whose bytes were checked, and what was read from them.
module Core.Binary.Checked

import Core.Binary.Prims
import Core.Core

import Data.Buffer
import Hash.KT128
import Hash.KT128.Raw

%default covering

||| The immutable payload survives a change of session. Its cursor starts
||| immediately after the version, size and integrity digest.
export
data VerifiedBytes : Int -> Type where
  Verified : Binary -> VerifiedBytes version

export
wholeImage : VerifiedBytes version -> Binary
wholeImage (Verified payload) = { loc := 0 } payload

||| Only the decoding session owns the names in this head and body.
export
data CheckedTTC : (head, body : Type) -> Type where
  MkCheckedTTC : head -> Either Binary body -> CheckedTTC head body

export
ttcHead : CheckedTTC h c -> h
ttcHead (MkCheckedTTC h _) = h

export
getDigest : {auto b : BinCursor} -> Core Digest
getDigest {b} = do
  Just (Just d) <- readFixed b 32 (\buf, loc => readDigest buf loc)
    | _ => corrupt "KT128 Digest"
  pure d

||| Check the complete image once, before any session decodes its names.
export
checkTTC : (version : Int) -> (file : String) -> Binary -> Core (VerifiedBytes version)
checkTTC version file raw
    = do b <- openBinary raw
         hdr <- getText
         when (hdr /= "TT2") $
           corrupt ("TTC header in " ++ file ++ " " ++ show hdr)
         ver <- fromBuf @{Wasteful} {ids = noFileTables}
         when (ver /= version) (throw $ TTCError $ Format file ver version)
         len <- fromBuf @{Wasteful} {ids = noFileTables}
         digest <- getDigest
         at <- getLoc
         unless (len > 0 && len == raw.used - at) (corrupt ("TTC size in " ++ file))
         Just sl <- coreLift (slice raw.buf at len) | Nothing => corrupt "TTC payload"
         actual <- coreLift (hashRawSlices [sl])
         unless (actual == digest) (corrupt ("TTC integrity in " ++ file))
         Verified <$> freezeBinary b

export
decodeTTC : VerifiedBytes version -> (BinCursor -> Core h) -> Core (CheckedTTC h c)
decodeTTC (Verified payload) readHead
    = do b <- openBinary payload
         h <- readHead b
         body <- freezeBinary b
         unless (body.used > body.loc) (corrupt "TTC body size")
         pure (MkCheckedTTC h (Left body))

||| The body, read from the checked bytes the first time, and the file that
||| holds it from then on.
export
ttcBody : CheckedTTC h c -> (BinCursor -> Core c) -> Core (c, CheckedTTC h c)
ttcBody file@(MkCheckedTTC _ (Right body)) _ = pure (body, file)
ttcBody (MkCheckedTTC h (Left bytes)) readBody
    = do body <- readWhole "TTC body" bytes readBody
         pure (body, MkCheckedTTC h (Right body))
