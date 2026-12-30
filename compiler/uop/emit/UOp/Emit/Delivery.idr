-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.Delivery

import Concurrent.Parallel
import Concurrent.Process
import Control.WellFounded
import Data.Buffer
import Data.List
import Data.List1
import Data.Nat
import Data.String
import Front
import Hash.KT128
import System
import System.Directory
import System.File
import System.Path
import UOp.Arena
import UOp.Emit.Error
import UOp.ExtSym
import UOp.Op
import Front.Request
import UOp.Pass.STTables
import UOp.TargetProofs
import UOp.Wire

%default total

streamCap : Nat
streamCap = 65536

export
parentDirOf : String -> String
parentDirOf path = case break (== '/') (dropWhile (== '/') (reverse (unpack path))) of
  (_, '/' :: revDir) => let d = pack (reverse revDir) in if d == "" then "/" else d
  _ => "."

safeParentDir : String -> String
safeParentDir path =
  let d = parentDirOf path
  in if isPrefixOf "-" d then "./" ++ d else d

export
kt128Digest : (({0 s : Type} -> Hasher s -> IO a)) -> IO (a, String)
kt128Digest feed = do
  (res, d) <- withTtcInput $ \_, h => feed h
  pure (res, toHex d)

-- A file may shrink, grow or return a short read between the size probe
-- and EOF. Only the initial size reaching zero exactly at EOF commits.
streamChunks : FileUse -> String -> (Buffer -> Int -> IO (Either CompileError ())) -> Build Int
streamChunks use path consume = do
  Just buf <- newBuffer (cast streamCap) | Nothing => throwE (NoSpace (cast streamCap))
  res <- liftIO $ withFile path Read (pure . FileFailed use) $ \h => do
    Right sz <- fileSize h | Left err => pure (Left (FileFailed use err))
    if sz < 0 then pure (Left (FileFailed use FileReadError))
      else map (map (const sz)) (loop h buf (cast sz) (sizeAccessible (cast sz)))
  either throwE pure res
  where
    loop : File -> Buffer -> (left : Nat) -> (0 acc : SizeAccessible left) -> IO (Either CompileError ())
    loop h buf left (Access rec) = do
      Right got <- readBufferData h buf 0 (cast streamCap) | Left err => pure (Left (FileFailed use err))
      let bad = Left (FileFailed use FileReadError)
      if got == 0 then pure (if left == 0 then Right () else bad)
        else if got < 0 || got > cast streamCap || got > cast left then pure bad
        else do
          let rest = minus left (cast got)
          EYes smaller <- pure (decLTE (S rest) left) | ENo _ => pure bad
          Right () <- consume buf got | Left err => pure (Left err)
          loop h buf rest (rec rest smaller)

export
streamHashFile : FileUse -> String -> Build (Int, String)
streamHashFile use path = do
  (result, digest) <- liftIO $ kt128Digest $ \hasher =>
    runEitherT $ streamChunks use path $ \buf, got => do
      Just sl <- slice buf 0 got | Nothing => pure (Left (FileFailed use FileReadError))
      update hasher sl
      pure (Right ())
  pure (!(either throwE pure result), digest)

hashBufferSlice : Buffer -> (off, len : Int) -> IO (Either FileError (Int, String))
hashBufferSlice buf off len =
  if len < 0 then pure (Left FileWriteError)
   else if len == 0 then do
    (_, digest) <- kt128Digest (\_ => pure ())
    pure (Right (0, digest))
   else do
    Just sl <- slice buf off len | Nothing => pure (Left FileWriteError)
    (_, digest) <- kt128Digest (\h => update h sl)
    pure (Right (len, digest))

verifyFileDigest : FileUse -> (Int, String) -> String -> Build (Either CompileError ())
verifyFileDigest use expected path = do
  res <- tryError (streamHashFile use path)
  pure $ case res of
    Left err => Left err
    Right actual => if actual == expected then Right () else Left (ArtifactWriteFailed path)

export
fillBuf : Buffer -> Int -> List Bits8 -> IO ()
fillBuf _ _ [] = pure ()
fillBuf buf idx (b :: bs) = setBits8 buf idx b >> fillBuf buf (idx + 1) bs

-- Structural Nat bound ensures totality even on adversarial zero-progress FDs.
readExact : File -> Buffer -> (off, rem : Nat) -> IO (Either FileError Bool)
readExact h buf off rem = go rem off rem
  where
    go : (fuel, pos, left : Nat) -> IO (Either FileError Bool)
    go _ _ Z = pure (Right True)
    go Z _ (S _) = pure (Right False)
    go (S f) pos left = do
      Right got <- readBufferData h buf (cast pos) (cast left) | Left err => pure (Left err)
      if got <= 0 || cast got > left then pure (Right False) else go f (pos + cast got) (minus left (cast got))

bytesMatchAt : Buffer -> Int -> List Bits8 -> IO Bool
bytesMatchAt _ _ [] = pure True
bytesMatchAt buf idx (b :: bs) = do
  got <- getBits8 buf idx
  if got == b then bytesMatchAt buf (idx + 1) bs else pure False

machOExecutable : Buffer -> Int -> IO Bool
machOExecutable buf n =
  if n < 32 then pure False else do
    magic <- bytesMatchAt buf 0 [0xCF, 0xFA, 0xED, 0xFE]
    cpu <- bytesMatchAt buf 4 [0x0C, 0x00, 0x00, 0x01]
    ftype <- bytesMatchAt buf 12 [0x02, 0x00, 0x00, 0x00]
    pure (magic && cpu && ftype)

elfExecutable : List Bits8 -> Buffer -> Int -> IO Bool
elfExecutable machBytes buf n =
  if n < 64 then pure False else do
    magic <- bytesMatchAt buf 0 [0x7F, 0x45, 0x4C, 0x46, 0x02, 0x01, 0x01]
    execTy <- bytesMatchAt buf 16 [0x02, 0x00]
    pieTy <- bytesMatchAt buf 16 [0x03, 0x00]
    mach <- bytesMatchAt buf 18 machBytes
    pure (magic && (execTy || pieTy) && mach)

headerOkFor : ConcreteTarget -> Buffer -> Int -> IO Bool
headerOkFor TgtWasm64 buf n =
  if n < 8 then pure False else bytesMatchAt buf 0 [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]
headerOkFor (TgtMac _) buf n = machOExecutable buf n
headerOkFor (TgtIos _) buf n = machOExecutable buf n
headerOkFor (TgtArm64Linux _) buf n = elfExecutable [0xB7, 0x00] buf n
headerOkFor (TgtX86 _) buf n = elfExecutable [0x3E, 0x00] buf n
headerOkFor (TgtGpu _) _ _ = pure False

export
verifyArtifactHeader : ConcreteTarget -> String -> Build ()
verifyArtifactHeader tid path = do
  ok <- onFile ReadCopy $ withFile path Read pure $ \h => do
    Right sz <- fileSize h | Left err => pure (Left err)
    if sz <= 0 then pure (Right False) else do
      let want : Int = min 64 sz
      Just buf <- newBuffer want | Nothing => pure (Left FileReadError)
      case !(readExact h buf 0 (cast want)) of
        Left err => pure (Left err)
        Right False => pure (Right False)
        Right True => Right <$> headerOkFor tid buf want
  unless ok (throwE (ArtifactWriteFailed path))

writeExact : File -> Buffer -> (off, rem : Nat) -> IO (Either FileError ())
writeExact h buf off rem = go rem off rem
  where
    go : (fuel, pos, left : Nat) -> IO (Either FileError ())
    go _ _ Z = pure (Right ())
    go Z _ (S _) = pure (Left FileWriteError)
    go (S f) pos left = case !(writeBufferData h buf (cast pos) (cast left)) of
      Right () => pure (Right ())
      Left (err, wrote) =>
        if wrote <= 0 || cast wrote >= left then pure (Left err) else go f (pos + cast wrote) (minus left (cast wrote))

probeEof : File -> Buffer -> IO (Either FileError Bool)
probeEof h buf = map (map (== 0)) (readBufferData h buf 0 1)

-- File size is not evidence of a complete read. Loop on short reads and probe
-- one trailing byte so zero-filled suffixes or post-stat growth fail closed.
export
readArtifact : String -> Maybe Int -> Build Buffer
readArtifact path wanted = do
  result <- onFile (OpenRequest path) $ withFile path Read pure $ \h => do
    Right n <- fileSize h | Left err => pure (Left err)
    if n < 0 || maybe False (/= n) wanted then pure (Right Nothing) else do
      Just buf <- newBuffer n | Nothing => pure (Left FileReadError)
      case !(readExact h buf 0 (cast n)) of
        Left err => pure (Left err)
        Right False => pure (Right Nothing)
        Right True => do
          Just probe <- newBuffer 1 | Nothing => pure (Left FileReadError)
          Right eof <- probeEof h probe | Left err => pure (Left err)
          pure (Right (if eof then Just buf else Nothing))
  maybe (throwE (StaleRequest path)) pure result

streamWriteRequest : {0 s : Type} -> Hasher s -> File -> Buffer -> (hw : HwTarget) -> (src : SourceGraph hw imports) -> IO (Either FileError Int)
streamWriteRequest hasher h buf hw src = do
  Right (used, totalBytes) <- foldRequestChunksM pushChunk (the (Either FileError (Int, Int)) (Right (0, 0))) hw src
    | Left err => pure (Left err)
  if used == 0 then pure (Right totalBytes)
    else do
      Right () <- flushChunk hasher h buf used | Left err => pure (Left err)
      pure (Right totalBytes)
  where
    flushChunk : Hasher s -> File -> Buffer -> Int -> IO (Either FileError ())
    flushChunk hasher h buf len = do
      Just sl <- slice buf 0 len | Nothing => pure (Left FileWriteError)
      update hasher sl
      writeExact h buf 0 (cast len)
    pushBytes : Int -> Int -> List Bits8 -> IO (Either FileError (Int, Int))
    pushBytes used tot [] = pure (Right (used, tot))
    pushBytes used tot (b :: bs) =
      if used == cast streamCap then do
        Right () <- flushChunk hasher h buf used | Left err => pure (Left err)
        setBits8 buf 0 b >> pushBytes 1 (tot + 1) bs
      else setBits8 buf used b >> pushBytes (used + 1) (tot + 1) bs
    pushChunk : Either FileError (Int, Int) -> List Bits8 -> IO (Either FileError (Int, Int))
    pushChunk (Left err) _ = pure (Left err)
    pushChunk (Right (used, tot)) bs = pushBytes used tot bs

streamVerifyRequest : File -> Buffer -> (hw : HwTarget) -> (src : SourceGraph hw imports) -> IO (Either FileError Bool)
streamVerifyRequest h buf hw src = do
  Right sz <- fileSize h | Left err => pure (Left err)
  if sz /= cast (requestByteLength hw src) then pure (Right False) else do
    Right state <- foldRequestChunksM checkChunk (the (Either FileError (Maybe (Int, Int))) (Right (Just (0, 0)))) hw src
      | Left err => pure (Left err)
    case state of
      Just (pos, avail) => if pos /= avail then pure (Right False) else probeEof h buf
      Nothing => pure (Right False)
  where
    checkBytes : Int -> Int -> List Bits8 -> IO (Either FileError (Maybe (Int, Int)))
    checkBytes pos avail [] = pure (Right (Just (pos, avail)))
    checkBytes pos avail (b :: bs) =
      if pos < avail then do
        actual <- getBits8 buf pos
        if actual == b then checkBytes (pos + 1) avail bs else pure (Right Nothing)
      else do
        Right got <- readBufferData h buf 0 (cast streamCap) | Left err => pure (Left err)
        if got <= 0 || got > cast streamCap then pure (Right Nothing) else do
          actual <- getBits8 buf 0
          if actual == b then checkBytes 1 got bs else pure (Right Nothing)
    checkChunk : Either FileError (Maybe (Int, Int)) -> List Bits8 -> IO (Either FileError (Maybe (Int, Int)))
    checkChunk (Right (Just (pos, avail))) bs = checkBytes pos avail bs
    checkChunk st _ = pure st

export
streamFileToStdout : FileUse -> String -> Build ()
streamFileToStdout use path = do
  _ <- streamChunks use path $ \buf, got => mapFst (FileFailed WriteStdout) <$> writeExact stdout buf 0 (cast got)
  liftIO (fflush stdout)

notDir : String -> (CompileError -> Build ()) -> Build ()
notDir path fail = do
  Left _ <- liftIO (openDir path) | Right d => liftIO (closeDir d) >> fail (OutputIsDirectory path)
  pure ()

runCmd : String -> List String -> Build ()
runCmd label args = do
  Right _ <- liftIO (runCommand label "" args) | Left err => throwE (ToolFailed err)
  pure ()

export
preflightPath : String -> String -> Build ()
preflightPath label path = do
  runCmd label ["/bin/test", "!", "-L", path]
  notDir path throwE

toFileErr : CompileError -> FileError
toFileErr (FileFailed _ err) = err
toFileErr _ = FileWriteError

lastSegment : String -> String
lastSegment path = case break (== '/') (dropWhile (== '/') (reverse (unpack path))) of
  (revBase, _) => pack (reverse revBase)

||| Closed specification for an output committed atomically by `publishBatch`,
||| `publishProtected`, `publishBuffers`, or `publishAfter`.
public export
data PublishSpec : Type where
  MoveFile  : (label, src, dest : String) -> (expected : (Int, String)) -> PublishSpec
  MoveDir   : (label, src, dest : String) -> PublishSpec
  StageFile : (label, tempPrefix : String) -> FileUse -> (dest : String) ->
              (write : String -> Build (Int, String)) -> PublishSpec

writeBufferExact : FileUse -> String -> Buffer -> Int -> Build ()
writeBufferExact use path buf len = do
  when (len < 0) (throwE (FileFailed use FileWriteError))
  onFile use $ withFile path WriteTruncate pure $ \h => writeExact h buf 0 (cast len)

writeHashedBuf : FileUse -> String -> Buffer -> Int -> Build (Int, String)
writeHashedBuf use tmp buf len = do
  expected <- onFile use (hashBufferSlice buf 0 len)
  writeBufferExact use tmp buf len
  pure expected

||| Stage an in-memory buffer slice `[0, len)` with KT128 digest verification.
stageBuffer : (label, tempPrefix : String) -> FileUse -> (dest : String) -> Buffer -> (len : Int) -> PublishSpec
stageBuffer label tempPrefix use dest buf len =
  StageFile label tempPrefix use dest (\tmp => writeHashedBuf use tmp buf len)

||| Stage UTF-8 text with KT128 digest verification.
export
stageText : (label, tempPrefix : String) -> FileUse -> (dest, content : String) -> PublishSpec
stageText label tempPrefix use dest content =
  StageFile label tempPrefix use dest $ \tmp => do
    let n = stringByteLength content
    when (n < 0) (throwE (FileFailed use FileWriteError))
    if n == 0
      then do
        (_, digest) <- liftIO (kt128Digest (\_ => pure ()))
        onFile use (writeFile tmp "")
        pure (0, digest)
      else do
        Just buf <- newBuffer n | Nothing => throwE (NoSpace n)
        liftIO (setString buf 0 content)
        writeHashedBuf use tmp buf n

data Entry
  = EntryFile String String String (Int, String) Bool (Maybe (String, (Int, String)))
  | EntryNewDir String String String

data RollbackAction
  = RestorePriorFile String String (Int, String)
  | RemoveNewFile String
  | MoveBackNewDir String String

cleanupEntry : Entry -> IO ()
cleanupEntry (EntryFile _ stagedPath _ _ owned bak) = do
  when owned (ignore (removeFile stagedPath))
  maybe (pure ()) (\(bakPath, _) => ignore (removeFile bakPath)) bak
cleanupEntry (EntryNewDir {}) = pure ()

discardCommittedBackups : List RollbackAction -> IO ()
discardCommittedBackups [] = pure ()
discardCommittedBackups (RestorePriorFile _ bakPath _ :: rest) =
  ignore (removeFile bakPath) >> discardCommittedBackups rest
discardCommittedBackups (_ :: rest) = discardCommittedBackups rest

preflightNewDir : String -> String -> String -> Build ()
preflightNewDir label src dest = do
  runCmd ("built " ++ label) ["/bin/test", "-d", src]
  runCmd ("existing " ++ label ++ " symlink") ["/bin/test", "!", "-L", dest]
  runCmd ("existing " ++ label) ["/bin/test", "!", "-e", dest]

allocTemp : String -> String -> String -> Build String
allocTemp purpose namePrefix dest = do
  Right raw <- liftIO (runCommand purpose "" ["mktemp", "--", safeParentDir dest ++ "/" ++ namePrefix ++ ".XXXXXX"])
    | Left err => throwE (ToolFailed err)
  let tmp = case reverse (unpack raw) of
              '\n' :: rest => pack (reverse rest)
              _ => raw
  when (tmp == "") (throwE (ArtifactWriteFailed dest))
  pure tmp

stageOne : PublishSpec -> Build Entry
stageOne (MoveFile label src dest expected) = do
  preflightPath (label ++ " must not be a symlink") dest
  pure (EntryFile label src dest expected False Nothing)
stageOne (MoveDir label src dest) = do
  preflightNewDir label src dest
  pure (EntryNewDir label src dest)
stageOne (StageFile label tempPrefix _ dest write) = do
  preflightPath (label ++ " must not be a symlink") dest
  tmp <- allocTemp ("allocate temp " ++ label) tempPrefix dest
  let abort : CompileError -> Build Entry
      abort err = liftIO (ignore (removeFile tmp)) >> throwE err
  Right expected <- liftIO (runEitherT (write tmp)) | Left err => abort err
  Right () <- verifyFileDigest ReadCopy expected tmp | Left err => abort err
  pure (EntryFile label tmp dest expected True Nothing)

stageAll : List PublishSpec -> Build (List Entry)
stageAll = go []
  where
    go : List Entry -> List PublishSpec -> Build (List Entry)
    go acc [] = pure (reverse acc)
    go acc (spec :: rest) =
      case !(liftIO (runEitherT (stageOne spec))) of
        Left err => liftIO (traverse_ cleanupEntry acc) >> throwE err
        Right entry => go (entry :: acc) rest

backupOne : Entry -> Build Entry
backupOne e@(EntryNewDir {}) = pure e
backupOne e@(EntryFile label stagedPath dest expected owned _) = do
  ex <- liftIO (exists dest)
  if not ex
    then pure e
    else do
      priorDigest <- streamHashFile ReadCopy dest
      bak <- allocTemp ("allocate backup " ++ label) ".idris-bak" dest
      let abort : CompileError -> Build Entry
          abort err = liftIO (ignore (removeFile bak)) >> throwE err
      Right _ <- liftIO (runCommand ("backup prior " ++ label) "" ["/bin/cp", "-p", "--", dest, bak])
        | Left err => abort (ToolFailed err)
      Right () <- verifyFileDigest ReadCopy priorDigest bak
        | Left err => abort err
      pure (EntryFile label stagedPath dest expected owned (Just (bak, priorDigest)))

prepareAll : List Entry -> Build (List Entry)
prepareAll = go []
  where
    go : List Entry -> List Entry -> Build (List Entry)
    go acc [] = pure (reverse acc)
    go acc (entry :: rest) =
      case !(liftIO (runEitherT (backupOne entry))) of
        Left err => do
          liftIO (traverse_ cleanupEntry acc)
          liftIO (traverse_ cleanupEntry (entry :: rest))
          throwE err
        Right prep => go (prep :: acc) rest

runRollbackOne : RollbackAction -> IO (Maybe RestoreError)
runRollbackOne (RestorePriorFile dest bakPath priorDigest) = do
  Right _ <- runCommand "restore prior artifact" "" ["/bin/mv", "-f", "--", bakPath, dest]
    | Left err => ignore (removeFile bakPath) >> pure (Just (RestoreMoveFailed dest err))
  Right actual <- runEitherT (streamHashFile ReadCopy dest)
    | Left err => pure (Just (RestoreReadFailed dest (toFileErr err)))
  pure (if actual == priorDigest then Nothing else Just (RestoreDigestMismatch dest))
runRollbackOne (RemoveNewFile dest) = do
  ex <- exists dest
  if not ex
    then pure Nothing
    else do
      Right () <- removeFile dest | Left fe => pure (Just (RestoreRemoveFailed dest fe))
      pure Nothing
runRollbackOne (MoveBackNewDir dest stagedPath) = do
  Right _ <- runCommand "withdraw partial directory" "" ["/bin/mv", "-f", "--", dest, stagedPath]
    | Left err => pure (Just (RestoreMoveFailed dest err))
  pure Nothing

rollbackAll : CompileError -> List RollbackAction -> Build ()
rollbackAll cause actions = do
  errs <- liftIO (go [] actions)
  case errs of
    [] => throwE cause
    (e :: es) => throwE (PublishRollbackFailed cause (e ::: es))
  where
    go : List RestoreError -> List RollbackAction -> IO (List RestoreError)
    go acc [] = pure (reverse acc)
    go acc (act :: rest) = case !(runRollbackOne act) of
      Nothing => go acc rest
      Just e  => go (e :: acc) rest

verifyMovedFile : String -> (Int, String) -> Build ()
verifyMovedFile dest expected = do
  notDir dest throwE
  either throwE pure !(verifyFileDigest ReadCopy expected dest)

publishFile : String -> String -> String -> Maybe (String, (Int, String)) -> Build ()
publishFile label src dest (Just _) = runCmd ("publish " ++ label) ["/bin/mv", "-f", "--", src, dest]
publishFile label src dest Nothing = do
  runCmd ("publish " ++ label) ["/bin/mv", "-n", "--", src, dest]
  runCmd ("output appeared during publication " ++ dest) ["/bin/test", "!", "-e", src]

commitPrepared : List Entry -> Build ()
commitPrepared = go []
  where
    abort : List Entry -> List RollbackAction -> CompileError -> Build ()
    abort rem undo err = liftIO (traverse_ cleanupEntry rem) >> rollbackAll err undo

    go : List RollbackAction -> List Entry -> Build ()
    go committed [] = liftIO (discardCommittedBackups committed)
    go committed (prep@(EntryFile label stagedPath dest expected _ bak) :: rest) = do
      let undoThis = maybe (RemoveNewFile dest) (\(b, d) => RestorePriorFile dest b d) bak
      Right () <- liftIO (runEitherT (preflightPath (label ++ " must not be a symlink") dest))
        | Left err => abort (prep :: rest) committed err
      Right () <- liftIO (runEitherT (publishFile label stagedPath dest bak))
        | Left err => abort (prep :: rest) committed err
      Right () <- liftIO (runEitherT (verifyMovedFile dest expected))
        | Left err => abort rest (undoThis :: committed) err
      go (undoThis :: committed) rest
    go committed (prep@(EntryNewDir label stagedPath dest) :: rest) = do
      Right () <- liftIO (runEitherT (preflightNewDir label stagedPath dest))
        | Left err => abort (prep :: rest) committed err
      Right () <- liftIO (runEitherT (runCmd ("publish " ++ label) ["/bin/mv", "-f", "--", stagedPath, dest]))
        | Left err => abort (prep :: rest) committed err
      let nested = dest ++ "/" ++ lastSegment stagedPath
      nestedRes <- liftIO (runCommand ("check nested " ++ label) "" ["/bin/test", "-d", nested])
      case nestedRes of
        Right _ => abort rest (MoveBackNewDir nested stagedPath :: committed) (ArtifactWriteFailed dest)
        Left _ => do
          Right () <- liftIO (runEitherT (runCmd ("verify published " ++ label ++ " not symlink") ["/bin/test", "!", "-L", dest]))
            | Left err => abort rest (MoveBackNewDir dest stagedPath :: committed) err
          Right () <- liftIO (runEitherT (runCmd ("verify published " ++ label) ["/bin/test", "-d", dest]))
            | Left err => abort rest (MoveBackNewDir dest stagedPath :: committed) err
          go (MoveBackNewDir dest stagedPath :: committed) rest

commitStaged : List Entry -> Build ()
commitStaged entries = prepareAll entries >>= commitPrepared

specDest : PublishSpec -> String
specDest (MoveFile _ _ dest _)     = dest
specDest (MoveDir _ _ dest)        = dest
specDest (StageFile _ _ _ dest _)  = dest

normalizeIn : String -> String -> Either CompileError LexicalPath
normalizeIn cwd p =
  maybe (Left (ArtifactWriteFailed "invalid path containing NUL byte")) Right
        (lexicalPath (cwd </> p))

checkExisting : List String -> List String -> Build ()
checkExisting _ [] = pure ()
checkExisting prot (d :: ds) = do
  when !(exists d) $ for_ (prot ++ ds) $ \p =>
    runCmd "overlapping output paths" ["/bin/test", "!", d, "-ef", p]
  checkExisting prot ds

checkDistinctDests : List LexicalPath -> List LexicalPath -> Either CompileError ()
checkDistinctDests _ [] = Right ()
checkDistinctDests prot (d :: ds) =
  if elem d prot then Left (ArtifactWriteFailed ("output destination aliases protected input: " ++ show d))
  else if elem d ds then Left (ArtifactWriteFailed ("duplicate output destination: " ++ show d))
  else checkDistinctDests prot ds

||| Validate that planned destinations are non-empty, NUL-free, distinct from
||| one another, and disjoint from `protectedInputs` (lexically and by inode
||| for existing paths). Rejects a missing working directory with `NoPlace StartDirectory`.
export
validateDestinations : List String -> List String -> Build ()
validateDestinations _ [] = pure ()
validateDestinations protectedInputs rawDests = do
  when (any (== "") rawDests) $
    throwE (ArtifactWriteFailed "invalid empty output path")
  Just cwd <- liftIO currentDir | Nothing => throwE (NoPlace StartDirectory)
  protNorm <- liftEither (traverse (normalizeIn cwd) protectedInputs)
  destNorm <- liftEither (traverse (normalizeIn cwd) rawDests)
  liftEither (checkDistinctDests protNorm destNorm)
  checkExisting protectedInputs rawDests

||| Stage and verify all requested outputs before committing any destination.
||| Multi-output commits back up existing files on the same filesystem and
||| report explicit `PublishRollbackFailed` if restoration fails.
export
publishBatch : List PublishSpec -> Build ()
publishBatch specs = stageAll specs >>= commitStaged

||| Shared buffer-staging and atomic commit contract for callers publishing
||| in-memory `(dest, buf, len)` outputs alongside protected inputs.
export
publishBuffers : List String -> List (String, Buffer, Int) -> Build ()
publishBuffers _ [] = pure ()
publishBuffers protectedInputs items = do
  let specs = map (\(dest, buf, len) => stageBuffer "output path" ".idris-stage" (WriteOutput dest) dest buf len) items
  validateDestinations protectedInputs (map specDest specs)
  publishBatch specs

||| Stage and verify auxiliary outputs before executing `emitStdout`; commit
||| only if `emitStdout` succeeds, otherwise clean up staged temps.
export
publishAfter : Build () -> List PublishSpec -> Build ()
publishAfter emitStdout specs = do
  staged <- stageAll specs
  Right () <- liftIO (runEitherT emitStdout)
    | Left err => liftIO (traverse_ cleanupEntry staged) >> throwE err
  commitStaged staged

export
atomicWriteRaw : String -> String -> String -> IO (Either FileError ())
atomicWriteRaw tempPrefix path content =
  map (mapFst toFileErr) (runEitherT (publishBatch [stageText "output path" tempPrefix (WriteOutput path) path content]))

capture : RequestUse -> (hw : HwTarget) -> String -> (source : SourceGraph hw imports) -> Build ()
capture use hw path source = do
  preflightPath "request path must not be a symlink" path
  Just buf <- newBuffer (cast streamCap) | Nothing => throwE (NoSpace (cast streamCap))
  let verifyAt = \file => withFile file Read pure (\h => streamVerifyRequest h buf hw source)
  case use of
    Revalidate => do
      ok <- onFile (OpenRequest path) (verifyAt path)
      unless ok (throwE (StaleRequest path))
    Save => publishBatch [StageFile "request" ".idris-req" (WriteScratch path) path $ \tmp => do
      (res, digest) <- liftIO $ kt128Digest $ \hasher =>
        withFile tmp WriteTruncate pure (\h => streamWriteRequest hasher h buf hw source)
      written <- onFile (WriteScratch tmp) (pure res)
      ok <- onFile (OpenRequest tmp) (verifyAt tmp)
      unless ok (throwE (ArtifactWriteFailed tmp))
      pure (written, digest)]

targetPath : String -> Delivery -> String
targetPath _ (GenerateCode (Just (_, reqPath))) = reqPath
targetPath path _ = path

export
authorizeOutput : (hw : HwTarget) -> String -> (src : SourceGraph hw imports) -> Build Bool
authorizeOutput hw path src = do
  liftEither (mapFst (NotWritable (targetPath path src.intent.delivery)) (checkPlacements src.input.mod))
  case src.intent.delivery of
    RequestOnly => capture Save hw path src $> False
    GenerateCode Nothing => pure True
    GenerateCode (Just (use, file)) => capture use hw file src $> True
