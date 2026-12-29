-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.Delivery

import Concurrent.Process
import Data.Buffer
import Data.List
import Data.Nat
import Data.String
import Front
import System
import System.Directory
import System.File
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Emit.Error
import UOp.Request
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

export
fillBuf : Buffer -> Int -> List Bits8 -> IO ()
fillBuf _ _ [] = pure ()
fillBuf buf idx (b :: bs) = setBits8 buf idx b >> fillBuf buf (idx + 1) bs

-- Structural Nat bound ensures totality even on adversarial zero-progress FDs.
export
readExact : File -> Buffer -> (off, rem : Nat) -> IO (Either FileError Bool)
readExact h buf off rem = go rem off rem
  where
    go : (fuel, pos, left : Nat) -> IO (Either FileError Bool)
    go _ _ Z = pure (Right True)
    go Z _ (S _) = pure (Right False)
    go (S f) pos left = do
      Right got <- readBufferData h buf (cast pos) (cast left) | Left err => pure (Left err)
      if got <= 0 || cast got > left then pure (Right False) else go f (pos + cast got) (minus left (cast got))

export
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

streamWriteRequest : File -> Buffer -> (hw : HwTarget) -> (src : SourceGraph hw imports) -> IO (Either FileError ())
streamWriteRequest h buf hw src = do
  Right used <- foldRequestChunksM pushChunk (the (Either FileError Nat) (Right 0)) hw src | Left err => pure (Left err)
  if used == 0 then pure (Right ()) else writeExact h buf 0 used
  where
    pushBytes : Nat -> List Bits8 -> IO (Either FileError Nat)
    pushBytes used [] = pure (Right used)
    pushBytes used (b :: bs) =
      if used == streamCap then do
        Right () <- writeExact h buf 0 used | Left err => pure (Left err)
        setBits8 buf 0 b >> pushBytes 1 bs
      else setBits8 buf (cast used) b >> pushBytes (S used) bs
    pushChunk : Either FileError Nat -> List Bits8 -> IO (Either FileError Nat)
    pushChunk (Left err) _ = pure (Left err)
    pushChunk (Right used) bs = pushBytes used bs

streamVerifyRequest : File -> Buffer -> (hw : HwTarget) -> (src : SourceGraph hw imports) -> IO (Either FileError Bool)
streamVerifyRequest h buf hw src = do
  Right sz <- fileSize h | Left err => pure (Left err)
  if sz /= cast (requestByteLength hw src) then pure (Right False) else do
    Right state <- foldRequestChunksM checkChunk (the (Either FileError (Maybe (Nat, Nat))) (Right (Just (0, 0)))) hw src
      | Left err => pure (Left err)
    case state of
      Just (pos, avail) => if pos /= avail then pure (Right False) else probeEof h buf
      Nothing => pure (Right False)
  where
    checkBytes : Nat -> Nat -> List Bits8 -> IO (Either FileError (Maybe (Nat, Nat)))
    checkBytes pos avail [] = pure (Right (Just (pos, avail)))
    checkBytes pos avail (b :: bs) =
      if pos < avail then do
        actual <- getBits8 buf (cast pos)
        if actual == b then checkBytes (S pos) avail bs else pure (Right Nothing)
      else do
        Right got <- readBufferData h buf 0 (cast streamCap) | Left err => pure (Left err)
        if got <= 0 || cast got > streamCap then pure (Right Nothing) else do
          actual <- getBits8 buf 0
          if actual == b then checkBytes 1 (cast got) bs else pure (Right Nothing)
    checkChunk : Either FileError (Maybe (Nat, Nat))) -> List Bits8 -> IO (Either FileError (Maybe (Nat, Nat)))
    checkChunk (Right (Just (pos, avail))) bs = checkBytes pos avail bs
    checkChunk st _ = pure st

export
notDir : String -> (CompileError -> Build ()) -> Build ()
notDir path fail = do
  Left _ <- liftIO (openDir path) | Right d => liftIO (closeDir d) >> fail (OutputIsDirectory path)
  pure ()

export
preflightPath : String -> String -> Build ()
preflightPath label path = do
  Right _ <- liftIO (runCommand label "" ["/bin/test", "!", "-L", path]) | Left err => throwE (ToolFailed err)
  notDir path throwE

writeVerifiedFile : String -> String -> IO (Either FileError ())
writeVerifiedFile path content = do
  let expected = stringByteLength content
  Right () <- writeFile path content | Left err => pure (Left err)
  withFile path Read pure $ \h => do
    Right actual <- fileSize h | Left err => pure (Left err)
    pure (if actual == expected then Right () else Left FileWriteError)

atomicPublish : String -> String -> String -> (String -> Build (Either CompileError ())) ->
                (String -> Build (Either CompileError ())) -> Build ()
atomicPublish label prefix path write verify = do
  preflightPath (label ++ " must not be a symlink") path
  Right rawTmp <- liftIO (runCommand ("allocate temp " ++ label) "" ["mktemp", parentDirOf path ++ "/" ++ prefix ++ ".XXXXXX"])
    | Left err => throwE (ToolFailed err)
  let tmp = trim rawTmp
      abort : CompileError -> Build a
      abort err = liftIO (ignore (removeFile tmp)) >> throwE err
      check : (CompileError -> Build ()) -> String -> Build ()
      check fail file = either fail pure !(verify file)
  when (tmp == "") (throwE (ArtifactWriteFailed path))
  either abort pure !(write tmp)
  check abort tmp
  notDir path abort
  Right _ <- liftIO (runCommand ("publish " ++ label) "" ["/bin/mv", "-f", "--", tmp, path])
    | Left err => abort (ToolFailed err)
  notDir path throwE
  check throwE path

export
atomicWriteFile : FileUse -> String -> String -> Build ()
atomicWriteFile use path content =
  atomicPublish "output path" ".idris-out" path
    (\tmp => map (mapFst (FileFailed use)) (liftIO (writeVerifiedFile tmp content)))
    (\_ => pure (Right ()))

export
atomicWriteRaw : String -> String -> String -> IO (Either FileError ())
atomicWriteRaw prefix path content = do
  Right _ <- runCommand "output path must not be a symlink" "" ["/bin/test", "!", "-L", path] | Left _ => pure (Left FileWriteError)
  Left _ <- openDir path | Right d => closeDir d >> pure (Left FileWriteError)
  Right rawTmp <- runCommand "allocate temp output" "" ["mktemp", parentDirOf path ++ "/" ++ prefix ++ ".XXXXXX"]
    | Left _ => pure (Left FileWriteError)
  let tmp = trim rawTmp
  if tmp == "" then pure (Left FileWriteError) else case !(writeVerifiedFile tmp content) of
    Left err => ignore (removeFile tmp) >> pure (Left err)
    Right () => do
      Left _ <- openDir path | Right d => closeDir d >> ignore (removeFile tmp) >> pure (Left FileWriteError)
      Right _ <- runCommand "publish output" "" ["/bin/mv", "-f", "--", tmp, path]
        | Left _ => ignore (removeFile tmp) >> pure (Left FileWriteError)
      Left _ <- openDir path | Right d => closeDir d >> pure (Left FileWriteError)
      pure (Right ())

capture : RequestUse -> (hw : HwTarget) -> String -> (source : SourceGraph hw imports) ->
          (0 canonical : CanonicalCapture hw source) -> Build ()
capture use hw path source _ = do
  preflightPath "request path must not be a symlink" path
  Just buf <- newBuffer (cast streamCap) | Nothing => throwE (NoSpace (cast streamCap))
  let verifyAt = \file => withFile file Read pure (\h => streamVerifyRequest h buf hw source)
  case use of
    Revalidate => do
      ok <- onFile (OpenRequest path) (verifyAt path)
      unless ok (throwE (StaleRequest path))
    Save => atomicPublish "request" ".idris-req" path
      (\tmp => map (mapFst (FileFailed (WriteScratch tmp))) (liftIO (withFile tmp WriteTruncate pure (\h => streamWriteRequest h buf hw source))))
      (\file => liftIO (verifyAt file) >>= \r => pure $ case r of
        Left err => Left (FileFailed (OpenRequest file) err)
        Right True => Right ()
        Right False => Left (ArtifactWriteFailed file))

-- A private top-level constructor is visible in child namespaces. Keep
-- the receipt constructor local to the action that earns it.
issue : (hw : HwTarget) -> (src : SourceGraph hw imports) -> (0 canonical : CanonicalCapture hw src) ->
        Exists (\r : (Maybe (RequestUse, String) -> Type) =>
                  (request : Maybe (RequestUse, String)) -> Build (Proven (r request)))
issue hw src canonical = Evidence Receipt perform
  where
    data Receipt : Maybe (RequestUse, String) -> Type where [noHints]
      Fresh : Receipt Nothing
      Captured : Receipt (Just (use, path))
    perform : (request : Maybe (RequestUse, String)) -> Build (Proven (Receipt request))
    perform Nothing = pure (Because Fresh)
    perform (Just (use, file)) = capture use hw file src canonical $> Because Captured

export
data Permission : (0 src : SourceGraph hw imports) -> Type where
  Granted : {0 src : SourceGraph hw imports} -> (0 selected : src.intent.delivery = GenerateCode request) ->
            (0 canonical : CanonicalCapture hw src) ->
            (0 done : (issue hw src canonical).fst request) -> Permission src

export
0 canonicalOf : {0 src : SourceGraph hw imports} -> Permission src -> CanonicalCapture hw src
canonicalOf (Granted _ canonical _) = canonical

targetPath : String -> Delivery -> String
targetPath _ (GenerateCode (Just (_, reqPath))) = reqPath
targetPath path _ = path

export
authorizeOutput : (hw : HwTarget) -> String -> (src : SourceGraph hw imports) -> Build (Maybe (Permission src))
authorizeOutput hw path src = do
  Because canonical <- liftEither (mapFst (NotWritable (targetPath path src.intent.delivery)) (captureProof hw src))
  dispatch canonical src.intent.delivery Refl
  where
    dispatch : (0 canonical : CanonicalCapture hw src) -> (mode : Delivery) ->
               (0 selected : src.intent.delivery = mode) -> Build (Maybe (Permission src))
    dispatch cert RequestOnly _ = capture Save hw path src cert $> Nothing
    dispatch cert (GenerateCode request) selected = do
      Because done <- (issue hw src cert).snd request
      pure (Just (Granted selected cert done))
