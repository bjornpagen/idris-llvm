-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.Delivery

import Concurrent.Process
import Control.WellFounded
import Data.Buffer
import Data.DPair
import Data.Nat
import Front
import System
import System.Directory
import System.File
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Emit.Error
import UOp.Proofs.Emit.Delivery
import UOp.Request
import UOp.TargetProofs
import UOp.Wire

%default total

export
fillBuf : Buffer -> Int -> List Bits8 -> IO ()
fillBuf _ _ []            = pure ()
fillBuf buf idx (b :: bs) = setBits8 buf idx b >> fillBuf buf (idx + 1) bs

-- File size is not evidence of a complete read. A zero-filled suffix can
-- otherwise turn a short read into a valid request or provider table.
export
readArtifact : String -> Maybe Int -> Build Buffer
readArtifact path wanted = do
  result <- onFile (OpenRequest path) $ withFile path Read pure $ \h => do
    Right n <- fileSize h | Left err => pure (Left err)
    if n < 0 || maybe False (/= n) wanted then pure (Right Nothing) else do
      Just buf <- newBuffer n | Nothing => pure (Left FileReadError)
      Right got <- readBufferData h buf 0 n | Left err => pure (Left err)
      if got /= n then pure (Right Nothing) else do
        Just probe <- newBuffer 1 | Nothing => pure (Left FileReadError)
        Right extra <- readBufferData h probe 0 1 | Left err => pure (Left err)
        pure (Right (if extra == 0 then Just buf else Nothing))
  maybe (throwE (StaleRequest path)) pure result

-- Separate local chunk index (`[0, span)`) from stream index (`[base, base + span)`).
-- Erased bounds prove neither buffer can be indexed out of range across chunk seams.
compareChunk : {0 totalBytes : Nat} -> (actual, expected : Buffer) -> (base, span, rem : Nat) ->
               (0 fitChunk : LTE rem span) -> (0 fitStream : LTE (base + span) totalBytes) ->
               IO Bool
compareChunk _ _ _ _ Z _ _ = pure True
compareChunk actual expected base span (S k) fitChunk fitStream = do
  let local  : Nat = minus span (S k)
      stream : Nat = base + local
  x <- getBits8 actual (cast local)
  y <- getBits8 expected (cast stream)
  if x == y
    then compareChunk actual expected base span k (lteSuccLeft fitChunk) fitStream
    else pure False

data ChunkSpan : (cap, rem : Nat) -> Type where
  MkSpan : (span : Nat) -> (0 pos : LT Z span) -> (0 fit : LTE span rem) -> ChunkSpan cap rem

pickSpan : (cap, rem : Nat) -> (0 cPos : LT Z cap) -> (0 rPos : LT Z rem) -> ChunkSpan cap rem
pickSpan cap rem cPos rPos with (lte cap rem) proof eq
  _ | True  = MkSpan cap cPos (lteBoolSound cap rem eq)
  _ | False = MkSpan rem rPos reflexive

-- One canonical chunked verification shared by both `Save` and `Revalidate`.
-- Carries `0 eq : base + rem = totalBytes` so `span <= rem` derives `base + span <= totalBytes`
-- with zero per-chunk `isLTE` / runtime bound checks.
verifyStream : File -> Buffer -> Nat -> IO (Either FileError Bool)
verifyStream file expected totalBytes = do
  Right sz <- fileSize file | Left err => pure (Left err)
  if sz /= cast totalBytes then pure (Right False) else do
    let Element bufCap capPos = the (Subset Nat (LT Z)) $ case totalBytes of
          Z    => Element 1 (LTESucc LTEZero)
          S r0 => let MkSpan c p _ = pickSpan 65536 (S r0) (LTESucc LTEZero) (LTESucc LTEZero)
                  in Element c p
    Just chunk <- newBuffer (cast bufCap) | Nothing => pure (Left FileReadError)
    go chunk totalBytes bufCap capPos 0 totalBytes Refl (sizeAccessible totalBytes)
  where
    go : Buffer -> (0 tot : Nat) -> (bufCap : Nat) -> (0 capPos : LT Z bufCap) ->
         (base, rem : Nat) -> (0 eq : base + rem = tot) ->
         (0 acc : SizeAccessible rem) -> IO (Either FileError Bool)
    go chunk _ _ _ _ Z _ _ = do
      Right extra <- readBufferData file chunk 0 1 | Left err => pure (Left err)
      pure (Right (extra == 0))
    go chunk tot bufCap capPos base (S r) eq (Access rec) = do
      let MkSpan span spanPos spanLe = pickSpan bufCap (S r) capPos (LTESucc LTEZero)
          0 fitStream : LTE (base + span) tot
          fitStream = rewrite sym eq in plusLteMonotone reflexive spanLe
          0 nextEq : (base + span) + minus (S r) span = tot
          nextEq = plusMinusEq base span (S r) tot spanLe eq
      Right got <- readBufferData file chunk 0 (cast span) | Left err => pure (Left err)
      if got /= cast span then pure (Right False) else do
        ok <- compareChunk chunk expected base span span reflexive fitStream
        if ok
          then go chunk tot bufCap capPos (base + span) (minus (S r) span) nextEq
                 (rec (minus (S r) span) (minusPosLt (S r) span (LTESucc LTEZero) spanPos))
          else pure (Right False)

capture : RequestUse -> (hw : HwTarget) -> String -> (source : SourceGraph hw imports) ->
          (0 canonical : CanonicalCapture hw source) -> Build ()
capture use hw path source _ = do
  let header = encodeRequestHeader hw source
  let size = cast {to = Int} (length header)
  when (size < 0) (throwE (NoSpace size))
  Just buf <- newBuffer size | Nothing => throwE (NoSpace size)
  liftIO (fillBuf buf 0 header)
  writeFns buf size size source.input.mod.fns
  where
    verifyAt : String -> Buffer -> Int -> IO (Either FileError Bool)
    verifyAt file buf used =
      if used < 0 then pure (Right False)
      else withFile file Read pure (\h => verifyStream h buf (cast used))

    saveAtomic : Buffer -> Int -> Build ()
    saveAtomic buf used = do
      Right _ <- liftIO (runCommand "request path must not be a symlink" "" ["/bin/test", "!", "-L", path])
        | Left err => throwE (ToolFailed err)
      Left _ <- liftIO (openDir path)
        | Right dir => liftIO (closeDir dir) >> throwE (OutputIsDirectory path)
      pid <- liftIO getPID
      let tmp = path ++ ".tmp." ++ show pid
          abort : CompileError -> Build a
          abort err = liftIO (ignore (removeFile tmp)) >> throwE err
          checkWritten : (CompileError -> Build ()) -> String -> Build ()
          checkWritten fail file = do
            Right ok <- liftIO (verifyAt file buf used)
              | Left err => fail (FileFailed (OpenRequest path) err)
            unless ok (fail (ArtifactWriteFailed path))
      liftIO (ignore (removeFile tmp))
      Right () <- liftIO (mapFst fst <$> writeBufferToFile tmp buf used)
        | Left err => abort (FileFailed (WriteRequest path) err)
      checkWritten abort tmp
      Right _ <- liftIO (runCommand "publish request" "" ["/bin/mv", "-f", "--", tmp, path])
        | Left err => abort (ToolFailed err)
      checkWritten throwE path

    writeFns : Buffer -> Int -> Int -> List FnGraph -> Build ()
    writeFns buf _ used [] = case use of
      Save       => saveAtomic buf used
      Revalidate => do
        ok <- onFile (OpenRequest path) (verifyAt path buf used)
        unless ok (throwE (StaleRequest path))
    writeFns buf cap used (fg :: rest) = do
      let body = encodeFnBody fg
          end = used + cast (length body)
          size = if end > cap then max end (cap + cap) else cap
      when (end < used) (throwE (NoSpace end))
      Just dst <- the (Build (Maybe Buffer)) (if size == cap then pure (Just buf) else resizeBuffer buf size)
        | Nothing => throwE (NoSpace size)
      liftIO (fillBuf dst used body)
      writeFns dst size end rest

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

export
authorizeOutput : (hw : HwTarget) -> String -> (src : SourceGraph hw imports) -> Build (Maybe (Permission src))
authorizeOutput hw path src = do
  Because canonical <- liftEither (mapFst (NotWritable path) (captureProof hw src))
  dispatch canonical src.intent.delivery Refl
  where
    dispatch : (0 canonical : CanonicalCapture hw src) -> (mode : Delivery) ->
               (0 selected : src.intent.delivery = mode) -> Build (Maybe (Permission src))
    dispatch cert RequestOnly _ = capture Save hw path src cert $> Nothing
    dispatch cert (GenerateCode request) selected = do
      Because done <- (issue hw src cert).snd request
      pure (Just (Granted selected cert done))
