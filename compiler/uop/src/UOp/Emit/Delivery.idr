-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.Delivery

import Data.Buffer
import Data.DPair
import Front
import System.File
import UOp.Arena
import UOp.Emit.Error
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
    if maybe False (/= n) wanted then pure (Right Nothing) else do
      Just buf <- newBuffer n | Nothing => pure (Left FileReadError)
      Right got <- readBufferData h buf 0 n | Left err => pure (Left err)
      pure (Right (if got == n then Just buf else Nothing))
  maybe (throwE (StaleRequest path)) pure result

-- Keep only the current wire record as a list. Grow one packed buffer
-- before opening the file so allocation errors leave the destination alone.
capture : RequestUse -> (hw : HwTarget) -> String -> (source : SourceGraph hw imports) ->
          Build (Proven (CanonicalCapture hw source))
capture use hw path source = do
  canonical <- liftEither (mapFst (NotWritable path) (captureProof hw source))
  let header = encodeRequestHeader hw source
  let size = cast {to = Int} (length header)
  Just buf <- newBuffer size | Nothing => throwE (NoSpace size)
  liftIO (fillBuf buf 0 header)
  writeFns (moduleBodies source.input.mod) buf size size source.input.mod.fns
  pure canonical
  where
    match : Buffer -> Buffer -> Nat -> Build ()
    match _ _ Z = pure ()
    match buf expected (S i) = do
      x <- getBits8 buf (cast i)
      y <- getBits8 expected (cast i)
      unless (x == y) (throwE (StaleRequest path))
      match buf expected i

    writeFns : Bodies -> Buffer -> Int -> Int -> List FnGraph -> Build ()
    writeFns _ buf _ used [] = case use of
      Save => onFile (WriteRequest path) (mapFst fst <$> writeBufferToFile path buf used)
      Revalidate => do
        expected <- readArtifact path (Just used)
        match buf expected (cast used)
    writeFns bodies buf cap used (fg :: rest) = do
      let body = encodeFnBody bodies fg
          end = used + cast (length body)
          size = if end > cap then max end (cap + cap) else cap
      when (end < used) (throwE (NoSpace end))
      Just dst <- the (Build (Maybe Buffer)) (if size == cap then pure (Just buf) else resizeBuffer buf size)
        | Nothing => throwE (NoSpace size)
      liftIO (fillBuf dst used body)
      writeFns bodies dst size end rest

-- A private top-level constructor is visible in child namespaces. Keep
-- the receipt constructor local to the action that earns it.
issue : (hw : HwTarget) -> (src : SourceGraph hw imports) ->
        Exists (\r : (Maybe (RequestUse, String) -> Type) =>
                  (request : Maybe (RequestUse, String)) -> Build (Proven (r request)))
issue hw src = Evidence Receipt perform
  where
    data Receipt : Maybe (RequestUse, String) -> Type where [noHints]
      Fresh : Receipt Nothing
      Captured : (0 canonical : CanonicalCapture hw src) -> Receipt (Just (use, path))

    perform : (request : Maybe (RequestUse, String)) -> Build (Proven (Receipt request))
    perform Nothing = pure (Because Fresh)
    perform (Just (use, file)) = do
      Because canonical <- capture use hw file src
      pure (Because (Captured canonical))

export
data Permission : (0 src : SourceGraph hw imports) -> Type where
  Granted : {0 src : SourceGraph hw imports} -> (0 selected : src.intent.delivery = GenerateCode request) ->
            (0 done : (issue hw src).fst request) -> Permission src

export
authorizeOutput : (hw : HwTarget) -> String -> (src : SourceGraph hw imports) -> Build (Maybe (Permission src))
authorizeOutput hw path src with (src.intent.delivery) proof selected
  _ | RequestOnly = capture Save hw path src $> Nothing
  _ | GenerateCode request = do
    Because done <- (issue hw src).snd request
    pure (Just (Granted selected done))
