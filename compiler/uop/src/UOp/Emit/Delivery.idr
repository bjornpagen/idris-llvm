-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module UOp.Emit.Delivery

import Data.Buffer
import Front
import System.File
import System.File.Buffer
import UOp.Arena
import UOp.Emit.Error
import UOp.Request
import UOp.TargetProofs
import UOp.Wire

%default total

-- This is an action receipt, not a serializable credential. Indexing by
-- the translation prevents a successful comparison licensing a second job.
export
data Permission : (0 src : SourceGraph hw imports) -> Type where
  Ready : (0 selected : src.intent.delivery = GenerateCode request) -> Permission src

export
fillBuf : Buffer -> Int -> List Bits8 -> IO ()
fillBuf _ _ []            = pure ()
fillBuf buf idx (b :: bs) = setBits8 buf idx b >> fillBuf buf (idx + 1) bs

-- Keep only the current wire record as a list. Grow one packed buffer
-- before opening the file so allocation errors leave the destination alone.
covering
capture : RequestUse -> (hw : HwTarget) -> String -> (source : SourceGraph hw imports) -> Build ()
capture use hw path source = do
  Because _ <- liftEither (mapFst (NotWritable path) (captureProof hw source))
  let header = encodeRequestHeader hw source
  let size = cast {to = Int} (length header)
  Just buf <- newBuffer size | Nothing => throwE (NoSpace size)
  liftIO (fillBuf buf 0 header)
  writeFns (moduleBodies source.input.mod) buf size size source.input.mod.fns
  where
    match : Buffer -> Buffer -> Int -> Build ()
    match buf expected end = when (end > 0) $ do
      let i = end - 1
      x <- getBits8 buf i
      y <- getBits8 expected i
      unless (x == y) (throwE (StaleRequest path))
      match buf expected i

    writeFns : Bodies -> Buffer -> Int -> Int -> List FnGraph -> Build ()
    writeFns _ buf _ used [] = case use of
      Save => onFile (WriteRequest path) (mapFst fst <$> writeBufferToFile path buf used)
      Revalidate => do
        expected <- onFile (OpenRequest path) (createBufferFromFile path)
        unless (!(rawSize expected) == used) (throwE (StaleRequest path))
        match buf expected used
    writeFns bodies buf cap used (fg :: rest) = do
      let body = encodeFnBody bodies fg
          end = used + cast (length body)
          size = if end > cap then max end (cap + cap) else cap
      when (end < used) (throwE (NoSpace end))
      Just dst <- the (Build (Maybe Buffer)) (if size == cap then pure (Just buf) else resizeBuffer buf size)
        | Nothing => throwE (NoSpace size)
      liftIO (fillBuf dst used body)
      writeFns bodies dst size end rest

export
covering
authorizeOutput : (hw : HwTarget) -> String -> (src : SourceGraph hw imports) -> Build (Maybe (Permission src))
authorizeOutput hw path src with (src.intent.delivery) proof selected
  _ | RequestOnly = capture Save hw path src $> Nothing
  _ | GenerateCode Nothing = pure (Just (Ready selected))
  _ | GenerateCode (Just (use, file)) = capture use hw file src $> Just (Ready selected)
