-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
export
stringToUtf8Buf : String -> IO (Maybe (Buffer, Int64))
stringToUtf8Buf str = do
  let n = stringByteLength str
  Just b <- newBuffer n | Nothing => pure Nothing
  if n == 0 then pure () else setString b 0 str
  pure (Just (b, cast n))
