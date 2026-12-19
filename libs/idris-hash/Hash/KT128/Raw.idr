-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Raw uncustomized RFC 9861 KT128 and explicit borrowed customization entry
||| points for known-answer vector conformance and domain testing.
module Hash.KT128.Raw

import Hash.KT128
import Hash.KT128.Internal

%default total

||| Incremental raw KT128 streaming state bound to erased scope `s`.
export
data RawStream : (0 s : Type) -> Type where
  MkRawStream : RawHasher s -> RawStream s

||| Feed a validated borrowed byte range into a raw KT128 stream without copying.
export
updateRaw : HasIO io => RawStream s -> ByteSlice -> io ()
updateRaw (MkRawStream h) sl = updateBuf h (sliceBuffer sl) (sliceOffset sl) (sliceLength sl)

updateRawSlices : HasIO io => RawStream s -> List ByteSlice -> io ()
updateRawSlices _ [] = pure ()
updateRawSlices h (x :: xs) = do
  updateRaw h x
  updateRawSlices h xs

||| Run a scoped incremental raw KT128 stream (empty customization `""`).
export
withRaw : HasIO io => ((0 s : Type) -> RawStream s -> io a) -> io (a, Digest)
withRaw body = do
  (res, w0, w1, w2, w3) <- withDomainWords DomainRaw (\s, rh => body s (MkRawStream rh))
  pure (res, fromWordsLE w0 w1 w2 w3)

||| Hash an ordered sequence of validated borrowed byte slices with raw KT128
||| (empty customization `""`).
export
hashRawSlices : HasIO io => List ByteSlice -> io Digest
hashRawSlices xs = snd <$> withRaw (\_, h => updateRawSlices h xs)

||| Compute one-shot KT128 with an explicit borrowed customization slice via
||| `k12::CustomRefKt128::new_customized`.
export
hashCustomSlice : HasIO io => (cust : ByteSlice) -> (input : ByteSlice) -> io Digest
hashCustomSlice cust input = do
  (w0, w1, w2, w3) <- oneshotWords (sliceBuffer cust) (sliceOffset cust) (sliceLength cust)
                                   (sliceBuffer input) (sliceOffset input) (sliceLength input)
  pure (fromWordsLE w0 w1 w2 w3)
