-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The encoder measures and writes the same fragments. Code stays in the
||| final buffer while hashing, so the executable bytes cannot be substituted.
module Array.Device.GpuPlan

import Data.Buffer
import Data.List
import Data.Vect
import Hash.KT128
import Hash.KT128.Raw
import System
import System.File
import UOp.Arena
import UOp.Module
import UOp.Request
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

export
data Block = Invalid String | Put Nat (Buffer -> Int -> IO Bool)

export
Semigroup Block where
  Invalid e <+> _ = Invalid e
  _ <+> Invalid e = Invalid e
  Put n f <+> Put m g = Put (n + m) $ \b, i => do
    True <- f b i | False => pure False
    g b (i + cast n)

export
Monoid Block where
  neutral = Put 0 (\_, _ => pure True)

export
byte : Bits8 -> Block
byte x = Put 1 (\b,i => setBits8 b i x $> True)

export
count32 : Nat -> Block
count32 x = if x > 4294967295 then Invalid "count exceeds u32"
            else Put 4 (\b,i => setBits32 b i (cast x) $> True)

export
word64 : Bits64 -> Block
word64 x = Put 8 (\b,i => setBits64 b i x $> True)

export
extent : Nat -> Block
extent x = if x > 9223372036854775807 then Invalid "extent exceeds i64" else word64 (cast x)

export
table : (a -> Block) -> List a -> Block
table f xs = count32 (length xs) <+> foldMap f xs

export
label : String -> Block
label s =
  let n = cast {to=Nat} (stringByteLength s) in
  if n == 0 || elem '\0' (unpack s) then Invalid "empty or NUL label"
    else count32 n <+> Put n (\b,i => setString b i s $> True)

digest : Digest -> Block
digest d = Put 32 (\b,i => writeDigest b i d)

-- A model is a single immutable image shared by all its tensor bindings.
-- Resolve relative names from the plan directory, exactly as at admission.
export
weightsFile : String -> String -> IO Block
weightsFile dir path = do
  let file = case unpack path of
        '/' :: _ => path
        _ => dir ++ "/" ++ path
  Right buf <- createBufferFromFile file | Left _ => pure (Invalid ("cannot read weights " ++ file))
  n <- rawSize buf
  True <- pure (n >= 8) | False => pure (Invalid "truncated weights file")
  key <- hashRawSlices [!(wholeBuffer buf)]
  pure (byte 6 <+> label path <+> extent (cast n) <+> digest key)

export
codeBytes : String -> Block
codeBytes src =
  let n = stringByteLength src in
  if n <= 0 || elem '\0' (unpack src) then Invalid "empty or NUL kernel"
    else Put (40 + cast n) $ \b,i => do
      setBits64 b (i + 32) (cast n)
      setString b (i + 40) src
      Just bytes <- slice b (i + 40) n | Nothing => pure False
      writeDigest b i !(hashRawSlices [bytes])

materialize : Block -> IO (Either String Buffer)
materialize (Invalid e) = pure (Left e)
materialize (Put n write) =
  if n > 9223372036854775807 then pure (Left "plan length overflow") else do
    Just buf <- newBuffer (cast n) | Nothing => pure (Left "plan allocation failed")
    True <- write buf 0 | False => pure (Left "invalid digest range")
    pure (Right buf)

-- Feed each complete length-prefixed request before encoding the next.
-- Only one graph's wire bytes need to coexist with the executable.
requests : HwTarget -> RawStream s -> List FnGraph -> IO (Either String ())
requests _ _ [] = pure (Right ())
requests hw stream (f :: fs) = do
  let m = kernelModule f []
      payload = encodeRequestHeader hw f.fnName m ++ encodeFnBody (moduleBodies m) f
      n = length payload
  Right buf <- materialize (extent n <+> Put n (\b,i => fill b i payload))
    | Left e => pure (Left e)
  updateRaw stream !(wholeBuffer buf)
  requests hw stream fs
  where
    fill : Buffer -> Int -> List Bits8 -> IO Bool
    fill b i [] = pure True
    fill b i (x :: xs) = do setBits8 b i x; fill b (i + 1) xs

export
data Origin : (0 p : GpuProfileId) -> Type where
  Issued : Digest -> Digest -> Origin p

||| Build identity comes from the trusted build, independently of the
||| embedded graph and code. No path or target spelling stands in for it.
export
origin : (p : GpuProfileId) -> List FnGraph -> IO (Either String (Origin p))
origin p graphs = do
  Just path <- getEnv "IDRIS_LLVM_GPU_BUILD_RECEIPT"
    | Nothing => pure (Left "missing IDRIS_LLVM_GPU_BUILD_RECEIPT")
  Right receipt <- createBufferFromFile path | Left _ => pure (Left "unreadable GPU build receipt")
  False <- (== 0) <$> rawSize receipt | True => pure (Left "empty GPU build receipt")
  (Right (), req) <- withRaw (\_, h => requests (gpuProfileTarget p) h graphs)
    | (Left e, _) => pure (Left e)
  pure (Right (Issued req !(hashRawSlices [!(wholeBuffer receipt)])))

size : Block -> Block
size (Invalid e) = Invalid e
size (Put n _) = extent n

export
seal : (p : GpuProfileId) -> Origin p -> Bits64 -> Vect 5 Block -> IO (Either String (Buffer, Digest))
seal p (Issued req build) features sections = do
  let payload = foldMap id sections
      header = word64 0x0000000250555047 <+> size (Put 176 (\_,_ => pure True) <+> payload)
          <+> foldMap size sections <+> byte (gpuTargetCode p) <+> byte (gpuProfileCode p)
          <+> byte (gpuLanguageCode p) <+> byte 0 <+> count32 (cast wireVersion)
          <+> word64 features <+> word64 1 <+> digest req <+> digest build
  Right buf <- materialize (header <+> Put 32 (\_,_ => pure True) <+> payload)
    | Left e => pure (Left e)
  Just first <- slice buf 0 144 | Nothing => pure (Left "short header")
  Just rest <- slice buf 176 (!(rawSize buf) - 176) | Nothing => pure (Left "short payload")
  key <- hashRawSlices [first,rest]
  True <- writeDigest buf 144 key | False => pure (Left "short plan")
  pure (Right (buf,key))

export
publish : String -> (Buffer, Digest) -> IO (Either String ())
publish dir (buf,key) = do
  Right () <- writeBufferToFile (dir ++ "/plan.gpup") buf !(rawSize buf)
    | Left _ => pure (Left "cannot write plan.gpup")
  putStrLn ("GPUP " ++ toHex key)
  pure (Right ())
