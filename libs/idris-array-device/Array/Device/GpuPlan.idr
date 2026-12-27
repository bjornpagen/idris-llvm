-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The encoder measures and writes the same fragments. Code stays in the
||| final buffer while hashing, so the executable bytes cannot be substituted.
module Array.Device.GpuPlan

import Data.Buffer
import Data.DPair
import Data.List
import Front
import Hash.KT128
import Hash.KT128.Raw
import System
import System.File
import UOp.Arena
import UOp.Emit.Metal
import UOp.Emit.PTX
import UOp.ExtSym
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

export byte : Bits8 -> Block
byte x = Put 1 (\b,i => setBits8 b i x $> True)

export count32 : Nat -> Block
count32 x = if x > 4294967295 then Invalid "count exceeds u32"
            else Put 4 (\b,i => setBits32 b i (cast x) $> True)

export word64 : Bits64 -> Block
word64 x = Put 8 (\b,i => setBits64 b i x $> True)

export extent : Nat -> Block
extent x = if x > 9223372036854775807 then Invalid "extent exceeds i64" else word64 (cast x)

export table : (a -> Block) -> List a -> Block
table f xs = count32 (length xs) <+> foldMap f xs

export label : String -> Block
label s =
  let n = cast {to=Nat} (stringByteLength s) in
  if n == 0 || elem '\0' (unpack s) then Invalid "empty or NUL label"
    else count32 n <+> Put n (\b,i => setString b i s $> True)

export digest : Digest -> Block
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

codeBytes : String -> Block
codeBytes src =
  let n = stringByteLength src in
  if n <= 0 || elem '\0' (unpack src) then Invalid "empty or NUL kernel"
    else Put (40 + cast n) $ \b,i => do
      setBits64 b (i + 32) (cast n)
      setString b (i + 40) src
      Just bytes <- slice b (i + 40) n | Nothing => pure False
      writeDigest b i !(hashRawSlices [bytes])

export
launchCode : (p : GpuProfileId) -> {0 spec : GpuKernelSpec p} -> BoundLaunch p spec -> Either String (Block, Nat)
launchCode (ProfMetal tier) ready = do
  source <- mapFst show (emitMetal [boundSpec ready])
  pure (codeBytes source, 0)
launchCode (ProfPtx tier) ready = do
  ptx <- mapFst show (emitPTX tier [boundSpec ready])
  [plan] <- pure ptx.bindingPlans | _ => Left "expected one PTX entry"
  pure (codeBytes ptx.ptxSource, plan.maxRegsPerThread)

export materialize : Block -> IO (Either String Buffer)
materialize (Invalid e) = pure (Left e)
materialize (Put n write) =
  if n > 9223372036854775807 then pure (Left "plan length overflow") else do
    Just buf <- newBuffer (cast n) | Nothing => pure (Left "plan allocation failed")
    True <- write buf 0 | False => pure (Left "invalid digest range")
    pure (Right buf)

public export
Capture : HwTarget -> Type
Capture hw = Subset (SourceGraph hw UOp.ExtSym.noImports) (CanonicalCapture hw)

-- Feed each complete length-prefixed request before encoding the next.
-- Only one graph's wire bytes need to coexist with the executable.
requests : (hw : HwTarget) -> RawStream s -> List (Capture hw) -> IO (Either String ())
requests _ _ [] = pure (Right ())
requests hw stream (Element src _ :: fs) = do
  let m = src.input.mod
      payload = encodeRequestHeader hw src ++ encodeListElems (encodeFnBody (moduleBodies m)) m.fns
      n = length payload
  Right buf <- materialize (extent n <+> Put n (\b,i => fill b i payload))
    | Left e => pure (Left e)
  updateRaw stream !(wholeBuffer buf)
  requests hw stream fs
  where
    fill : Buffer -> Int -> List Bits8 -> IO Bool
    fill b i [] = pure True
    fill b i (x :: xs) = do setBits8 b i x; fill b (i + 1) xs

export size : Nat -> Block -> Block
size _ (Invalid e) = Invalid e
size extra (Put n _) = extent (extra + n)

export
receipts : (hw : HwTarget) -> List (Capture hw) -> IO (Either String (Digest, Digest))
receipts hw units = do
  Just path <- getEnv "IDRIS_LLVM_GPU_BUILD_RECEIPT"
    | Nothing => pure (Left "missing IDRIS_LLVM_GPU_BUILD_RECEIPT")
  Right receipt <- createBufferFromFile path | Left _ => pure (Left "unreadable GPU build receipt")
  False <- (== 0) <$> rawSize receipt | True => pure (Left "empty GPU build receipt")
  (Right (), req) <- withRaw (\_, h => requests hw h units)
    | (Left e, _) => pure (Left e)
  build <- hashRawSlices [!(wholeBuffer receipt)]
  pure (Right (req,build))
