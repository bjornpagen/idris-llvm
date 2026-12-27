-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The encoder measures and writes the same fragments. Code stays in the
||| final buffer while hashing, so the executable bytes cannot be substituted.
module Array.Device.GpuPlan

import Data.Buffer
import Data.DPair
import Data.List
import Data.String
import Front
import Hash.KT128
import Hash.KT128.Raw
import System
import System.File
import Control.Monad.Either
import UOp.Arena
import UOp.Emit.Delivery
import UOp.Emit.Error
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
  if n == 0 || Data.String.isInfixOf "\0" s then Invalid "empty or NUL label"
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
  if n <= 0 || Data.String.isInfixOf "\0" src then Invalid "empty or NUL kernel"
    else Put (40 + cast n) $ \b,i => do
      setBits64 b (i + 32) (cast n)
      setString b (i + 40) src
      Just bytes <- slice b (i + 40) n | Nothing => pure False
      writeDigest b i !(hashRawSlices [bytes])

-- A GPUP program is a single entry. Only PTX carries a register budget.
export
data Shader : (0 p : GpuProfileId) -> (0 image : GpuArtifact p) -> Type where
  MSL : {0 t : MetalTier} -> {0 a : GpuArtifact (ProfMetal t)} -> MetalSource (ProfMetal t) [a] -> Shader (ProfMetal t) a
  PTX : {0 t : PtxTier} -> {0 a : GpuArtifact (ProfPtx t)} -> PtxEmitResult t [a] -> Shader (ProfPtx t) a

export
launchCode : (p : GpuProfileId) -> (a : GpuArtifact p) -> Either String (Shader p a)
launchCode (ProfMetal tier) a = MSL <$> mapFst show (emitMetal {p = ProfMetal tier} [a])
launchCode (ProfPtx tier) a = PTX <$> mapFst show (emitPTX tier [a])

export shaderBytes : Shader p a -> Block
shaderBytes (MSL unit) = codeBytes unit.metalSource
shaderBytes (PTX unit) = codeBytes unit.ptxSource

export registerLimit : Shader p a -> Nat
registerLimit (MSL _) = 0
registerLimit (PTX unit) = (singleBinding unit).maxRegsPerThread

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

-- Stream the 8-byte length prefix, framed header, and each function body
-- separately so only one graph's wire bytes coexist with the executable.
streamBufCap : Int
streamBufCap = 65536

flushSlice : RawStream s -> Buffer -> Int -> EitherT String IO ()
flushSlice _ _ 0 = pure ()
flushSlice stream buf n = do
  Just sl <- liftIO (slice buf 0 n) | Nothing => left "invalid stream buffer slice"
  liftIO (updateRaw stream sl)

feedBytes : RawStream s -> Buffer -> Int -> List Bits8 -> EitherT String IO Int
feedBytes _ _ pos [] = pure pos
feedBytes stream buf pos (b :: bs) = do
  liftIO (setBits8 buf pos b)
  let next = pos + 1
  if next == streamBufCap
    then flushSlice stream buf next *> feedBytes stream buf 0 bs
    else feedBytes stream buf next bs

requests : (hw : HwTarget) -> RawStream s -> List (Capture hw) -> IO (Either String ())
requests _ _ [] = pure (Right ())
requests hw stream units = do
  Just buf <- newBuffer streamBufCap | Nothing => pure (Left "stream buffer allocation failed")
  runEitherT (go buf units)
  where
    go : Buffer -> List (Capture hw) -> EitherT String IO ()
    go _ [] = pure ()
    go buf (Element src _ :: fs) = do
      let n = requestByteLength hw src
      when (n > 9223372036854775807) (left "extent exceeds i64")
      liftIO (setBits64 buf 0 (cast n))
      flushSlice stream buf 8
      feedRequestChunks (\chunk => do
        end <- feedBytes stream buf 0 chunk
        flushSlice stream buf end) hw src
      go buf fs

export size : Nat -> Block -> Block
size _ (Invalid e) = Invalid e
size extra (Put n _) = extent (extra + n)

export
receipts : (hw : HwTarget) -> List (Capture hw) -> IO (Either String (Digest, Digest))
receipts hw units = do
  Just path <- getEnv "IDRIS_LLVM_GPU_BUILD_RECEIPT"
    | Nothing => pure (Left "missing IDRIS_LLVM_GPU_BUILD_RECEIPT")
  Right receipt <- runEitherT (readArtifact path Nothing) | Left _ => pure (Left "unreadable GPU build receipt")
  False <- (== 0) <$> rawSize receipt | True => pure (Left "empty GPU build receipt")
  (Right (), req) <- withRaw (\_, h => requests hw h units)
    | (Left e, _) => pure (Left e)
  build <- hashRawSlices [!(wholeBuffer receipt)]
  pure (Right (req,build))
