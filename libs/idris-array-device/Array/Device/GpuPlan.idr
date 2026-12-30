-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The encoder measures and writes the same fragments. Code stays in the
||| final buffer while hashing, so the executable bytes cannot be substituted.
module Array.Device.GpuPlan

import Control.Monad.Either
import Control.Monad.State
import Data.Bits
import Data.Buffer
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Front
import Hash.KT128
import Hash.KT128.Raw
import System
import System.File
import UOp.Arena
import UOp.Emit.Delivery
import UOp.Emit.Error
import UOp.Emit.GpuBatch
import UOp.Emit.Metal
import UOp.Emit.PTX
import UOp.ExtSym
import Front.Request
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

export byte : Bits8 -> Block; byte x = Put 1 (\b, i => setBits8 b i x $> True)
export count32 : Nat -> Block
count32 x = if x > 4294967295 then Invalid "count exceeds u32" else Put 4 (\b, i => setBits32 b i (cast x) $> True)
export word64 : Bits64 -> Block; word64 x = Put 8 (\b, i => setBits64 b i x $> True)
export extent : Nat -> Block
extent x = if x > 9223372036854775807 then Invalid "extent exceeds i64" else word64 (cast x)
export table : (a -> Block) -> List a -> Block; table f xs = count32 (length xs) <+> foldMap f xs
export label : String -> Block
label s = let n = cast {to = Nat} (stringByteLength s) in
  if n == 0 || isInfixOf "\0" s then Invalid "empty or NUL label" else count32 n <+> Put n (\b, i => setString b i s $> True)
export digest : Digest -> Block; digest d = Put 32 (\b, i => writeDigest b i d)
export size : Nat -> Block -> Block; size _ (Invalid e) = Invalid e; size extra (Put n _) = extent (extra + n)

export
weightsFile : String -> String -> IO (Either String (String, Block))
weightsFile dir path = do
  False <- pure (path == "" || isPrefixOf "/" path || isInfixOf "\0" path || any (== "..") (split (== '/') path))
    | True => pure (Left "invalid safetensors path")
  let file = dir ++ "/" ++ path
  Right buf <- createBufferFromFile file | Left _ => pure (Left ("cannot read weights " ++ file))
  n <- rawSize buf
  if n < 8
    then pure (Left "truncated weights file")
    else hashRawSlices [!(wholeBuffer buf)] >>= \key => pure (Right (file, byte 6 <+> label path <+> extent (cast n) <+> digest key))

codeBytes : String -> Block
codeBytes src = let n = stringByteLength src in
  if n <= 0 || isInfixOf "\0" src then Invalid "empty or NUL kernel"
  else Put (40 + cast n) $ \b, i => do
    setBits64 b (i + 32) (cast n); setString b (i + 40) src
    maybe (pure False) (\bytes => writeDigest b i !(hashRawSlices [bytes])) !(slice b (i + 40) n)

export
data Shader : (0 p : GpuProfileId) -> (0 image : GpuArtifact p) -> Type where
  MSL : {0 t : MetalTier} -> {0 a : GpuArtifact (ProfMetal t)} -> MetalSource (ProfMetal t) [a] -> Shader (ProfMetal t) a
  PTX : {0 t : PtxTier} -> {0 a : GpuArtifact (ProfPtx t)} -> PtxEmitResult t [a] -> Shader (ProfPtx t) a

export launchCode : (p : GpuProfileId) -> (a : GpuArtifact p) -> Either String (Shader p a)
launchCode (ProfMetal tier) a = MSL <$> mapFst show (emitMetal {p = ProfMetal tier} [a])
launchCode (ProfPtx tier) a   = PTX <$> mapFst show (emitPTX tier [a])

export shaderBytes : Shader p a -> Block
shaderBytes (MSL u) = codeBytes u.metalSource; shaderBytes (PTX u) = codeBytes u.ptxSource

export registerLimit : Shader p a -> Nat
registerLimit (MSL _) = 0; registerLimit (PTX u) = (singleBinding u).maxRegsPerThread

export
materialize : Block -> IO (Either String Buffer)
materialize (Invalid e) = pure (Left e)
materialize (Put n write) =
  if n > 9223372036854775807 then pure (Left "plan length overflow") else do
    Just buf <- newBuffer (cast n) | Nothing => pure (Left "plan allocation failed")
    True <- write buf 0 | False => pure (Left "invalid digest range")
    pure (Right buf)

public export
Capture : HwTarget -> Type
Capture hw = SourceGraph hw UOp.ExtSym.noImports

streamBufCap : Int; streamBufCap = 65536

flushSlice : RawStream s -> Buffer -> Int -> EitherT String IO ()
flushSlice _ _ 0 = pure ()
flushSlice stream buf n = maybe (left "invalid stream buffer slice") (liftIO . updateRaw stream) !(liftIO (slice buf 0 n))

feedBytes : RawStream s -> Buffer -> Int -> List Bits8 -> EitherT String IO Int
feedBytes _ _ pos [] = pure pos
feedBytes stream buf pos (b :: bs) = do
  liftIO (setBits8 buf pos b)
  let next = pos + 1
  if next == streamBufCap then flushSlice stream buf next *> feedBytes stream buf 0 bs else feedBytes stream buf next bs

requests : (hw : HwTarget) -> RawStream s -> List (Capture hw) -> IO (Either String ())
requests _ _ [] = pure (Right ())
requests hw stream units = do
  Just buf <- newBuffer streamBufCap | Nothing => pure (Left "stream buffer allocation failed")
  runEitherT $ for_ units $ \src => do
    let n = requestByteLength hw src
    when (n > 9223372036854775807) (left "extent exceeds i64")
    liftIO (setBits64 buf 0 (cast n))
    flushSlice stream buf 8
    feedRequestChunks (\chunk => feedBytes stream buf 0 chunk >>= flushSlice stream buf) hw src

export
receipts : (hw : HwTarget) -> List (Capture hw) -> IO (Either String (Digest, Digest, String))
receipts hw units = do
  Just path <- getEnv "IDRIS_LLVM_GPU_BUILD_RECEIPT" | Nothing => pure (Left "missing IDRIS_LLVM_GPU_BUILD_RECEIPT")
  Right receipt <- runEitherT (readArtifact path Nothing) | Left _ => pure (Left "unreadable GPU build receipt")
  False <- (== 0) <$> rawSize receipt | True => pure (Left "empty GPU build receipt")
  (Right (), req) <- withRaw (\_, h => requests hw h units) | (Left e, _) => pure (Left e)
  pure (Right (req, !(hashRawSlices [!(wholeBuffer receipt)]), path))

record PlanCursor where
  constructor MkPlanCursor
  buf : Buffer
  pos, end : Nat
Decode : Type -> Type; Decode = StateT PlanCursor (EitherT BatchError IO)
invalid : String -> Decode a; invalid = lift . left . BatchInvalidPlan
require : Bool -> String -> Decode ()
require ok msg = unless ok (invalid msg)

reserve : Nat -> Decode (Buffer, Int)
reserve n = do
  c <- get
  let next = c.pos + n
  require (next <= c.end) "unexpected EOF"
  put ({ pos := next } c)
  pure (c.buf, cast c.pos)

section : String -> Nat -> Decode a -> Decode a
section name n dec = do
  (buf, off) <- reserve n; let start = cast {to = Nat} off
  (c, res) <- lift (runStateT (MkPlanCursor buf start (start + n)) dec)
  require (c.pos == c.end) ("trailing bytes in " ++ name ++ " section"); pure res

readByte : Decode Bits8; readByte = reserve 1 >>= uncurry getBits8
readU32LE : Decode Bits32; readU32LE = reserve 4 >>= uncurry getBits32
readU64LE : Decode Bits64; readU64LE = reserve 8 >>= uncurry getBits64
readCount : Decode Nat; readCount = cast <$> readU32LE
readSize : Decode Nat
readSize = readU64LE >>= \n => require (n <= 9223372036854775807) "size exceeds i64" $> cast n
readKey : Decode Digest
readKey = reserve 32 >>= uncurry readDigest >>= maybe (invalid "truncated digest") pure

readLabel : Decode String
readLabel = do
  n <- readCount; require (n /= 0) "invalid label length"
  (buf, off) <- reserve n
  bs <- traverse (\i => getBits8 buf (off + cast i)) [0 .. pred n]
  require (all (/= 0) bs) "NUL byte in label"
  pure (pack (map (chr . cast) bs))

readProfile : Decode GpuProfileId
readProfile = do
  (tgt, prof, lang) <- [| (,,) readByte readByte readByte |]
  case filter (\p => (gpuTargetCode p, gpuProfileCode p, gpuLanguageCode p) == (tgt, prof, lang)) allGpuProfiles of
    [p] => pure p; _ => invalid "unknown or mismatched GPU profile/target/language tuple"

export addZeroInputs : List String
addZeroInputs = ["opTag", "intWidth", "lhsRow", "rhsRow", "isZeroInt"]

record Columns where
  constructor Ordered
  inputs : List Nat
  output : Nat

readColumns : (Nat -> Decode a) -> Decode (List a)
readColumns rd = readCount >>= \n => require (n == S (length addZeroInputs)) "wrong number of add-zero columns" *> traverse rd [0 .. pred n]

decodeAddZeroAllocs : Decode (Nat, Columns)
decodeAddZeroAllocs = do
  _ <- readLabel
  allocs <- readColumns $ \idx => do
    name <- readLabel; role <- readByte; bytes <- readSize; align <- readU64LE; backing <- readByte
    let exp = if name == "out" then (the Bits8 4, the Bits8 1) else (3, 2)
    require ((role, backing) == exp && align > 0 && align <= 9223372036854775807 && (align .&. (align - 1)) == 0) ("invalid allocation: " ++ name)
    pure (name, (idx, bytes))
  Just (out, bytes) <- pure (lookup "out" allocs) | Nothing => invalid "missing 'out' allocation"
  let rows = div bytes 4
  require (rows /= 0 && rows < 2147483647 && mod bytes 4 == 0) "invalid 'out' allocation"
  ins <- for addZeroInputs $ \name => do
    Just (idx, len) <- pure (lookup name allocs) | Nothing => invalid ("missing allocation: " ++ name)
    require (len == S rows * 4) "add-zero input allocations mismatch 'out' row count" $> idx
  pure (rows, Ordered ins out)

decodeAddZeroViews : Nat -> Columns -> Decode Columns
decodeAddZeroViews rowCount allocs = do
  views <- readColumns $ \idx => do
    _ <- readLabel; owner <- readCount; (dt, tr, acc) <- [| (,,) readByte readByte readByte |]; rank <- readCount
    (off, rows, cols, rs, cs) <- [| (,,,,) readSize readSize readSize readSize readSize |]
    let exp = if owner == allocs.output then (the Bits8 2, rowCount) else (1, S rowCount)
    require (dt == 6 && tr == 0 && rank == 2 && off == 0 && cols == 1 && rs == 4 && cs == 4 && (acc, rows) == exp) "invalid add-zero view"
    pure (owner, idx)
  let resolve : Nat -> Decode Nat; resolve i = maybe (invalid "missing add-zero allocation view") pure (lookup i views)
  Ordered <$> traverse resolve allocs.inputs <*> resolve allocs.output

decodeAddZeroProgram : GpuProfileId -> Bits64 -> Decode FpContract
decodeAddZeroProgram profile features = do
  require (!readCount == 1) "expected exactly 1 program"; _ <- readLabel
  advertised <- readKey; n <- readSize; require (n /= 0) "invalid program code length"
  (buf, off) <- reserve n; Just code <- slice buf off (cast n) | Nothing => invalid "cannot slice program code"
  require (!(hashRawSlices [code]) == advertised) "program code digest mismatch"
  Just grant <- fpFromCode <$> readByte | Nothing => invalid "invalid fp contract byte"
  flags <- readU64LE; sched <- readLabel; simd <- readCount; _ <- readSize; _ <- readSize; regs <- readU32LE; params <- readCount
  let regsOk = case profile of ProfMetal _ => regs == 0; ProfPtx _ => regs >= 1 && regs <= 255
  require (flags == features && sched == "element_1d" && simd == (gpuLimits profile).group.subgroupWidth &&
           regsOk && params == S (S (length addZeroInputs))) "program metadata mismatch"
  let param : Bits8 -> Bits8 -> Bits8 -> Decode ()
      param k t a = [| (,,) readByte readByte readByte |] <* readSize >>= \got => require (got == (k, t, a)) "invalid add-zero parameter"
  traverse_ (\_ => param 1 6 1) addZeroInputs; param 1 6 2; param 2 5 0
  pure grant

decodeAddZeroDispatch : Nat -> Columns -> Decode ()
decodeAddZeroDispatch rows views = do
  (ext, k) <- [| (,) readCount readCount |]; require (ext == 0 && k == 1) "expected 0 extents and exactly 1 dispatch"
  _ <- readLabel; (prog, mode, deps) <- [| (,,) readCount readByte readCount |]
  require (prog == 0 && mode == 1 && deps == 0) "invalid add-zero dispatch header"
  traverse_ (\_ => require (!readByte == 1) "expected static grid rule in indexed add-zero plan" *> ignore readSize) [1..3]
  traverse_ (\_ => require (!readU32LE /= 0) "zero threadgroup dimension") [1..3]
  for_ (views.inputs ++ [views.output]) (\idx => require (!readCount == idx) "wrong add-zero column binding")
  require (!readU64LE == cast rows) "indexed dispatch row count differs from output allocation"
  require (!readByte == 1) "invalid dispatch section terminator"

decodePlan : Buffer -> Int -> String -> Decode InstalledPlanPin
decodePlan buf len destination = do
  magic <- readU64LE; totalLen <- readSize
  require (magic == 0x0000000250555047 && totalLen == cast len) "invalid GPUP magic, version, or length"
  (allocLen, viewLen, progLen, runLen, resultLen) <- [| (,,,,) readSize readSize readSize readSize readSize |]
  require (176 + allocLen + viewLen + progLen + runLen + resultLen == totalLen) "GPUP section sizes do not sum to payload length"
  profile <- readProfile; pad <- readByte; wv <- readU32LE; feats <- readU64LE; credits <- readU64LE
  require (pad == 0 && wv == cast wireVersion && credits == 1) "invalid GPUP header pad, wireVersion, or credits"
  (req, build, plan) <- [| (,,) readKey readKey readKey |]
  Just first <- slice buf 0 144 | Nothing => invalid "cannot slice header"
  Just rest <- slice buf 176 (len - 176) | Nothing => invalid "cannot slice payload"
  unless (!(hashRawSlices [first, rest]) == plan) (lift (left (BatchBadDigest PlanDigest)))
  (rows, allocs) <- section "allocations" allocLen decodeAddZeroAllocs
  views <- section "views" viewLen (decodeAddZeroViews rows allocs)
  grant <- section "programs" progLen (decodeAddZeroProgram profile feats)
  section "dispatch" runLen (decodeAddZeroDispatch rows views)
  section "results" resultLen $ do
    (nOut, out, flag, chk) <- [| (,,,) readCount readCount readByte readCount |]
    require (nOut == 1 && out == views.output && flag == 1 && chk == 0) "invalid results section"
  either (lift . left) pure (verifyInstalledPlanPin profile grant (toHex plan) (toHex req) (toHex build) 1 rows
    (expectedAddZeroH2dBytes rows) (expectedAddZeroD2hBytes rows) destination)

export
decodeInstalledAddZeroPlanBuffer : Buffer -> String -> IO (Either BatchError InstalledPlanPin)
decodeInstalledAddZeroPlanBuffer buf destination = do
  len <- rawSize buf
  if len < 176 then pure (Left (BatchInvalidPlan "truncated GPUP header"))
    else runEitherT (evalStateT (MkPlanCursor buf 0 (cast len)) (decodePlan buf len destination))

export
readInstalledAddZeroPlan : String -> String -> IO (Either BatchError InstalledPlanPin)
readInstalledAddZeroPlan planPath destination = do
  Right buf <- runEitherT (preflightPath "plan.gpup must not be a symlink" planPath >> readArtifact planPath Nothing)
    | Left err => pure (Left (BatchInvalidPlan (show err)))
  decodeInstalledAddZeroPlanBuffer buf destination
