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
weightsFile : String -> String -> IO (Either String (String, Block))
weightsFile dir path = do
  False <- pure (path == "" || Data.String.isPrefixOf "/" path || Data.String.isInfixOf "\0" path ||
                 any (== "..") (Data.String.split (== '/') path))
    | True => pure (Left "invalid safetensors path")
  let file = dir ++ "/" ++ path
  Right buf <- createBufferFromFile file | Left _ => pure (Left ("cannot read weights " ++ file))
  n <- rawSize buf
  True <- pure (n >= 8) | False => pure (Left "truncated weights file")
  key <- hashRawSlices [!(wholeBuffer buf)]
  pure (Right (file, byte 6 <+> label path <+> extent (cast n) <+> digest key))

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
receipts : (hw : HwTarget) -> List (Capture hw) -> IO (Either String (Digest, Digest, String))
receipts hw units = do
  Just path <- getEnv "IDRIS_LLVM_GPU_BUILD_RECEIPT"
    | Nothing => pure (Left "missing IDRIS_LLVM_GPU_BUILD_RECEIPT")
  Right receipt <- runEitherT (readArtifact path Nothing) | Left _ => pure (Left "unreadable GPU build receipt")
  False <- (== 0) <$> rawSize receipt | True => pure (Left "empty GPU build receipt")
  (Right (), req) <- withRaw (\_, h => requests hw h units)
    | (Left e, _) => pure (Left e)
  build <- hashRawSlices [!(wholeBuffer receipt)]
  pure (Right (req,build,path))

-- Each section owns a bounded cursor. A successful decode consumes every byte.
record PlanCursor where
  constructor MkPlanCursor
  buf : Buffer
  pos, end : Nat

Decode : Type -> Type
Decode = StateT PlanCursor (EitherT BatchError IO)

invalid : String -> Decode a
invalid = lift . left . BatchInvalidPlan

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
section name n decode = do
  (buf, off) <- reserve n
  let start = cast {to = Nat} off
  (c, result) <- lift (runStateT (MkPlanCursor buf start (start + n)) decode)
  require (c.pos == c.end) ("trailing bytes in " ++ name ++ " section")
  pure result

readByte : Decode Bits8
readByte = do (buf, off) <- reserve 1; getBits8 buf off

readU32LE : Decode Bits32
readU32LE = do (buf, off) <- reserve 4; getBits32 buf off

readU64LE : Decode Bits64
readU64LE = do (buf, off) <- reserve 8; getBits64 buf off

readSize : Decode Nat
readSize = do
  n <- readU64LE
  require (n <= 9223372036854775807) "size exceeds i64"
  pure (cast n)

readCount : Decode Nat
readCount = cast <$> readU32LE

readKey : Decode Digest
readKey = do
  (buf, off) <- reserve 32
  Just key <- readDigest buf off | Nothing => invalid "truncated digest"
  pure key

readLabel : Decode String
readLabel = do
  n <- readCount
  require (n /= 0) "invalid label length"
  (buf, off) <- reserve n
  go buf off n []
  where
    go : Buffer -> Int -> Nat -> List Char -> Decode String
    go _ _ Z chars = pure (pack (reverse chars))
    go buf off (S n) chars = do
      b <- getBits8 buf off
      require (b /= 0) "NUL byte in label"
      go buf (off + 1) n (chr (cast b) :: chars)

readProfile : Decode GpuProfileId
readProfile = do
  tgt <- readByte
  prof <- readByte
  lang <- readByte
  case filter (\p => gpuTargetCode p == tgt && gpuProfileCode p == prof && gpuLanguageCode p == lang) allGpuProfiles of
    [p] => pure p
    _ => invalid "unknown or mismatched GPU profile/target/language tuple"

-- This order is the dispatch ABI. Allocation and view records can be
-- permuted, so resolve each level before consuming its references.
export
addZeroInputs : List String
addZeroInputs = ["opTag", "intWidth", "lhsRow", "rhsRow", "isZeroInt"]

record Columns where
  constructor Ordered
  inputs : List Nat
  output : Nat

-- Reading exactly one slot per expected column and resolving all distinct
-- columns also rejects duplicates, missing columns and out-of-range slots.
readColumns : (Nat -> Decode a) -> Decode (List a)
readColumns read = do
  n <- readCount
  require (n == S (length addZeroInputs)) "wrong number of add-zero columns"
  traverse read [0 .. pred n]

readAlloc : Nat -> Decode (String, (Nat, Nat))
readAlloc idx = do
  name <- readLabel
  role <- readByte
  bytes <- readSize
  align <- readU64LE
  backing <- readByte
  let expected : (Bits8, Bits8) = if name == "out" then (4, 1) else (3, 2)
  require ((role, backing) == expected && align > 0 && align <= 9223372036854775807 &&
           (align .&. (align - 1)) == 0) ("invalid allocation: " ++ name)
  pure (name, (idx, bytes))

decodeAddZeroAllocs : Decode (Nat, Columns)
decodeAddZeroAllocs = do
  _ <- readLabel
  allocs <- readColumns readAlloc
  Just (out, bytes) <- pure (lookup "out" allocs) | Nothing => invalid "missing 'out' allocation"
  let rows = div bytes 4
  require (rows /= 0 && rows < 2147483647 && mod bytes 4 == 0) "invalid 'out' allocation"
  ins <- for addZeroInputs $ \name => do
    Just (idx, len) <- pure (lookup name allocs) | Nothing => invalid ("missing allocation: " ++ name)
    require (len == S rows * 4) "add-zero input allocations mismatch 'out' row count"
    pure idx
  pure (rows, Ordered ins out)

decodeAddZeroViews : Nat -> Columns -> Decode Columns
decodeAddZeroViews rowCount allocs = do
  views <- readColumns $ \idx => do
    _ <- readLabel
    owner <- readCount
    dtype <- readByte
    trans <- readByte
    access <- readByte
    rank <- readCount
    offset <- readSize
    rows <- readSize
    cols <- readSize
    rs <- readSize
    cs <- readSize
    let expected : (Bits8, Nat) = if owner == allocs.output then (2, rowCount) else (1, S rowCount)
    require (dtype == 6 && trans == 0 && rank == 2 && offset == 0 && cols == 1 &&
             rs == 4 && cs == 4 && (access, rows) == expected) "invalid add-zero view"
    pure (owner, idx)
  let resolve : Nat -> Decode Nat
      resolve i = maybe (invalid "missing add-zero allocation view") pure (lookup i views)
  Ordered <$> traverse resolve allocs.inputs <*> resolve allocs.output

parameter : Bits8 -> Bits8 -> Bits8 -> Decode ()
parameter kind dtype access = do
  k <- readByte
  t <- readByte
  a <- readByte
  _ <- readSize
  require ((k, t, a) == (kind, dtype, access)) "invalid add-zero parameter"

decodeAddZeroProgram : GpuProfileId -> Bits64 -> Decode FpContract
decodeAddZeroProgram profile features = do
  require (!readCount == 1) "expected exactly 1 program"
  _ <- readLabel
  advertised <- readKey
  n <- readSize
  require (n /= 0) "invalid program code length"
  (buf, off) <- reserve n
  Just code <- slice buf off (cast n) | Nothing => invalid "cannot slice program code"
  require (!(hashRawSlices [code]) == advertised) "program code digest mismatch"
  Just grant <- fpFromCode <$> readByte | Nothing => invalid "invalid fp contract byte"
  flags <- readU64LE
  sched <- readLabel
  simd <- readCount
  _ <- readSize
  _ <- readSize
  regs <- readU32LE
  params <- readCount
  let regsOk = case profile of
                 ProfMetal _ => regs == 0
                 ProfPtx _ => regs >= 1 && regs <= 255
  require (flags == features && sched == "element_1d" && simd == (gpuLimits profile).group.subgroupWidth &&
           regsOk && params == S (S (length addZeroInputs))) "program metadata mismatch"
  traverse_ (\_ => parameter 1 6 1) addZeroInputs
  parameter 1 6 2
  parameter 2 5 0
  pure grant

decodeAddZeroDispatch : Nat -> Columns -> Decode ()
decodeAddZeroDispatch rows views = do
  extents <- readCount
  kernels <- readCount
  require (extents == 0 && kernels == 1) "expected 0 extents and exactly 1 dispatch"
  _ <- readLabel
  prog <- readCount
  mode <- readByte
  deps <- readCount
  require (prog == 0 && mode == 1 && deps == 0) "invalid add-zero dispatch header"
  for_ (replicate 3 ()) $ \_ => do
    require (!readByte == 1) "expected static grid rule in indexed add-zero plan"
    ignore readSize
  for_ (replicate 3 ()) $ \_ => do
    require (!readU32LE /= 0) "zero threadgroup dimension"
  for_ (views.inputs ++ [views.output]) $ \idx => do
    require (!readCount == idx) "wrong add-zero column binding"
  require (!readU64LE == cast rows) "indexed dispatch row count differs from output allocation"
  require (!readByte == 1) "invalid dispatch section terminator"

decodeAddZeroResults : Columns -> Decode ()
decodeAddZeroResults views = do
  require (!readCount == 1) "expected exactly 1 exported output"
  output <- readCount
  flag <- readByte
  checks <- readCount
  require (output == views.output && flag == 1 && checks == 0) "invalid results section"

decodePlan : Buffer -> Int -> String -> Decode InstalledPlanPin
decodePlan buf len destination = do
  magic <- readU64LE
  totalLen <- readSize
  require (magic == 0x0000000250555047 && totalLen == cast len) "invalid GPUP magic, version, or length"
  allocLen <- readSize
  viewLen <- readSize
  progLen <- readSize
  runLen <- readSize
  resultLen <- readSize
  require (176 + allocLen + viewLen + progLen + runLen + resultLen == totalLen)
          "GPUP section sizes do not sum to payload length"
  profile <- readProfile
  pad <- readByte
  wv <- readU32LE
  feats <- readU64LE
  credits <- readU64LE
  require (pad == 0 && wv == cast wireVersion && credits == 1)
          "invalid GPUP header pad, wireVersion, or credits"
  req <- readKey
  build <- readKey
  plan <- readKey
  Just first <- slice buf 0 144 | Nothing => invalid "cannot slice header"
  Just rest <- slice buf 176 (len - 176) | Nothing => invalid "cannot slice payload"
  unless (!(hashRawSlices [first, rest]) == plan) (lift (left (BatchBadDigest PlanDigest)))
  (rows, allocs) <- section "allocations" allocLen decodeAddZeroAllocs
  views <- section "views" viewLen (decodeAddZeroViews rows allocs)
  grant <- section "programs" progLen (decodeAddZeroProgram profile feats)
  section "dispatch" runLen (decodeAddZeroDispatch rows views)
  section "results" resultLen (decodeAddZeroResults views)
  let Right pin = verifyInstalledPlanPin profile grant (toHex plan) (toHex req) (toHex build) 1 rows
                    (expectedAddZeroH2dBytes rows) (expectedAddZeroD2hBytes rows) destination
        | Left err => lift (left err)
  pure pin

||| Bind the exact plan bytes and commit destination after resolving all columns.
export
decodeInstalledAddZeroPlanBuffer :
  (buf : Buffer) -> (destination : String) -> IO (Either BatchError InstalledPlanPin)
decodeInstalledAddZeroPlanBuffer buf destination = do
  len <- rawSize buf
  if len < 176 then pure (Left (BatchInvalidPlan "truncated GPUP header"))
    else runEitherT (evalStateT (MkPlanCursor buf 0 (cast len)) (decodePlan buf len destination))

||| Preflight and read an installed `plan.gpup` file through `UOp.Emit.Delivery`,
||| then decode and bind it to `destination`.
export
readInstalledAddZeroPlan :
  (planPath : String) -> (destination : String) -> IO (Either BatchError InstalledPlanPin)
readInstalledAddZeroPlan planPath destination = do
  Right buf <- runEitherT (preflightPath "plan.gpup must not be a symlink" planPath >> readArtifact planPath Nothing)
    | Left err => pure (Left (BatchInvalidPlan (show err)))
  decodeInstalledAddZeroPlanBuffer buf destination
