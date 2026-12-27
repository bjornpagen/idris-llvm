-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Explicit device kernels for packed E2M1 gather. Width, order and
||| ownership come from the graph constructors, including the unfused cost
||| control. Both routes reduce the same balanced tree of eight terms.
module LowerUirm

import Array.Core
import Array.Gpu
import Array.Device
import Array.Device.Graph
import Array.Device.GpuPlan
import Data.Bits
import Data.DPair
import Data.Fin
import Data.List
import Data.SortedMap as SM
import Data.String
import Data.Vect
import EvalF32
import System
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.PTX
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

wordT : Ty
wordT = TInt W32 Unsigned

readPort : Ty -> BuildM BlockArg
readPort t = blockParam (TLArray 1 t) Borrow

writePort : BuildM BlockArg
writePort = blockParam (TLArray 1 TF32) Unique

-- The 4-bit sign is applied after computing the magnitude to retain -0.
unpackLane : RegionId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
unpackLane r word scale start = do
  bit <- emitU32 1 r
  u <- emitAlu AluShrU wordT r [word,start]
  mag <- emitAlu AluAnd wordT r [u,!(emitU32 7 r)]
  e <- emitAlu AluShrU wordT r [mag,bit]
  sign <- emitAlu AluAnd wordT r [u,!(emitU32 8 r)]
  neg <- emitAlu AluNe TBool r [sign,!(emitU32 0 r)]
  mant <- emitAlu AluAnd wordT r [mag,bit]
  has <- emitAlu AluMin wordT r [bit,e]
  sig <- emitAlu AluOr wordT r [mant, !(emitAlu AluShlU wordT r [has,bit])]
  twice <- emitAlu AluShlU wordT r [sig,!(emitAlu AluSub wordT r [e,has])]
  x <- emitAlu AluFMul TF32 r [!(emitCast CastUIToFP TF32 r twice),!(emitFloatBits TF32 0x3fe0000000000000 r)]
  y <- emitWhere TF32 r neg !(emitAlu AluFNeg TF32 r [x]) x
  emitAlu AluFMul TF32 r [y,scale]

data Inputs = Packed BlockArg BlockArg BlockArg | Materialized BlockArg

offset : RegionId -> UOpId -> UOpId -> UOpId -> UOpId -> BuildM UOpId
offset r buf i width j = emitLoad TF32 r buf !(rowIndex r i width j)

gather : RegionId -> BlockArg -> UOpId -> BuildM (UOpId,UOpId)
gather r idx i = do
  raw <- emitLoad i32T r idx.argId i
  pure (raw,!(emitCast CastSExt i64T r raw))

wordPair : RegionId -> BlockArg -> BlockArg -> UOpId -> UOpId -> UOpId -> UOpId -> BuildM (UOpId,UOpId)
wordPair r w s row k words blocks = do
  ix <- rowIndex r row words k
  b <- emitAlu AluEuclidDiv i64T r [k,!(emitI64 2 r)]
  a <- emitLoad wordT r w.argId ix
  scale <- offset r s.argId row blocks b
  pure (a,scale)

wordTerms : RegionId -> Inputs -> UOpId -> UOpId -> UOpId -> UOpId -> BuildM (List UOpId,Vect 8 UOpId)
wordTerms r lhs i k width blocks = case lhs of
  Packed w s ids => do
    (key,row) <- gather r ids i
    (x,a) <- wordPair r w s row k width blocks
    xs <- traverse (\j => unpackLane r x a !(emitU32 (4*j) r)) [0,1,2,3,4,5,6,7]
    pure ([key,x,a],xs)
  Materialized tmp => do
    start <- emitAlu AluMul i64T r [!(rowIndex r i width k), !(emitI64 8 r)]
    xs <- traverse (\j => emitLoad TF32 r tmp.argId !(emitAlu AluAdd i64T r [start,!(emitI64 j r)])) [0,1,2,3,4,5,6,7]
    pure (toList xs,xs)

-- A term can change sign at zero. Only an empty reduction begins at +0.
dot : RegionId -> Inputs -> BlockArg -> BlockArg -> UOpId -> UOpId -> Operand (TInt W64 Signed) -> UOpId ->
      BuildM (Operand TF32,RegionNode)
dot col lhs p s i j width blocks = do
  empty <- emitAlu AluEq TBool col [width.ref,!(emitI64 0 col)]
  z <- whereValue TF32 col empty !(emitFloatBits TF32 0 col) !(emitFloatBits TF32 f64NegZeroBits col)
  (r ** q) <- gridAxis
  (reads,xs) <- wordTerms r lhs i q.counter width.ref blocks
  (w,a) <- wordPair r p s j q.counter width.ref blocks
  [x0,x1,x2,x3,x4,x5,x6,x7] <- traverse (\(x,l) => do
    y <- unpackLane r w a !(emitU32 l r)
    emitAlu AluFMul TF32 r [x,y]) (zip xs [0,4,8,12,16,20,24,28])
  let add = \u,v => emitAlu AluFAdd TF32 r [u,v]
  lo <- add !(add x0 x1) !(add x2 x3)
  hi <- add !(add x4 x5) !(add x6 x7)
  totalWord <- aluValue AluFAdd TF32 r [lo,hi]
  emitReduce fpContractStrict AcAdd col width z r q (reads ++ [w,a]) totalWord

grid : List BlockArg -> UOpId -> UOpId ->
       (RegionId -> UOpId -> UOpId -> BuildM (List UOpId,List RegionNode)) -> BuildM (List RegionNode)
grid ports rows cols body = do
  (row ** i) <- gridAxis
  (col ** j) <- gridAxis
  (stores,bodies) <- body col i.counter j.counter
  (inner,nested) <- globalRange row col cols j stores bodies
  (outer,children) <- globalRange rootId row rows i [inner] nested
  pure (MkRegionNode rootId Nothing RgnFnBody ports [] [outer] !(emitUnitRet rootId) :: children)

projection : String -> BuildM Inputs -> FnGraph
projection name source = buildFnGraph name TUnit $ do
  lhs <- source
  let inputs : List BlockArg = case lhs of Packed x a ids => [x,a,ids]; Materialized tmp => [tmp]
  p <- readPort wordT
  s <- readPort TF32
  out <- writePort
  rows <- blockParam i64T Borrow
  cols <- blockParam i64T Borrow
  (k,width) <- typedParam i64T Borrow
  blocks <- blockParam i64T Borrow
  grid (inputs ++ [p,s,out,rows,cols,k,blocks]) rows.argId cols.argId $ \col,i,j => do
    (val,body) <- dot col lhs p s i j width blocks.argId
    st <- emitStore col out.argId !(rowIndex col i cols.argId j) val.ref
    pure ([val.ref,st],[body])

dequant : FnGraph
dequant = buildFnGraph "gemma_dequant_gather" TUnit $ do
  w <- readPort wordT
  s <- readPort TF32
  keys <- readPort i32T
  out <- writePort
  rows <- blockParam i64T Borrow
  hidden <- blockParam i64T Borrow
  words <- blockParam i64T Borrow
  blocks <- blockParam i64T Borrow
  grid [w,s,keys,out,rows,hidden,words,blocks] rows.argId hidden.argId $ \col,i,j => do
    (key,row) <- gather col keys i
    k <- emitAlu AluEuclidDiv i64T col [j,!(emitI64 8 col)]
    (x,a) <- wordPair col w s row k words.argId blocks.argId
    lane <- emitAlu AluAnd i64T col [j,!(emitI64 7 col)]
    l <- emitCast CastTrunc wordT col lane
    y <- unpackLane col x a !(emitAlu AluShlU wordT col [l,!(emitU32 2 col)])
    st <- emitStore col out.argId !(rowIndex col i hidden.argId j) y
    pure ([key,x,a,st],[])

scan : FnGraph
scan = buildFnGraph "scan_max_u32" TUnit $ do
  xs <- readPort wordT
  dst <- blockParam (TLArray 1 wordT) Unique
  (n,lim) <- typedParam i64T Borrow
  (z,seed) <- typedParam wordT Borrow
  (r ** q) <- gridAxis
  x <- loadValue wordT r xs.argId q.counter
  (v,body) <- emitReduce fpContractStrict AcMax rootId lim seed r q [x.ref] x
  store <- emitStore rootId dst.argId !(emitI64 0 rootId) v.ref
  pure [MkRegionNode rootId Nothing RgnFnBody [xs,dst,n,z] [] [v.ref,store] !(emitUnitRet rootId),body]

scanCases : Either String ()
scanCases = traverse_ check $ the (List (List Bits32,Bits32)) [([1,3],3), ([5,5,5,5],5), ([1,0xffffffff,2],0xffffffff), ([],0)]
  where
    check : (List Bits32, Bits32) -> Either String ()
    check (words,mx) = do
      let args : List F32Val = [FVArr 0,FVArr 1,FVBits W64 Signed (cast (length words)),FVBits W32 Unsigned 0]
      (_,mem) <- runFnF32 scan args (setU32Array 0 words (setU32Array 1 [55] emptyF32Mem))
      unless ((SM.lookup 1 mem.u32Arrs >>= SM.lookup 0) == Just mx) (Left "incorrect index maximum")

runF32EvalChecks : FnGraph -> FnGraph -> FnGraph -> Either String ()
runF32EvalChecks fusedFn dequantFn projFn = do
  -- Exact 2-row projection matching GemmaGather.idr main:
  -- V=4, M=2, N=3, H=16 (nWords=2, nBlks=1).
  -- Row 1: 0x76543210, 0xFEDCBA98 (all 16 E2M1 codes), ws = 1.5f (0x3FC00000)
  -- Row 3: 0x88888888, 0x88888888 (all -0.0),          ws = 1.0f (0x3F800000)
  -- P[0]: all +1.0 (0x22222222), ps = 1.0f (0x3F800000)
  -- P[1]: 0x97654321, 0x12345678, ps = -0.5f (0xBF000000)
  -- P[2]: all +1.0 (0x22222222), ps = 2.0f (0x40000000)
  let mem0 =
        setF32Array 6 (replicate 32 0) $
        setF32Array 5 (replicate 6 0) $
        setF32Array 4 [0x3F800000, 0xBF000000, 0x40000000] $
        setU32Array 3 [0x22222222, 0x22222222, 0x97654321, 0x12345678, 0x22222222, 0x22222222] $
        setU32Array 2 [1, 3] $
        setF32Array 1 [0x3F800000, 0x3FC00000, 0x3F800000, 0x3F800000] $
        setU32Array 0 [0, 0, 0x76543210, 0xFEDCBA98, 0, 0, 0x88888888, 0x88888888] $
        emptyF32Mem
      i64 : Integer -> F32Val
      i64 = FVBits W64 Signed
      fusedArgs : List F32Val
      fusedArgs = [FVArr 0, FVArr 1, FVArr 2, FVArr 3, FVArr 4, FVArr 5, i64 2,i64 3,i64 2,i64 1]
  (_, memF) <- runFnF32 fusedFn fusedArgs mem0
  let yFused = readF32Array 5 6 memF
      -- Expected bit-exact FP32 IEEE-754 patterns:
      -- y[0,0] = +0.0f (0x00000000)
      -- y[0,1] = -12.75f (0xC14C0000)
      -- y[0,2] = +0.0f (0x00000000)
      -- y[1,0] = -0.0f (0x80000000)  <-- exact negative zero!
      -- y[1,1] = +0.0f (0x00000000)  <-- P[1] has negative & positive nibbles with ps=-0.5 -> +0.0 & -0.0 -> +0.0!
      -- y[1,2] = -0.0f (0x80000000)  <-- exact negative zero!
      expected : List Bits32 = [0x00000000, 0xC14C0000, 0x00000000, 0x80000000, 0x00000000, 0x80000000]
  if yFused /= expected
    then Left ("EvalF32 fused 2-row bit mismatch: got " ++ show yFused ++ " expected " ++ show expected)
    else do
      let deqArgs : List F32Val = [FVArr 0, FVArr 1, FVArr 2, FVArr 6, i64 2,i64 16,i64 2,i64 1]
          projArgs : List F32Val
          projArgs = [FVArr 6, FVArr 3, FVArr 4, FVArr 5, i64 2,i64 3,i64 2,i64 1]
      (_, memD) <- runFnF32 dequantFn deqArgs mem0
      (_, memU) <- runFnF32 projFn projArgs memD
      let yUnfus = readF32Array 5 6 memU
      if yUnfus /= yFused
        then Left ("EvalF32 fused != unfused: fused=" ++ show yFused ++ " unfused=" ++ show yUnfus)
        else Right ()


-- Validate representative backing, exact I/O dimensions, dispatch geometry,
-- a stale index and a truncated weight buffer for the gather.
checked : IncomingSources -> (p : GpuProfileId) -> (FnGraph, List LaunchArg) -> IO (Either String (GpuArtifact p))
checked origins p (g, args) = do
  let input = generalKernel g
      order = Grid p ReqElement fpContractStrict
  Right (Element src rights) <- origins order g | Left err => pure (Left err)
  pure $ do
    Element vk issued <- mapFst show (verifySource order input src (fst rights) (snd rights))
    Element spec _ <- mapFst show (planGpuKernel p ReqElement vk fpContractStrict (snd issued))
    bound <- mapFst show (bindLaunch spec args)
    let DispatchRun {} = boundGrid bound | _ => Left "empty grid for nonempty projection"
    unless (launchBlockDims spec.launch == (16,16,1)) (Left "unexpected block geometry")
    (\(Element image _) => image) <$> mapFst show (authorizeLaunch bound)

plans : IncomingSources -> (p : GpuProfileId) -> (f, d, t : FnGraph) -> IO (Either String ())
plans origins p f d t = do
  let ro = \key,ty,len => BufferArg key ParamReadOnly (TLArray 1 ty) (len * 4)
      rw = \key,len => BufferArg key ParamReadWrite (TLArray 1 TF32) (len * 4)
      idx = \row => IndexArg W32 3 (Array.Core.tabulate [<2] (\[<i] => if i == 0 then 1 else row))
      arg = IntArg W64 Signed
      tail : List LaunchArg
      tail = [arg 2,arg 3,arg 2,arg 1]
      weights : Nat -> Nat -> List LaunchArg
      weights = \words,row => [ro 1 wordT words,ro 2 TF32 4,idx row]
      rhs : List LaunchArg
      rhs = [ro 4 wordT 6,ro 5 TF32 3,rw 6 6] ++ tail
  Right x <- checked origins p (f, weights 8 3 ++ rhs) | Left err => pure (Left err)
  Right y <- checked origins p (d, weights 8 3 ++ [rw 7 32, arg 2, arg 16, arg 2, arg 1]) | Left err => pure (Left err)
  Right z <- checked origins p (t, ro 7 TF32 32 :: rhs) | Left err => pure (Left err)
  pure $ do
    Left (PlanStorageError _) <- pure (bindLaunch (artifactSpec x) (weights 8 4 ++ rhs)) | _ => Left "accepted stale index"
    Left (PlanStorageError _) <- pure (bindLaunch (artifactSpec x) (weights 7 3 ++ rhs)) | _ => Left "accepted short backing"
    -- Target and entry diagnostics stay in memory. Only a GPUP can be submitted.
    case p of
      ProfMetal tier => emitKernelBatch show (\a => launchCode (ProfMetal tier) a $> ()) [x,y,z] $> ()
      ProfPtx tier => do
        program <- mapFst show (emitPTX tier [x,y,z])
        let rows = map trim (lines program.ptxSource)
        unless (elem (".target " ++ ptxArch tier) rows &&
                length (filter (isPrefixOf ".visible .entry ") rows) == 3) $
          Left ("unexpected PTX target or entry inventory " ++ ptxArch tier)

compile : IncomingSources -> IO (Either String ())
compile origins = do
  let f = projection "gemma_gather_proj_fused" [| Packed (readPort wordT) (readPort TF32) (readPort i32T) |]
      t = projection "gemma_project_from_temp" (Materialized <$> readPort TF32)
      raw = kernelModule f [dequant,t]
  Right (fused, deq, temp) <- pure $ do
    scanCases
    restored <- mapFst show (decodeModule (encodeModule raw))
    unless (restored == raw) (Left "wire roundtrip changed the projection")
    let [fused,deq,temp] = restored.fns | _ => Left "missing graph"
    runF32EvalChecks fused deq temp
    Right (fused, deq, temp)
    | Left err => pure (Left err)
  let go : List GpuProfileId -> IO (Either String ())
      go [] = pure (Right ())
      go (p :: ps) = do
        Right () <- mapFst (\e => show p ++ " " ++ e) <$> plans origins p fused deq temp
          | Left err => pure (Left err)
        go ps
  go allGpuProfiles

export
main : IncomingSources -> IO ()
main origins = do
  Right () <- compile origins | Left err => die err
  putStrLn "PASS strict fused + materialized, signed zero, 4 index scans, stale and truncated backing refusals"
