-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Kernels
import Main
import Array.Device
import Array.Device.Graph
import Array.Device.TensorOps
import Data.DPair
import Data.Vect
import System
import UOp.Arena
import UOp.Emit.Metal
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Apply
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types
%default total

quotients : FnGraph
quotients = arrayKernel "ratios" (FixedRows 4) [(TLArray 1 TF32, Borrow), (TLArray 1 TF32, Borrow),
                                                (TLArray 1 TF32, Unique)] $ \[xs,ys,out],n => do
  (r ** i) <- gridAxis
  x <- emitLoad TF32 r xs i.counter
  y <- emitLoad TF32 r ys i.counter
  q <- emitAlu AluFDiv TF32 r [x,y]
  b <- convertFloat CastNumNarrow DtBF16 r q
  put <- emitStore r out i.counter !(convertFloat CastNumWiden DtF32 r b)
  globalRange rootId r n i [x,y,put] []

plan : IncomingSources -> FnGraph -> List LaunchArg -> IO (Either String (GpuArtifact (ProfMetal MetalM2)))
plan origins graph args = do
  let p = ProfMetal MetalM2
      order = Grid p ReqElement fpContractStrict
      input = generalKernel graph
  Right (Element src rights) <- origins order graph | Left err => pure (Left err)
  pure $ do
    Element kernel issued <- mapFst show (verifySource order input src (fst rights) (snd rights))
    Element spec _ <- mapFst show (planGpuKernel p ReqElement kernel fpContractStrict (snd issued))
    bound <- mapFst show (bindLaunch spec args)
    (\(Element img _) => img) <$> mapFst show (authorizeLaunch bound)

emitCases : IncomingSources -> List (FnGraph, List LaunchArg) -> IO (Either String String)
emitCases origins cs = do
  Right arts <- sequence <$> traverse (uncurry (plan origins)) cs | Left err => pure (Left err)
  pure $ map (\m => m.metalSource) (mapFst show (emitMetal {p = ProfMetal MetalM2} arts))

buf : Nat -> ParamAccess -> Nat -> LaunchArg
buf slot access elems = BufferArg slot access (TLArray 1 TF32) (elems * 4)

main : IncomingSources -> IO ()
main origins = do
  checkViews
  let conv = \nm,w,c,o,k => (directConv2dBiasActGraph nm 1 w c o 1 k 0 0 1 1 ActLinear,
                             [buf 0 ParamReadOnly (w * c), buf 1 ParamReadOnly (k * c * o), buf 2 ParamReadOnly o, buf 3 ParamReadWrite (w * o)])
      up = \nm,c,o,s => (directConvTranspose2dBiasConcatGraph nm 1 1 1 1 c o s,
                         [buf 0 ParamReadOnly c, buf 1 ParamReadOnly (c * o), buf 2 ParamReadOnly o, buf 3 ParamReadOnly s, buf 4 ParamReadWrite (o + s)])
      ba = \nm,act => (biasActGraph nm 1 2 act, [buf 0 ParamReadOnly 2, buf 1 ParamReadOnly 2, buf 2 ParamReadWrite 2])
      cases = [conv "simple" 1 1 1 1, conv "pair" 2 1 2 1, conv "ordered" 3 8 2 2,
               conv "narrow" 1 1 4 1, up "reverse" 1 1 0, up "skip" 1 1 1, up "wide" 2 33 0, conv "empty" 1 0 1 1,
               ba "relu" ActRelu, ba "clamp" ActReluClamp01,
               (quotients, [buf 0 ParamReadOnly 4, buf 1 ParamReadOnly 4, buf 2 ParamReadWrite 4])]
  emitCases origins cases >>= either die putStr
