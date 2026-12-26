-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Kernels
import Main
import Array.Device.Graph
import Array.Device.TensorOps
import Data.Vect
import System
import UOp.Arena
import UOp.Emit.Metal
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Contraction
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

plan : FnGraph -> Either String (GpuKernelSpec (ProfMetal MetalM2))
plan graph = do
  kernel <- mapFst show (verifyKernel (gpuProfileTarget (ProfMetal MetalM2)) graph)
  mapFst show (planGpuKernel (ProfMetal MetalM2) ReqElement kernel)

main : IO ()
main = do
  checkViews
  let conv = \nm,w,c,o,k => directConv2dBiasActGraph nm 1 w c o 1 k 0 0 1 1 ActLinear
      up = \nm,c,o,s => directConvTranspose2dBiasConcatGraph nm 1 1 1 1 c o s
      cases = [conv "simple" 1 1 1 1, conv "pair" 2 1 2 1, conv "ordered" 3 8 2 2,
               conv "narrow" 1 1 4 1, up "reverse" 1 1 0, up "skip" 1 1 1, up "wide" 2 33 0, conv "empty" 1 0 1 1,
               biasActGraph "relu" 1 2 ActRelu, biasActGraph "clamp" 1 2 ActReluClamp01, quotients]
  either die putStr (traverse plan cases >>= mapFst show . emitMetal)
