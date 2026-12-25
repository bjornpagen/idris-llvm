-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Kernels
import Main
import Array.Device.TensorOps
import System
import UOp.Arena
import UOp.Emit.Metal
import UOp.Schedule.Contraction
import UOp.TargetProofs
%default total

plan : FnGraph -> Either String (GpuKernelSpec ProfMetalM2Max)
plan graph = do
  kernel <- verifyKernel (gpuProfileTarget ProfMetalM2Max) graph
  either (Left . show) Right (planGpuKernel ProfMetalM2Max ReqElement kernel)

main : IO ()
main = do
  checkViews
  let conv = \nm,w,c,o,k => directConv2dBiasActGraph nm 1 w c o 1 k 0 0 1 1 ActLinear
      up = \nm,c,o,s => directConvTranspose2dBiasConcatGraph nm 1 1 1 1 c o s
      cases = [conv "simple" 1 1 1 1, conv "pair" 2 1 2 1, conv "ordered" 3 8 2 2,
               conv "narrow" 1 1 4 1, up "reverse" 1 1 0, up "skip" 1 1 1, up "wide" 2 33 0,
               biasActGraph "relu" 1 2 ActRelu, biasActGraph "clamp" 1 2 ActReluClamp01]
  either die putStr (traverse plan cases >>= emitMetal)
