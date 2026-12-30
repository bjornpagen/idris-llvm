-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Kernels
import Main
import Array.Device
import Array.Device.Graph
import Array.Device.TensorOps
import Data.DPair
import Data.String
import Data.Vect
import Front
import System
import System.File
import UOp.Arena
import UOp.Emit.Metal
import UOp.Emit.Delivery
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

issueLaunch : (input : KernelSource) -> List LaunchArg -> (req : PlanRequest (ProfMetal MetalM2)) ->
              Translation (Grid (ProfMetal MetalM2) req UOp.Op.fpContractStrict) input ->
              Either String (GpuArtifact (ProfMetal MetalM2))
issueLaunch input args req (Element src rights) = do
  Element kernel issued <- mapFst show (verifySource (Grid (ProfMetal MetalM2) req fpContractStrict) input src (fst rights) (snd rights))
  Element spec _ <- mapFst show (planGpuKernel (ProfMetal MetalM2) req kernel fpContractStrict (snd issued))
  bound <- mapFst show (bindLaunch spec args)
  (\(Element img _) => img) <$> mapFst show (authorizeLaunch bound)

launch : GpuArtifact (ProfMetal MetalM2) -> Either String String
launch img = case boundGrid (artifactLaunch img) of
  DispatchEmpty => Left "expected a nonempty test dispatch"
  DispatchRun gx gy gz bx by bz => Right $
    unwords ((artifactSpec img).name :: map show [gx,gy,gz,bx,by,bz])

covering
emitCases : List (FnGraph, List LaunchArg) -> IO (Either String (String, List String))
emitCases cs = do
  Right cfg <- resolveProjectCheckerConfig | Left err => pure (Left (show err))
  Right issue <- checkedDagSource cfg "MetalPolicy.idr" "MetalPolicy" "schedule" (ProfMetal MetalM2)
    | Left err => pure (Left (show err))
  arts <- for cs $ \(graph, args) => do
    let input = generalKernel graph
    Right (req ** tr) <- issue input fpContractStrict | Left err => pure (Left (show err))
    pure (issueLaunch input args req tr)
  pure $ do
    ks <- sequence arts
    m <- mapFst show (emitMetal {p = ProfMetal MetalM2} ks)
    pure (m.metalSource, !(traverse launch ks))

buf : Nat -> ParamAccess -> Nat -> LaunchArg
buf slot access elems = BufferArg slot access (TLArray 1 TF32) (elems * 4)

covering
main : IO ()
main = do
  checkViews
  let conv = \nm,w,c,o,k => (directConv2dBiasActGraph nm 1 w c o 1 k 0 0 1 1 ActLinear,
                             [buf 0 ParamReadOnly (w * c), buf 1 ParamReadOnly (k * c * o), buf 2 ParamReadOnly o, buf 3 ParamReadWrite (w * o)])
      up = \nm,c,o,s => (directConvTranspose2dBiasConcatGraph nm 1 1 1 1 c o s,
                         [buf 0 ParamReadOnly c, buf 1 ParamReadOnly (c * o), buf 2 ParamReadOnly o] ++
                         if s == 0 then [buf 3 ParamReadWrite o]
                                   else [buf 3 ParamReadOnly s, buf 4 ParamReadWrite (o + s)])
      ba = \nm,act => (biasActGraph nm 1 2 act, [buf 0 ParamReadOnly 2, buf 1 ParamReadOnly 2, buf 2 ParamReadWrite 2])
      cases = [conv "simple" 1 1 1 1, conv "pair" 2 1 2 1, conv "ordered" 3 8 2 2,
               conv "narrow" 1 1 4 1, up "reverse" 1 1 0, up "skip" 1 1 1, up "wide" 2 33 0, conv "empty" 1 0 1 1,
               ba "relu" ActRelu, ba "clamp" ActReluClamp01,
               (quotients, [buf 0 ParamReadOnly 4, buf 1 ParamReadOnly 4, buf 2 ParamReadWrite 4])]
  Right (src, launches) <- emitCases cases | Left err => die err
  Right () <- writeFile "kernels.metal" src | Left err => die (show err)
  traverse_ putStrLn launches
