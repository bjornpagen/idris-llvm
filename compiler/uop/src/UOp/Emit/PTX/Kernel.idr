-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| NVIDIA PTX ISA 8.0 (`sm_86`, RTX 3090) validated launch planning,
||| structured statement & region lowering (strictly decreasing on region depth),
||| kernel dispatcher, and `emitPTX` entrypoint. Zero `.local` spills.
module UOp.Emit.PTX.Kernel

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Alu
import UOp.Emit.PTX.Mma
import UOp.Emit.PTX.Reduce
import UOp.Emit.PTX.Types
import UOp.ExtSym
import UOp.Op
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

public export
record PtxEmitResult where
  constructor MkPtxEmitResult
  ptxSource    : String
  kernelNames  : List String
  bindingPlans : List PtxBindingPlan

-- 1. Boundary Target, Header, and Launch-Geometry Parsing

isValidPtxIdent : String -> Bool
isValidPtxIdent s =
  case unpack s of
    [] => False
    (c :: cs) => (isAlpha c || c == '_' || c == '$')
                 && all (\x => isAlphaNum x || x == '_' || x == '$') cs

ensure : Bool -> String -> Either String ()
ensure True  _   = Right ()
ensure False msg = Left msg

validatePtxTarget : HwTarget -> Either String ()
validatePtxTarget target = do
  ensure (target.backend == BackendPTX) ("emitPTX requires BackendPTX target, got " ++ target.name)
  ensure (target.cpuOrArch == sm86Limits.archName)
    ("emitPTX targets PTX ISA " ++ sm86Limits.ptxVersion ++ " / " ++ sm86Limits.archName
     ++ " only, got " ++ target.name ++ " (" ++ target.cpuOrArch ++ ")")
  ensure (target.warpWidth == sm86Limits.warpSize)
    ("emitPTX requires " ++ show sm86Limits.warpSize ++ "-lane warp target, got warpWidth="
     ++ show target.warpWidth)

gridDimOf : PtxKernelHeader -> PtxDim -> Nat
gridDimOf h DimX = h.gridX
gridDimOf h DimY = h.gridY
gridDimOf h DimZ = h.gridZ

blockDimOf : PtxKernelHeader -> PtxDim -> Nat
blockDimOf h DimX = h.blockX
blockDimOf h DimY = h.blockY
blockDimOf h DimZ = h.blockZ

gridRuleOf : (GridAxisRule, GridAxisRule, GridAxisRule) -> PtxDim -> GridAxisRule
gridRuleOf (rx, _,  _)  DimX = rx
gridRuleOf (_,  ry, _)  DimY = ry
gridRuleOf (_,  _,  rz) DimZ = rz

isGridAxisOne : (GridAxisRule, GridAxisRule, GridAxisRule) -> PtxKernelHeader -> PtxDim -> Bool
isGridAxisOne rules hdr d = gridRuleOf rules d == AxisConst 1 && gridDimOf hdr d == 1

validatePtxKernelHeader : GpuKernelSpec -> IndexedGraph -> Either String PtxKernelHeader
validatePtxKernelHeader spec ig = do
  ensure (isGpuFnAdmissible spec.body) ("kernel '" ++ spec.name ++ "' failed GPU admissibility gate")
  ensure (isValidPtxIdent spec.name) ("invalid PTX kernel identifier: '" ++ spec.name ++ "'")
  let (gxRule, gyRule, gzRule) = launchGridRules spec.launch
      (lbx, lby, lbz) = launchBlockDims spec.launch
  ensure (spec.blockX == lbx && spec.blockY == lby && spec.blockZ == lbz)
    ("kernel '" ++ spec.name ++ "' block dims ("
     ++ show spec.blockX ++ ", " ++ show spec.blockY ++ ", " ++ show spec.blockZ
     ++ ") disagree with LaunchMapping ("
     ++ show lbx ++ ", " ++ show lby ++ ", " ++ show lbz ++ ")")
  checkGridBound "x" spec.gridX gxRule sm86Limits.maxGridX
  checkGridBound "y" spec.gridY gyRule sm86Limits.maxGridYZ
  checkGridBound "z" spec.gridZ gzRule sm86Limits.maxGridYZ
  let blockThreads = spec.blockX * spec.blockY * spec.blockZ
      warpsPerBlk  = natCeilDiv blockThreads sm86Limits.warpSize
  ensure (spec.blockX >= 1 && spec.blockX <= sm86Limits.maxBlockXY
          && spec.blockY >= 1 && spec.blockY <= sm86Limits.maxBlockXY
          && spec.blockZ >= 1 && spec.blockZ <= sm86Limits.maxBlockZ
          && blockThreads >= 1 && blockThreads <= sm86Limits.maxThreadsPerBlock
          && blockThreads <= sm86Limits.maxThreadsPerSm
          && warpsPerBlk <= sm86Limits.maxWarpsPerSm)
    ("invalid PTX sm_86 block dimensions ("
     ++ show spec.blockX ++ ", " ++ show spec.blockY ++ ", " ++ show spec.blockZ
     ++ ") for kernel '" ++ spec.name ++ "'")
  ensure (spec.sharedMemBytes <= sm86Limits.maxDynamicSharedBytes)
    ("kernel '" ++ spec.name ++ "' shared memory " ++ show spec.sharedMemBytes
     ++ " B exceeds sm_86 CTA limit (" ++ show sm86Limits.maxDynamicSharedBytes ++ " B)")
  ensure (length spec.params == length spec.body.params)
    ("kernel '" ++ spec.name ++ "' param count mismatch: spec has "
     ++ show (length spec.params) ++ ", body has " ++ show (length spec.body.params))
  rootR <- maybe (Left ("kernel '" ++ spec.name ++ "' missing root region")) Right (findRgnM ig spec.body.root)
  ensure (rootR.kind == RgnFnBody) ("kernel '" ++ spec.name ++ "' root region is not RgnFnBody")
  ensure (length rootR.params == length spec.params) ("kernel '" ++ spec.name ++ "' root region param count mismatch")
  (parsedParams, seenNames) <- checkParams 0 SS.empty spec.params spec.body.params rootR.params
  checkGridParamSlots parsedParams [("x", gxRule), ("y", gyRule), ("z", gzRule)]
  impOut <- checkImplicitOut seenNames (gxRule, gyRule, gzRule)
  Right (MkPtxKernelHeader spec.name spec.gridX spec.gridY spec.gridZ
                           spec.blockX spec.blockY spec.blockZ parsedParams impOut)
  where
    checkGridBound : String -> Nat -> GridAxisRule -> Nat -> Either String ()
    checkGridBound ax gVal (AxisConst n) maxD =
      ensure (n >= 1 && n <= maxD && gVal == n)
        ("invalid PTX sm_86 static grid." ++ ax ++ " (spec=" ++ show gVal
         ++ ", rule=" ++ show n ++ ", max=" ++ show maxD ++ ") for kernel '" ++ spec.name ++ "'")
    checkGridBound ax gVal (AxisParamDiv _ d) maxD =
      ensure (d >= 1 && gVal <= maxD)
        ("invalid PTX sm_86 parametric grid." ++ ax ++ " (div=" ++ show d
         ++ ", spec=" ++ show gVal ++ ") for kernel '" ++ spec.name ++ "'")
    checkGridBound ax gVal AxisUnresolved maxD =
      ensure (gVal >= 1 && gVal <= maxD)
        ("unresolved PTX sm_86 grid." ++ ax ++ " (spec=" ++ show gVal
         ++ ") for kernel '" ++ spec.name ++ "'")

    checkGridParamSlots : List PtxKernelParam -> List (String, GridAxisRule) -> Either String ()
    checkGridParamSlots _ [] = Right ()
    checkGridParamSlots ps ((ax, AxisParamDiv sl _) :: rest) =
      case listNth sl ps of
        Just p => case p.ty of
          PParamScalar (PSInt _ _) => checkGridParamSlots ps rest
          _ => Left ("kernel '" ++ spec.name ++ "' grid." ++ ax ++ " param slot "
                     ++ show sl ++ " is not an integer scalar")
        Nothing => Left ("kernel '" ++ spec.name ++ "' grid." ++ ax ++ " param slot "
                         ++ show sl ++ " out of bounds")
    checkGridParamSlots ps (_ :: rest) = checkGridParamSlots ps rest

    checkParams : Nat -> SS.SortedSet String -> List GpuKernelParam -> List (Ty, OwnershipMode) ->
                  List UOpId -> Either String (List PtxKernelParam, SS.SortedSet String)
    checkParams _ seen [] [] [] = Right ([], seen)
    checkParams idx seen (gp :: gps) ((bTy, _) :: bts) (pid :: pids) = do
      ensure (isValidPtxIdent gp.name)
        ("invalid PTX parameter identifier '" ++ gp.name ++ "' in kernel '" ++ spec.name ++ "'")
      ensure (not (SS.contains gp.name seen))
        ("duplicate PTX parameter name '" ++ gp.name ++ "' in kernel '" ++ spec.name ++ "'")
      ensure (gp.ty == bTy)
        ("param '" ++ gp.name ++ "' type mismatch: spec " ++ show gp.ty ++ " vs body " ++ show bTy)
      pn <- maybe (Left ("missing root param node v" ++ show pid)) Right (findNodeM ig pid)
      case pn.instr of
        InstParam sl _ => do
          ensure (pn.home == spec.body.root && sl == idx && pn.ty == bTy)
            ("root param v" ++ show pid ++ " slot/type mismatch in kernel '" ++ spec.name ++ "'")
          pty <- parsePtxParamTy gp.ty
          (rest, seen') <- checkParams (S idx) (SS.insert gp.name seen) gps bts pids
          Right (MkPtxKernelParam idx gp.name pty :: rest, seen')
        _ => Left ("root param node v" ++ show pid ++ " is not OpParam")
    checkParams _ _ _ _ _ = Left ("param list mismatch in kernel '" ++ spec.name ++ "'")

    checkImplicitOut : SS.SortedSet String -> (GridAxisRule, GridAxisRule, GridAxisRule) -> Either String (Maybe PtxImplicitOut)
    checkImplicitOut seen (gxR, gyR, gzR) =
      if ig.hasImplicitOut then do
        ensure (not (SS.contains "out_result" seen))
          ("kernel '" ++ spec.name ++ "' param 'out_result' collides with implicit output buffer")
        retSc <- parsePtxScalarTy spec.body.retTy
        let singleGrid  = gxR == AxisConst 1 && gyR == AxisConst 1 && gzR == AxisConst 1
                          && spec.gridX == 1 && spec.gridY == 1 && spec.gridZ == 1
            singleBlock = spec.blockX == 1 && spec.blockY == 1 && spec.blockZ == 1
        Right (Just (MkPtxImplicitOut retSc (not (singleGrid && singleBlock))))
      else do
        ensure (spec.body.retTy == TUnit)
          ("PTX kernel '" ++ spec.name ++ "' with output buffer param must return unit, got " ++ show spec.body.retTy)
        Right Nothing

isParallelAxis : AxisKind -> Bool
isParallelAxis AxisGlobal = True
isParallelAxis AxisLocal  = True
isParallelAxis AxisWarp   = True
isParallelAxis _          = False

maxParamAlignBytes : List PtxKernelParam -> Nat
maxParamAlignBytes = foldl step 1
  where
    step : Nat -> PtxKernelParam -> Nat
    step acc p =
      case p.ty of
        PParamPtr elSc => max acc (ptxScalarBytes elSc)
        PParamScalar _ => acc

planGeneralPtxLaunch : PtxKernelHeader -> GpuKernelSpec -> IndexedGraph -> Either String PtxLaunchPlan
planGeneralPtxLaunch hdr spec ig = do
  let fg    = spec.body
      rules = launchGridRules spec.launch
  (allocsRev, usedSmem) <- collectSharedAllocs fg.nodes [] 0
  ensure (usedSmem <= sm86Limits.maxStaticSharedBytes)
    ("kernel '" ++ hdr.kernelName ++ "' static shared memory (" ++ show usedSmem
     ++ " B) exceeds sm_86 48 KiB (" ++ show sm86Limits.maxStaticSharedBytes ++ " B) limit")
  owners <- collectRangeOwners fg.nodes SM.empty
  (seqMap, parRanges) <- classifyRanges owners fg.nodes SM.empty []
  let maxParDepth : Nat = foldl (\mx, (_, _, d) => max mx (S d)) 0 parRanges
  activeDims <- dimsForDepth maxParDepth
  checkInactiveDims rules activeDims [DimX, DimY, DimZ]
  fullRangeMap <- bindParallelRanges rules activeDims parRanges seqMap
  let hasWarpOp = any (\n => n.op == OpShuffle
                          || (n.op == OpBarrier && n.arg == ArgBarrier ScopeWarp)) fg.nodes
      totalBlock = hdr.blockX * hdr.blockY * hdr.blockZ
  ensure (not hasWarpOp || natMod totalBlock sm86Limits.warpSize == 0)
    ("kernel '" ++ hdr.kernelName ++ "' uses full-mask warp ops with non-warp-aligned block size "
     ++ show totalBlock)
  let needsReq = hasWarpOp
                 || any (\(_, ax, _) => ax == AxisLocal || ax == AxisWarp) parRanges
                 || any (\n => n.op == OpBarrier && n.arg == ArgBarrier ScopeCta) fg.nodes
      dir      = if needsReq then DirReqNtid else DirMaxNtid
      remMode  = if isNil parRanges then RemNone else RemExtentBounds
      vecAlign = maxParamAlignBytes hdr.params
  validatePtxLaunchPlan
    (MkPtxLaunchPlan hdr dir (reverse allocsRev) usedSmem 0 vecAlign remMode rules 0 fullRangeMap)
  where
    collectSharedAllocs : List UOpNode -> List PtxSharedAlloc -> Nat -> Either String (List PtxSharedAlloc, Nat)
    collectSharedAllocs [] acc used = Right (acc, used)
    collectSharedAllocs (nd :: rest) acc used =
      if nd.op /= OpAlloc then collectSharedAllocs rest acc used
      else case nd.arg of
        ArgAlloc AllocLocal  => addOne nd rest acc used
        ArgAlloc AllocShared => addOne nd rest acc used
        ArgAlloc ak => Left ("unsupported OpAlloc kind '" ++ allocKindName ak ++ "' in PTX kernel")
        _           => Left "malformed OpAlloc payload in PTX kernel"
      where
        addOne : UOpNode -> List UOpNode -> List PtxSharedAlloc -> Nat -> Either String (List PtxSharedAlloc, Nat)
        addOne n rs a u =
          case n.src of
            [cntId] =>
              case constInt64M ig cntId of
                Just v =>
                  if v <= 0 then
                    Left ("PTX static shared OpAlloc v" ++ show n.nodeId ++ " requires positive constant count, got " ++ show v)
                  else if not (isArrayTy n.ty) then
                    Left ("PTX OpAlloc v" ++ show n.nodeId ++ " must have array type, got " ++ show n.ty)
                  else do
                    elSc <- parsePtxScalarTy (arrayElemTy n.ty)
                    let bytes = cast v * ptxScalarBytes elSc
                        nextU = u + alignUpNat bytes sm86Limits.sharedAlignBytes
                    collectSharedAllocs rs (MkPtxSharedAlloc n.nodeId ("smem_n" ++ show n.nodeId) bytes :: a) nextU
                Nothing =>
                  Left ("PTX static shared OpAlloc v" ++ show n.nodeId ++ " requires compile-time constant count")
            _ => Left ("PTX OpAlloc v" ++ show n.nodeId ++ " expects 1 count operand")

    collectRangeOwners : List UOpNode -> SM.SortedMap RegionId UOpNode -> Either String (SM.SortedMap RegionId UOpNode)
    collectRangeOwners [] mp = Right mp
    collectRangeOwners (n :: ns) mp =
      case n.instr of
        InstRange _ bId =>
          case SM.lookup bId mp of
            Just _  => Left ("duplicate OpRange owner for region r" ++ show bId)
            Nothing => collectRangeOwners ns (SM.insert bId n mp)
        _ => collectRangeOwners ns mp

    parallelDepthOf : SM.SortedMap RegionId UOpNode -> Nat -> RegionId -> Nat -> Either String Nat
    parallelDepthOf _ Z _ _ = Left "cyclic region tree while computing PTX parallel range depth"
    parallelDepthOf owners (S fuel) rgnId acc =
      case findRgnM ig rgnId of
        Nothing => Left ("missing region r" ++ show rgnId ++ " while planning PTX launch")
        Just rn =>
          if rn.kind == RgnReduceBody then
            Left "parallel OpRange inside OpReduce body is unsupported in PTX"
          else
            let acc1 = if rn.kind == RgnRangeBody then
                         case SM.lookup rgnId owners of
                           Just owner => case owner.instr of
                             InstRange ax _ => if isParallelAxis ax then S acc else acc
                             _ => acc
                           Nothing => acc
                       else acc
            in case rn.parent of
                 Nothing => Right acc1
                 Just p  => parallelDepthOf owners fuel p acc1

    classifyRanges : SM.SortedMap RegionId UOpNode -> List UOpNode ->
                     SM.SortedMap UOpId PtxRangeBinding -> List (UOpNode, AxisKind, Nat) ->
                     Either String (SM.SortedMap UOpId PtxRangeBinding, List (UOpNode, AxisKind, Nat))
    classifyRanges _ [] mp pars = Right (mp, pars)
    classifyRanges owners (n :: ns) mp pars =
      if n.op /= OpRange then classifyRanges owners ns mp pars
      else case n.arg of
        ArgRange AxisLoop _   => classifyRanges owners ns (SM.insert n.nodeId BindSeqLoop mp) pars
        ArgRange AxisUnroll _ => classifyRanges owners ns (SM.insert n.nodeId BindSeqLoop mp) pars
        ArgRange ax _ =>
          if isParallelAxis ax then do
            d <- parallelDepthOf owners (S (length spec.body.regions)) n.home 0
            classifyRanges owners ns mp ((n, ax, d) :: pars)
          else Left ("unsupported range axis '" ++ axisKindName ax ++ "' in general PTX kernel")
        _ => Left ("malformed OpRange payload at v" ++ show n.nodeId)

    dimsForDepth : Nat -> Either String (List PtxDim)
    dimsForDepth 0 = Right []
    dimsForDepth 1 = Right [DimX]
    dimsForDepth 2 = Right [DimY, DimX]
    dimsForDepth 3 = Right [DimZ, DimY, DimX]
    dimsForDepth n = Left ("PTX supports at most 3 nested parallel axes, got " ++ show n)

    checkInactiveDims : (GridAxisRule, GridAxisRule, GridAxisRule) -> List PtxDim -> List PtxDim -> Either String ()
    checkInactiveDims _ _ [] = Right ()
    checkInactiveDims rules active (d :: ds) =
      if elem d active then checkInactiveDims rules active ds
      else if not (isGridAxisOne rules hdr d) || blockDimOf hdr d /= 1 then
        Left ("unmapped PTX launch dimension " ++ dimSuffix d
              ++ " (grid=" ++ show (gridRuleOf rules d) ++ ", block=" ++ show (blockDimOf hdr d)
              ++ ") for " ++ show (length active) ++ "D parallel kernel '" ++ hdr.kernelName ++ "'")
      else checkInactiveDims rules active ds

    checkLocalExtent : UOpNode -> PtxDim -> Nat -> Either String ()
    checkLocalExtent n dim blk =
      case n.src of
        (extId :: _) =>
          case constInt64M ig extId of
            Just e =>
              if e > cast blk then
                Left ("AxisLocal/AxisWarp extent " ++ show e ++ " at v" ++ show n.nodeId
                      ++ " exceeds block" ++ dimSuffix dim ++ "=" ++ show blk)
              else Right ()
            Nothing => Right ()
        [] => Left ("malformed OpRange missing extent at v" ++ show n.nodeId)

    bindParallelRanges : (GridAxisRule, GridAxisRule, GridAxisRule) -> List PtxDim -> List (UOpNode, AxisKind, Nat) ->
                         SM.SortedMap UOpId PtxRangeBinding ->
                         Either String (SM.SortedMap UOpId PtxRangeBinding)
    bindParallelRanges _ _ [] mp = Right mp
    bindParallelRanges rules active ((n, ax, dIdx) :: rest) mp = do
      dim <- maybe (Left "internal PTX launch dimension index error") Right (listNth dIdx active)
      case ax of
        AxisGlobal => bindParallelRanges rules active rest (SM.insert n.nodeId (BindGlobal dim) mp)
        AxisLocal =>
          if not (isGridAxisOne rules hdr dim) then
            Left ("AxisLocal on " ++ dimSuffix dim ++ " cannot launch with grid" ++ dimSuffix dim
                  ++ "=" ++ show (gridRuleOf rules dim) ++ " /= 1 (would execute duplicate CTAs)")
          else do
            checkLocalExtent n dim (blockDimOf hdr dim)
            bindParallelRanges rules active rest (SM.insert n.nodeId (BindLocal dim) mp)
        AxisWarp =>
          if dim /= DimX then
            Left ("AxisWarp must bind innermost DimX, not " ++ dimSuffix dim)
          else if not (isGridAxisOne rules hdr DimX) then
            Left ("AxisWarp cannot launch with grid.x=" ++ show (gridRuleOf rules DimX) ++ " /= 1")
          else if not ((hdr.blockY == 1 && hdr.blockZ == 1 && hdr.blockX <= sm86Limits.warpSize)
                       || hdr.blockX == sm86Limits.warpSize) then
            Left ("AxisWarp requires single warp (block.x <= 32, block.y = block.z = 1) or block.x = 32, got ("
                  ++ show hdr.blockX ++ ", " ++ show hdr.blockY ++ ", " ++ show hdr.blockZ ++ ")")
          else do
            checkLocalExtent n DimX hdr.blockX
            bindParallelRanges rules active rest (SM.insert n.nodeId BindWarp mp)
        _ => Left ("unexpected axis kind in PTX parallel binding: " ++ axisKindName ax)

seqOnlyRangeMap : FnGraph -> SM.SortedMap UOpId PtxRangeBinding
seqOnlyRangeMap fg =
  foldl (\mp, n => case n.instr of
                     InstRange AxisLoop _   => SM.insert n.nodeId BindSeqLoop mp
                     InstRange AxisUnroll _ => SM.insert n.nodeId BindSeqLoop mp
                     _ => mp) SM.empty fg.nodes

-- 2. Structured Statement & Region Lowering (100% Structurally Total)

data PtxReturnTarget
  = RetKernel PtxLaunchPlan
  | RetRangeExit String
  | RetReduceVal String AcOp PtxScalarTy String

emitWidenExtent64P : IndexedGraph -> UOpId -> PtxState -> Either String (String, Bool, PtxState)
emitWidenExtent64P ig extId st0 = do
  nd <- maybe (Left ("PTX range/reduce missing extent node v" ++ show extId)) Right (findNodeM ig extId)
  sc <- parsePtxScalarTy nd.ty
  r  <- lookupRegP st0 extId
  case sc of
    PSInt W64 Signed   => Right (r, False, st0)
    PSInt W64 Unsigned => Right (r, True,  st0)
    PSInt _   Signed   => let (r6, s1) = cvt64  r st0 in Right (r6, False, s1)
    PSInt _   Unsigned => let (r6, s1) = cvtU64 r st0 in Right (r6, True,  s1)
    _ => Left ("PTX range/reduce extent v" ++ show extId ++ " must be an integer, got " ++ show nd.ty)

bindIdxFrom64P : IndexedGraph -> UOpId -> String -> PtxState -> Either String PtxState
bindIdxFrom64P ig p0 idx64 st0 = do
  pn <- maybe (Left ("PTX range/reduce missing index param v" ++ show p0)) Right (findNodeM ig p0)
  sc <- parsePtxScalarTy pn.ty
  case sc of
    PSInt W64 _ => Right (bindP p0 idx64 st0)
    PSInt w   s =>
      let (r, s1) = r32 st0
          s2 = canonIntP w s r (op2 "cvt.u32.u64" r idx64 s1)
      in Right (bindP p0 r s2)
    _ => Left ("PTX range/reduce index param v" ++ show p0 ++ " must be an integer, got " ++ show pn.ty)

emitThread0GuardP : PtxLaunchPlan -> String -> PtxState -> PtxState
emitThread0GuardP plan skipL st0 =
  let hdr   = plan.header
      rules = plan.gridRule
      axes : List String
      axes = (if not (isGridAxisOne rules hdr DimX) then ["%ctaid.x"] else [])
          ++ (if not (isGridAxisOne rules hdr DimY) then ["%ctaid.y"] else [])
          ++ (if not (isGridAxisOne rules hdr DimZ) then ["%ctaid.z"] else [])
          ++ (if hdr.blockX > 1 then ["%tid.x"]   else [])
          ++ (if hdr.blockY > 1 then ["%tid.y"]   else [])
          ++ (if hdr.blockZ > 1 then ["%tid.z"]   else [])
  in case axes of
       [] => st0
       (a0 :: rest) =>
         let (acc, s1) = r32 st0
             s2 = mov ".u32" acc a0 s1
             s3 = foldl (\s, ax =>
                          let (t, sa) = r32 s
                          in op3 "or.b32" acc acc t (mov ".u32" t ax sa)) s2 rest
         in brUnless "eq.u32" acc "0" skipL s3

emitJoinOrLoopP : IndexedGraph -> Bool -> UOpNode -> PtxState -> Either String PtxState
emitJoinOrLoopP ig isJoin nd st0 =
  case nd.arg of
    ArgRegion srId => do
      sr <- maybe (Left "join/loop missing region in PTX") Right (findRgnM ig srId)
      ensure (isJoin || length sr.params == length nd.src)
        ("OpLoop arg count (" ++ show (length nd.src) ++ ") does not match loop param count ("
         ++ show (length sr.params) ++ ")")
      st1 <- allocParams sr.params nd.src st0
      Right (if isJoin then { pendingJoins := sr.rgnId :: st1.pendingJoins } st1 else st1)
    _ => Left "join/loop missing ArgRegion in PTX"
  where
    allocParams : List UOpId -> List UOpId -> PtxState -> Either String PtxState
    allocParams [] _ s = Right s
    allocParams (pid :: ps) args s = do
      pn <- maybe (Left ("join/loop missing param node v" ++ show pid)) Right (findNodeM ig pid)
      case pn.ty of
        TUnit => do
          restArgs <- if isJoin then Right args else
            case args of
              (a :: as) => do
                an <- maybe (Left ("loop missing init arg v" ++ show a)) Right (findNodeM ig a)
                ensure (an.ty == TUnit) ("loop init arg type mismatch at v" ++ show a)
                Right as
              [] => Left "loop missing init arg"
          allocParams ps restArgs (markUnitEmittedP pid s)
        _ => do
          pty <- parsePtxParamTy pn.ty
          let rc = case pty of PParamPtr _ => RC_S64; PParamScalar sc => ptxScalarRegClass sc
              (r, s1) = allocS rc s
          (s2, restArgs) <- if isJoin then Right (s1, args) else
            case args of
              (a :: as) => do
                an <- maybe (Left ("loop missing init arg v" ++ show a)) Right (findNodeM ig a)
                ensure (an.ty == pn.ty) ("loop init arg type mismatch at v" ++ show a)
                case pty of
                  PParamPtr _ => do
                    ensure (not (SS.contains a s1.sharedBufs) && isNothing (SM.lookup a s1.views))
                      "passing shared buffer or array view through OpLoop parameter is unsupported in PTX"
                    aR <- lookupRegP s1 a
                    Right (emitCopyParamP pty r aR s1, as)
                  PParamScalar _ => do
                    aR <- lookupRegP s1 a
                    Right (emitCopyParamP pty r aR s1, as)
              [] => Left "loop missing init arg"
          allocParams ps restArgs (bindP pid r s2)

copyJumpArgsP : IndexedGraph -> List UOpId -> List UOpId -> PtxState -> Either String PtxState
copyJumpArgsP ig params args st0 =
  if length params /= length args then
    Left ("OpJump arg count (" ++ show (length args) ++ ") does not match target param count ("
          ++ show (length params) ++ ")")
  else do
    (tmps, st1) <- allocTmps (zip params args) st0
    moveTmps tmps st1
  where
    allocTmps : List (UOpId, UOpId) -> PtxState -> Either String (List (String, PtxParamTy, String), PtxState)
    allocTmps [] s = Right ([], s)
    allocTmps ((p, v) :: rest) s0 = do
      pn <- maybe (Left ("jump missing param node v" ++ show p)) Right (findNodeM ig p)
      vn <- maybe (Left ("jump missing arg node v" ++ show v)) Right (findNodeM ig v)
      ensure (pn.ty == vn.ty) ("jump arg type mismatch: v" ++ show v ++ " -> v" ++ show p)
      case pn.ty of
        TUnit => allocTmps rest s0
        _ => do
          pty <- parsePtxParamTy pn.ty
          case pty of
            PParamPtr _ =>
              ensure (not (SS.contains v s0.sharedBufs) && isNothing (SM.lookup v s0.views))
                "passing shared buffer or array view through OpJump is unsupported in PTX"
            PParamScalar _ => Right ()
          pR <- lookupRegP s0 p
          vR <- lookupRegP s0 v
          let rc = case pty of PParamPtr _ => RC_S64; PParamScalar sc => ptxScalarRegClass sc
              (t, s1) = allocS rc s0
              s2 = emitCopyParamP pty t vR s1
          (rs, s3) <- allocTmps rest s2
          Right ((pR, pty, t) :: rs, s3)

    moveTmps : List (String, PtxParamTy, String) -> PtxState -> Either String PtxState
    moveTmps [] s = Right s
    moveTmps ((pR, pty, t) :: rest) s = moveTmps rest (emitCopyParamP pty pR t s)

emitShuffleP : IndexedGraph -> UOpNode -> PtxState -> Either String PtxState
emitShuffleP ig nd st0 =
  case (nd.arg, nd.src) of
    (ArgShuffle sm, [valId, laneId]) => do
      valNd  <- maybe (Left ("shuffle missing value node v" ++ show valId)) Right (findNodeM ig valId)
      laneNd <- maybe (Left ("shuffle missing lane node v" ++ show laneId)) Right (findNodeM ig laneId)
      ensure (valNd.ty == nd.ty) ("shuffle result type mismatch at v" ++ show nd.nodeId)
      valSc  <- parsePtxScalarTy nd.ty
      laneSc <- parsePtxScalarTy laneNd.ty
      valR   <- lookupRegP st0 valId
      laneR0 <- lookupRegP st0 laneId
      (lane32, s1) <- laneTo32 laneSc laneNd.ty laneR0 st0
      let modeS = case sm of
                    ShflXor       => "bfly"
                    ShflDown      => "down"
                    ShflUp        => "up"
                    ShflIdx       => "idx"
                    ShflBroadcast => "idx"
          clamp = case sm of ShflUp => "0"; _ => "31"
          shfl1 : String -> String -> PtxState -> PtxState
          shfl1 d a = insn ("shfl.sync." ++ modeS ++ ".b32 " ++ d ++ ", " ++ a ++ ", "
                            ++ lane32 ++ ", " ++ clamp ++ ", 0xffffffff;")
      let (dst, s2) = allocS (ptxScalarRegClass valSc) s1
          shflFloat32 : PtxState -> PtxState
          shflFloat32 s =
            let (b0, sa) = rB32 s; (b1, sb) = rB32 sa
            in mov ".b32" dst b1 (shfl1 b1 b0 (mov ".b32" b0 valR sb))
          shfl64 : PtxState -> PtxState
          shfl64 s =
            let (l0, s3) = rB32 s; (h0, s4) = rB32 s3; (l1, s5) = rB32 s4; (h1, s6) = rB32 s5
            in op2 "mov.b64" dst ("{" ++ l1 ++ ", " ++ h1 ++ "}")
               $ shfl1 h1 h0 $ shfl1 l1 l0
               $ op2 "mov.b64" ("{" ++ l0 ++ ", " ++ h0 ++ "}") valR s6
      case valSc of
        PSBool =>
          let (b0, s3) = rB32 s2; (b1, s4) = rB32 s3
              s5 = op3 "setp.ne.u32" dst b1 "0"
                 $ shfl1 b1 b0
                 $ insn ("selp.u32 " ++ b0 ++ ", 1, 0, " ++ valR ++ ";") s4
          in Right (bindP nd.nodeId dst s5)
        PSInt W64 _   => Right (bindP nd.nodeId dst (shfl64 s2))
        PSFloat PF64  => Right (bindP nd.nodeId dst (shfl64 s2))
        PSInt W32 _   => Right (bindP nd.nodeId dst (shfl1 dst valR s2))
        PSInt W16 _   => Right (bindP nd.nodeId dst (shfl1 dst valR s2))
        PSInt W8  _   => Right (bindP nd.nodeId dst (shfl1 dst valR s2))
        PSFloat PF32  => Right (bindP nd.nodeId dst (shflFloat32 s2))
        PSFloat PF16  => Right (bindP nd.nodeId dst (shflFloat32 s2))
        PSFloat PBF16 => Right (bindP nd.nodeId dst (shflFloat32 s2))
    _ => Left "shuffle expects ArgShuffle + [val, laneOrMask] in PTX"
  where
    laneTo32 : PtxScalarTy -> Ty -> String -> PtxState -> Either String (String, PtxState)
    laneTo32 (PSInt W64 _) _ lr st = let (r, s) = r32 st in Right (r, op2 "cvt.u32.u64" r lr s)
    laneTo32 (PSInt w   s) _ lr st = Right (maskSubWordP w s lr st)
    laneTo32 _ origTy _ _ = Left ("shuffle lane/mask operand must be an integer, got " ++ show origTy)

emitAsyncCopyP : IndexedGraph -> UOpNode -> PtxState -> Either String PtxState
emitAsyncCopyP ig nd st0 =
  case (nd.arg, nd.src) of
    (ArgAsyncCopy CopyGlobalToShared, [dstId, srcId, bytesId]) =>
      if isJust (SM.lookup dstId st0.views) || isJust (SM.lookup srcId st0.views) then
        Left "PTX async_copy on OpArrayView is unsupported"
      else if not (SS.contains dstId st0.sharedBufs) then
        Left ("PTX async_copy destination v" ++ show dstId ++ " must be a .shared allocation")
      else if SS.contains srcId st0.sharedBufs then
        Left ("PTX async_copy source v" ++ show srcId ++ " must be in .global memory")
      else case constInt64M ig bytesId of
        Just nBytes =>
          if nBytes /= 4 && nBytes /= 8 && nBytes /= 16 then
            Left ("PTX cp.async supports only 4, 8, or 16 bytes, got " ++ show nBytes)
          else do
            dst64 <- lookupRegP st0 dstId
            src64 <- lookupRegP st0 srcId
            let (dst32, s1) = r32 st0
                cacheOp = if nBytes == 16 then ".cg" else ".ca"
                s2 = insn "cp.async.wait_group 0;"
                   $ insn "cp.async.commit_group;"
                   $ insn ("cp.async" ++ cacheOp ++ ".shared.global [" ++ dst32 ++ "], ["
                           ++ src64 ++ "], " ++ show nBytes ++ ";")
                   $ op2 "cvt.u32.u64" dst32 dst64 s1
            case nd.ty of
              TUnit => Right (markUnitEmittedP nd.nodeId s2)
              _ =>
                let (hReg, s3) = r64 s2
                in Right (bindP nd.nodeId hReg (mov ".u64" hReg "0" s3))
        Nothing => Left "PTX cp.async requires compile-time constant byte count (4, 8, or 16)"
    (ArgAsyncCopy kind, _) =>
      Left ("unsupported async_copy kind '" ++ asyncCopyKindName kind ++ "' on PTX sm_86")
    _ => Left "async_copy expects ArgAsyncCopy + [dst, src, bytes] in PTX"

mutual
  emitStmtsListP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
                   Nat -> RegionId -> List UOpId -> PtxState -> Either String PtxState
  emitStmtsListP _ _ _ _ _ [] st = Right st
  emitStmtsListP fg ig rMap depth rgnId (sid :: rest) st =
    case findNodeM ig sid of
      Nothing => Left ("missing statement node v" ++ show sid ++ " in PTX")
      Just sn => do
        st1 <- emitStmtP fg ig rMap depth sn st
        st2 <- flushPureP fg ig rgnId st1
        emitStmtsListP fg ig rMap depth rgnId rest st2

  emitSpanP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
              Nat -> RegionId -> List UOpId -> PtxState -> Either String PtxState
  emitSpanP fg ig rMap depth rgnId stmts st0 = do
    st1 <- flushPureP fg ig rgnId st0
    emitStmtsListP fg ig rMap depth rgnId stmts st1

  emitReduceStepP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
                    Nat -> RegionId -> String -> AcOp -> PtxScalarTy ->
                    PtxState -> Either String PtxState
  emitReduceStepP _ _ _ Z _ _ _ _ _ = Left "region nesting exceeded graph region count"
  emitReduceStepP fg ig rMap (S depth) bodyRgn accReg ac accSc st0 = do
    let (stepL, s1) = freshLbl "red_step" st0
    s2 <- emitRegionP fg ig rMap depth bodyRgn (RetReduceVal accReg ac accSc stepL) [] s1
    Right (label stepL s2)

  emitStmtP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
              Nat -> UOpNode -> PtxState -> Either String PtxState
  emitStmtP _ _ _ Z _ _ = Left "region nesting exceeded graph region count"
  emitStmtP fg ig rMap (S depth) nd st =
    if opRole nd.op == RolePure then emitPureNodeP ig nd st
    else case nd.op of
      OpAlloc =>
        case nd.arg of
          ArgAlloc AllocLocal  => Right st
          ArgAlloc AllocShared => Right st
          _ => Left ("unsupported OpAlloc in PTX at v" ++ show nd.nodeId)
      OpBarrier =>
        case nd.arg of
          ArgBarrier ScopeThread => Right st
          ArgBarrier ScopeWarp   => Right (insn "bar.warp.sync 0xffffffff;" st)
          ArgBarrier ScopeCta    => Right (insn "bar.sync 0;" st)
          ArgBarrier ScopeDevice => Right (insn "membar.gl;" st)
          ArgBarrier ScopeSystem => Right (insn "membar.sys;" st)
          _                      => Left "malformed barrier payload in PTX"
      OpShuffle => emitShuffleP ig nd st
      OpMma =>
        Left "scalar OpMma is unsupported in general PTX kernel (requires scheduled contraction Tensor Core path)"
      OpAsyncCopy => emitAsyncCopyP ig nd st
      OpLoad =>
        case (nd.arg, nd.src) of
          (ArgLoad mode, [buf, ix]) => do
            elSc  <- parsePtxScalarTy nd.ty
            bufNd <- maybe (Left ("load missing buffer node v" ++ show buf)) Right (findNodeM ig buf)
            ensure (isArrayTy bufNd.ty && arrayElemTy bufNd.ty == nd.ty)
              ("load buffer/element type mismatch at v" ++ show nd.nodeId)
            ensure (mode /= LoadMaybeCell && not (mode == LoadUnalignedBytes && ptxScalarBytes elSc > 1))
              ("unsupported load mode '" ++ loadModeName mode ++ "' in PTX at v" ++ show nd.nodeId)
            (addr, sh, s1) <- emitIndexedAddrP ig buf [ix] elSc st
            let (val, s2) = emitLoadScalarP elSc addr (if sh then ".shared" else ".global") s1
            Right (bindP nd.nodeId val s2)
          _ => Left "load expects ArgLoad + [buf, idx] in PTX"
      OpStore =>
        case (nd.arg, nd.src) of
          (ArgStore mode, [buf, ix, val]) => do
            valNd <- maybe (Left ("store missing value node v" ++ show val)) Right (findNodeM ig val)
            bufNd <- maybe (Left ("store missing buffer node v" ++ show buf)) Right (findNodeM ig buf)
            elSc  <- parsePtxScalarTy valNd.ty
            ensure (isArrayTy bufNd.ty && arrayElemTy bufNd.ty == valNd.ty)
              ("store buffer/value type mismatch at v" ++ show nd.nodeId)
            ensure (not (mode == StoreUnalignedBytes && ptxScalarBytes elSc > 1))
              ("unsupported store mode '" ++ storeModeName mode ++ "' in PTX at v" ++ show nd.nodeId)
            (addr, sh, s1) <- emitIndexedAddrP ig buf [ix] elSc st
            valR <- lookupRegP s1 val
            Right (emitStoreScalarP elSc addr valR sh s1)
          _ => Left "store expects ArgStore + [buf, idx, val] in PTX"
      OpRange =>
        case (nd.src, nd.arg) of
          ([ext], ArgRange _ bodyId) => do
            binding <- maybe (Left ("unplanned OpRange v" ++ show nd.nodeId ++ " in PTX")) Right (SM.lookup nd.nodeId rMap)
            rb      <- maybe (Left "malformed range: missing body region in PTX") Right (findRgnM ig bodyId)
            p0      <- maybe (Left "malformed range: missing index param in PTX") Right (head' rb.params)
            (ext64, extUns, s0) <- emitWidenExtent64P ig ext st
            let cmp64 = if extUns then "lo.u64" else "lt.s64"
            case binding of
              BindGlobal dim => do
                let dSfx = dimSuffix dim
                    (endL, s1) = freshLbl "rng_end" s0
                    (rC, s2) = r32 s1; (rN, s3) = r32 s2; (rT, s4) = r32 s3
                    (rdT, s5) = r64 s4; (idx64, s6) = r64 s5
                    s7 = insn ("mad.wide.u32 " ++ idx64 ++ ", " ++ rC ++ ", " ++ rN ++ ", " ++ rdT ++ ";")
                       $ op2 "cvt.u64.u32" rdT rT
                       $ mov ".u32" rT ("%tid" ++ dSfx)
                       $ mov ".u32" rN ("%ntid" ++ dSfx)
                       $ mov ".u32" rC ("%ctaid" ++ dSfx) s6
                    s8 = brUnless cmp64 idx64 ext64 endL s7
                s9  <- bindIdxFrom64P ig p0 idx64 s8
                s10 <- emitRegionP fg ig rMap depth rb.rgnId (RetRangeExit endL) [] s9
                Right (label endL s10)
              BindLocal dim => do
                let dSfx = dimSuffix dim
                    (endL, s1) = freshLbl "rng_end" s0
                    (rT, s2) = r32 s1
                    (idx64, s3) = cvtU64 rT (mov ".u32" rT ("%tid" ++ dSfx) s2)
                    s4 = brUnless cmp64 idx64 ext64 endL s3
                s5 <- bindIdxFrom64P ig p0 idx64 s4
                s6 <- emitRegionP fg ig rMap depth rb.rgnId (RetRangeExit endL) [] s5
                Right (label endL s6)
              BindWarp => do
                let (endL, s1) = freshLbl "rng_end" s0
                    (rL, s2) = r32 s1
                    (idx64, s3) = cvtU64 rL (mov ".u32" rL "%laneid" s2)
                    s4 = brUnless cmp64 idx64 ext64 endL s3
                s5 <- bindIdxFrom64P ig p0 idx64 s4
                s6 <- emitRegionP fg ig rMap depth rb.rgnId (RetRangeExit endL) [] s5
                Right (label endL s6)
              BindSeqLoop => do
                let (idx64, s1) = r64 s0
                    (hdr,  s2) = freshLbl "lp_hdr" (mov ".b64" idx64 "0" s1)
                    (step, s3) = freshLbl "lp_step" s2
                    (end,  s4) = freshLbl "lp_end" s3
                    s5 = brUnless cmp64 idx64 ext64 end (label hdr s4)
                s6 <- bindIdxFrom64P ig p0 idx64 s5
                s7 <- emitRegionP fg ig rMap depth rb.rgnId (RetRangeExit step) [] s6
                Right (label end (insn ("bra " ++ hdr ++ ";") (op3 "add.u64" idx64 idx64 "1" (label step s7))))
          _ => Left "malformed range in PTX"
      OpReduce =>
        case (nd.src, nd.arg) of
          ([ext, initV], ArgReduce ac bodyId) => do
            rb     <- maybe (Left "malformed reduce: missing body region in PTX") Right (findRgnM ig bodyId)
            p0     <- maybe (Left "malformed reduce: missing index param in PTX") Right (head' rb.params)
            initNd <- maybe (Left ("reduce missing init node v" ++ show initV)) Right (findNodeM ig initV)
            ensure (initNd.ty == nd.ty) ("reduce init type mismatch at v" ++ show nd.nodeId)
            accSc <- parsePtxScalarTy nd.ty
            initR <- lookupRegP st initV
            (ext64, extUns, s0) <- emitWidenExtent64P ig ext st
            let cmp64 = if extUns then "lo.u64" else "lt.s64"
                (acc, s1) = allocS (ptxScalarRegClass accSc) s0
                (iv,  s2) = r64 s1
                (hdr, s3) = freshLbl "red_hdr" (mov ".b64" iv "0" (emitCopyScalarP accSc acc initR s2))
                (step,s4) = freshLbl "red_step" s3
                (end, s5) = freshLbl "red_end" s4
                s6 = brUnless cmp64 iv ext64 end (label hdr s5)
            s7 <- bindIdxFrom64P ig p0 iv s6
            s8 <- emitRegionP fg ig rMap depth rb.rgnId (RetReduceVal acc ac accSc step) [] s7
            let s9 = label end (insn ("bra " ++ hdr ++ ";") (op3 "add.u64" iv iv "1" (label step s8)))
            Right (bindP nd.nodeId acc s9)
          _ => Left "malformed reduce in PTX"
      OpJoin => emitJoinOrLoopP ig True nd st
      OpLoop => emitJoinOrLoopP ig False nd st
      _      => Left ("unsupported statement op in PTX kernel: " ++ opName nd.op)

  emitSwitchArmBodiesP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
                         Nat -> PtxReturnTarget -> List (RegionId, String) ->
                         String -> List (String, RegionId) -> PtxState -> Either String PtxState
  emitSwitchArmBodiesP _ _ _ _ _ _ _ [] st = Right st
  emitSwitchArmBodiesP fg ig rMap depth retTgt activeLoops endL ((lbl, tgt) :: rest) st0 = do
    st1 <- emitRegionP fg ig rMap depth tgt retTgt activeLoops (label lbl st0)
    emitSwitchArmBodiesP fg ig rMap depth retTgt activeLoops endL rest (insn ("bra " ++ endL ++ ";") st1)

  flushPendingJoinsP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
                       Nat -> Nat -> PtxReturnTarget -> List (RegionId, String) ->
                       PtxState -> Either String PtxState
  flushPendingJoinsP _ _ _ Z joinMark _ _ st0 =
    if length st0.pendingJoins <= joinMark then Right st0
    else Left "region nesting exceeded graph region count while flushing joins"
  flushPendingJoinsP fg ig rMap (S d') joinMark retTgt activeLoops st0 =
    if length st0.pendingJoins <= joinMark then Right st0
    else case st0.pendingJoins of
      [] => Right st0
      (jid :: rest) => do
        st1 <- emitRegionP fg ig rMap d' jid retTgt activeLoops
                 (label ("L_join_r" ++ show jid) ({ pendingJoins := rest } st0))
        flushPendingJoinsP fg ig rMap d' joinMark retTgt activeLoops st1

  emitRegionP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
                Nat -> RegionId -> PtxReturnTarget -> List (RegionId, String) ->
                PtxState -> Either String PtxState
  emitRegionP _ _ _ Z _ _ _ _ = Left "region nesting exceeded graph region count"
  emitRegionP fg ig rMap (S depth) rgnId retTgt activeLoops st0 =
    case findRgnM ig rgnId of
      Nothing => Left "missing region in PTX"
      Just rn => do
        let joinMark = length st0.pendingJoins
        st1 <- emitSpanP fg ig rMap depth rgnId rn.stmts st0
        case findNodeM ig rn.term of
          Nothing => Left "missing terminator in PTX"
          Just term => do
            st2 <- emitTermP fg ig rMap depth rn term retTgt activeLoops st1
            flushPendingJoinsP fg ig rMap depth joinMark retTgt activeLoops st2

  emitTermP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
              Nat -> RegionNode -> UOpNode -> PtxReturnTarget -> List (RegionId, String) ->
              PtxState -> Either String PtxState
  emitTermP fg ig rMap depth rn term retTgt activeLoops st =
    case term.op of
      OpReturn =>
        case retTgt of
          RetKernel plan =>
            let hdr = plan.header
            in case hdr.implicitOut of
              Nothing => Right (insn "ret;" st)
              Just imp =>
                case term.src of
                  [rv] => do
                    rvNd <- maybe (Left ("return missing value node v" ++ show rv)) Right (findNodeM ig rv)
                    rvSc <- parsePtxScalarTy rvNd.ty
                    ensure (rvSc == imp.retTy)
                      ("return value type mismatch in PTX kernel '" ++ hdr.kernelName ++ "'")
                    rvR <- lookupRegP st rv
                    case imp.needsThread0Guard of
                      True =>
                        let (skipL, s1) = freshLbl "imp_skip" st
                            s2 = emitThread0GuardP plan skipL s1
                            s3 = emitStoreScalarP imp.retTy s2.outBufReg rvR False s2
                        in Right (insn "ret;" (label skipL s3))
                      False =>
                        Right (insn "ret;" (emitStoreScalarP imp.retTy st.outBufReg rvR False st))
                  _ => Left ("PTX kernel '" ++ hdr.kernelName ++ "' return missing value for implicit output")
          RetRangeExit stepL =>
            if rn.kind == RgnRangeBody then Right st
            else Right (insn ("bra " ++ stepL ++ ";") st)
          RetReduceVal accReg ac accSc stepL =>
            case term.src of
              [r0] => do
                r0Nd <- maybe (Left ("reduce return missing value v" ++ show r0)) Right (findNodeM ig r0)
                r0Sc <- parsePtxScalarTy r0Nd.ty
                ensure (r0Sc == accSc) "reduce body return type mismatch in PTX"
                r0R <- lookupRegP st r0
                s1  <- emitCombineScalarP ac accSc accReg accReg r0R st
                case rn.kind of
                  RgnReduceBody => Right s1
                  _             => Right (insn ("bra " ++ stepL ++ ";") s1)
              _ => Left "reduce body must terminate with single return value in PTX"
      OpUnreachable =>
        case term.arg of
          ArgUnreachable True => Right (insn "trap;" st)
          _ => Left ("untrusted OpUnreachable in PTX at v" ++ show term.nodeId)
      OpSwitch =>
        case (term.src, term.arg) of
          ([sc], ArgSwitch arms defR) => do
            scNd <- maybe (Left ("switch missing scrutinee node v" ++ show sc)) Right (findNodeM ig sc)
            scSc <- parsePtxScalarTy scNd.ty
            scR  <- lookupRegP st sc
            let (endL, s1) = freshLbl "sw_end" st
            (armPairs, s2) <- emitSwitchDispatch scSc scR arms s1
            s3 <- emitRegionP fg ig rMap depth defR retTgt activeLoops s2
            s4 <- emitSwitchArmBodiesP fg ig rMap depth retTgt activeLoops endL armPairs (insn ("bra " ++ endL ++ ";") s3)
            Right (label endL s4)
          _ => Left "switch expects 1 scrutinee and ArgSwitch in PTX"
      OpJump =>
        case term.arg of
          ArgJump targetR =>
            case findRgnM ig targetR of
              Nothing => Left "jump missing target in PTX"
              Just tr =>
                case tr.kind of
                  RgnLoop => do
                    s1 <- copyJumpArgsP ig tr.params term.src st
                    case lookup targetR activeLoops of
                      Just aLbl => Right (insn ("bra " ++ aLbl ++ ";") s1)
                      Nothing =>
                        let (lp, s2) = freshLbl ("loop_r" ++ show targetR) s1
                        in emitRegionP fg ig rMap depth targetR retTgt ((targetR, lp) :: activeLoops) (label lp s2)
                  RgnJoin => do
                    s1 <- copyJumpArgsP ig tr.params term.src st
                    Right (insn ("bra L_join_r" ++ show targetR ++ ";") s1)
                  _ => Left "invalid jump target region kind in PTX"
          _ => Left "jump missing ArgJump in PTX"
      _ => Left ("unsupported terminator in PTX kernel: " ++ opName term.op)
    where
      emitSwitchDispatch : PtxScalarTy -> String -> List (Integer, RegionId) -> PtxState ->
                           Either String (List (String, RegionId), PtxState)
      emitSwitchDispatch (PSFloat _) _ _ _ = Left "switch scrutinee cannot be floating-point in PTX"
      emitSwitchDispatch _ _ [] s = Right ([], s)
      emitSwitchDispatch PSBool scReg ((k, tgt) :: rest) s0 =
        if k == 0 || k == 1 then do
          let (lbl, s1) = freshLbl "sw_arm" s0
              s2 = insn ((if k == 0 then "@!" else "@") ++ scReg ++ " bra " ++ lbl ++ ";") s1
          (rs, s3) <- emitSwitchDispatch PSBool scReg rest s2
          Right ((lbl, tgt) :: rs, s3)
        else
          -- Out-of-range key can never match a `TBool` scrutinee.
          emitSwitchDispatch PSBool scReg rest s0
      emitSwitchDispatch (PSInt w s) scReg ((k, tgt) :: rest) s0 =
        if interpBits w s k /= k then
          -- Out-of-range key can never match `interpBits w s` in `UOp.Eval`.
          emitSwitchDispatch (PSInt w s) scReg rest s0
        else do
          let (lbl, s1) = freshLbl "sw_arm" s0
              (pm,  sa) = rP s1
              eqOpc     = ptxIntEqOpc w s k
              s2 = insn ("@" ++ pm ++ " bra " ++ lbl ++ ";") (op3 eqOpc pm scReg (ptxIntLit w s k) sa)
          (rs, s3) <- emitSwitchDispatch (PSInt w s) scReg rest s2
          Right ((lbl, tgt) :: rs, s3)

-- 3. Single-Kernel & Module Entrypoints

emitGeneralPtxKernel : PtxKernelHeader -> GpuKernelSpec -> IndexedGraph -> Either String (PtxLaunchPlan, PtxState)
emitGeneralPtxKernel hdr spec ig = do
  plan <- planGeneralPtxLaunch hdr spec ig
  let fg    = spec.body
      depth = S (S (length fg.regions) * 3)
  st1 <- loadValidatedParamsP hdr ig fg.root initPtxState
  let st2 = declareValidatedSharedAllocsP plan.sharedAllocs st1
  st3 <- emitRegionP fg ig plan.rangeMap depth fg.root (RetKernel plan) [] st2
  Right (plan, st3)

finalizePtxKernel : GpuKernelSpec -> PtxLaunchPlan -> PtxState -> Either String (String, PtxBindingPlan)
finalizePtxKernel spec plan st = do
  kBody <- wrapPtxLaunchPlan plan st
  let bp = buildPtxBindingPlan plan spec.params (derivePtxArithContract spec.body)
  Right (formatPtxBindingPlan bp ++ kBody, bp)

||| Emit one validated `sm_86` PTX kernel alongside its structured `PtxBindingPlan`
||| (always `execStatus = RungEmitted`).
public export
emitPtxKernelWithPlan : GpuKernelSpec -> Either String (String, PtxBindingPlan)
emitPtxKernelWithPlan spec = do
  let ig = indexKernel spec
  hdr <- validatePtxKernelHeader spec ig
  let depth   = S (S (length spec.body.regions) * 3)
      sMap    = seqOnlyRangeMap spec.body
      spanFn  = \rid, ss, s => emitSpanP spec.body ig sMap depth rid ss s
      redStep = \br, acc, ac, ty, s => emitReduceStepP spec.body ig sMap depth br acc ac ty s
  case tryEmitAmpereTensorMma hdr spec ig initPtxState of
    Just r => do
      st <- r
      m  <- maybe (Left "PTX MMA missing CheckedContraction") Right spec.contraction
      let mmaPlan = MkPtxLaunchPlan
            hdr DirReqNtid [] m.sched.sharedBytes 0 16
            (RemMmaCpAsyncZeroFill m.sched.tileN m.sched.tileK)
            (launchGridRules spec.launch) m.sched.regsPerThread SM.empty
      finalizePtxKernel spec mmaPlan st
    Nothing =>
      case (if spec.usesWarpReduce then tryEmitWarpButterflyReducePlan hdr spec ig spanFn redStep initPtxState else Nothing) of
        Just r => do
          (wPlan, st) <- r
          finalizePtxKernel spec wPlan st
        Nothing => do
          (gPlan, st) <- emitGeneralPtxKernel hdr spec ig
          finalizePtxKernel spec gPlan st

public export
emitPtxKernel : GpuKernelSpec -> Either String String
emitPtxKernel spec = map Builtin.fst (emitPtxKernelWithPlan spec)

public export
emitPTX : UIRModule -> List GpuKernelSpec -> HwTarget -> Either String PtxEmitResult
emitPTX _ kernels target = do
  validatePtxTarget target
  (srcsRev, namesRev, plansRev) <- go kernels SS.empty [] [] []
  let hdr = "// Generated by idris-llvm PTX backend (" ++ target.name
            ++ ", warp=" ++ show target.warpWidth ++ ", status=emitted)\n"
            ++ ".version " ++ sm86Limits.ptxVersion ++ "\n"
            ++ ".target " ++ sm86Limits.archName ++ "\n"
            ++ ".address_size 64\n\n"
  Right (MkPtxEmitResult (hdr ++ fastConcat (reverse srcsRev)) (reverse namesRev) (reverse plansRev))
  where
    go : List GpuKernelSpec -> SS.SortedSet String -> List String -> List String -> List PtxBindingPlan ->
         Either String (List String, List String, List PtxBindingPlan)
    go [] _ ss ns ps = Right (ss, ns, ps)
    go (k :: ks) seen ss ns ps =
      if SS.contains k.name seen then
        Left ("duplicate PTX kernel name '" ++ k.name ++ "'")
      else do
        (kSrc, bp) <- emitPtxKernelWithPlan k
        go ks (SS.insert k.name seen) ((kSrc ++ "\n") :: ss) (k.name :: ns) (bp :: ps)
