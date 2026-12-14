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
import UOp.Schedule.Contraction
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

public export
record PtxEmitResult where
  constructor MkPtxEmitResult
  ptxSource    : String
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

validBlock : Nat -> Nat -> Nat -> Bool
validBlock x y z = x >= 1 && x <= sm86Limits.maxBlockXY && y >= 1 && y <= sm86Limits.maxBlockXY
                   && z >= 1 && z <= sm86Limits.maxBlockZ && x * y * z <= sm86Limits.maxThreadsPerBlock

||| Resolve actual argument values before dispatch. The shared thread bounds
||| alone do not enforce Ampere's smaller grid limits on y and z.
public export
evalPtxLaunchGrid : GpuKernelSpec -> (Nat -> Maybe Integer) -> Either String DispatchGrid
evalPtxLaunchGrid spec args = do
  ensure (spec.profile == HwPtxSm86) "PTX dispatch requires an sm_86 kernel"
  Right grid <- pure (evalLaunchGrid spec args) | Left err => Left (show err)
  case grid of
    DispatchEmpty => Right DispatchEmpty
    DispatchRun x y z bx by bz => do
      ensure (validBlock bx by bz && x <= sm86Limits.maxGridX && y <= sm86Limits.maxGridYZ && z <= sm86Limits.maxGridYZ)
        ("invalid PTX sm_86 launch: " ++ show grid)
      Right grid

validatePtxKernelHeader : GpuKernelSpec -> IndexedGraph -> Either String PtxKernelHeader
validatePtxKernelHeader spec ig = do
  ensure (spec.profile == HwPtxSm86) ("PTX kernel '" ++ spec.name ++ "' scheduled for " ++ show spec.profile)
  ensure (isValidPtxIdent spec.name) ("invalid PTX kernel identifier: '" ++ spec.name ++ "'")
  let (gx, gy, gz) = launchGridRules spec.launch
  ensure (validBlock spec.blockX spec.blockY spec.blockZ)
    ("invalid PTX sm_86 block dimensions ("
     ++ show spec.blockX ++ ", " ++ show spec.blockY ++ ", " ++ show spec.blockZ
     ++ ") for kernel '" ++ spec.name ++ "'")
  ensure (spec.sharedMemBytes <= sm86Limits.maxDynamicSharedBytes)
    ("kernel '" ++ spec.name ++ "' shared memory " ++ show spec.sharedMemBytes
     ++ " B exceeds sm_86 CTA limit (" ++ show sm86Limits.maxDynamicSharedBytes ++ " B)")
  rootR <- maybe (Left ("kernel '" ++ spec.name ++ "' missing root region")) Right (findRgnM ig spec.body.root)
  ensure (rootR.kind == RgnFnBody) ("kernel '" ++ spec.name ++ "' root region is not RgnFnBody")
  (parsedParams, seenNames) <- checkParams 0 SS.empty spec.params rootR.args
  impOut <- checkImplicitOut seenNames
  Right (MkPtxKernelHeader spec.name gx gy gz
                           spec.blockX spec.blockY spec.blockZ parsedParams impOut)
  where
    checkParams : Nat -> SS.SortedSet String -> List GpuKernelParam -> List BlockArg ->
                  Either String (List PtxKernelParam, SS.SortedSet String)
    checkParams _ seen [] [] = Right ([], seen)
    checkParams idx seen (gp :: gps) (arg :: restArgs) = do
      ensure (isValidPtxIdent gp.name)
        ("invalid PTX parameter identifier '" ++ gp.name ++ "' in kernel '" ++ spec.name ++ "'")
      ensure (not (SS.contains gp.name seen))
        ("duplicate PTX parameter name '" ++ gp.name ++ "' in kernel '" ++ spec.name ++ "'")
      ensure (gp.ty == arg.argTy)
        ("param '" ++ gp.name ++ "' type mismatch: spec " ++ show gp.ty ++ " vs body " ++ show arg.argTy)
      pty <- parsePtxParamTy gp.ty
      (rest, seen') <- checkParams (S idx) (SS.insert gp.name seen) gps restArgs
      Right (MkPtxKernelParam idx gp.name pty :: rest, seen')
    checkParams _ _ _ _ = Left ("param list mismatch in kernel '" ++ spec.name ++ "'")

    checkImplicitOut : SS.SortedSet String -> Either String (Maybe PtxImplicitOut)
    checkImplicitOut seen =
      if ig.hasImplicitOut then do
        ensure (not (SS.contains "out_result" seen))
          ("kernel '" ++ spec.name ++ "' param 'out_result' collides with implicit output buffer")
        retSc <- parsePtxScalarTy spec.body.retTy
        let single = launchGridRules spec.launch == (AxisConst 1, AxisConst 1, AxisConst 1)
                     && launchBlockDims spec.launch == (1, 1, 1)
        Right (Just (MkPtxImplicitOut retSc (not single)))
      else do
        ensure (spec.body.retTy == TUnit)
          ("PTX kernel '" ++ spec.name ++ "' with output buffer param must return unit, got " ++ show spec.body.retTy)
        Right Nothing

isDynamic : GridAxisRule -> Bool
isDynamic (AxisParamDiv _ _) = True
isDynamic _ = False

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
  allocs <- traverse sharedAlloc spec.buffers
  owners <- collectRangeOwners fg.nodes SM.empty
  (seqMap, parRanges) <- classifyRanges owners fg.nodes SM.empty []
  let maxParDepth : Nat = foldl (\mx, (_, _, d) => max mx (S d)) 0 parRanges
  activeDims <- dimsForDepth maxParDepth
  checkInactiveDims activeDims [DimX, DimY, DimZ]
  fullRangeMap <- bindParallelRanges activeDims parRanges seqMap
  let hasWarpOp = any (\n => n.op == OpShuffle || n.instr == InstBarrier ScopeWarp) fg.nodes
      totalBlock = hdr.blockX * hdr.blockY * hdr.blockZ
  ensure (not hasWarpOp || natMod totalBlock sm86Limits.warpSize == 0)
    ("kernel '" ++ hdr.kernelName ++ "' uses full-mask warp ops with non-warp-aligned block size "
     ++ show totalBlock)
  let needsReq = hasWarpOp || any isDynamic [hdr.gridX, hdr.gridY, hdr.gridZ]
                 || any (\(_, ax, _) => ax == AxisLocal || ax == AxisWarp) parRanges
                 || any (\n => n.instr == InstBarrier ScopeCta) fg.nodes
      dir      = if needsReq then DirReqNtid else DirMaxNtid
      remMode  = if isNil parRanges then RemNone else RemExtentBounds
      vecAlign = maxParamAlignBytes hdr.params
  Right (MkPtxLaunchPlan hdr dir allocs spec.sharedMemBytes 0 vecAlign remMode 0 fullRangeMap)
  where
    sharedAlloc : SharedBuffer -> Either String PtxSharedAlloc
    sharedAlloc b = do
      sc <- parsePtxScalarTy b.ty
      pure (MkPtxSharedAlloc b.node ("smem_n" ++ show b.node) (b.count * ptxScalarBytes sc))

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
      case n.instr of
        InstRange AxisLoop _   => classifyRanges owners ns (SM.insert n.nodeId BindSeqLoop mp) pars
        InstRange AxisUnroll _ => classifyRanges owners ns (SM.insert n.nodeId BindSeqLoop mp) pars
        InstRange ax _ =>
          if isParallelAxis ax then do
            d <- parallelDepthOf owners (S (length spec.body.regions)) n.home 0
            classifyRanges owners ns mp ((n, ax, d) :: pars)
          else Left ("unsupported range axis '" ++ axisKindName ax ++ "' in general PTX kernel")
        _ => classifyRanges owners ns mp pars

    dimsForDepth : Nat -> Either String (List PtxDim)
    dimsForDepth 0 = Right []
    dimsForDepth 1 = Right [DimX]
    dimsForDepth 2 = Right [DimY, DimX]
    dimsForDepth 3 = Right [DimZ, DimY, DimX]
    dimsForDepth n = Left ("PTX supports at most 3 nested parallel axes, got " ++ show n)

    checkInactiveDims : List PtxDim -> List PtxDim -> Either String ()
    checkInactiveDims _ [] = Right ()
    checkInactiveDims active (d :: ds) =
      if elem d active then checkInactiveDims active ds
      else if gridDimOf hdr d /= AxisConst 1 || blockDimOf hdr d /= 1 then
        Left ("unmapped PTX launch dimension " ++ dimSuffix d
              ++ " (grid=" ++ show (gridDimOf hdr d) ++ ", block=" ++ show (blockDimOf hdr d)
              ++ ") for " ++ show (length active) ++ "D parallel kernel '" ++ hdr.kernelName ++ "'")
      else checkInactiveDims active ds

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

    bindParallelRanges : List PtxDim -> List (UOpNode, AxisKind, Nat) ->
                         SM.SortedMap UOpId PtxRangeBinding ->
                         Either String (SM.SortedMap UOpId PtxRangeBinding)
    bindParallelRanges _ [] mp = Right mp
    bindParallelRanges active ((n, ax, dIdx) :: rest) mp = do
      dim <- maybe (Left "internal PTX launch dimension index error") Right (listNth dIdx active)
      case ax of
        AxisGlobal => do
          case gridDimOf hdr dim of
            AxisParamDiv slot _ => do
              [ext] <- pure n.src | _ => Left "dynamic PTX range requires one extent"
              ensure (resolveGridExtent ig spec.body.root (S (length spec.body.nodes)) ext == Just (BoundArg slot))
                ("PTX launch rule disagrees with global range v" ++ show n.nodeId)
            _ => Right ()
          bindParallelRanges active rest (SM.insert n.nodeId (BindGlobal dim) mp)
        AxisLocal =>
          if gridDimOf hdr dim /= AxisConst 1 then
            Left ("AxisLocal on " ++ dimSuffix dim ++ " cannot launch with grid" ++ dimSuffix dim
                  ++ "=" ++ show (gridDimOf hdr dim) ++ " > 1 (would execute duplicate CTAs)")
          else do
            checkLocalExtent n dim (blockDimOf hdr dim)
            bindParallelRanges active rest (SM.insert n.nodeId (BindLocal dim) mp)
        AxisWarp =>
          if dim /= DimX then
            Left ("AxisWarp must bind innermost DimX, not " ++ dimSuffix dim)
          else if hdr.gridX /= AxisConst 1 then
            Left ("AxisWarp cannot launch with grid.x=" ++ show hdr.gridX ++ " > 1")
          else if not ((hdr.blockY == 1 && hdr.blockZ == 1 && hdr.blockX <= sm86Limits.warpSize) || hdr.blockX == sm86Limits.warpSize) then
            Left ("AxisWarp requires single warp (block.x <= 32, block.y = block.z = 1) or block.x = 32, got ("
                  ++ show hdr.blockX ++ ", " ++ show hdr.blockY ++ ", " ++ show hdr.blockZ ++ ")")
          else do
            checkLocalExtent n DimX hdr.blockX
            bindParallelRanges active rest (SM.insert n.nodeId BindWarp mp)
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
  ty <- valueTyM ig extId
  sc <- parsePtxScalarTy ty
  r  <- lookupRegP st0 extId
  case sc of
    PSInt W64 Signed   => Right (r, False, st0)
    PSInt W64 Unsigned => Right (r, True,  st0)
    PSInt _   Signed   => let (r6, s1) = cvt64  r st0 in Right (r6, False, s1)
    PSInt _   Unsigned => let (r6, s1) = cvtU64 r st0 in Right (r6, True,  s1)
    _ => Left ("PTX range/reduce extent v" ++ show extId ++ " must be an integer, got " ++ show ty)

bindIdxFrom64P : IndexedGraph -> UOpId -> String -> PtxState -> Either String PtxState
bindIdxFrom64P ig p0 idx64 st0 = do
  ty <- valueTyM ig p0
  sc <- parsePtxScalarTy ty
  case sc of
    PSInt W64 _ => Right (bindP p0 idx64 st0)
    PSInt w   s =>
      let (r, s1) = r32 st0
          s2 = canonIntP w s r (op2 "cvt.u32.u64" r idx64 s1)
      in Right (bindP p0 r s2)
    _ => Left ("PTX range/reduce index param v" ++ show p0 ++ " must be an integer, got " ++ show ty)

emitThread0GuardP : PtxLaunchPlan -> String -> PtxState -> PtxState
emitThread0GuardP plan skipL st0 =
  let hdr   = plan.header
      axes : List String
      axes = (if hdr.gridX /= AxisConst 1 then ["%ctaid.x"] else [])
          ++ (if hdr.gridY /= AxisConst 1 then ["%ctaid.y"] else [])
          ++ (if hdr.gridZ /= AxisConst 1 then ["%ctaid.z"] else [])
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

paramClass : PtxParamTy -> PtxRegClass
paramClass (PParamPtr _) = RC_S64
paramClass (PParamScalar sc) = ptxScalarRegClass sc

-- The declaration only allocates the destination registers. Their first
-- contents arrive at the owner exit via the same moves as a backedge.
declareP : RegionNode -> PtxState -> Either String PtxState
declareP label st = do
  s <- foldlM alloc st label.args
  pure (if label.kind == RgnJoin then {pendingJoins := label.rgnId :: s.pendingJoins} s else s)
  where
    alloc : PtxState -> BlockArg -> Either String PtxState
    alloc s arg = case arg.argTy of
      TUnit => Right (markUnitEmittedP arg.argId s)
      ty => do
        pty <- parsePtxParamTy ty
        let (r, s1) = allocS (paramClass pty) s
        pure (bindP arg.argId r s1)

copyJumpArgsP : List (BlockArg, UOpId) -> PtxState -> Either String PtxState
copyJumpArgsP [] st = Right st
copyJumpArgsP ((arg, v) :: rest) st = case arg.argTy of
  TUnit => copyJumpArgsP rest st
  ty => do
    pty <- parsePtxParamTy ty
    case pty of
      PParamPtr _ =>
        ensure (not (SS.contains v st.sharedBufs) && isNothing (SM.lookup v st.views))
          "passing shared buffer or array view through jump is unsupported in PTX"
      PParamScalar _ => Right ()
    dest <- lookupRegP st arg.argId
    src <- lookupRegP st v
    let (tmp, s1) = allocS (paramClass pty) st
    -- Save on descent and write on return. All sources precede all writes.
    s2 <- copyJumpArgsP rest (emitCopyParamP pty tmp src s1)
    pure (emitCopyParamP pty dest tmp s2)

emitShuffleP : IndexedGraph -> UOpNode -> ShuffleMode -> PtxState -> Either String PtxState
emitShuffleP ig nd sm st0 =
  case nd.src of
    [valId, laneId] => do
      valTy <- valueTyM ig valId
      laneTy <- valueTyM ig laneId
      ensure (valTy == nd.ty) ("shuffle result type mismatch at v" ++ show nd.nodeId)
      valSc  <- parsePtxScalarTy nd.ty
      laneSc <- parsePtxScalarTy laneTy
      valR   <- lookupRegP st0 valId
      laneR0 <- lookupRegP st0 laneId
      (lane32, s1) <- laneTo32 laneSc laneTy laneR0 st0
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
    _ => Left "shuffle expects [val, laneOrMask] in PTX"
  where
    laneTo32 : PtxScalarTy -> Ty -> String -> PtxState -> Either String (String, PtxState)
    laneTo32 (PSInt W64 _) _ lr st = let (r, s) = r32 st in Right (r, op2 "cvt.u32.u64" r lr s)
    laneTo32 (PSInt w   s) _ lr st = Right (maskSubWordP w s lr st)
    laneTo32 _ origTy _ _ = Left ("shuffle lane/mask operand must be an integer, got " ++ show origTy)

mutual
  emitStmtsListP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
                   Nat -> RegionId -> List GpuSite -> PtxState -> Either String PtxState
  emitStmtsListP _ _ _ _ _ [] st = Right st
  emitStmtsListP fg ig rMap depth rgnId (site :: rest) st = do
    st1 <- case site of
      BindLabel child => declareP child st
      EmitBinding n => emitStmtP fg ig rMap depth n st
    st2 <- flushPureP fg ig rgnId st1
    emitStmtsListP fg ig rMap depth rgnId rest st2

  emitSpanP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
              Nat -> RegionId -> List GpuSite -> PtxState -> Either String PtxState
  emitSpanP fg ig rMap depth rgnId stmts st0 = do
    st1 <- flushPureP fg ig rgnId st0
    emitStmtsListP fg ig rMap depth rgnId stmts st1

  emitBodyP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
              Nat -> RegionId -> PtxReturnTarget -> PtxState -> Either String PtxState
  emitBodyP fg ig rMap depth rid out st = do
    s <- emitRegionP fg ig rMap depth rid out [] ({pendingJoins := []} st)
    pure ({pendingJoins := st.pendingJoins} s)

  emitReduceStepP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
                    Nat -> RegionId -> String -> AcOp -> PtxScalarTy ->
                    PtxState -> Either String PtxState
  emitReduceStepP _ _ _ Z _ _ _ _ _ = Left "region nesting exceeded graph region count"
  emitReduceStepP fg ig rMap (S depth) bodyRgn accReg ac accSc st0 = do
    let (stepL, s1) = freshLbl "red_step" st0
    s2 <- emitBodyP fg ig rMap depth bodyRgn (RetReduceVal accReg ac accSc stepL) s1
    Right (label stepL s2)

  emitStmtP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
              Nat -> UOpNode -> PtxState -> Either String PtxState
  emitStmtP _ _ _ Z _ _ = Left "region nesting exceeded graph region count"
  emitStmtP fg ig rMap (S depth) nd st =
    if opRole nd.op == RolePure then emitPureNodeP ig nd st
    else case nd.instr of
      InstAlloc AllocLocal  => Right st
      InstAlloc AllocShared => Right st
      InstBarrier ScopeThread => Right st
      InstBarrier ScopeWarp   => Right (insn "bar.warp.sync 0xffffffff;" st)
      InstBarrier ScopeCta    => Right (insn "bar.sync 0;" st)
      InstBarrier ScopeDevice => Right (insn "membar.gl;" st)
      InstBarrier ScopeSystem => Right (insn "membar.sys;" st)
      InstShuffle sm => emitShuffleP ig nd sm st
      InstLoad mode =>
        case nd.src of
          [buf, ix] => do
            elSc  <- parsePtxScalarTy nd.ty
            bufTy <- valueTyM ig buf
            ensure (isArrayTy bufTy && arrayElemTy bufTy == nd.ty)
              ("load buffer/element type mismatch at v" ++ show nd.nodeId)
            ensure (mode /= LoadMaybeCell && not (mode == LoadUnalignedBytes && ptxScalarBytes elSc > 1))
              ("unsupported load mode '" ++ loadModeName mode ++ "' in PTX at v" ++ show nd.nodeId)
            (addr, sh, s1) <- emitIndexedAddrP ig buf [ix] elSc st
            let (val, s2) = emitLoadScalarP elSc addr (if sh then ".shared" else ".global") s1
            Right (bindP nd.nodeId val s2)
          _ => Left "load expects [buf, idx] in PTX"
      InstStore mode =>
        case nd.src of
          [buf, ix, val] => do
            valTy <- valueTyM ig val
            bufTy <- valueTyM ig buf
            elSc  <- parsePtxScalarTy valTy
            ensure (isArrayTy bufTy && arrayElemTy bufTy == valTy)
              ("store buffer/value type mismatch at v" ++ show nd.nodeId)
            ensure (not (mode == StoreUnalignedBytes && ptxScalarBytes elSc > 1))
              ("unsupported store mode '" ++ storeModeName mode ++ "' in PTX at v" ++ show nd.nodeId)
            (addr, sh, s1) <- emitIndexedAddrP ig buf [ix] elSc st
            valR <- lookupRegP s1 val
            Right (emitStoreScalarP elSc addr valR sh s1)
          _ => Left "store expects [buf, idx, val] in PTX"
      InstRange _ bodyId =>
        case nd.src of
          [ext] => do
            binding <- maybe (Left ("unplanned OpRange v" ++ show nd.nodeId ++ " in PTX")) Right (SM.lookup nd.nodeId rMap)
            rb      <- maybe (Left "malformed range: missing body region in PTX") Right (findRgnM ig bodyId)
            let [p0] = rb.params | _ => Left "range expects one index in PTX"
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
                s10 <- emitBodyP fg ig rMap depth rb.rgnId (RetRangeExit endL) s9
                Right (label endL s10)
              BindLocal dim => do
                let dSfx = dimSuffix dim
                    (endL, s1) = freshLbl "rng_end" s0
                    (rT, s2) = r32 s1
                    (idx64, s3) = cvtU64 rT (mov ".u32" rT ("%tid" ++ dSfx) s2)
                    s4 = brUnless cmp64 idx64 ext64 endL s3
                s5 <- bindIdxFrom64P ig p0 idx64 s4
                s6 <- emitBodyP fg ig rMap depth rb.rgnId (RetRangeExit endL) s5
                Right (label endL s6)
              BindWarp => do
                let (endL, s1) = freshLbl "rng_end" s0
                    (rL, s2) = r32 s1
                    (idx64, s3) = cvtU64 rL (mov ".u32" rL "%laneid" s2)
                    s4 = brUnless cmp64 idx64 ext64 endL s3
                s5 <- bindIdxFrom64P ig p0 idx64 s4
                s6 <- emitBodyP fg ig rMap depth rb.rgnId (RetRangeExit endL) s5
                Right (label endL s6)
              BindSeqLoop => do
                let (idx64, s1) = r64 s0
                    (hdr,  s2) = freshLbl "lp_hdr" (mov ".b64" idx64 "0" s1)
                    (step, s3) = freshLbl "lp_step" s2
                    (end,  s4) = freshLbl "lp_end" s3
                    s5 = brUnless cmp64 idx64 ext64 end (label hdr s4)
                s6 <- bindIdxFrom64P ig p0 idx64 s5
                s7 <- emitBodyP fg ig rMap depth rb.rgnId (RetRangeExit step) s6
                Right (label end (insn ("bra " ++ hdr ++ ";") (op3 "add.u64" idx64 idx64 "1" (label step s7))))
          _ => Left "malformed range in PTX"
      InstReduce _ _ =>
        case viewReduction nd of
          Just red => do
            rb <- maybe (Left "malformed reduce: missing body region in PTX") Right (findRgnM ig red.bodyId)
            let [p0] = rb.params | _ => Left "malformed reduce: expected one index parameter in PTX"
            accSc <- parsePtxScalarTy red.accTy
            initR <- lookupRegP st red.seed
            (ext64, extUns, s0) <- emitWidenExtent64P ig red.extent st
            let cmp64 = if extUns then "lo.u64" else "lt.s64"
                (acc, s1) = allocS (ptxScalarRegClass accSc) s0
                (iv,  s2) = r64 s1
                (hdr, s3) = freshLbl "red_hdr" (mov ".b64" iv "0" (emitCopyScalarP accSc acc initR s2))
                (step,s4) = freshLbl "red_step" s3
                (end, s5) = freshLbl "red_end" s4
                s6 = brUnless cmp64 iv ext64 end (label hdr s5)
            s7 <- bindIdxFrom64P ig p0 iv s6
            s8 <- emitBodyP fg ig rMap depth rb.rgnId (RetReduceVal acc red.combiner accSc step) s7
            let s9 = label end (insn ("bra " ++ hdr ++ ";") (op3 "add.u64" iv iv "1" (label step s8)))
            Right (bindP nd.nodeId acc s9)
          Nothing => Left "malformed reduce in PTX"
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
        spine <- gpuSpine ig rn
        st1 <- emitSpanP fg ig rMap depth rgnId spine st0
        case findNodeM ig rn.term of
          Nothing => Left "missing terminator in PTX"
          Just term => do
            st2 <- emitTermP fg ig rMap depth rn term retTgt activeLoops st1
            flushPendingJoinsP fg ig rMap depth joinMark retTgt activeLoops st2

  emitTermP : FnGraph -> IndexedGraph -> SM.SortedMap UOpId PtxRangeBinding ->
              Nat -> RegionNode -> UOpNode -> PtxReturnTarget -> List (RegionId, String) ->
              PtxState -> Either String PtxState
  emitTermP fg ig rMap depth rn term retTgt activeLoops st =
    case term.instr of
      InstReturn =>
        case retTgt of
          RetKernel plan =>
            let hdr = plan.header
            in case hdr.implicitOut of
              Nothing => Right (insn "ret;" st)
              Just imp =>
                case term.src of
                  [rv] => do
                    rvTy <- valueTyM ig rv
                    rvSc <- parsePtxScalarTy rvTy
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
            if rn.kind == RgnRangeBody && null rn.decls then Right st
            else Right (insn ("bra " ++ stepL ++ ";") st)
          RetReduceVal accReg ac accSc stepL =>
            case term.src of
              [r0] => do
                r0Ty <- valueTyM ig r0
                r0Sc <- parsePtxScalarTy r0Ty
                ensure (r0Sc == accSc) "reduce body return type mismatch in PTX"
                r0R <- lookupRegP st r0
                s1  <- emitCombineScalarP ac accSc accReg accReg r0R st
                if rn.kind == RgnReduceBody && null rn.decls then Right s1
                  else Right (insn ("bra " ++ stepL ++ ";") s1)
              _ => Left "reduce body must terminate with single return value in PTX"
      InstUnreachable True => Right (insn "trap;" st)
      InstSwitch arms defR =>
        case term.src of
          [sc] => do
            scTy <- valueTyM ig sc
            scSc <- parsePtxScalarTy scTy
            scR  <- lookupRegP st sc
            let (endL, s1) = freshLbl "sw_end" st
                grouped = gpuArms arms defR
                armPairs = map (\(t, _) => (armLabel t, t)) grouped
            s2 <- foldlM (\s, (t, keys) => foldlM (dispatch scSc scR (armLabel t)) s keys) s1 grouped
            s3 <- emitRegionP fg ig rMap depth defR retTgt activeLoops s2
            s4 <- emitSwitchArmBodiesP fg ig rMap depth retTgt activeLoops endL armPairs (insn ("bra " ++ endL ++ ";") s3)
            Right (label endL s4)
          _ => Left "switch expects 1 scrutinee in PTX"
      InstJump targetR => do
        edge <- gpuJump ig rn (map fst activeLoops) st.pendingJoins targetR term.src
        s1 <- copyJumpArgsP edge.moves st
        case edge.transfer of
          EnterJoin => Right (insn ("bra L_join_r" ++ show targetR ++ ";") s1)
          RepeatLoop => do
            Just lp <- pure (lookup targetR activeLoops) | Nothing => Left "missing PTX loop label"
            Right (insn ("bra " ++ lp ++ ";") s1)
          EnterLoop =>
            let (lp, s2) = freshLbl ("loop_r" ++ show targetR) s1
            in emitRegionP fg ig rMap depth targetR retTgt ((targetR, lp) :: activeLoops) (label lp s2)
      _ => Left ("unsupported terminator in PTX kernel: " ++ opName term.op)
    where
      armLabel : RegionId -> String
      armLabel r = "L_switch_r" ++ show r

      dispatch : PtxScalarTy -> String -> String -> PtxState -> Integer -> Either String PtxState
      dispatch (PSFloat _) _ _ _ _ = Left "switch scrutinee cannot be floating-point in PTX"
      dispatch PSBool src dest s k =
        Right (insn ((if k == 0 then "@!" else "@") ++ src ++ " bra " ++ dest ++ ";") s)
      dispatch (PSInt w sign) src dest s k =
        let (pm, sa) = rP s
            cmp = op3 (ptxIntEqOpc w sign k) pm src (ptxIntLit w sign k) sa
        in Right (insn ("@" ++ pm ++ " bra " ++ dest ++ ";") cmp)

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
  -- All paths pass the same plan and emitted-resource checks before
  -- serializing either the kernel or its host-visible launch contract.
  kBody <- wrapPtxLaunchPlan plan st
  let bp = buildPtxBindingPlan plan spec.params st.sfuUse
  Right ("// " ++ formatLaunchDescriptor spec.launch ++ "\n" ++ formatPtxBindingPlan bp ++ kBody, bp)

||| Emit one validated `sm_86` PTX kernel alongside its structured `PtxBindingPlan`
||| (always `execStatus = RungEmitted`).
public export
emitPtxKernelWithPlan : GpuKernelSpec -> Either String (String, PtxBindingPlan)
emitPtxKernelWithPlan spec = do
  let ig = indexKernel spec
  hdr <- validatePtxKernelHeader spec ig
  let depth   = S (S (length spec.body.regions) * 3)
      sMap    = seqOnlyRangeMap spec.body
      spanFn  = \rid, ss, s => do
        sites <- traverse (gpuBinding ig) ss
        emitSpanP spec.body ig sMap depth rid sites s
      redStep = \br, acc, ac, ty, s => emitReduceStepP spec.body ig sMap depth br acc ac ty s
  (plan, st) <- case spec.launch of
    MapTiledMma m => do
      state <- emitAmpereTensorMma hdr spec ig m initPtxState
      let mma = MkPtxLaunchPlan hdr DirReqNtid [] m.sched.sharedBytes 0 16
                   (RemMmaCpAsyncZeroFill m.sched.tileN m.sched.tileK)
                   m.sched.regsPerThread SM.empty
      Right (mma, state)
    MapWarpPerRow _ _ rp rows wm =>
      emitWarpButterflyReducePlan hdr spec ig wm (RowPerWarp rp rows) spanFn redStep initPtxState
    MapGlobalReduce _ out wm =>
      emitWarpButterflyReducePlan hdr spec ig wm (SingleCta out) spanFn redStep initPtxState
    MapGroupPerRow {} => Left "PTX has no online threadgroup reduction implementation"
    MapSingleGroup {} => Left "PTX has no online threadgroup reduction implementation"
    _ => emitGeneralPtxKernel hdr spec ig
  finalizePtxKernel spec plan st

public export
emitPTX : List GpuKernelSpec -> Either String PtxEmitResult
emitPTX kernels = do
  emitted <- emitKernelBatch emitPtxKernelWithPlan kernels
  let target = hwTargetOf HwPtxSm86
      (sources, plans) = unzip emitted
  let hdr = "// Generated by idris-llvm PTX backend (" ++ target.name
            ++ ", warp=" ++ show target.warpWidth ++ ", status=emitted)\n"
            ++ ".version " ++ sm86Limits.ptxVersion ++ "\n"
            ++ ".target " ++ sm86Limits.archName ++ "\n"
            ++ ".address_size 64\n\n"
  Right (MkPtxEmitResult (hdr ++ fastConcat sources) plans)
