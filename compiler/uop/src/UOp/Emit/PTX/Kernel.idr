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
evalPtxLaunchGrid : GpuKernelSpec -> List LaunchArg -> Either String DispatchGrid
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
    checkParams : Nat -> SS.SortedSet String -> List KernelParam -> List BlockArg ->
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
isDynamic (AxisParamDiv _ _ _) = True
isDynamic _ = False

axisSuffix : ElementDim -> String
axisSuffix ElementX = ".x"
axisSuffix ElementY = ".y"

maxParamAlignBytes : List PtxKernelParam -> Nat
maxParamAlignBytes = foldl step 1
  where
    step : Nat -> PtxKernelParam -> Nat
    step acc p =
      case p.ty of
        PParamPtr elSc => max acc (ptxScalarBytes elSc)
        PParamScalar _ => acc

planGeneralPtxLaunch : PtxKernelHeader -> GpuKernelSpec -> Either String PtxLaunchPlan
planGeneralPtxLaunch hdr spec = do
  let fg    = spec.body
  allocs <- traverse sharedAlloc spec.buffers
  let needsReq = not (null allocs) || any isDynamic [hdr.gridX, hdr.gridY, hdr.gridZ]
                 || any needsBlock fg.nodes
      dir      = if needsReq then DirReqNtid else DirMaxNtid
      remMode  = case spec.launch of MapScalar => RemNone; _ => RemExtentBounds
      vecAlign = maxParamAlignBytes hdr.params
  Right (MkPtxLaunchPlan hdr dir allocs spec.sharedMemBytes 0 vecAlign remMode 0)
  where
    needsBlock : UOpNode -> Bool
    needsBlock n = case n.instr of
      InstRange AxisLocal _ => True
      InstRange AxisWarp _ => True
      InstBarrier ScopeCta => True
      InstBarrier ScopeWarp => True
      InstShuffle _ => True
      _ => False

    sharedAlloc : SharedBuffer -> Either String PtxSharedAlloc
    sharedAlloc b = do
      sc <- parsePtxScalarTy b.ty
      pure (MkPtxSharedAlloc b.node ("smem_n" ++ show b.node) (physicalSlots b * ptxScalarBytes sc))

-- 2. Structured Statement & Region Lowering (100% Structurally Total)

-- No spills. Every lane owns a contiguous, disjoint slice charged
-- to the block. Re-entering a lexical allocation initializes it again.
allocateScratchP : GpuKernelSpec -> SharedBuffer -> PtxState -> Either String PtxState
allocateScratchP spec b st = case b.space of
  BlockTile => Right st
  LanePrivate => Left "Metal scratch layout in PTX"
  LaneSlices _ => do
    base <- lookupRegP st b.node
    let bytes = show (b.count * deviceStride b.ty)
        (tid,s1) = r32 st
        (row,s2) = r32 (mov ".u32" tid "%tid.x" s1)
        s3 = if spec.blockY == 1 then s2 else
               op3 "add.u32" tid tid row
                 (op3 "mul.lo.u32" row row (show spec.blockX) (mov ".u32" row "%tid.y" s2))
        (ptr,s4) = r64 s3
        (cur,s5) = r64 (op3 "add.u64" ptr base ptr (op3 "mul.wide.u32" ptr tid bytes s4))
        (end,s6) = r64 (mov ".u64" cur ptr s5)
        (again,s7) = freshLbl "clear" (op3 "add.u64" end ptr bytes s6)
        s8 = op2 "st.shared.u8" ("[" ++ cur ++ "]") row (label again (mov ".u32" row "0" s7))
        s9 = brUnless "eq.u64" cur end again (op3 "add.u64" cur cur "1" s8)
    pure (bindP b.node ptr s9)

data PtxReturnTarget
  = RetKernel PtxLaunchPlan
  | RetRangeExit String
  | RetReduceVal String AcOp PtxScalarTy String

threadIndexP : ThreadIndex -> PtxState -> (String, PtxState)
threadIndexP which st =
  let (t, s1) = r32 st
      tid = \name => cvtU64 t (mov ".u32" t name s1)
  in case which of
    BindLocal dim => tid ("%tid" ++ axisSuffix dim)
    BindWarp => tid "%laneid"
    BindGlobal dim =>
      let d = axisSuffix dim
          (c, s2) = r32 s1; (n, s3) = r32 s2
          (dt, s4) = cvtU64 t (mov ".u32" t ("%tid" ++ d) s3)
          (ix, s5) = r64 s4
      in (ix, insn ("mad.wide.u32 " ++ ix ++ ", " ++ c ++ ", " ++ n ++ ", " ++ dt ++ ";")
              $ mov ".u32" n ("%ntid" ++ d) $ mov ".u32" c ("%ctaid" ++ d) s5)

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
  pure (if label.kind == RgnJoin then {pendingJoins := (label.rgnId,s.emitted) :: s.pendingJoins} s else s)
  where
    alloc : PtxState -> BlockArg -> Either String PtxState
    alloc s arg = case arg.argTy of
      TUnit => Right (markUnitEmittedP arg.argId s)
      ty => do
        pty <- parsePtxParamTy ty
        let (r, s1) = allocS (paramClass pty) s
        pure (bindP arg.argId r s1)

copyJumpArgsP : IndexedGraph -> List (BlockArg, UOpId) -> PtxState -> Either String PtxState
copyJumpArgsP _ [] st = Right st
copyJumpArgsP ig ((arg, v) :: rest) st = case arg.argTy of
  TUnit => copyJumpArgsP ig rest st
  ty => do
    pty <- parsePtxParamTy ty
    case pty of
      PParamPtr _ =>
        ensure (not (SS.contains v st.sharedBufs) && isNothing (SM.lookup v ig.views))
          "passing shared buffer or array view through jump is unsupported in PTX"
      PParamScalar _ => Right ()
    dest <- lookupRegP st arg.argId
    src <- lookupRegP st v
    let (tmp, s1) = allocS (paramClass pty) st
    -- Save on descent and write on return. All sources precede all writes.
    s2 <- copyJumpArgsP ig rest (emitCopyParamP pty tmp src s1)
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
  emitStmtsListP : GpuKernelSpec -> IndexedGraph ->
                   Nat -> List GpuSite -> PtxState -> Either String PtxState
  emitStmtsListP _ _ _ [] st = Right st
  emitStmtsListP spec ig depth (site :: rest) st = do
    st1 <- case site of
      BindLabel child => declareP child st
      EmitBinding n => emitStmtP spec ig depth n st
    emitStmtsListP spec ig depth rest st1

  emitBodyP : GpuKernelSpec -> IndexedGraph ->
              Nat -> RegionId -> PtxReturnTarget -> PtxState -> Either String PtxState
  emitBodyP spec ig depth rid out st = do
    s <- emitRegionP spec ig depth rid out [] ({pendingJoins := []} st)
    pure ({pendingJoins := st.pendingJoins} s)

  emitSerialP : GpuKernelSpec -> IndexedGraph -> Nat -> RegionId -> UOpId -> UOpId ->
                (String -> PtxReturnTarget) -> PtxState -> Either String PtxState
  emitSerialP spec ig depth body extent param exit st = do
    limit <- lookupRegP st extent
    let (iv, s1) = r64 st
        (hdr, s2) = freshLbl "lp_hdr" (mov ".b64" iv "0" s1)
        (step,s3) = freshLbl "lp_step" s2
        (end, s4) = freshLbl "lp_end" s3
        s5 = brUnless "lt.s64" iv limit end (label hdr s4)
    s6 <- emitBodyP spec ig depth body (exit step) (bindP param iv s5)
    Right (label end (insn ("bra " ++ hdr ++ ";") (op3 "add.u64" iv iv "1" (label step s6))))

  emitReduceStepP : GpuKernelSpec -> IndexedGraph ->
                    Nat -> RegionId -> String -> AcOp -> PtxScalarTy ->
                    PtxState -> Either String PtxState
  emitReduceStepP _ _ Z _ _ _ _ _ = Left "region nesting exceeded graph region count"
  emitReduceStepP spec ig (S depth) bodyRgn accReg ac accSc st0 = do
    let (stepL, s1) = freshLbl "red_step" st0
    s2 <- emitBodyP spec ig depth bodyRgn (RetReduceVal accReg ac accSc stepL) s1
    Right (label stepL s2)

  emitStmtP : GpuKernelSpec -> IndexedGraph ->
              Nat -> UOpNode -> PtxState -> Either String PtxState
  emitStmtP _ _ Z _ _ = Left "region nesting exceeded graph region count"
  emitStmtP spec ig (S depth) nd st0 = do
    ready <- demandP spec.body ig nd.src st0
    let st = if nd.ty == TUnit then markUnitEmittedP nd.nodeId ready else ready
    if gpuExpression nd then emitExpressionP ig nd st else case nd.instr of
      InstAlloc _ => do b <- scratchAt spec nd.nodeId; allocateScratchP spec b st
      InstBarrier ScopeThread => Right st
      InstBarrier ScopeWarp   => Right (insn "bar.warp.sync 0xffffffff;" st)
      InstBarrier ScopeCta    => Right (insn "bar.sync 0;" st)
      InstBarrier ScopeDevice => Right (insn "membar.gl;" st)
      InstBarrier ScopeSystem => Right (insn "membar.sys;" st)
      InstShuffle sm => emitShuffleP ig nd sm st
      InstLoad =>
        case nd.src of
          [buf, ix] => do
            elSc  <- parsePtxScalarTy nd.ty
            bufTy <- valueTyM ig buf
            ensure (isArrayTy bufTy && arrayElemTy bufTy == nd.ty)
              ("load buffer/element type mismatch at v" ++ show nd.nodeId)
            (addr, sh, s1) <- emitIndexedAddrP ig buf [ix] elSc st
            let (val, s2) = emitLoadScalarP elSc addr (if sh then ".shared" else ".global") s1
            Right (bindP nd.nodeId val s2)
          _ => Left "load expects [buf, idx] in PTX"
      InstStore =>
        case nd.src of
          [buf, ix, val] => do
            valTy <- valueTyM ig val
            bufTy <- valueTyM ig buf
            elSc  <- parsePtxScalarTy valTy
            ensure (isArrayTy bufTy && arrayElemTy bufTy == valTy)
              ("store buffer/value type mismatch at v" ++ show nd.nodeId)
            (addr, sh, s1) <- emitIndexedAddrP ig buf [ix] elSc st
            valR <- lookupRegP s1 val
            Right (emitStoreScalarP elSc addr valR sh s1)
          _ => Left "store expects [buf, idx, val] in PTX"
      InstRange {} => do
        (binding, ext, body, p0) <- plannedRange spec nd
        case binding of
          BindSeqLoop _ => emitSerialP spec ig depth body ext p0 RetRangeExit st
          PerThread coord => do
            limit <- lookupRegP st ext
            let (end, s1) = freshLbl "rng_end" st
                (iv, s2) = threadIndexP coord s1
                s3 = brUnless "lt.s64" iv limit end s2
            s4 <- emitBodyP spec ig depth body (RetRangeExit end) (bindP p0 iv s3)
            Right (label end s4)
      InstReduce {} => do
        (red, p0) <- plannedReduction spec nd
        accSc <- parsePtxScalarTy red.accTy
        seed <- lookupRegP st red.seed
        let (acc, s1) = allocS (ptxScalarRegClass accSc) st
        s2 <- emitSerialP spec ig depth red.bodyId red.extent p0 (RetReduceVal acc red.combiner accSc)
                (emitCopyScalarP accSc acc seed s1)
        Right (bindP nd.nodeId acc s2)
      _      => Left ("unsupported statement op in PTX kernel: " ++ opName nd.op)

  emitSwitchArmBodiesP : GpuKernelSpec -> IndexedGraph ->
                         Nat -> PtxReturnTarget -> List (RegionId, String) ->
                         String -> List (String, RegionId) -> PtxState -> Either String PtxState
  emitSwitchArmBodiesP _ _ _ _ _ _ [] st = Right st
  emitSwitchArmBodiesP spec ig depth retTgt activeLoops endL ((lbl, tgt) :: rest) st0 = do
    st1 <- emitRegionP spec ig depth tgt retTgt activeLoops (label lbl st0)
    emitSwitchArmBodiesP spec ig depth retTgt activeLoops endL rest (insn ("bra " ++ endL ++ ";") st1)

  flushPendingJoinsP : GpuKernelSpec -> IndexedGraph ->
                       Nat -> Nat -> PtxReturnTarget -> List (RegionId, String) ->
                       PtxState -> Either String PtxState
  flushPendingJoinsP _ _ Z joinMark _ _ st0 =
    if length st0.pendingJoins <= joinMark then Right st0
    else Left "region nesting exceeded graph region count while flushing joins"
  flushPendingJoinsP spec ig (S d') joinMark retTgt activeLoops st0 =
    if length st0.pendingJoins <= joinMark then Right st0
    else case st0.pendingJoins of
      [] => Right st0
      ((jid, scope) :: rest) => do
        st1 <- emitRegionP spec ig d' jid retTgt activeLoops
                 (label ("L_join_r" ++ show jid) ({ pendingJoins := rest, emitted := scope } st0))
        flushPendingJoinsP spec ig d' joinMark retTgt activeLoops st1

  emitRegionP : GpuKernelSpec -> IndexedGraph ->
                Nat -> RegionId -> PtxReturnTarget -> List (RegionId, String) ->
                PtxState -> Either String PtxState
  emitRegionP _ _ Z _ _ _ _ = Left "region nesting exceeded graph region count"
  emitRegionP spec ig (S depth) rgnId retTgt activeLoops st0 =
    case findRgnM ig rgnId of
      Nothing => Left "missing region in PTX"
      Just rn => do
        let joinMark = length st0.pendingJoins
        spine <- gpuSpine ig rn
        st1 <- emitStmtsListP spec ig depth spine st0
        case findNodeM ig rn.term of
          Nothing => Left "missing terminator in PTX"
          Just term => do
            ready <- demandP spec.body ig term.src st1
            st2 <- emitTermP spec ig depth rn term retTgt activeLoops ready
            end <- flushPendingJoinsP spec ig depth joinMark retTgt activeLoops st2
            pure ({emitted := st0.emitted} end)

  emitTermP : GpuKernelSpec -> IndexedGraph ->
              Nat -> RegionNode -> UOpNode -> PtxReturnTarget -> List (RegionId, String) ->
              PtxState -> Either String PtxState
  emitTermP spec ig depth rn term retTgt activeLoops st =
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
            s3 <- emitRegionP spec ig depth defR retTgt activeLoops s2
            s4 <- emitSwitchArmBodiesP spec ig depth retTgt activeLoops endL armPairs (insn ("bra " ++ endL ++ ";") s3)
            Right (label endL s4)
          _ => Left "switch expects 1 scrutinee in PTX"
      InstJump targetR => do
        edge <- gpuJump ig rn (map fst activeLoops) st.pendingJoins targetR term.src
        s1 <- copyJumpArgsP ig edge.moves st
        case edge.transfer of
          EnterJoin => Right (insn ("bra L_join_r" ++ show targetR ++ ";") s1)
          RepeatLoop => do
            Just lp <- pure (lookup targetR activeLoops) | Nothing => Left "missing PTX loop label"
            Right (insn ("bra " ++ lp ++ ";") s1)
          EnterLoop =>
            let (lp, s2) = freshLbl ("loop_r" ++ show targetR) s1
            in emitRegionP spec ig depth targetR retTgt ((targetR, lp) :: activeLoops) (label lp s2)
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
  plan <- planGeneralPtxLaunch hdr spec
  let fg    = spec.body
      depth = S (S (length fg.regions) * 3)
  st1 <- loadValidatedParamsP hdr ig fg.root initPtxState
  let st2 = declareValidatedSharedAllocsP plan.sharedAllocs st1
  st3 <- emitRegionP spec ig depth fg.root (RetKernel plan) [] st2
  Right (plan, st3)

finalizePtxKernel : GpuKernelSpec -> PtxLaunchPlan -> PtxState -> Either String (String, PtxBindingPlan)
finalizePtxKernel spec plan st = do
  -- All paths pass the same plan and emitted-resource checks before
  -- serializing either the kernel or its host-visible launch contract.
  kBody <- wrapPtxLaunchPlan plan st
  let bp = buildPtxBindingPlan plan spec.params
  Right ("// " ++ formatLaunchDescriptor spec.launch ++ "\n" ++ formatPtxBindingPlan bp ++ kBody, bp)

||| Emit one validated `sm_86` PTX kernel alongside its structured `PtxBindingPlan`
||| (always `execStatus = RungEmitted`).
public export
emitPtxKernelWithPlan : GpuKernelSpec -> Either String (String, PtxBindingPlan)
emitPtxKernelWithPlan spec = do
  let ig = indexKernel spec
  hdr <- validatePtxKernelHeader spec ig
  let depth   = S (S (length spec.body.regions) * 3)
      spanFn  = \ss, s => do
        sites <- traverse (gpuBinding ig) ss
        emitStmtsListP spec ig depth sites s
      redStep = \br, acc, ac, ty, s => emitReduceStepP spec ig depth br acc ac ty s
  (plan, st) <- case spec.launch of
    MapTiledMma _ => emitAmpereTensorMma hdr spec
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
