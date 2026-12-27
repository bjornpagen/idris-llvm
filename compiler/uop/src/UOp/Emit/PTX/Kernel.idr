-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| One profile-indexed dispatch, shared by every admitted PTX architecture.
module UOp.Emit.PTX.Kernel

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import Data.String
import Data.Vect
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Alu
import UOp.Emit.PTX.Mma
import UOp.Emit.PTX.Reduce
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

axisSuffix : ElementDim -> String
axisSuffix ElementX = ".x"
axisSuffix ElementY = ".y"

sharedAlloc : SharedBuffer -> Either PtxFault PtxSharedAlloc
sharedAlloc b = do
  sc <- parsePtxScalarTy b.ty
  pure (Reserve (LocalBuffer b.node) (physicalSlots b * ptxScalarBytes sc))

-- No spills. Every lane owns a contiguous, disjoint slice charged
-- to the block. Re-entering a lexical allocation initializes it again.
allocateScratchP : GpuKernelSpec p -> SharedBuffer -> PtxState -> Either PtxFault PtxState
allocateScratchP spec b st = case b.space of
  BlockTile => Right st
  LanePrivate => Left (PtxScratchSpace b.node)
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

data PtxReturnTarget = RetKernel | RetRangeExit String | RetReduceVal String AcOp PtxScalarTy String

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

storeResultP : GpuKernelSpec p -> PtxScalarTy -> String -> PtxState -> PtxState
storeResultP spec sc reg st =
  let (gx, gy, gz) = launchGridRules spec.launch
      (bx, by, bz) = launchBlockDims spec.launch
      store = emitStoreScalarP sc st.outBufReg reg False
      axes : List String
      axes = mapMaybe (\(cond, reg) => toMaybe cond reg)
               [ (gx /= AxisConst 1, "%ctaid.x"), (gy /= AxisConst 1, "%ctaid.y"), (gz /= AxisConst 1, "%ctaid.z")
               , (bx > 1, "%tid.x"), (by > 1, "%tid.y"), (bz > 1, "%tid.z") ]
  in case axes of
       [] => store st
       (a0 :: rest) =>
         let (skipL, st0) = freshLbl "imp_skip" st
             (acc, s1) = r32 st0
             s2 = mov ".u32" acc a0 s1
             s3 = foldl (\s, ax =>
                          let (t, sa) = r32 s
                          in op3 "or.b32" acc acc t (mov ".u32" t ax sa)) s2 rest
         in label skipL (store (brUnless "eq.u32" acc "0" skipL s3))

paramClass : PtxParamTy -> PtxRegClass
paramClass (PParamPtr _) = RC_S64
paramClass (PParamScalar sc) = ptxScalarRegClass sc

-- The declaration only allocates the destination registers. Their first
-- contents arrive at the owner exit via the same moves as a backedge.
declareP : RegionNode -> PtxState -> Either PtxFault PtxState
declareP label st = do
  s <- foldlM alloc st label.args
  pure (if label.kind == RgnJoin then {pendingJoins := (label,s.varMap) :: s.pendingJoins} s else s)
  where
    alloc : PtxState -> BlockArg -> Either PtxFault PtxState
    alloc s arg = case arg.argTy of
      TUnit => Right (markUnitEmittedP arg.argId s)
      ty => do
        pty <- parsePtxParamTy ty
        let (r, s1) = allocS (paramClass pty) s
        pure (bindP arg.argId r s1)

copyJumpArgsP : IndexedGraph -> List (BlockArg, UOpId) -> PtxState -> Either PtxFault PtxState
copyJumpArgsP _ [] st = Right st
copyJumpArgsP ig ((arg, v) :: rest) st = case arg.argTy of
  TUnit => copyJumpArgsP ig rest st
  ty => do
    pty <- parsePtxParamTy ty
    case pty of
      PParamPtr _ =>
        when (SS.contains v st.sharedBufs || isJust (SM.lookup v ig.views)) (Left (PtxRegionJump v))
      PParamScalar _ => Right ()
    dest <- lookupRegP st arg.argId
    src <- lookupRegP st v
    let (tmp, s1) = allocS (paramClass pty) st
    -- Save on descent and write on return. All sources precede all writes.
    s2 <- copyJumpArgsP ig rest (emitCopyParamP pty tmp src s1)
    pure (emitCopyParamP pty dest tmp s2)

emitShuffleP : IndexedGraph -> UOpNode -> ShuffleMode -> PtxState -> Either PtxFault PtxState
emitShuffleP ig nd sm st0 =
  case nd.src of
    [valId, laneId] => do
      valTy <- ptxValueTy ig valId
      laneTy <- ptxValueTy ig laneId
      unless (valTy == nd.ty) (Left (PtxTypeMismatch nd.nodeId nd.op))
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
          (dst, s2) = allocS (ptxScalarRegClass valSc) s1
      Right (bindP nd.nodeId dst (emitShflSyncP modeS clamp lane32 valSc dst valR "0xffffffff" s2))
    _ => ptxArity nd
  where
    laneTo32 : PtxScalarTy -> Ty -> String -> PtxState -> Either PtxFault (String, PtxState)
    laneTo32 (PSInt W64 _) _ lr st = let (r, s) = r32 st in Right (r, op2 "cvt.u32.u64" r lr s)
    laneTo32 (PSInt w   s) _ lr st = Right (maskSubWordP w s lr st)
    laneTo32 _ origTy _ _ = Left (PtxLane nd.nodeId origTy)

arrayAddrP : IndexedGraph -> UOpNode -> UOpId -> UOpId -> Ty -> PtxState ->
             Either PtxFault (PtxScalarTy, String, Bool, PtxState)
arrayAddrP ig nd buf ix elTy st = do
  elSc  <- parsePtxScalarTy elTy
  bufTy <- ptxValueTy ig buf
  unless (isArrayTy bufTy && arrayElemTy bufTy == elTy) (Left (PtxTypeMismatch nd.nodeId nd.op))
  (addr, sh, s1) <- emitIndexedAddrP ig buf [ix] elSc st
  Right (elSc, addr, sh, s1)

mutual
  emitStmtsListP : GpuArtifact p -> (rem : List RegionNode) -> (0 bound : Nat) -> (0 fits : LTE (length rem) bound) ->
                   (0 acc : AccLT bound) -> List GpuSite -> PtxState -> Either PtxFault (SubRegions rem PtxState)
  emitStmtsListP _ rem _ _ _ [] st = Right (keepRegions {rem} st)
  emitStmtsListP kernel rem bound fits acc (site :: rest) st = do
    DoneRegions st1 rem1 le1 <- case site of
      BindLabel child => withRegions {rem} (declareP child st)
      EmitBinding n => emitStmtP kernel rem bound fits acc n st
    DoneRegions st2 rem2 le2 <- emitStmtsListP kernel rem1 bound (transitive le1 fits) acc rest st1
    pure (DoneRegions st2 rem2 (subTrans le2 le1))

  emitBodyP : GpuArtifact p -> (rem : List RegionNode) -> (0 bound : Nat) -> (0 fits : LTE (length rem) bound) ->
              (0 acc : AccLT bound) -> RegionId -> PtxReturnTarget -> PtxState -> Either PtxFault (StrictSubRegions rem PtxState)
  emitBodyP kernel rem bound fits acc rid out st = do
    DoneStrict s rest lt <- emitRegionP kernel rem bound fits acc rid out [] ({pendingJoins := []} st)
    pure (DoneStrict ({pendingJoins := st.pendingJoins} s) rest lt)

  emitSerialP : GpuArtifact p -> (rem : List RegionNode) -> (0 bound : Nat) -> (0 fits : LTE (length rem) bound) ->
                (0 acc : AccLT bound) -> RegionId -> UOpId -> UOpId -> (String -> PtxReturnTarget) -> PtxState ->
                Either PtxFault (StrictSubRegions rem PtxState)
  emitSerialP kernel rem bound fits acc body extent param exit st = do
    limit <- lookupRegP st extent
    let (iv, s1) = r64 st
        (hdr, s2) = freshLbl "lp_hdr" (mov ".b64" iv "0" s1)
        (step,s3) = freshLbl "lp_step" s2
        (end, s4) = freshLbl "lp_end" s3
        s5 = brUnless "lt.s64" iv limit end (label hdr s4)
    DoneStrict s6 rem1 lt <- emitBodyP kernel rem bound fits acc body (exit step) (bindP param iv s5)
    Right (DoneStrict (label end (insn ("bra " ++ hdr ++ ";") (op3 "add.u64" iv iv "1" (label step s6)))) rem1 lt)

  emitStmtP : GpuArtifact p -> (rem : List RegionNode) -> (0 bound : Nat) -> (0 fits : LTE (length rem) bound) ->
              (0 acc : AccLT bound) -> UOpNode -> PtxState -> Either PtxFault (SubRegions rem PtxState)
  emitStmtP kernel rem bound fits acc nd st0 = do
    let spec = artifactSpec kernel
        ig = indexKernel spec
        done = \s => Right (keepRegions {rem} s)
    ready <- demandP kernel nd.src st0
    let st = if nd.ty == TUnit then markUnitEmittedP nd.nodeId ready else ready
    if gpuExpression nd then withRegions {rem} (emitExpressionP kernel nd st) else case nd.instr of
      InstAlloc _ => mapFst PtxDevice (scratchAt spec nd.nodeId) >>= \b => withRegions {rem} (allocateScratchP spec b st)
      InstSync FenceThread => done st
      InstSync ArriveWarp  => done (insn "bar.warp.sync 0xffffffff;" st)
      InstSync ArriveCta   => done (insn "bar.sync 0;" st)
      InstSync FenceDevice => done (insn "membar.gl;" st)
      InstSync FenceSystem => done (insn "membar.sys;" st)
      InstShuffle sm => withRegions {rem} (emitShuffleP ig nd sm st)
      InstLoad =>
        case nd.src of
          [buf, ix] => do
            (elSc, addr, sh, s1) <- arrayAddrP ig nd buf ix nd.ty st
            let (val, s2) = emitLoadScalarP elSc addr (if sh then ".shared" else ".global") s1
            done (bindP nd.nodeId val s2)
          _ => ptxArity nd
      InstStore =>
        case nd.src of
          [buf, ix, val] => do
            valTy <- ptxValueTy ig val
            (elSc, addr, sh, s1) <- arrayAddrP ig nd buf ix valTy st
            valR <- lookupRegP s1 val
            done (emitStoreScalarP elSc addr valR sh s1)
          _ => ptxArity nd
      InstRange {} => do
        (binding, ext, body, p0) <- mapFst PtxDevice (plannedRange spec nd)
        case binding of
          BindSeqLoop _ => do
            DoneStrict s1 rem1 lt <- emitSerialP kernel rem bound fits acc body ext p0 RetRangeExit st
            Right (DoneRegions s1 rem1 (lteSuccLeft lt))
          PerThread coord => do
            limit <- lookupRegP st ext
            let (end, s1) = freshLbl "rng_end" st
                (iv, s2) = threadIndexP coord s1
                s3 = brUnless "lt.s64" iv limit end s2
            DoneStrict s4 rem1 lt <- emitBodyP kernel rem bound fits acc body (RetRangeExit end) (bindP p0 iv s3)
            Right (DoneRegions (label end s4) rem1 (lteSuccLeft lt))
      InstReduce {} => do
        (red, p0) <- mapFst PtxDevice (plannedReduction spec nd)
        accSc <- parsePtxScalarTy red.accTy
        seed <- lookupRegP st red.seed
        let (rAcc, s1) = allocS (ptxScalarRegClass accSc) st
        DoneStrict s2 rem1 lt <- emitSerialP kernel rem bound fits acc red.bodyId red.extent p0 (RetReduceVal rAcc red.combiner accSc)
                                   (emitCopyScalarP accSc rAcc seed s1)
        Right (DoneRegions (bindP nd.nodeId rAcc s2) rem1 (lteSuccLeft lt))
      _      => Left (PtxDevice (UnsupportedOp nd.nodeId nd.op))

  emitSwitchArmBodiesP : GpuArtifact p -> (rem : List RegionNode) -> (0 bound : Nat) -> (0 fits : LTE (length rem) bound) ->
                         (0 acc : AccLT bound) -> PtxReturnTarget -> List (RegionId, String) -> String -> List (String, RegionId) ->
                         PtxState -> Either PtxFault (SubRegions rem PtxState)
  emitSwitchArmBodiesP _ rem _ _ _ _ _ _ [] st = Right (keepRegions {rem} st)
  emitSwitchArmBodiesP kernel rem bound fits acc@(MkAccLT step) retTgt activeLoops endL ((lbl, tgt) :: rest) st0 = do
    DoneStrict st1 rem1 lt1 <- emitRegionP kernel rem bound fits acc tgt retTgt activeLoops (label lbl st0)
    DoneRegions st2 rem2 le2 <- emitSwitchArmBodiesP kernel rem1 (length rem1) reflexive (step (length rem1) (transitive lt1 fits)) retTgt activeLoops endL rest (insn ("bra " ++ endL ++ ";") st1)
    pure (DoneRegions st2 rem2 (subTrans le2 (lteSuccLeft lt1)))

  flushPendingJoinsP : GpuArtifact p -> (rem : List RegionNode) -> (0 bound : Nat) -> (0 fits : LTE (length rem) bound) ->
                       (0 acc : AccLT bound) -> RegionId -> PtxReturnTarget -> List (RegionId, String) -> PtxState ->
                       Either PtxFault (SubRegions rem PtxState)
  flushPendingJoinsP kernel rem bound fits acc@(MkAccLT step) owner retTgt activeLoops st = do
    Just (jid, scope, rest) <- pure (localJoin owner st.pendingJoins) | Nothing => Right (keepRegions {rem} st)
    DoneStrict body rem1 lt1 <- emitRegionP kernel rem bound fits acc jid retTgt activeLoops
                                  (label ("L_join_r" ++ show jid) ({ pendingJoins := rest, varMap := scope } st))
    DoneRegions final rem2 le2 <- flushPendingJoinsP kernel rem1 (length rem1) reflexive (step (length rem1) (transitive lt1 fits)) owner retTgt activeLoops body
    pure (DoneRegions final rem2 (subTrans le2 (lteSuccLeft lt1)))

  emitRegionP : GpuArtifact p -> (rem : List RegionNode) -> (0 bound : Nat) -> (0 fits : LTE (length rem) bound) ->
                (0 acc : AccLT bound) -> RegionId -> PtxReturnTarget -> List (RegionId, String) -> PtxState ->
                Either PtxFault (StrictSubRegions rem PtxState)
  emitRegionP kernel rem bound fits (MkAccLT step) rgnId retTgt activeLoops st0 = do
    let ig = indexKernel (artifactSpec kernel)
    Just (CutRegion rn rest lt0) <- pure (takeRegion rgnId rem) | Nothing => Left (PtxDevice (RegionDepth rgnId))
    spine <- mapFst PtxDevice (gpuSpine ig rn)
    DoneRegions st1 rem1 le1 <- emitStmtsListP kernel rest (length rest) reflexive (step (length rest) (transitive lt0 fits)) spine st0
    let Just term = findNodeM ig rn.term | Nothing => Left (PtxDevice (MissingTerminator rgnId rn.term))
    ready <- demandP kernel term.src st1
    DoneRegions st2 rem2 le2 <- emitTermP kernel rem1 (length rest) le1 (step (length rest) (transitive lt0 fits)) rn term retTgt activeLoops ready
    DoneRegions end rem3 le3 <- flushPendingJoinsP kernel rem2 (length rest) (transitive le2 le1) (step (length rest) (transitive lt0 fits)) rgnId retTgt activeLoops st2
    pure (DoneStrict ({varMap := st0.varMap} end) rem3 (subLT (subTrans le3 (subTrans le2 le1)) lt0))

  emitTermP : GpuArtifact p -> (rem : List RegionNode) -> (0 bound : Nat) -> (0 fits : LTE (length rem) bound) ->
              (0 acc : AccLT bound) -> RegionNode -> UOpNode -> PtxReturnTarget -> List (RegionId, String) ->
              PtxState -> Either PtxFault (SubRegions rem PtxState)
  emitTermP kernel rem bound fits acc rn term retTgt activeLoops st =
    let spec = artifactSpec kernel
        ig = indexKernel spec
        done = \s => Right (keepRegions {rem} s) in case term.instr of
      InstReturn =>
        case retTgt of
          RetKernel => if not ig.hasImplicitOut then done (insn "ret;" st) else do
            [rv] <- pure term.src | _ => Left (PtxMissingResult spec.name)
            rvTy <- ptxValueTy ig rv
            sc <- parsePtxScalarTy rvTy
            unless (rvTy == spec.body.retTy) (Left (PtxReturnType spec.name))
            reg <- lookupRegP st rv
            done (insn "ret;" (storeResultP spec sc reg st))
          RetRangeExit stepL =>
            if rn.kind == RgnRangeBody && null rn.decls then done st
            else done (insn ("bra " ++ stepL ++ ";") st)
          RetReduceVal accReg ac accSc stepL =>
            case term.src of
              [r0] => do
                r0Ty <- ptxValueTy ig r0
                r0Sc <- parsePtxScalarTy r0Ty
                unless (r0Sc == accSc) (Left (PtxReductionResult term.nodeId))
                r0R <- lookupRegP st r0
                s1  <- emitCombineScalarP ac accSc accReg accReg r0R st
                if rn.kind == RgnReduceBody && null rn.decls then done s1
                  else done (insn ("bra " ++ stepL ++ ";") s1)
              _ => ptxArity term
      InstSwitch arms defR =>
        case term.src of
          [sc] => do
            scTy <- ptxValueTy ig sc
            scSc <- parsePtxScalarTy scTy
            scR  <- lookupRegP st sc
            let (endL, s1) = freshLbl "sw_end" st
                grouped = gpuArms arms defR
                armPairs = map (\(t, _) => (armLabel t, t)) grouped
            s2 <- foldlM (\s, (t, keys) => foldlM (dispatch scSc scR (armLabel t)) s keys) s1 grouped
            DoneStrict s3 rem1 lt1 <- emitRegionP kernel rem bound fits acc defR retTgt activeLoops s2
            let 0 acc1 = case acc of MkAccLT step => step (length rem1) (transitive lt1 fits)
            DoneRegions s4 rem2 le2 <- emitSwitchArmBodiesP kernel rem1 (length rem1) reflexive acc1 retTgt activeLoops endL armPairs (insn ("bra " ++ endL ++ ";") s3)
            Right (DoneRegions (label endL s4) rem2 (subTrans le2 (lteSuccLeft lt1)))
          _ => ptxArity term
      InstJump targetR => do
        edge <- mapFst PtxDevice (gpuJump ig rn (map fst activeLoops) st.pendingJoins targetR term.src)
        s1 <- copyJumpArgsP ig edge.moves st
        case edge.transfer of
          EnterJoin => done (insn ("bra L_join_r" ++ show targetR ++ ";") s1)
          RepeatLoop => do
            Just lp <- pure (lookup targetR activeLoops) | Nothing => Left (PtxLoopLabel targetR)
            done (insn ("bra " ++ lp ++ ";") s1)
          EnterLoop =>
            let (lp, s2) = freshLbl ("loop_r" ++ show targetR) s1
            in do DoneStrict s3 rem1 lt1 <- emitRegionP kernel rem bound fits acc targetR retTgt ((targetR, lp) :: activeLoops) (label lp s2)
                  Right (DoneRegions s3 rem1 (lteSuccLeft lt1))
      _ => Left (PtxDevice (UnsupportedOp term.nodeId term.op))
    where
      armLabel : RegionId -> String
      armLabel r = "L_switch_r" ++ show r

      dispatch : PtxScalarTy -> String -> String -> PtxState -> Integer -> Either PtxFault PtxState
      dispatch (PSFloat _) _ _ _ _ = Left (PtxSwitch term.nodeId)
      dispatch PSBool src dest s k =
        Right (insn ((if k == 0 then "@!" else "@") ++ src ++ " bra " ++ dest ++ ";") s)
      dispatch (PSInt w sign) src dest s k =
        let (pm, sa) = rP s
            cmp = op3 (ptxIntEqOpc w sign k) pm src (ptxIntLit w sign k) sa
        in Right (insn ("@" ++ pm ++ " bra " ++ dest ++ ";") cmp)

emitPtxBody : {tier : PtxTier} -> (artifact : GpuArtifact (ProfPtx tier)) -> PtxParams artifact ->
              Either PtxFault (PtxBody (ProfPtx tier) artifact)
emitPtxBody {tier} artifact params = dispatch (artifactSpec artifact).launch Refl
  where
    spec : GpuKernelSpec (ProfPtx tier)
    spec = artifactSpec artifact

    redStep : RegionId -> String -> AcOp -> PtxScalarTy -> PtxState -> Either PtxFault PtxState
    redStep bodyRgn accReg ac accSc st0 = do
      let (stepL, s1) = freshLbl "red_step" st0
      DoneStrict s2 _ _ <- emitBodyP artifact spec.body.regions (length spec.body.regions) reflexive (accNat (length spec.body.regions)) bodyRgn (RetReduceVal accReg ac accSc stepL) s1
      Right (label stepL s2)

    spanFn : List UOpId -> PtxState -> Either PtxFault PtxState
    spanFn ss s = do
      sites <- mapFst PtxDevice (traverse (gpuBinding (indexKernel spec)) ss)
      (.state) <$> emitStmtsListP artifact spec.body.regions (length spec.body.regions) reflexive (accNat (length spec.body.regions)) sites s

    direct : PtxRemainderMode -> Either PtxFault (PtxBody (ProfPtx tier) artifact)
    direct mode = do
      allocs <- traverse sharedAlloc spec.buffers
      let align = foldl (\a, b => if b.role == RoleScalarArg then a else max a b.alignBytes) 1 (bindings params)
      st <- loadValidatedParamsP artifact params
      DoneStrict code _ _ <- emitRegionP artifact spec.body.regions (length spec.body.regions) reflexive (accNat (length spec.body.regions)) spec.body.root RetKernel [] (bindSharedBuffers allocs st)
      Right (Body allocs align mode code)

    dispatch : (lm : LaunchMapping (ProfPtx tier)) -> (0 picked : (artifactSpec artifact).launch = lm) ->
               Either PtxFault (PtxBody (ProfPtx tier) artifact)
    dispatch (MapTiledMma m) picked = emitTensorMma artifact params m picked
    dispatch (MapWarpPerRow n w rp rows wm) picked =
      emitWarpButterflyReducePlan artifact params wm (RowPerWarp {n} {w} rp rows picked) spanFn redStep
    dispatch (MapGlobalReduce w out wm) picked =
      emitWarpButterflyReducePlan artifact params wm (SingleCta {w} out picked) spanFn redStep
    dispatch (MapGroupPerRow {isMetal = Refl} _ _ _ _ _) _ impossible
    dispatch (MapSingleGroup {isMetal = Refl} _ _) _ impossible
    dispatch MapScalar _ = direct RemNone
    dispatch (MapElement1D _) _ = direct RemExtentBounds
    dispatch (MapElement2D _ _) _ = direct RemExtentBounds

emitPtxKernelWithPlan : (tier : PtxTier) -> GpuArtifact (ProfPtx tier) -> Either PtxFault (String, PtxBindingPlan)
emitPtxKernelWithPlan tier artifact = do
  params <- ptxParams artifact
  plan <- emitPtxBody artifact params
  cap <- validatePtxBody artifact params plan
  let spec = artifactSpec artifact
      MkStaticBill _ _ _ _ _ stSh dynSh tmem _ _ _ _ = boundBill (artifactLaunch artifact)
      dims@(bx, by, bz) = launchBlockDims spec.launch
      binding = MkPtxBindingPlan tier spec.name (bindings params) dims (launchGridRules spec.launch)
                  stSh dynSh (dynSh > 0)
                  tmem plan.vectorAlignBytes plan.remainderMode cap (remModeRequiresNoFmad plan.remainderMode)
      reserve : PtxSharedAlloc -> String
      reserve a = "  .shared .align 16 .b8 " ++ sharedName a.object ++ "[" ++ show a.bytes ++ "];\n"
      slabs = if dynSh > 0 then "" else fastConcat (map reserve plan.sharedAllocs)
      ps = map (\p => "  .param " ++ p.ptxParamTy ++ " " ++ p.name) (bindings params)
      body = ".visible .entry " ++ spec.name ++ "(\n" ++ fmtParams ps ++ ")\n"
          ++ ".reqntid " ++ show bx ++ ", " ++ show by ++ ", " ++ show bz ++ "\n"
          ++ "{\n" ++ regBankDecls plan.code.regs ++ slabs ++ fastConcat (reverse plan.code.bodyRev) ++ "}\n"
  Right ("// " ++ formatLaunchDescriptor spec.launch ++ "\n" ++ formatPtxBindingPlan binding ++ body, binding)
  where
    fmtParams : List String -> String
    fmtParams [] = ""
    fmtParams ps = joinBy ",\n" ps ++ "\n"

renderPTX : (tier : PtxTier) -> (ks : List (GpuArtifact (ProfPtx tier))) ->
            Either PtxFault (String, Vect (length ks) PtxBindingPlan)
renderPTX tier kernels = do
  emitted <- emitKernelBatch PtxDevice (emitPtxKernelWithPlan tier) kernels
  let (sources, plans) = unzip emitted
      hdr = ".version " ++ ptxIsa tier ++ "\n.target " ++ ptxArch tier ++ "\n.address_size 64\n\n"
      slab = if any (\b => b.optInDynamicSmem) plans
               then ".extern .shared .align 16 .b8 smem_dyn[];\n"
               else ""
  Right (hdr ++ slab ++ fastConcat (toList sources), plans)

export
data PtxEmitResult : (0 tier : PtxTier) -> (0 ks : List (GpuArtifact (ProfPtx tier))) -> Type where
  Assembled : (src : String) -> (plans : Vect (length ks) PtxBindingPlan) ->
              (0 exact : renderPTX tier ks = Right (src, plans)) -> PtxEmitResult tier ks

export (.ptxSource) : PtxEmitResult tier ks -> String
(.ptxSource) (Assembled src _ _) = src
export (.bindingPlans) : PtxEmitResult tier ks -> List PtxBindingPlan
(.bindingPlans) (Assembled _ plans _) = toList plans
export singleBinding : PtxEmitResult tier [a] -> PtxBindingPlan
singleBinding (Assembled _ [plan] _) = plan

export
emitPTX : (tier : PtxTier) -> (ks : List (GpuArtifact (ProfPtx tier))) -> Either PtxFault (PtxEmitResult tier ks)
emitPTX tier ks with (renderPTX tier ks) proof exact
  _ | Left err = Left err
  _ | Right (src, plans) = Right (Assembled src plans exact)
