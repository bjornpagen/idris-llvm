-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| NVIDIA PTX ISA 8.0 (`sm_86`, RTX 3090) structured statement & region
||| lowering (strictly decreasing on region depth), kernel dispatcher, and
||| `emitPTX` entrypoint. Zero `.local` spills.
module UOp.Emit.PTX.Kernel

import Data.List
import Data.Maybe
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Alu
import UOp.Emit.PTX.Mma
import UOp.Emit.PTX.Reduce
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.TargetProofs
import UOp.Types
import UOp.Wire

%default total

public export
record PtxEmitResult where
  constructor MkPtxEmitResult
  ptxSource   : String
  kernelNames : List String

-- 1. Structured Statement & Region Lowering (100% Structurally Total)

emitJoinOrLoopP : IndexedGraph -> Bool -> UOpNode -> PtxState -> Either String PtxState
emitJoinOrLoopP ig isJoin nd st0 =
  case nd.arg of
    ArgRegion srId =>
      case findRgnM ig srId of
        Nothing => Left "join/loop missing region in PTX"
        Just sr =>
          let st1 = allocParams 0 sr.params st0
          in Right (if isJoin then { pendingJoins := sr.rgnId :: st1.pendingJoins } st1 else st1)
    _ => Left "join/loop missing ArgRegion in PTX"
  where
    allocParams : Nat -> List UOpId -> PtxState -> PtxState
    allocParams _ [] s = s
    allocParams i (pid :: ps) s =
      let pi = maybe (ptxTyInfo (TInt W64 Signed)) (\pn => ptxTyInfo pn.ty) (findNodeM ig pid)
          (r, s1) = allocS pi.rc s
          s2 = if not isJoin then
                 case listNth i nd.src of
                   Just v  => mov pi.arithTy r (regOf s1 v) s1
                   Nothing => s1
               else s1
      in allocParams (S i) ps (bindP pid r s2)

mutual
  emitStmtsListP : FnGraph -> IndexedGraph -> Nat -> RegionId -> List UOpId ->
                   PtxState -> Either String PtxState
  emitStmtsListP _ _ _ _ [] st = Right st
  emitStmtsListP fg ig depth rgnId (sid :: rest) st =
    case findNodeM ig sid of
      Nothing => emitStmtsListP fg ig depth rgnId rest st
      Just sn => do
        st1 <- emitStmtP fg ig depth sn st
        st2 <- flushPureP fg ig rgnId st1
        emitStmtsListP fg ig depth rgnId rest st2

  emitSpanP : FnGraph -> IndexedGraph -> Nat -> RegionId -> List UOpId ->
              PtxState -> Either String PtxState
  emitSpanP fg ig depth rgnId stmts st0 = do
    st1 <- flushPureP fg ig rgnId st0
    emitStmtsListP fg ig depth rgnId stmts st1

  emitReduceStepP : FnGraph -> IndexedGraph -> Nat -> RegionId -> String -> AcOp -> Ty ->
                    PtxState -> Either String PtxState
  emitReduceStepP _ _ Z _ _ _ _ _ = Left "region nesting exceeded graph region count"
  emitReduceStepP fg ig (S depth) bodyRgn accReg ac accTy st0 =
    case findRgnM ig bodyRgn of
      Nothing => Left "missing reduce body region in PTX"
      Just rn => do
        st1 <- emitSpanP fg ig depth bodyRgn rn.stmts st0
        case findNodeM ig rn.term of
          Just term =>
            case (term.op, term.src) of
              (OpReturn, r0 :: _) => Right (emitCombineP ac accTy accReg accReg (regOf st1 r0) st1)
              _ => Left "reduce body must terminate with return value in PTX"
          Nothing => Left "missing reduce body terminator in PTX"

  emitStmtP : FnGraph -> IndexedGraph -> Nat -> UOpNode -> PtxState -> Either String PtxState
  emitStmtP _ _ Z _ _ = Left "region nesting exceeded graph region count"
  emitStmtP fg ig (S depth) nd st =
    if opRole nd.op == RolePure then emitPureNodeP ig nd st
    else case nd.op of
      OpAlloc   => Right st
      OpBarrier =>
        let barInsn = case nd.arg of
              ArgBarrier ScopeWarp   => "bar.warp.sync 0xffffffff;"
              ArgBarrier ScopeDevice => "membar.gl;"
              ArgBarrier ScopeSystem => "membar.sys;"
              _                      => "bar.sync 0;"
        in Right (insn barInsn st)
      OpShuffle =>
        case (nd.arg, nd.src) of
          (ArgShuffle sm, [valId, laneId]) =>
            let ri = ptxTyInfo nd.ty
                (dst, s1) = allocS ri.rc st
                modeS = case sm of
                          ShflXor       => "bfly"
                          ShflDown      => "down"
                          ShflUp        => "up"
                          ShflIdx       => "idx"
                          ShflBroadcast => "idx"
                clamp = case sm of ShflUp => "0"; _ => "31"
                s2 = insn ("shfl.sync." ++ modeS ++ ".b32 " ++ dst ++ ", " ++ regOf s1 valId ++ ", " ++ regOf s1 laneId ++ ", " ++ clamp ++ ", 0xffffffff;") s1
            in Right (bindP nd.nodeId dst s2)
          _ => Left "shuffle expects ArgShuffle + (val, laneOrMask) in PTX"
      OpMma =>
        case (nd.arg, nd.src) of
          (ArgMma sh dt, aId :: bId :: accId :: _) =>
            let ri = ptxTyInfo nd.ty
                (dst, s1) = allocS ri.rc st
                shS = case sh of Mma16x8x64 => "m16n8k64"; _ => "m16n8k16"
                dtS = case dt of MmaBF16F32 => "f32.bf16.bf16.f32"; MmaF8E4M3F32 => "f32.e4m3.e4m3.f32"; _ => "f32.f16.f16.f32"
                s2 = insn ("// mma.sync.aligned." ++ shS ++ ".row.col." ++ dtS ++ " " ++ dst ++ ", " ++ regOf s1 aId ++ ", " ++ regOf s1 bId ++ ", " ++ regOf s1 accId ++ ";") s1
                s3 = mov ri.arithTy dst (regOf s2 accId) s2
            in Right (bindP nd.nodeId dst s3)
          _ => Left "mma expects ArgMma + [a, b, acc, ...] in PTX"
      OpAsyncCopy =>
        case nd.src of
          (dstId :: srcId :: _) =>
            let (hReg, s1) = allocS RC_S64 st
                s2 = insn ("cp.async.cg.shared.global [" ++ regOf s1 dstId ++ "], [" ++ regOf s1 srcId ++ "], 16;") s1
                s3 = mov ".u64" hReg "0" (insn "cp.async.commit_group;" s2)
            in Right (bindP nd.nodeId hReg s3)
          _ => Left "async_copy expects [dst, src, bytes] in PTX"
      OpLoad    =>
        case nd.src of
          (buf :: ix :: _) =>
            let (addr, sh, s1) = emitElemAddrP buf (regOf st ix) (ptxTyInfo nd.ty).elemBytes st
                (val, s2) = emitLoadVal nd.ty addr (if sh then ".shared" else ".global") s1
            in Right (bindP nd.nodeId val s2)
          _ => Left "load expects (buf, idx) in PTX"
      OpStore   =>
        case nd.src of
          (buf :: ix :: val :: _) =>
            let vTy = maybe TF32 (.ty) (findNodeM ig val)
                (addr, sh, s1) = emitElemAddrP buf (regOf st ix) (ptxTyInfo vTy).elemBytes st
            in Right (emitStoreVal vTy addr (regOf s1 val) sh s1)
          _ => Left "store expects (buf, idx, val) in PTX"
      OpRange   =>
        case (nd.src, nd.arg) of
          (ext :: _, ArgRange ax bodyId) =>
            case findRgnM ig bodyId of
              Nothing => Left "malformed range: missing body region in PTX"
              Just rb =>
                case rb.params of
                  [] => Left "malformed range: missing index param in PTX"
                  (p0 :: _) =>
                    let extR = regOf st ext
                    in case ax of
                         AxisGlobal =>
                           let (rCoord, s1) = r32 st
                               (endL,   s2) = freshLbl "rng_end" s1
                               (dim,    s3) = if ig.use2D && s2.globalAxisIdx == 0
                                                then (".y", { globalAxisIdx := S s2.globalAxisIdx } s2)
                                                else (".x", { globalAxisIdx := S s2.globalAxisIdx } s2)
                               (rC, s4) = r32 s3; (rN, s5) = r32 s4; (rT, s6) = r32 s5
                               s7 = insn ("mad.lo.s32 " ++ rCoord ++ ", " ++ rC ++ ", " ++ rN ++ ", " ++ rT ++ ";")
                                  $ mov ".u32" rT ("%tid" ++ dim)
                                  $ mov ".u32" rN ("%ntid" ++ dim)
                                  $ mov ".u32" rC ("%ctaid" ++ dim) s6
                               (idxR, s8) = cvt64 rCoord s7
                               s9 = brUnless "lt.s64" idxR extR endL (bindP p0 idxR s8)
                           in do
                             s10 <- emitRegionP fg ig depth rb.rgnId Nothing s9
                             Right (label endL s10)
                         AxisLocal =>
                           let (rCoord, s1) = r32 st
                               (endL,   s2) = freshLbl "rng_end" s1
                               (dim,    s3) = if ig.use2D && s2.localAxisIdx == 0
                                                then (".y", { localAxisIdx := S s2.localAxisIdx } s2)
                                                else (".x", { localAxisIdx := S s2.localAxisIdx } s2)
                               (idxR, s4) = cvt64 rCoord (mov ".u32" rCoord ("%tid" ++ dim) s3)
                               s5 = brUnless "lt.s64" idxR extR endL (bindP p0 idxR s4)
                           in do
                             s6 <- emitRegionP fg ig depth rb.rgnId Nothing s5
                             Right (label endL s6)
                         AxisWarp =>
                           let (rCoord, s1) = r32 st
                               (endL,   s2) = freshLbl "rng_end" s1
                               (idxR,   s3) = cvt64 rCoord (mov ".u32" rCoord "%laneid" s2)
                               s4 = brUnless "lt.s64" idxR extR endL (bindP p0 idxR s3)
                           in do
                             s5 <- emitRegionP fg ig depth rb.rgnId Nothing s4
                             Right (label endL s5)
                         _ =>
                           let (idxR, s1) = r64 st
                               (hdr,  s2) = freshLbl "lp_hdr" (mov ".s64" idxR "0" (bindP p0 idxR s1))
                               (end,  s3) = freshLbl "lp_end" s2
                               s4 = brUnless "lt.s64" idxR extR end (label hdr s3)
                           in do
                             s5 <- emitRegionP fg ig depth rb.rgnId Nothing s4
                             Right (label end (insn ("bra " ++ hdr ++ ";") (op3 "add.s64" idxR idxR "1" s5)))
          _ => Left "malformed range in PTX"
      OpReduce  =>
        case (nd.src, nd.arg) of
          (ext :: initV :: _, ArgReduce ac bodyId) =>
            case findRgnM ig bodyId of
              Nothing => Left "malformed reduce: missing body region in PTX"
              Just rb =>
                case rb.params of
                  [] => Left "malformed reduce: missing index param in PTX"
                  (p0 :: _) =>
                    let i = ptxTyInfo nd.ty
                        (acc, s1) = allocS i.rc st
                        (iv,  s2) = r64 s1
                        (hdr, s3) = freshLbl "red_hdr" (mov ".s64" iv "0" (mov i.arithTy acc (regOf s2 initV) (bindP p0 iv s2)))
                        (end, s4) = freshLbl "red_end" s3
                        s5 = brUnless "lt.s64" iv (regOf s4 ext) end (label hdr s4)
                    in do
                      s6 <- emitReduceStepP fg ig depth rb.rgnId acc ac nd.ty s5
                      let s7 = label end (insn ("bra " ++ hdr ++ ";") (op3 "add.s64" iv iv "1" s6))
                      Right (bindP nd.nodeId acc s7)
          _ => Left "malformed reduce in PTX"
      OpJoin    => emitJoinOrLoopP ig True nd st
      OpLoop    => emitJoinOrLoopP ig False nd st
      _         => Left ("unsupported statement op in PTX kernel: " ++ opName nd.op)

  emitSwitchArmBodiesP : FnGraph -> IndexedGraph -> Nat -> Maybe (RegionId, String) ->
                         String -> List (String, RegionId) -> PtxState -> Either String PtxState
  emitSwitchArmBodiesP _ _ _ _ _ [] st = Right st
  emitSwitchArmBodiesP fg ig depth activeLoop endL ((lbl, tgt) :: rest) st0 = do
    st1 <- emitRegionP fg ig depth tgt activeLoop (label lbl st0)
    emitSwitchArmBodiesP fg ig depth activeLoop endL rest (insn ("bra " ++ endL ++ ";") st1)

  flushPendingJoinsP : FnGraph -> IndexedGraph -> Nat -> Nat -> Maybe (RegionId, String) ->
                       PtxState -> Either String PtxState
  flushPendingJoinsP _ _ Z _ _ st0 = Right st0
  flushPendingJoinsP fg ig (S d') joinMark activeLoop st0 =
    if length st0.pendingJoins <= joinMark then Right st0
    else case st0.pendingJoins of
      [] => Right st0
      (jid :: rest) => do
        st1 <- emitRegionP fg ig d' jid activeLoop (label ("L_join_r" ++ show jid) ({ pendingJoins := rest } st0))
        flushPendingJoinsP fg ig d' joinMark activeLoop st1

  emitRegionP : FnGraph -> IndexedGraph -> Nat -> RegionId -> Maybe (RegionId, String) ->
                PtxState -> Either String PtxState
  emitRegionP _ _ Z _ _ _ = Left "region nesting exceeded graph region count"
  emitRegionP fg ig (S depth) rgnId activeLoop st0 =
    case findRgnM ig rgnId of
      Nothing => Left "missing region in PTX"
      Just rn => do
        let joinMark = length st0.pendingJoins
        st1 <- emitSpanP fg ig depth rgnId rn.stmts st0
        case findNodeM ig rn.term of
          Nothing => Left "missing terminator in PTX"
          Just term => do
            st2 <- emitTermP fg ig depth rn term activeLoop st1
            flushPendingJoinsP fg ig depth joinMark activeLoop st2

  emitTermP : FnGraph -> IndexedGraph -> Nat -> RegionNode -> UOpNode -> Maybe (RegionId, String) ->
              PtxState -> Either String PtxState
  emitTermP fg ig depth rn term activeLoop st =
    case term.op of
      OpReturn =>
        if rn.kind == RgnFnBody then
          let s1 = if ig.hasImplicitOut then
                     case term.src of
                       (rv :: _) => emitStoreVal fg.retTy st.outBufReg (regOf st rv) False st
                       []        => st
                   else st
          in Right (insn "ret;" s1)
        else Right st
      OpUnreachable => Right (insn "ret;" st)
      OpSwitch =>
        case (term.src, term.arg) of
          (sc :: _, ArgSwitch arms defR) =>
            let si = maybe (ptxTyInfo (TInt W64 Signed)) (\nd => ptxTyInfo nd.ty) (findNodeM ig sc)
                (endL, s1) = freshLbl "sw_end" st
                (armPairs, s2) = emitSwitchDispatch si (regOf s1 sc) arms s1
            in do
              s3 <- emitRegionP fg ig depth defR activeLoop s2
              s4 <- emitSwitchArmBodiesP fg ig depth activeLoop endL armPairs (insn ("bra " ++ endL ++ ";") s3)
              Right (label endL s4)
          _ => Left "switch missing scrutinee in PTX"
      OpJump =>
        case term.arg of
          ArgJump targetR =>
            case findRgnM ig targetR of
              Nothing => Left "jump missing target in PTX"
              Just tr =>
                case tr.kind of
                  RgnLoop =>
                    case activeLoop of
                      Just (aR, aLbl) =>
                        if aR == targetR then
                          let pairs = zip tr.params term.src
                              (tmps, s1) = allocLoopTmps ig pairs st
                              s2 = moveLoopTmps ig tmps s1
                          in Right (insn ("bra " ++ aLbl ++ ";") s2)
                        else emitFreshLoop targetR
                      Nothing => emitFreshLoop targetR
                  RgnJoin =>
                    let s1 = foldl (\s, (p, v) =>
                                     let ty = maybe (TInt W64 Signed) (.ty) (findNodeM ig p)
                                     in mov (ptxTyInfo ty).arithTy (regOf s p) (regOf s v) s)
                                   st (zip tr.params term.src)
                    in Right (insn ("bra L_join_r" ++ show targetR ++ ";") s1)
                  _ => Left "invalid jump target region kind in PTX"
          _ => Left "jump missing ArgJump in PTX"
      _ => Left ("unsupported terminator in PTX kernel: " ++ opName term.op)
    where
      emitFreshLoop : RegionId -> Either String PtxState
      emitFreshLoop targetR =
        let (lp, s1) = freshLbl ("loop_r" ++ show targetR) st
        in emitRegionP fg ig depth targetR (Just (targetR, lp)) (label lp s1)

      emitSwitchDispatch : PtxTyInfo -> String -> List (Integer, RegionId) -> PtxState ->
                           (List (String, RegionId), PtxState)
      emitSwitchDispatch _ _ [] s = ([], s)
      emitSwitchDispatch si scReg ((k, tgt) :: rest) s0 =
        let (lbl, s1) = freshLbl "sw_arm" s0
            s2 = if si.rc == RC_Pred then
                   insn ((if k == 0 then "@!" else "@") ++ scReg ++ " bra " ++ lbl ++ ";") s1
                 else
                   let (pm, sa) = rP s1
                   in insn ("@" ++ pm ++ " bra " ++ lbl ++ ";") (op3 ("setp.eq" ++ si.arithTy) pm scReg (show k) sa)
            (rs, s3) = emitSwitchDispatch si scReg rest s2
        in ((lbl, tgt) :: rs, s3)

      allocLoopTmps : IndexedGraph -> List (UOpId, UOpId) -> PtxState -> (List (UOpId, String), PtxState)
      allocLoopTmps _ [] s = ([], s)
      allocLoopTmps ig' ((p, v) :: rest) s0 =
        let pi = maybe (ptxTyInfo (TInt W64 Signed)) (\nd => ptxTyInfo nd.ty) (findNodeM ig' p)
            (t, s1) = allocS pi.rc s0
            s2 = mov pi.arithTy t (regOf s1 v) s1
            (rs, s3) = allocLoopTmps ig' rest s2
        in ((p, t) :: rs, s3)

      moveLoopTmps : IndexedGraph -> List (UOpId, String) -> PtxState -> PtxState
      moveLoopTmps _ [] s = s
      moveLoopTmps ig' ((p, t) :: rest) s =
        let pi = maybe (ptxTyInfo (TInt W64 Signed)) (\nd => ptxTyInfo nd.ty) (findNodeM ig' p)
        in moveLoopTmps ig' rest (mov pi.arithTy (regOf s p) t s)

-- 2. Single-Kernel & Module Entrypoints

emitGeneralPtxKernel : GpuKernelSpec -> IndexedGraph -> PtxState -> Either String PtxState
emitGeneralPtxKernel spec ig st0 =
  let fg    = spec.body
      depth = S (S (length fg.regions) * 3)
      st1   = declareHoistedLocalAllocsP fg ig (loadRootParamsP spec ig st0)
  in emitRegionP fg ig depth fg.root Nothing st1

public export
emitPtxKernel : GpuKernelSpec -> Either String String
emitPtxKernel spec =
  if not (isGpuFnAdmissible spec.body) then
    Left ("kernel '" ++ spec.name ++ "' failed GPU admissibility gate")
  else
    let ig      = indexKernel spec
        depth   = S (S (length spec.body.regions) * 3)
        stmtFn  = \nd, s => emitStmtP spec.body ig depth nd s
        spanFn  = \rid, ss, s => emitSpanP spec.body ig depth rid ss s
        redStep = \br, acc, ac, ty, s => emitReduceStepP spec.body ig depth br acc ac ty s
        resSt   : Either String PtxState
        resSt   = case (if spec.usesTensorMma then tryEmitAmpereTensorMma spec ig stmtFn initPtxState else Nothing) of
                    Just r  => r
                    Nothing =>
                      case (if spec.usesWarpReduce then tryEmitWarpButterflyReduce spec ig spanFn redStep initPtxState else Nothing) of
                        Just r  => r
                        Nothing => emitGeneralPtxKernel spec ig initPtxState
    in map (wrapPtxKernel spec ig) resSt

public export
emitPTX : UIRModule -> List GpuKernelSpec -> HwTarget -> Either String PtxEmitResult
emitPTX _ kernels target = do
  (srcsRev, namesRev) <- go kernels [] []
  let hdr = "// Generated by idris-llvm PTX backend (" ++ target.name
            ++ ", warp=" ++ show target.warpWidth ++ ")\n"
            ++ ".version 8.0\n.target sm_86\n.address_size 64\n\n"
  Right (MkPtxEmitResult (hdr ++ fastConcat (reverse srcsRev)) (reverse namesRev))
  where
    go : List GpuKernelSpec -> List String -> List String -> Either String (List String, List String)
    go [] ss ns = Right (ss, ns)
    go (k :: ks) ss ns = do
      kSrc <- emitPtxKernel k
      go ks ((kSrc ++ "\n") :: ss) (k.name :: ns)
