-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Specialized NVIDIA Ampere `sm_86` 1-pass Online Softmax (`ex2.approx.ftz.f32`),
||| Welford Online LayerNorm (`fma.rn.f32` + `rsqrt.approx.f32`), and
||| `shfl.sync.bfly.b32` warp-butterfly reduction emitters (zero `.local` spills).
module UOp.Emit.PTX.Reduce

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.PTX.Alu
import UOp.Emit.PTX.Mma
import UOp.Emit.PTX.Types
import UOp.Op
import UOp.Types

%default total

dim64P : IndexedGraph -> UOpId -> PtxState -> (String, PtxState)
dim64P ig u st =
  case constInt64M ig u of
    Just c  => if c > 0 then let (r, s1) = r64 st in (r, mov ".s64" r (show c) s1) else (regOf st u, st)
    Nothing => (regOf st u, st)

emitTgRed : String -> String -> String -> AcOp -> Ty -> String -> String -> Bool ->
            PtxState -> (String, PtxState)
emitTgRed rLane rWarp rNw ac ty val rdSm broadcast st0 =
  let ti = ptxTyInfo ty
      sh : Nat = if ti.is64 then 3 else 2
      (tmp, s1) = allocS ti.rc st0
      (skS, s2) = freshLbl "tgs" s1
      (skW, s3) = freshLbl "tgw" s2
      (skL, s4) = freshLbl "tgl" s3
      (sk0, s5) = freshLbl "tg0" s4
      s6 = emitWarpButterflyP ac ty tmp (mov ti.arithTy tmp val s5)
      s7 = brUnless "eq.u32" rLane "0" skS s6
      (stAddr, s8) = emitOffAddr32 rdSm rWarp sh s7
      s9 = insn "bar.sync 0;" (label skS (emitStoreVal ty stAddr tmp True s8))
      s10 = brUnless "lt.u32" rLane rNw skL (mov ti.arithTy tmp (ptxIdentityLit ac ty) (brUnless "eq.u32" rWarp "0" skW s9))
      (ldAddr, s11) = emitOffAddr32 rdSm rLane sh s10
      s12 = emitWarpButterflyP ac ty tmp (label skL (op2 ("ld.shared" ++ ti.memTy) tmp ("[" ++ ldAddr ++ "]") s11))
  in if not broadcast then (tmp, label skW s12)
     else
       let s13 = insn "bar.sync 0;" (label skW (label sk0 (emitStoreVal ty rdSm tmp True (brUnless "eq.u32" rLane "0" sk0 s12))))
           (outR, s14) = allocS ti.rc s13
       in (outR, op2 ("ld.shared" ++ ti.memTy) outR ("[" ++ rdSm ++ "]") s14)

gAddrF32 : String -> String -> PtxState -> (String, PtxState)
gAddrF32 bp idx s0 =
  let (o, s1) = r64 s0; (a, s2) = r64 s1
  in (a, op3 "add.u64" a bp o (op3 "shl.b64" o idx "2" s2))

ldGlobalF32 : String -> String -> PtxState -> (String, PtxState)
ldGlobalF32 bp idx s0 =
  let (a, s1) = gAddrF32 bp idx s0
  in emitLoadVal TF32 a ".global" s1

emitOnlineNormP : GpuKernelSpec -> IndexedGraph -> OnlineNormMatch ->
                  String -> String -> String -> String -> String -> String -> String ->
                  PtxState -> Either String PtxState
emitOnlineNormP spec ig nm rCta rNt rTid rLane rWarp rNw doneL st0 =
  let s1 = addSharedDecl "  .shared .align 16 .b8 smem[128];" st0
      rootR = spec.body.root
      rdIn  = slotRegP ig rootR s1 nm.inIdx
      rdOut = slotRegP ig rootR s1 nm.outIdx
      (rdCols, s2) = dim64P ig nm.colsNode s1
      (rdBase, s3) = r64 s2
      (rdSm,   s4) = r64 s3
      (rdStr,  s5) = cvt64 rNt s4
      (rdC,    s6) = r64 s5
      s7 = mov ".u64" rdSm "smem" s6
      s8 = case (nm.hasRows, nm.rowsNode) of
             (True, Just rNd) =>
               let (rdRow, sa) = cvt64 rCta s7
                   (rdRows, sb) = dim64P ig rNd sa
               in op3 "mul.lo.s64" rdBase rdRow rdCols (brUnless "lt.s64" rdRow rdRows doneL sb)
             _ => mov ".s64" rdBase "0" s7
  in case nm.kind of
       NormSoftmax => do
         let (fM, sa) = rF32 s8; (fD, sb) = rF32 sa; (fMn, sc) = rF32 sb
             (fDx,sd) = rF32 sc; (fDm,se) = rF32 sd; (fEd, sf) = rF32 se
             (fSc,sg) = rF32 sf; (pPos,sh) = rP sg
             si = op2 "cvt.s64.s32" rdC rTid
                $ mov ".f32" fD "0f00000000"
                $ mov ".f32" fM (ptxIdentityLit AcMax TF32) sh
         sj <- emitCountedLoopP "sm1" rdC rdCols rdStr (\sl =>
                 let (idx, l1) = r64 sl
                     l2 = op3 "add.s64" idx rdBase rdC l1
                     (fX, l3) = ldGlobalF32 rdIn idx l2
                     l4 = op3 "setp.gt.f32" pPos fD "0f00000000"
                        $ op3 "sub.rn.f32" fDx fX fMn
                        $ op3 "sub.rn.f32" fDm fM fMn
                        $ op3 "max.f32" fMn fM fX l3
                     (eDm, l5) = emitExpF32 fDm l4
                     l6 = insn ("selp.f32 " ++ fEd ++ ", " ++ fSc ++ ", 0f00000000, " ++ pPos ++ ";")
                        $ op3 "mul.rn.f32" fSc fD eDm l5
                     (eDx, l7) = emitExpF32 fDx l6
                     l8 = mov ".f32" fM fMn (op3 "add.rn.f32" fD fEd eDx l7)
                 in Right l8) si
         let (fGm, sk) = emitTgRed rLane rWarp rNw AcMax TF32 fM rdSm True sj
             sl1 = op3 "setp.gt.f32" pPos fD "0f00000000" (op3 "sub.rn.f32" fDm fM fGm sk)
             (eDm2, sm) = emitExpF32 fDm sl1
             sn = insn ("selp.f32 " ++ fD ++ ", " ++ fSc ++ ", 0f00000000, " ++ pPos ++ ";")
                $ op3 "mul.rn.f32" fSc fD eDm2 sm
             (fGd, so) = emitTgRed rLane rWarp rNw AcAdd TF32 fD rdSm True sn
             (fInvD, sp) = rF32 so
             sq = op2 "cvt.s64.s32" rdC rTid (op2 "rcp.rn.f32" fInvD fGd sp)
         sr <- emitCountedLoopP "sm2" rdC rdCols rdStr (\sl =>
                 let (idx, l1) = r64 sl; (fY, l2) = rF32 l1
                     l3 = op3 "add.s64" idx rdBase rdC l2
                     (fX, l4) = ldGlobalF32 rdIn idx l3
                     (eDx, l5) = emitExpF32 fDx (op3 "sub.rn.f32" fDx fX fGm l4)
                     l6 = op3 "mul.rn.f32" fY eDx fInvD l5
                     (oAddr, l7) = gAddrF32 rdOut idx l6
                 in Right (emitStoreVal TF32 oAddr fY False l7)) sq
         Right (insn "ret;" (label doneL sr))
       NormLayerNorm => do
         let (fMu,  sa) = rF32 s8; (fM2,  sb) = rF32 sa; (fCnt, sc) = rF32 sb
             (fDel, sd) = rF32 sc; (fDx,  se) = rF32 sd; (fCols,sf) = rF32 se
             (fSum, sg) = rF32 sf; (fGm,  sh) = rF32 sg; (fM2T, si) = rF32 sh
             (fVar, sj) = rF32 si; (fInvS,sk) = rF32 sj
             sl = op2 "cvt.s64.s32" rdC rTid
                $ mov ".f32" fCnt "0f00000000"
                $ mov ".f32" fM2  "0f00000000"
                $ mov ".f32" fMu  "0f00000000" sk
         sm <- emitCountedLoopP "ln1" rdC rdCols rdStr (\lp =>
                 let (idx, l1) = r64 lp; (fQ, l2) = rF32 l1
                     l3 = op3 "add.s64" idx rdBase rdC l2
                     (fX, l4) = ldGlobalF32 rdIn idx l3
                     l5 = insn ("fma.rn.f32 " ++ fM2 ++ ", " ++ fDel ++ ", " ++ fDx ++ ", " ++ fM2 ++ ";")
                        $ op3 "sub.rn.f32" fDx fX fMu
                        $ op3 "add.rn.f32" fMu fMu fQ
                        $ op3 "div.rn.f32" fQ fDel fCnt
                        $ op3 "sub.rn.f32" fDel fX fMu
                        $ op3 "add.rn.f32" fCnt fCnt (hexF32FromF64Bits 0x3FF0000000000000) l4
                 in Right l5) sl
         let sn = op3 "mul.rn.f32" fSum fCnt fMu (op2 "cvt.rn.f32.s64" fCols rdCols sm)
             (sumRed, so) = emitTgRed rLane rWarp rNw AcAdd TF32 fSum rdSm True sn
             sp = insn ("fma.rn.f32 " ++ fM2T ++ ", " ++ fCnt ++ ", " ++ fDx ++ ", " ++ fM2 ++ ";")
                $ op3 "mul.rn.f32" fDx fDel fDel
                $ op3 "sub.rn.f32" fDel fMu fGm
                $ op3 "div.rn.f32" fGm sumRed fCols so
             (m2Red, sq) = emitTgRed rLane rWarp rNw AcAdd TF32 fM2T rdSm True sp
             epsVal = maybe (hexF32FromF64Bits nm.epsBits) (slotRegP ig rootR sq) nm.epsIdx
             sr = op2 "cvt.s64.s32" rdC rTid
                $ op2 "rsqrt.approx.f32" fInvS fVar
                $ op3 "add.rn.f32" fVar fVar epsVal
                $ op3 "div.rn.f32" fVar m2Red fCols sq
         ss <- emitCountedLoopP "ln2" rdC rdCols rdStr (\lp =>
                 let (idx, l1) = r64 lp; (fY, l2) = rF32 l1
                     l3 = op3 "add.s64" idx rdBase rdC l2
                     (fX, l4) = ldGlobalF32 rdIn idx l3
                     l5 = op3 "mul.rn.f32" fY fDx fInvS (op3 "sub.rn.f32" fDx fX fGm l4)
                     l6 = case (nm.gammaIdx, nm.betaIdx) of
                            (Just gi, Just bi) =>
                              let (gV, la) = ldGlobalF32 (slotRegP ig rootR l5 gi) rdC l5
                                  (bV, lb) = ldGlobalF32 (slotRegP ig rootR la bi) rdC la
                              in insn ("fma.rn.f32 " ++ fY ++ ", " ++ fY ++ ", " ++ gV ++ ", " ++ bV ++ ";") lb
                            _ => l5
                     (oAddr, l7) = gAddrF32 rdOut idx l6
                 in Right (emitStoreVal TF32 oAddr fY False l7)) sr
         Right (insn "ret;" (label doneL ss))

public export
tryEmitWarpButterflyReduce : GpuKernelSpec -> IndexedGraph ->
                             (RegionId -> List UOpId -> PtxState -> Either String PtxState) ->
                             (RegionId -> String -> AcOp -> Ty -> PtxState -> Either String PtxState) ->
                             PtxState -> Maybe (Either String PtxState)
tryEmitWarpButterflyReduce spec ig emitSpanFn emitRedStepFn st0 =
  let mNm = matchOnlineNormKernel spec ig
      mWm = case mNm of Just _ => Nothing; Nothing => matchWarpReduceKernel spec ig
  in case (mNm, mWm) of
       (Nothing, Nothing) => Nothing
       _ =>
         let s1 = declareHoistedLocalAllocsP spec.body ig (loadRootParamsP spec ig st0)
             (rCta,  s2) = r32 s1; (rNt,  s3) = r32 s2; (rTid, s4) = r32 s3
             (rLane, s5) = r32 s4; (rWarp,s6) = r32 s5; (rNw,  s7) = r32 s6
             s8 = op3 "shr.u32" rNw rNw "5"
                $ op3 "add.s32" rNw rNt "31"
                $ op3 "shr.u32" rWarp rTid "5"
                $ op3 "and.b32" rLane rTid "31"
                $ mov ".u32" rTid "%tid.x"
                $ mov ".u32" rNt "%ntid.x"
                $ mov ".u32" rCta "%ctaid.x" s7
             (doneL, s9) = freshLbl "red_done" s8
         in case mNm of
              Just nm => Just (emitOnlineNormP spec ig nm rCta rNt rTid rLane rWarp rNw doneL s9)
              Nothing =>
                case mWm of
                  Nothing => Nothing
                  Just wm => Just $
                    let fg    = spec.body
                        ac    = case wm.redNd.arg of ArgReduce a _ => a; _ => AcAdd
                        info  = ptxTyInfo wm.redNd.ty
                        sh    : Nat = if info.is64 then 3 else 2
                        (acc, sa) = allocS info.rc s9
                        ident = ptxIdentityLit ac wm.redNd.ty
                        ivId  = fromMaybe 0 (head' wm.bodyR.params)
                        preS  = take wm.redPos wm.workR.stmts
                        postS = drop (S wm.redPos) wm.workR.stmts
                        extId = fromMaybe 0 (listNth 0 wm.redNd.src)
                        iniId = fromMaybe 0 (listNth 1 wm.redNd.src)
                    in case (wm.rowParam, wm.rowsNode) of
                         (Just rp, Just rNd) => do
                           let (rWpb, sb) = r32 sa; (rRow, sc) = r32 sb
                               sd = insn ("mad.lo.s32 " ++ rRow ++ ", " ++ rCta ++ ", " ++ rWpb ++ ", " ++ rWarp ++ ";")
                                  $ op3 "max.u32" rWpb rWpb "1"
                                  $ op3 "shr.u32" rWpb rNt "5" sc
                               (rdRow, se) = cvt64 rRow sd
                               (rdRows, sf) = dim64P ig rNd (bindP rp rdRow se)
                               sg = brUnless "lt.s64" rdRow rdRows doneL sf
                           sh1 <- emitSpanFn wm.workR.rgnId preS sg
                           let (rdIv, si) = cvt64 rLane sh1
                               sj = bindP ivId rdIv (mov info.arithTy acc ident si)
                           sk <- emitCountedLoopP "rred" rdIv (regOf sj extId) "32"
                                   (\lp => emitRedStepFn wm.bodyR.rgnId acc ac wm.redNd.ty lp) sj
                           let sl = bindP wm.redNd.nodeId acc
                                  $ emitCombineP ac wm.redNd.ty acc (regOf sk iniId) acc
                                  $ brUnless "eq.u32" rLane "0" doneL
                                  $ emitWarpButterflyP ac wm.redNd.ty acc sk
                           sm <- emitSpanFn wm.workR.rgnId postS sl
                           Right (insn "ret;" (label doneL sm))
                         _ => do
                           let smBytes : Nat = if info.is64 then 256 else 128
                               sb = addSharedDecl ("  .shared .align 16 .b8 smem[" ++ show smBytes ++ "];") sa
                           sc <- emitSpanFn fg.root preS sb
                           let (rNc, sd) = r32 sc; (rGid, se) = r32 sd; (rGrid, sf) = r32 se
                               sg = op3 "mul.lo.s32" rGrid rNc rNt
                                  $ insn ("mad.lo.s32 " ++ rGid ++ ", " ++ rCta ++ ", " ++ rNt ++ ", " ++ rTid ++ ";")
                                  $ mov ".u32" rNc "%nctaid.x" sf
                               (rdIdx, sh1) = cvt64 rGid sg
                               (rdStr, si)  = cvt64 rGrid sh1
                               (rdSm,  sj)  = r64 si
                               (skipIn,sk)  = freshLbl "sk_in" sj
                               sl = bindP ivId rdIdx (mov info.arithTy acc ident sk)
                           sm <- emitCountedLoopP "red" rdIdx (regOf sl extId) rdStr
                                   (\lp => emitRedStepFn wm.bodyR.rgnId acc ac wm.redNd.ty lp) sl
                           let (resAcc, sn) = emitTgRed rLane rWarp rNw ac wm.redNd.ty acc rdSm False (mov ".u64" rdSm "smem" sm)
                               so = bindP wm.redNd.nodeId resAcc
                                  $ label skipIn
                                  $ emitCombineP ac wm.redNd.ty resAcc (regOf sn iniId) resAcc
                                  $ brUnless "eq.u32" rCta "0" skipIn
                                  $ brUnless "eq.u32" rTid "0" doneL sn
                           sp <- emitSpanFn fg.root postS so
                           let sq = case findNodeM ig wm.workR.term of
                                      Just term =>
                                        if term.op == OpReturn && ig.hasImplicitOut then
                                          case term.src of
                                            (rv :: _) =>
                                              let (oAddr, sx) = emitOffAddr32 sp.outBufReg rCta sh sp
                                              in emitStoreVal fg.retTy oAddr (regOf sx rv) False sx
                                            [] => sp
                                        else sp
                                      Nothing => sp
                           Right (insn "ret;" (label doneL sq))
