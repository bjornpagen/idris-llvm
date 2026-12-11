-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| String bulk operations (fastConcat, fastPack, fastUnpack) and Nat arithmetic hooks.
module Front.Lower.Hooks.Strings

import Core.Context
import Core.FC
import Core.Name
import Core.TT.Primitive
import Core.TT.Term
import Data.List
import Data.Maybe
import Data.SortedMap
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.Hooks.Util
import Front.Lower.State
import Front.Lower.SumType
import Front.Prims.Arith
import Front.Prims.Hooks
import Libraries.Data.IntMap
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

ensureListToStrFn : Nat -> Ty -> LowerM FnInfo
ensureListToStrFn listSid elemTy = do
  st <- get LSt
  let key = "__idr_list_to_str[" ++ show listSid ++ "," ++ show elemTy ++ "]"
  case lookup key st.fnMap of
    Just info => ok info
    Nothing => do
      let fnIdx   = st.nextFn
          mangled = "idr___list_to_str__f" ++ show fnIdx
          params  = [(TSum listSid, Owned), (TBuilder, Owned)]
          info    = MkFnInfo fnIdx mangled params TStr
          (pIds, b0) = initFnBuilder mangled params TStr
          curL = fromMaybe 0 (getAt 0 pIds)
          curB = fromMaybe 0 (getAt 1 pIds)
          (tagU, b1)     = emitTag curL b0
          (_, _, b2)     = enterSubRegion RgnSwitchArm [] b1
          (frozen, b3)   = emitCoreExt symStrFreeze [curB] b2
          (nilArm, b4)   = finishSubRegion OpReturn [frozen] ArgNone b3
          (_, _, b5)     = enterSubRegion RgnSwitchArm [] b4
          (hd, b6)       = emitField listSid 1 0 elemTy curL b5
          (tl, b7)       = emitField listSid 1 1 (TSum listSid) curL b6
          (curB', b8)    = emitStrWrite curB [hd] b7
          (consArm, b9)  = finishSubRegion OpTailCall [tl, curB'] (ArgCall fnIdx mangled) b8
          (_, _, b10)    = enterSubRegion RgnSwitchArm [] b9
          (defArm, b11)  = finishSubRegion OpCrash [] (ArgCrash CrashNoClauseMatched (MkLoc "<prim>" 0 0)) b10
          fg             = finishRoot OpSwitch [tagU] (ArgSwitch [(0, nilArm), (1, consArm)] defArm) b11
      put LSt ({ nextFn := S fnIdx, fnMap $= insert key info, fnGraphs $= insert (cast fnIdx) fg } st)
      ok info

ensureStrUnpackFn : Nat -> LowerM FnInfo
ensureStrUnpackFn listSid = do
  st <- get LSt
  let key = "__idr_str_unpack[" ++ show listSid ++ "]"
  case lookup key st.fnMap of
    Just info => ok info
    Nothing => do
      let fnIdx   = st.nextFn
          mangled = "idr___str_unpack__f" ++ show fnIdx
          params  = [(TStr, Borrow), (i64Ty, Owned), (TSum listSid, Owned)]
          info    = MkFnInfo fnIdx mangled params (TSum listSid)
          (pIds, b0) = initFnBuilder mangled params (TSum listSid)
          sP = fromMaybe 0 (getAt 0 pIds)
          iP = fromMaybe 0 (getAt 1 pIds)
          aP = fromMaybe 0 (getAt 2 pIds)
          (z0, b1)       = emitConst (CBits W64 Signed 0) b0
          (done, b2)     = emitAlu AluSLe TBool [iP, z0] b1
          (_, _, b3)     = enterSubRegion RgnSwitchArm [] b2
          (doneArm, b4)  = finishSubRegion OpReturn [aP] ArgNone b3
          (_, _, b5)     = enterSubRegion RgnSwitchArm [] b4
          (one, b6)      = emitConst (CBits W64 Signed 1) b5
          (im1, b7)      = emitAlu AluSub i64Ty [iP, one] b6
          (ch, b8)       = emitExtCall 31 "idris_rt_str_index" TChar [sP, im1] b7
          (aNext, b9)    = emitCon listSid 1 [ch, aP] b8
          (stepArm, b10) = finishSubRegion OpTailCall [sP, im1, aNext] (ArgCall fnIdx mangled) b9
          fg             = finishRoot OpSwitch [done] (ArgSwitch [(1, doneArm)] stepArm) b10
      put LSt ({ nextFn := S fnIdx, fnMap $= insert key info, fnGraphs $= insert (cast fnIdx) fg } st)
      ok info

ensureListSum : FC -> PrimType -> LowerM Nat
ensureListSum fc pt = do
  ns <- mkNS ["Prelude", "Basics"]
  li <- intern "List"
  ensureSum fc (NS ns (UN (Basic li))) [PrimVal fc (PrT pt)]

lowerNatBin : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars) -> FnBuilder ->
              (UOpId -> UOpId -> FnBuilder -> (UOpId, FnBuilder)) -> LowerM (UOpId, FnBuilder)
lowerNatBin cb fc lenv [aTm, bTm] b0 f =
  bindL (cb.cbLowerExpr fc lenv aTm TBig b0) $ \(aU, b1) =>
  bindL (cb.cbLowerExpr fc lenv bTm TBig b1) $ \(bU, b2) => ok (f aU bU b2)
lowerNatBin _ fc _ _ _ _ = failE (refuse RefPrimitive fc "Nat binary primitive expects 2 Nats" "apply to 2 Nats")

public export
lowerStrNatHook : LowerCallbacks -> FC -> StrNatHook -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerStrNatHook cb fc StrByteLen (sTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv sTm TStr b0) $ \(sU, b1) => ok (emitCoreExt symStrBytesLength [sU] b1)
lowerStrNatHook cb fc StrFastConcat (xsTm :: _) lenv _ b0 =
  bindL (ensureListSum fc StringType) $ \lsid =>
  bindL (cb.cbLowerExpr fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) =>
  bindL (ensureListToStrFn lsid TStr) $ \info =>
    let (bld0, b2) = emitConst CEmptyBuilder b1
    in ok (emitCall info.fnIdx info.mangledName TStr [xsU, bld0] b2)
lowerStrNatHook cb fc StrFastPack (xsTm :: _) lenv _ b0 =
  bindL (ensureListSum fc CharType) $ \lsid =>
  bindL (cb.cbLowerExpr fc lenv xsTm (TSum lsid) b0) $ \(xsU, b1) =>
  bindL (ensureListToStrFn lsid TChar) $ \info =>
    let (bld0, b2) = emitConst CEmptyBuilder b1
    in ok (emitCall info.fnIdx info.mangledName TStr [xsU, bld0] b2)
lowerStrNatHook cb fc StrFastUnpack (sTm :: _) lenv _ b0 =
  bindL (ensureListSum fc CharType) $ \lsid =>
  bindL (cb.cbLowerExpr fc lenv sTm TStr b0) $ \(sU, b1) =>
  bindL (ensureStrUnpackFn lsid) $ \info =>
    let (len, b2)  = emitCoreExt symStrLength [sU] b1
        (nilU, b3) = emitCon lsid 0 [] b2
    in ok (emitCall info.fnIdx info.mangledName (TSum lsid) [sU, len, nilU] b3)
lowerStrNatHook cb fc NatFromBig (xTm :: _) lenv _ b0 =
  bindL (cb.cbLowerExpr fc lenv xTm TBig b0) $ \(xU, b1) => ok (emitCoreExt symNatFromBig [xU] b1)
lowerStrNatHook cb fc NatToBig (xTm :: _) lenv _ b0 = cb.cbLowerExpr fc lenv xTm TBig b0
lowerStrNatHook cb fc NatPlus args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => emitCoreExt symBigAdd [a, b] s)
lowerStrNatHook cb fc NatMinus args lenv _ b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (diff, s1) = emitExtPair extBigSub TBig [a, b] s in emitCoreExt symNatFromBig [diff] s1
lowerStrNatHook cb fc NatMult args lenv _ b0 = lowerNatBin cb fc lenv args b0 (\a, b, s => emitExtPair extBigMul TBig [a, b] s)
lowerStrNatHook cb fc NatEq args lenv _ b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (ord, s1) = emitCoreExt symBigCmp [a, b] s
      (z32, s2) = emitConst (CBits W32 Signed 0) s1
  in emitAlu AluEq TBool [ord, z32] s2
lowerStrNatHook cb fc NatCmp args lenv (TSum ordSid) b0 = lowerNatBin cb fc lenv args b0 $ \a, b, s =>
  let (ord, s1)  = emitCoreExt symBigCmp [a, b] s
      (z32, s2)  = emitConst (CBits W32 Signed 0) s1
      (isLt, s3) = emitAlu AluSLt TBool [ord, z32] s2
      (isEq, s4) = emitAlu AluEq TBool [ord, z32] s3
      (cLT, s5)  = emitCon ordSid 0 [] s4
      (cEQ, s6)  = emitCon ordSid 1 [] s5
      (cGT, s7)  = emitCon ordSid 2 [] s6
      (eg, s8)   = emitWhere (TSum ordSid) isEq cEQ cGT s7
  in emitWhere (TSum ordSid) isLt cLT eg s8
lowerStrNatHook _ fc _ _ _ _ _ =
  failE (refuse RefPrimitive fc "string/Nat primitive received unexpected arity or type" "check primitive arguments")
