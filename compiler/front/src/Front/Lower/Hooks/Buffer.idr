-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Buffer runtime hook lowering (allocation, bounds-checked scalar/string/file ops).
module Front.Lower.Hooks.Buffer

import Core.FC
import Core.TT.Term
import Data.List
import Data.Vect
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.Hooks.Util
import Front.Lower.State
import Front.Prims.Hooks
import Front.Prims.Types
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

export
bufCheckRange : Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
bufCheckRange loc bu off len b0 = do
  (sz, b1) <- emitExtent loc bu b0
  emitGuardVal GuardInRange CrashByteRangeOutsideBuffer loc off [len, sz] b1

bufCheckFixed : Loc -> UOpId -> UOpId -> Integer -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
bufCheckFixed loc bu off nBytes b0 =
  let (cnt, b1) = emitConst (CBits W64 Signed nBytes) b0
  in bufCheckRange loc bu off cnt b1

public export
lowerBufHook : LowerCallbacks -> FC -> BufHook -> List (Term vars) ->
               LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerBufHook cb fc hook args lenv expTy b0 = do
  st <- get LSt
  let loc = crashLoc st fc
      emit : {0 n : Nat} -> HookOp -> Vect n (Term vars, Ty) -> List (Term vars) -> Core (Either FrontErr (UOpId, FnBuilder))
      emit op xs rest = lowerWithIOVect cb fc lenv xs rest expTy (\us => emitHookOp loc op (toList us)) b0
  case (hook, args) of
    (BufSize, bTm :: _) =>
      bindL (cb.cbLowerExpr fc lenv bTm TBuffer b0) $ \(bUid, b1) => pure (emitHookOp loc OpExtent [bUid] b1)
    (BufNew, szTm :: rest) => emit OpBufNew [(szTm, ti64)] rest
    (BufGet k, bTm :: oTm :: rest) => emit (OpBufGet k) [(bTm, TBuffer), (oTm, ti64)] rest
    (BufSet k, bTm :: oTm :: vTm :: rest) => emit (OpBufSet k) [(bTm, TBuffer), (oTm, ti64), (vTm, bufScalarTy k)] rest
    (BufCopy, sTm :: soTm :: lenTm :: dTm :: doTm :: rest) =>
      emit OpBufCopy [(sTm, TBuffer), (soTm, ti64), (lenTm, ti64), (dTm, TBuffer), (doTm, ti64)] rest
    (BufSetString, bTm :: oTm :: sTm :: rest) => emit OpBufSetString [(bTm, TBuffer), (oTm, ti64), (sTm, TStr)] rest
    (BufGetString, bTm :: oTm :: lTm :: rest) => emit OpBufGetString [(bTm, TBuffer), (oTm, ti64), (lTm, ti64)] rest
    (BufFileIO sym, hTm :: bTm :: oTm :: mTm :: rest) =>
      emit (OpBufFileIO sym) [(hTm, ti64), (bTm, TBuffer), (oTm, ti64), (mTm, ti64)] rest
    _ => failE (refuse RefPrimitive fc "buffer primitive received unexpected arity" "use Data.Buffer")
