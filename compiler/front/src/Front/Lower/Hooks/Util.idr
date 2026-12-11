-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared helpers for constant and external runtime hook lowering.
module Front.Lower.Hooks.Util

import Core.FC
import Core.Name
import Core.TT.Primitive
import Core.TT.Term
import Data.List
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.State
import Front.Prims.Arith
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

public export
i64Ty : Ty
i64Ty = TInt W64 Signed

public export
lowerConstant : FC -> Constant -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerConstant _ (I n)     b = ok (emitConst (CBits W64 Signed (cast n)) b)
lowerConstant _ (I8 n)    b = ok (emitConst (CBits W8 Signed (cast n)) b)
lowerConstant _ (I16 n)   b = ok (emitConst (CBits W16 Signed (cast n)) b)
lowerConstant _ (I32 n)   b = ok (emitConst (CBits W32 Signed (cast n)) b)
lowerConstant _ (I64 n)   b = ok (emitConst (CBits W64 Signed (cast n)) b)
lowerConstant _ (B8 n)    b = ok (emitConst (CBits W8 Unsigned (cast n)) b)
lowerConstant _ (B16 n)   b = ok (emitConst (CBits W16 Unsigned (cast n)) b)
lowerConstant _ (B32 n)   b = ok (emitConst (CBits W32 Unsigned (cast n)) b)
lowerConstant _ (B64 n)   b = ok (emitConst (CBits W64 Unsigned (cast n)) b)
lowerConstant _ (BI n)    b = ok (emitConst (CBig n) b)
lowerConstant _ (Ch c)    b = ok (emitConst (CChar c) b)
lowerConstant _ (Str s)   b = ok (emitConst (CStr s) b)
lowerConstant _ WorldVal  b = ok (emitConst CUnit b)
lowerConstant _ (PrT _)   b = ok (emitConst CUnit b)
lowerConstant _ (Db d)    b = doubleToBits64 d >>= \bits => ok (emitConst (CF64 bits) b)

public export
lowerExprListH : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars, Ty) ->
                 FnBuilder -> LowerM (List UOpId, FnBuilder)
lowerExprListH _ _ _ [] b = ok ([], b)
lowerExprListH cb fc lenv ((t, ty) :: rs) b0 =
  bindL (cb.cbLowerExpr fc lenv t ty b0) $ \(u, b1) =>
  bindL (lowerExprListH cb fc lenv rs b1) $ \(us, b2) => ok (u :: us, b2)

public export
etaHook : LowerCallbacks -> FC -> Name -> Nat -> List (Term vars) -> LocalEnv vars ->
          Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
etaHook cb fc fullN arity args lenv expTy b0 =
  let applied = foldl (\acc, a => App fc acc a) (Ref fc Func fullN) args
  in cb.cbLowerExpr fc lenv (etaExpandLam fc (minus arity (length args)) applied) expTy b0

||| Lower a PrimIO action directly (when `%World` is supplied) or wrapped in a `TClosure` thunk.
public export
wrapIOAction : List (UOpId, Ty) -> Bool -> Ty ->
               (List UOpId -> FnBuilder -> (UOpId, FnBuilder)) ->
               FnBuilder -> LowerM (UOpId, FnBuilder)
wrapIOAction capArgs hasWorld expTy emitAct b0 =
  case (hasWorld, expTy) of
    (False, TClosure cid) =>
      let (lamR, pIds, b1) = enterSubRegion RgnLambda ((TUnit, Owned) :: map (\(_, t) => (t, Owned)) capArgs) b0
          (resUid, b2)     = emitAct (drop 1 pIds) b1
          (_, b3)          = finishSubRegion OpReturn [resUid] ArgNone b2
      in ok (emitLambdaStmt cid lamR (map fst capArgs) b3)
    _ => ok (emitAct (map fst capArgs) b0)

||| Lower typed arguments then execute or thunk an IO emitter over those UOpIds.
public export
lowerWithIO : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars, Ty) -> Bool -> Ty ->
              (List UOpId -> FnBuilder -> (UOpId, FnBuilder)) ->
              FnBuilder -> LowerM (UOpId, FnBuilder)
lowerWithIO cb fc lenv typedArgs hasWorld expTy emitAct b0 =
  bindL (lowerExprListH cb fc lenv typedArgs b0) $ \(us, b1) =>
    wrapIOAction (zip us (map snd typedArgs)) hasWorld expTy emitAct b1

public export
coerceI64ToExp : Ty -> UOpId -> FnBuilder -> (UOpId, FnBuilder)
coerceI64ToExp TBig x b       = emitCast CastNumWiden TBig x b
coerceI64ToExp (TInt w s) x b = emitIntConvert W64 Signed w s x b
coerceI64ToExp _ x b          = (x, b)
