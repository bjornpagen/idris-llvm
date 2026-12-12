-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared helpers for constant, strict partial-application, and external runtime hook lowering.
module Front.Lower.Hooks.Util

import Algebra
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.Maybe
import Data.Vect
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Front.Prims.Arith
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

public export total
regionErrToFront : RegionError -> FrontErr
regionErrToFront err = ErrIO ("internal builder error: " ++ show err)

public export total
finishSubE : RegionEnd -> Either FrontErr (RegionId, FnBuilder)
finishSubE end = either (Left . regionErrToFront) Right (finishSubRegion end)

public export total
finishRootE : RegionEnd -> Either FrontErr FnGraph
finishRootE end = either (Left . regionErrToFront) Right (finishRoot end)

||| Pair a length-indexed vector of descriptors with a runtime list once at a boundary.
public export total
zipVectList : {0 n : Nat} -> Vect n a -> List b -> Maybe (Vect n b)
zipVectList []        []        = Just []
zipVectList (_ :: xs) (y :: ys) = (y ::) <$> zipVectList xs ys
zipVectList _         _         = Nothing

public export
lowerConstant : FC -> Constant -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerConstant _ c b = case c of
  I n   => ok (emitConst (CBits W64 Signed (cast n)) b);   I8 n  => ok (emitConst (CBits W8 Signed (cast n)) b)
  I16 n => ok (emitConst (CBits W16 Signed (cast n)) b);   I32 n => ok (emitConst (CBits W32 Signed (cast n)) b)
  I64 n => ok (emitConst (CBits W64 Signed (cast n)) b);   B8 n  => ok (emitConst (CBits W8 Unsigned (cast n)) b)
  B16 n => ok (emitConst (CBits W16 Unsigned (cast n)) b); B32 n => ok (emitConst (CBits W32 Unsigned (cast n)) b)
  B64 n => ok (emitConst (CBits W64 Unsigned (cast n)) b); BI n  => ok (emitConst (CBig n) b)
  Ch ch => ok (emitConst (CChar ch) b);                    Str s => ok (emitConst (CStr s) b)
  Db d  => doubleToBits64 d >>= \bits => ok (emitConst (CF64 bits) b)
  _     => ok (emitConst CUnit b)

public export
lowerExprListH : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars, Ty) ->
                 FnBuilder -> LowerM (List UOpId, FnBuilder)
lowerExprListH _ _ _ [] b = ok ([], b)
lowerExprListH cb fc lenv ((t, ty) :: rs) b0 =
  bindL (cb.cbLowerExpr fc lenv t ty b0) $ \(u, b1) =>
  bindL (lowerExprListH cb fc lenv rs b1) $ \(us, b2) => ok (u :: us, b2)

public export
lowerExprVect : {0 n : Nat} -> LowerCallbacks -> FC -> LocalEnv vars -> Vect n (Term vars, Ty) ->
                FnBuilder -> LowerM (Vect n UOpId, FnBuilder)
lowerExprVect _ _ _ [] b = ok ([], b)
lowerExprVect cb fc lenv ((t, ty) :: rs) b0 =
  bindL (cb.cbLowerExpr fc lenv t ty b0) $ \(u, b1) =>
  bindL (lowerExprVect cb fc lenv rs b1) $ \(us, b2) => ok (u :: us, b2)

isPureClosedData : Term vars -> Bool
isPureClosedData (PrimVal _ _)          = True
isPureClosedData (TType _ _)            = True
isPureClosedData (Ref _ (TyCon _) _)    = True
isPureClosedData (Ref _ (DataCon _ _) _)= True
isPureClosedData (Erased _ Placeholder) = True
isPureClosedData (Erased _ (Dotted t))  = isPureClosedData t
isPureClosedData (As _ _ _ p)           = isPureClosedData p
isPureClosedData tm@(App {}) = case unwindApp tm of
  (Ref _ (DataCon _ _) _, as) => all isPureClosedData as
  (Ref _ (TyCon _) _, as)     => all isPureClosedData as
  _                           => False
isPureClosedData _ = False

isStuckFunc : ClosedTerm -> Bool
isStuckFunc tm = case fst (unwindApp tm) of
  Ref _ Func _ => True
  _            => False

||| Evaluate already-supplied arguments of an under-applied function, constructor,
||| or primitive hook strictly left-to-right BEFORE eta-expanding the remaining
||| binders, so residual closures capture evaluated values instead of re-evaluating
||| or dropping supplied arguments.
public export
lowerPartialApp : LowerCallbacks -> FC -> NameType -> Name -> Nat -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerPartialApp cb fc nt fullN arity args lenv expTy b0 = do
  defs <- get Ctxt
  mGdef <- lookupCtxtExact fullN defs.gamma
  case args of
    [] => do
      rigs <- case mGdef of
                Just gd => peelRemainingRigs 0 arity gd.type
                Nothing => pure (replicate arity top)
      cb.cbLowerExpr fc lenv (etaExpandRigs fc rigs (Ref fc nt fullN)) expTy b0
    _ => case mGdef of
      Nothing => failE (refuse RefUnsupported fc ("undefined symbol " ++ show fullN ++ " in partial application")
                          "ensure the callee is defined and imported")
      Just gd => stepSupplied gd.type args lenv [] b0
  where
    stepSupplied : {0 vs : Scope} -> ClosedTerm -> List (Term vars) ->
                   LocalEnv vs -> List (Term vs) -> FnBuilder ->
                   Core (Either FrontErr (UOpId, FnBuilder))
    stepSupplied remTy [] extEnv revBoundArgs bCur = do
      rigs <- peelRemainingRigs 0 (minus arity (length args)) remTy
      let applied = foldl (\acc, a => App fc acc a) (Ref fc nt fullN) (reverse revBoundArgs)
      cb.cbLowerExpr fc extEnv (etaExpandRigs fc rigs applied) expTy bCur
    stepSupplied rawTy (arg :: rest) extEnv revBoundArgs bCur = do
      ty <- normaliseHead rawTy
      case ty of
        Bind _ _ (Pi _ rig _ dom) cod =>
          let ph = Erased fc Placeholder
              pushVal : LocalVal -> ClosedTerm -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))
              pushVal lv nextCod bNext =
                let nm = MN (known Kx) 0 in
                stepSupplied {vs = nm :: vs} nextCod rest (LCons {x = nm} lv extEnv)
                  (Local fc Nothing 0 First :: map weaken revBoundArgs) bNext
          in if isErased rig
               then let sVal = substStaticEnv lenv arg in pushVal (VStatic sVal) (subst sVal cod) bCur
               else bindL (isStaticDomain dom) $ \statDom => do
                 prepArg <- if statDom then prepareStatic lenv arg else pure arg
                 hasRt <- hasRuntimeArg lenv prepArg
                 if statDom
                   then if not hasRt
                          then do normArg <- normaliseTypeTerm (substStaticEnv lenv prepArg)
                                  pushVal (VStatic normArg) (subst normArg cod) bCur
                          else let (capTm, caps) = abstractRuntimeLocals fc lenv prepArg in
                               if isNil caps
                                 then do normArg <- normaliseTypeTerm capTm
                                         pushVal (VStatic normArg) (subst normArg cod) bCur
                                 else pushVal (VStaticCap capTm caps) (subst ph cod) bCur
                   else do
                     rel <- isRelevantInType 0 cod
                     if rel && not hasRt && isPureClosedData arg
                       then do normArg <- normaliseTypeTerm (substStaticEnv lenv arg)
                               pushVal (VStatic normArg) (subst normArg cod) bCur
                       else bindL (lowerTypeTerm fc dom) $ \domTy =>
                            bindL (cb.cbLowerExpr fc lenv arg domTy bCur) $ \(u, b1) =>
                            bindL (closMaskFor domTy dom) $ \mask => do
                              let mLocalRef : Maybe ClosedTerm
                                  mLocalRef = case arg of
                                    Local _ _ idx p => case lookupLocal idx lenv p of
                                      VRefined _ _ stm => Just stm
                                      _                => Nothing
                                    _ => Nothing
                              mRef <- case mLocalRef of
                                Just stm => pure (Just stm)
                                Nothing  =>
                                  if rel && not hasRt
                                    then do n <- normaliseTypeTerm (substStaticEnv lenv arg)
                                            pure (if isStuckFunc n then Nothing else Just n)
                                    else pure Nothing
                              let lv = maybe (VRuntime u domTy mask) (VRefined u domTy) mRef
                              pushVal lv (subst (fromMaybe ph mRef) cod) b1
        _ => failE (refuse RefType fc ("cannot partially apply " ++ show fullN ++ " at non-function type " ++ show ty)
                      "check the callee's declared arity and type")

||| Lower a fixed-arity PrimIO action directly (when `%World` is supplied) or wrapped
||| in a verified `ClosHandle` thunk, checking lambda parameter arity once at the boundary.
public export
wrapIOActionVect : {0 n : Nat} -> FC -> Vect n (UOpId, Ty) -> Bool -> Ty ->
                   (Vect n UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) ->
                   FnBuilder -> LowerM (UOpId, FnBuilder)
wrapIOActionVect fc capArgs hasWorld expTy emitAct b0 =
  case (hasWorld, expTy) of
    (False, TClosure cid) =>
      bindL (requireClosHandle fc cid) $ \h =>
        let capList = toList capArgs
            (lamR, pIds, b1) = enterSubRegion RgnLambda ((TUnit, Owned) :: map (\(_, t) => (t, Owned)) capList) b0
        in case zipVectList capArgs (drop 1 pIds) of
             Nothing => failE (refuse RefUnsupported fc "internal lambda capture parameter count mismatch" "report this issue")
             Just capParams => pure $ do
               (resUid, b2) <- emitAct capParams b1
               (_, b3)      <- finishSubE (InstReturn, [resUid], b2)
               Right (emitLambdaHandle h lamR (map fst capList) b3)
    _ => pure (emitAct (map fst capArgs) b0)

||| Lower a fixed-arity vector of typed arguments then execute or thunk an IO emitter.
public export
lowerWithIOVect : {0 n : Nat} -> LowerCallbacks -> FC -> LocalEnv vars -> Vect n (Term vars, Ty) -> Bool -> Ty ->
                  (Vect n UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) ->
                  FnBuilder -> LowerM (UOpId, FnBuilder)
lowerWithIOVect cb fc lenv typedArgs hasWorld expTy emitAct b0 =
  bindL (lowerExprVect cb fc lenv typedArgs b0) $ \(us, b1) =>
    wrapIOActionVect fc (zip us (map snd typedArgs)) hasWorld expTy emitAct b1

||| Lower a dynamic-arity PrimIO action directly or wrapped in a verified `ClosHandle` thunk.
public export
wrapIOActionList : FC -> List (UOpId, Ty) -> Bool -> Ty ->
                   (List UOpId -> FnBuilder -> (UOpId, FnBuilder)) ->
                   FnBuilder -> LowerM (UOpId, FnBuilder)
wrapIOActionList fc capArgs hasWorld expTy emitAct b0 =
  case (hasWorld, expTy) of
    (False, TClosure cid) =>
      bindL (requireClosHandle fc cid) $ \h =>
        let (lamR, pIds, b1) = enterSubRegion RgnLambda ((TUnit, Owned) :: map (\(_, t) => (t, Owned)) capArgs) b0
            (resUid, b2)     = emitAct (drop 1 pIds) b1
        in bindL (finishSubRegionM (InstReturn, [resUid], b2)) $ \(_, b3) =>
             ok (emitLambdaHandle h lamR (map fst capArgs) b3)
    _ => ok (emitAct (map fst capArgs) b0)

||| Lower a dynamic-arity list of typed arguments then execute or thunk an IO emitter.
public export
lowerWithIOList : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars, Ty) -> Bool -> Ty ->
                  (List UOpId -> FnBuilder -> (UOpId, FnBuilder)) ->
                  FnBuilder -> LowerM (UOpId, FnBuilder)
lowerWithIOList cb fc lenv typedArgs hasWorld expTy emitAct b0 =
  bindL (lowerExprListH cb fc lenv typedArgs b0) $ \(us, b1) =>
    wrapIOActionList fc (zip us (map snd typedArgs)) hasWorld expTy emitAct b1

public export
coerceI64ToExp : FC -> Ty -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
coerceI64ToExp _  TBig x b       = Right (emitCast CastNumWiden TBig x b)
coerceI64ToExp _  (TInt w s) x b = Right (emitIntConvert W64 Signed w s x b)
coerceI64ToExp fc expTy _ _      = Left (refuse RefType fc ("cannot convert i64 to " ++ show expTy)
                                           "use an integer or Nat target type")
