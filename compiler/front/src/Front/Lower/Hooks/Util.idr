-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Shared helpers for constant, strict partial-application, and external runtime hook lowering.
module Front.Lower.Hooks.Util

import Algebra
import Core.Context
import Core.Core
import Core.Env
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

-- Open aliases only for the still missing source binders.
declaredSpine : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Nat -> Env Term vs -> Term vs -> Core (Term vs)
declaredSpine Z _ ty = pure ty
declaredSpine (S n) env raw = do
  ty <- case raw of
          Bind _ _ (Pi {}) _ => pure raw
          _ => normaliseIn env raw
  case ty of
    Bind fc x b@(Pi {}) cod => Bind fc x b <$> declaredSpine n (b :: env) cod
    _ => pure ty

-- The declaration supplies both scope and multiplicity. Stop at the
-- definition's arity, without entering a function returned by its body.
total
abstractRemaining : FC -> Nat -> Term vs -> Term vs -> Maybe (Term vs)
abstractRemaining _ Z _ tm = Just tm
abstractRemaining fc (S n) (Bind _ x (Pi _ rig info dom) cod) tm =
  Bind fc x (Lam fc rig info dom) <$>
    abstractRemaining fc n cod (App fc (weaken tm) (Local fc Nothing 0 First))
abstractRemaining _ (S _) _ _ = Nothing

||| Evaluate already-supplied arguments of an under-applied function, constructor,
||| or primitive hook strictly left-to-right BEFORE eta-expanding the remaining
||| binders, so residual closures capture evaluated values instead of re-evaluating
||| or dropping supplied arguments.
public export
lowerPartialApp : LowerCallbacks -> FC -> NameType -> Name -> Nat -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM (UOpId, FnBuilder)
lowerPartialApp cb fc nt fullN arity args lenv expTy b0 = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma
    | Nothing => failE (refuse RefUnsupported fc ("undefined symbol " ++ show fullN ++ " in partial application")
                          "ensure the callee is defined and imported")
  stepSupplied gd.type args lenv [] b0
  where
    stepSupplied : {0 vs : Scope} -> ClosedTerm -> List (Term vars) ->
                   LocalEnv vs -> List (Term vs) -> FnBuilder ->
                   Core (Either FrontErr (UOpId, FnBuilder))
    stepSupplied remTy [] extEnv revBoundArgs bCur = do
      let need = minus arity (length args)
      ty <- declaredSpine need Env.empty remTy
      let applied = foldl (\acc, a => App fc acc a) (Ref fc nt fullN) (reverse revBoundArgs)
      Just body <- pure (abstractRemaining fc need (weakenClosed extEnv ty) applied)
        | Nothing => failE (refuse RefType fc ("partial application exceeds the declared type of " ++ show fullN)
                               "give the remaining parameters a concrete function type")
      cb.cbLowerExpr fc extEnv body expTy bCur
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
               else bindL (specializeArg lenv rig dom arg) $ \statDom => do
                 if statDom
                   then bindL (bindStaticArg cb fc lenv arg bCur) $ \(v, next) =>
                          pushVal v (subst (case v of VStatic t => t; _ => ph) cod) next
                   else do
                     hasRt <- hasRuntimeArg lenv arg
                     rel <- isRelevantInType 0 cod
                     if rel && not hasRt && isPureClosedData arg
                       then do normArg <- normaliseTypeTerm (substStaticEnv lenv arg)
                               pushVal (VStatic normArg) (subst normArg cod) bCur
                       else bindL (lowerTypeTerm fc dom) $ \domTy =>
                            bindL (cb.cbLowerExpr fc lenv arg domTy bCur) $ \(u, b1) => do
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
                              let lv = maybe (VRuntime u domTy) (VRefined u domTy) mRef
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
        bindL (pure (enterLambda (fcToLoc fc) h (toList capArgs) b0)) $ \(pIds, b1) =>
          case (h.closBinder, zipVectList capArgs (drop 1 pIds)) of
            (RuntimeBinder TUnit _, Just capParams) => pure $ do
              (resUid, b2) <- emitAct capParams b1
              finishBody (fcToLoc fc) (YieldValue resUid, b2)
            _ => failE (refuse RefType fc "IO action signature mismatch" "expect one world argument and the captured values")
    _ => pure (emitAct (map fst capArgs) b0)

||| Lower a fixed-arity vector of typed arguments then execute or thunk an IO emitter.
public export
lowerWithIOVect : {0 n : Nat} -> LowerCallbacks -> FC -> LocalEnv vars -> Vect n (Term vars, Ty) -> Bool -> Ty ->
                  (Vect n UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) ->
                  FnBuilder -> LowerM (UOpId, FnBuilder)
lowerWithIOVect cb fc lenv typedArgs hasWorld expTy emitAct b0 =
  bindL (lowerExprVect cb fc lenv typedArgs b0) $ \(us, b1) =>
    wrapIOActionVect fc (zip us (map snd typedArgs)) hasWorld expTy emitAct b1

||| Lower a dynamic-arity list of typed arguments then execute or thunk an IO emitter.
public export
lowerWithIOList : LowerCallbacks -> FC -> LocalEnv vars -> List (Term vars, Ty) -> Bool -> Ty ->
                  (List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) ->
                  FnBuilder -> LowerM (UOpId, FnBuilder)
lowerWithIOList cb fc lenv typedArgs hasWorld expTy emitAct =
  lowerWithIOVect cb fc lenv (Data.Vect.fromList typedArgs) hasWorld expTy (emitAct . toList)

public export
coerceI64ToExp : FC -> Ty -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
coerceI64ToExp fc TBig x b       = emitCast (fcToLoc fc) CastNumWiden TBig x b
coerceI64ToExp fc (TInt w s) x b = emitIntConvert (fcToLoc fc) w s x b
coerceI64ToExp fc expTy _ _      = Left (refuse RefType fc ("cannot convert i64 to " ++ show expTy)
                                           "use an integer or Nat target type")
