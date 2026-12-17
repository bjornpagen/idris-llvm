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
import Data.List.HasLength
import Data.Maybe
import Data.Nat
import Data.Vect
import Front.Builder
import Front.Diag
import Front.Lower.Env
import Front.Lower.FnSig
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.SumType
import Front.Lower.Types
import Libraries.Data.List.SizeOf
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

-- The index is the actual Core action. Each step must lower exactly
-- this operand and give the suffix its resulting builder on success.
0 Step : Type
Step = FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))

0 Lower : Scope -> Type
Lower vs = Term vs -> Ty -> Step

0 Inputs : Nat -> Type
Inputs n = Core (Either FrontErr (Vect n UOpId, FnBuilder))

data InOrder : (0 evaluateOne : Lower vs) -> (0 inputs : Vect n (Term vs, Ty)) ->
               (0 start : FnBuilder) -> (0 run : Inputs n) -> Type where
  Empty : InOrder evaluateOne [] b (ok ([], b))
  FirstThen : {0 more : FnBuilder -> Inputs n} ->
              {0 inputs : Vect n (Term vs, Ty)} ->
              (0 suffix : (next : FnBuilder) -> InOrder evaluateOne inputs next (more next)) ->
              InOrder evaluateOne ((arg,t) :: inputs) b
                (bindL (evaluateOne arg t b) $ \pair =>
                 bindL (more (snd pair)) $ \rest => ok (fst pair :: fst rest, snd rest))

total
lowerExprVect : {0 n : Nat} -> Lower vs -> (inputs : Vect n (Term vs, Ty)) -> FnBuilder -> Inputs n
lowerExprVect _ [] b = ok ([], b)
lowerExprVect evaluateOne ((arg,t) :: inputs) b =
  bindL (evaluateOne arg t b) $ \pair =>
  bindL (lowerExprVect evaluateOne inputs (snd pair)) $ \rest => ok (fst pair :: fst rest, snd rest)

total
0 ordered : {0 n : Nat} -> (evaluateOne : Lower vs) -> (inputs : Vect n (Term vs, Ty)) ->
            (b : FnBuilder) -> InOrder evaluateOne inputs b (lowerExprVect evaluateOne inputs b)
ordered _ [] _ = Empty
ordered evaluateOne ((_,_) :: inputs) _ = FirstThen {more = lowerExprVect evaluateOne inputs} (ordered evaluateOne inputs)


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

-- The newest locals are exactly the supplied arguments followed by
-- the missing binders. Build the call once, in decreasing index order.
total
0 Slots : Scope -> Nat -> Type
Slots vs n = (i : Nat) -> LT i n -> (x : Name ** IsVar x i vs)

total
0 extendSlots : {0 x : Name} -> Slots vs n -> Slots (x :: vs) (S n)
extendSlots {x} _ Z _ = (x ** First)
extendSlots before (S i) (LTESucc lt) = case before i lt of
  (nm ** p) => (nm ** Later p)

total
applySlots : FC -> (n : Nat) -> (0 slots : Slots vs n) -> Term vs -> Term vs
applySlots _ Z _ tm = tm
applySlots fc (S i) slots tm =
  applySlots fc i (\j, lt => slots j (lteSuccRight lt))
    (App fc tm (Local fc Nothing i (slots i reflexive).snd))

data EtaSpine : FC -> NameType -> Name -> Nat -> Nat -> Term vs -> Term vs -> Type where
  AllSupplied : {0 fc : FC} -> {0 fn : Name} -> {0 slots : Slots vs n} -> {0 declared : Term vs} ->
                EtaSpine fc nt fn n Z declared (applySlots fc n slots (Ref fc nt fn))
  OneMore : {0 fc : FC} -> {0 fn : Name} -> {0 vs : Scope} -> {0 x : Name} -> {0 dom : Term vs} ->
            {0 loc, pfc : FC} -> {0 rig : RigCount} -> {0 info : PiInfo (Term vs)} ->
            {0 cod, body : Term (x :: vs)} ->
            (0 rest : EtaSpine fc nt fn (S n) k cod body) ->
            EtaSpine fc nt fn n (S k) (Bind loc x (Pi pfc rig info dom) cod)
                                        (Bind fc x (Lam fc rig info dom) body)

data Abstraction : FC -> NameType -> Name -> Nat -> Nat -> Term vs -> Type where
  MissingBinder : {0 fc : FC} -> {0 fn : Name} -> Abstraction fc nt fn n k declared
  EtaBody : {0 fc : FC} -> {0 fn : Name} ->
            (body : Term vs) -> (0 exact : EtaSpine fc nt fn n k declared body) ->
            Abstraction fc nt fn n k declared

-- The declaration supplies both scope and multiplicity. Stop at the
-- definition's arity, without entering a function returned by its body.
total
abstractRemaining : (fc : FC) -> (nt : NameType) -> (fn : Name) -> (n : Nat) ->
                    (0 slots : Slots vs n) -> (k : Nat) -> (ty : Term vs) ->
                    Abstraction fc nt fn n k ty
abstractRemaining fc nt fn n slots Z _ =
  EtaBody (applySlots fc n slots (Ref fc nt fn)) (AllSupplied {slots})
abstractRemaining fc nt fn n slots (S k) (Bind _ x (Pi _ rig info dom) cod) =
  case abstractRemaining fc nt fn (S n) (extendSlots {x} slots) k cod of
    EtaBody body exact => EtaBody (Bind fc x (Lam fc rig info dom) body) (OneMore exact)
    MissingBinder => MissingBinder
abstractRemaining _ _ _ _ _ (S _) _ = MissingBinder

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
  stepSupplied gd.type args lenv 0 (\_, lt => absurd lt) b0
  where
    stepSupplied : {0 vs : Scope} -> ClosedTerm -> List (Term vars) ->
                   LocalEnv vs -> (n : Nat) -> (0 slots : Slots vs n) -> FnBuilder ->
                   Core (Either FrontErr (UOpId, FnBuilder))
    stepSupplied remTy [] extEnv n slots bCur = do
      let need = minus arity n
      ty <- declaredSpine need Env.empty remTy
      EtaBody body _ <- pure (abstractRemaining fc nt fullN n slots need (weakenClosed extEnv ty))
        | MissingBinder => failE (refuse RefType fc ("partial application exceeds the declared type of " ++ show fullN)
                               "give the remaining parameters a concrete function type")
      cb.cbLowerExpr fc extEnv body expTy bCur
    stepSupplied rawTy (arg :: rest) extEnv n slots bCur = do
      ty <- normaliseHead rawTy
      case ty of
        Bind _ _ (Pi _ rig _ dom) cod =>
          let ph = Erased fc Placeholder
              pushVal : LocalVal -> ClosedTerm -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))
              pushVal lv nextCod bNext =
                let nm = MN (known Kx) 0 in
                stepSupplied {vs = nm :: vs} nextCod rest (LCons {x = nm} lv extEnv)
                  (S n) (extendSlots {x=nm} slots) bNext
          in if isErased rig
               then let sVal = substStaticEnv lenv arg in pushVal (VStatic sVal) (subst sVal cod) bCur
               else bindL (bindStaticArg cb fc lenv rig dom arg bCur) $ \case
                 Just (v, next) => pushVal v (subst (staticValTerm v) cod) next
                 Nothing => do
                     hasRt <- hasRuntimeArg lenv arg
                     rel <- isRelevantInType 0 cod
                     let sArg = substStaticEnv lenv arg
                         isBarePh = case sArg of Erased _ Placeholder => True; _ => False
                     if rel && not hasRt && not isBarePh && isPureClosedData sArg
                       then do normArg <- normaliseTypeTerm sArg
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

0 Emit : Nat -> Type
Emit n = Vect n UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)

-- Build the caller's environment in one pass. The child receives a
-- fresh name for each value in this order, after the World binder.
total
captureLayout : Vect n UOpId -> Vect n (Term vs, Ty) -> List (UOpId, Ty)
captureLayout [] [] = []
captureLayout (u :: us) ((_,t) :: xs) = (u,t) :: captureLayout us xs

total
0 captureInputs : (us : Vect n UOpId) -> (xs : Vect n (Term vs, Ty)) ->
                  unzip (captureLayout us xs) = (toList us, map Builtin.snd (toList xs))
captureInputs [] [] = Refl
captureInputs (u :: us) ((tm,t) :: xs) = rewrite captureInputs us xs in Refl

total
0 captureParams : (us : Vect n a) -> (ids : List b) -> (caps : Vect n b) ->
                  (0 same : zipVectList us ids = Just caps) -> toList caps = ids
captureParams [] [] [] Refl = Refl
captureParams [] (_ :: _) [] Refl impossible
captureParams (_ :: _) [] _ Refl impossible
captureParams (_ :: more) (p :: ps) caps same with (zipVectList more ps) proof rec
  _ | Nothing = absurd same
  _ | Just xs = case same of
    Refl => cong (p ::) (captureParams more ps xs rec)

captureIO : {0 n : Nat} -> FC -> Vect n (Term vs, Ty) -> Ty -> Emit n -> FrontErr ->
            Vect n UOpId -> FnBuilder -> LowerM (UOpId, FnBuilder)
captureIO fc typedArgs expTy emitAct mismatch us b1 = case expTy of
  TClosure cid =>
    bindL (requireClosHandle fc cid) $ \h =>
      bindL (pure (enterLambda (fcToLoc fc) h (captureLayout us typedArgs) b1)) $ \(ids, b2) =>
        case (h.closBinder, ids) of
          (RuntimeBinder TUnit _, _ :: args) => case zipVectList us args of
            Just caps => pure $ do
              (result, b3) <- emitAct caps b2
              finishBody (fcToLoc fc) (YieldValue result, b3)
            Nothing => failE mismatch
          _ => failE mismatch
  _ => failE mismatch

ioMismatch : FC -> FrontErr
ioMismatch fc = refuse RefType fc "IO action signature mismatch" "expect one world argument and the captured values"

-- The only constructors describe forming the closure or executing it
-- after the supplied World. Discarding the World value cannot discard
-- its action. Both paths consume the builder produced by the operands.
data Invocation : (0 evaluateOne : Lower vs) -> (0 inputs : Vect n (Term vs, Ty)) ->
                  (0 worlds : List (Term vs)) -> (0 emit : Emit n) ->
                  (0 ioSite : FC) -> (0 expTy : Ty) ->
                  (0 b : FnBuilder) -> (0 run : Core (Either FrontErr (UOpId,FnBuilder))) -> Type where
  CaptureAll : {auto 0 c : Ref Ctxt Defs} -> {auto 0 s : Ref Syn SyntaxInfo} ->
           {auto 0 ls : Ref LSt LowerState} -> {0 values : Inputs n} -> {0 emit : Emit n} ->
           {0 evaluateOne : Lower vs} -> {0 inputs : Vect n (Term vs, Ty)} ->
           (0 paid : InOrder evaluateOne inputs b values) ->
           Invocation evaluateOne inputs [] emit ioSite ty b
             (bindL values $ \pair => captureIO ioSite inputs ty emit (ioMismatch ioSite) (fst pair) (snd pair))
  AfterWorld : {0 world : Term vs} -> {0 values : Inputs n} -> {0 emit : Emit n} ->
           {0 evaluateOne : Lower vs} -> {0 inputs : Vect n (Term vs, Ty)} ->
           (0 paid : InOrder evaluateOne inputs b values) ->
           Invocation evaluateOne inputs [world] emit ioSite ty b
             (bindL values $ \pair =>
              bindL (evaluateOne world TUnit (snd pair)) $ \unit => pure (emit (fst pair) (snd unit)))
  Invalid : {0 first, second : Term vs} -> {0 rest : List (Term vs)} ->
            Invocation evaluateOne inputs (first :: second :: rest) emit ioSite ty b (failE (ioMismatch ioSite))

public export
lowerWithIOVect : {0 n : Nat} -> LowerCallbacks -> FC -> LocalEnv vars -> Vect n (Term vars, Ty) ->
                  List (Term vars) -> Ty ->
                  (Vect n UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) ->
                  FnBuilder -> LowerM (UOpId, FnBuilder)
lowerWithIOVect cb fc lenv inputs [] expTy emit b =
  bindL (lowerExprVect (\tm, ty, acc => cb.cbLowerExpr fc lenv tm ty acc) inputs b) $ \pair =>
  captureIO fc inputs expTy emit (ioMismatch fc) (fst pair) (snd pair)
lowerWithIOVect cb fc lenv inputs [world] _ emit b =
  bindL (lowerExprVect (\tm, ty, acc => cb.cbLowerExpr fc lenv tm ty acc) inputs b) $ \pair =>
  bindL (cb.cbLowerExpr fc lenv world TUnit (snd pair)) $ \unit => pure (emit (fst pair) (snd unit))
lowerWithIOVect _ fc _ _ (_ :: _ :: _) _ _ _ = failE (ioMismatch fc)

total
0 invocationOrder : {0 n : Nat} -> {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                    {auto ls : Ref LSt LowerState} ->
                    (cb : LowerCallbacks) -> (fc : FC) -> (lenv : LocalEnv vs) ->
                    (inputs : Vect n (Term vs, Ty)) -> (worlds : List (Term vs)) ->
                    (expTy : Ty) -> (emit : Emit n) -> (b : FnBuilder) ->
                    Invocation (\tm, ty, acc => cb.cbLowerExpr fc lenv tm ty acc) inputs worlds emit fc expTy b
                      (lowerWithIOVect cb fc lenv inputs worlds expTy emit b)
invocationOrder cb fc lenv inputs [] _ _ b = CaptureAll (ordered (\tm, ty, acc => cb.cbLowerExpr fc lenv tm ty acc) inputs b)
invocationOrder cb fc lenv inputs [_] _ _ b = AfterWorld (ordered (\tm, ty, acc => cb.cbLowerExpr fc lenv tm ty acc) inputs b)
invocationOrder _ _ _ _ (_ :: _ :: _) _ _ _ = Invalid

-- The split must reconstruct both the declaration and every actual in
-- order. A partial application is possible only with a genuine shortfall.
public export
data Supplied : (0 types : List Ty) -> (0 actuals : List (Term vs)) -> Type where
  PartialArgs : (0 short : LT (length actuals) (length types)) -> Supplied types actuals
  Saturated : {0 n : Nat} -> (xs : Vect n (Term vs, Ty)) -> (rest : List (Term vs)) ->
              (0 declared : map Builtin.snd (toList xs) = types) ->
              (0 original : map Builtin.fst (toList xs) ++ rest = actuals) ->
              Supplied types actuals

public export total
supplied : (types : List Ty) -> (actuals : List (Term vs)) -> Supplied types actuals
supplied [] actuals = Saturated [] actuals Refl Refl
supplied (_ :: _) [] = PartialArgs (LTESucc LTEZero)
supplied (t :: ts) (a :: args) =
  case supplied ts args of
    PartialArgs short => PartialArgs (LTESucc short)
    Saturated xs more declared original =>
      Saturated ((a,t) :: xs) more (cong (t ::) declared) (cong (a ::) original)

public export
coerceI64ToExp : FC -> Ty -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
coerceI64ToExp fc TBig x b       = emitCast (fcToLoc fc) CastNumWiden TBig x b
coerceI64ToExp fc (TInt w s) x b = emitIntConvert (fcToLoc fc) w s x b
coerceI64ToExp fc expTy _ _      = Left (refuse RefType fc ("cannot convert i64 to " ++ show expTy)
                                           "use an integer or Nat target type")
