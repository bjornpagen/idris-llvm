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
import Data.DPair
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
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Typed
import UOp.Types

%default covering

||| Pair a length-indexed vector of descriptors with a runtime list once at a boundary.
public export total
zipVectList : {0 n : Nat} -> Vect n a -> List b -> Maybe (Vect n b)
zipVectList []        []        = Just []
zipVectList (_ :: xs) (y :: ys) = (y ::) <$> zipVectList xs ys
zipVectList _         _         = Nothing

public export
lowerConstant : FC -> (cst : Constant) -> (b0 : FnBuilder) -> LowerM (LoweredConst cst b0)
lowerConstant _ (Db d) b0 = do
  st <- get LSt
  Element bits bitsOk <- coreLift (encodeDoubleBits st.scratchBuf d)
  ok (emitLoweredConst (CF64 bits) (LowerDoubleConst bitsOk) b0)
lowerConstant _ cst b0 = case emitStaticConst cst b0 of
  Just res => ok res
  Nothing  => failE (ErrInternal (builderFnName b0) Misfit)

public export
lowerExprListProof : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> (lenv : LocalEnv vars) ->
                     (items : List (Term vars, Ty)) -> (b0 : FnBuilder) ->
                     LowerM {world} (Subset (List UOpId, FnBuilder) (\out => ExprListEnd world lenv items b0 out))
lowerExprListProof _ _ _ [] b = ok (Element ([], b) ExprListNil)
lowerExprListProof cb fc lenv ((t, ty) :: rs) b0 =
  bindL (cb.lowerExprP fc lenv t ty b0) $ \(Element (u, b1) hdOk) =>
  bindL (lowerExprListProof cb fc lenv rs b1) $ \(Element (us, b2) tlOk) =>
    ok (Element (u :: us, b2) (ExprListCons hdOk tlOk))

public export
lowerExprListH : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> LocalEnv vars -> List (Term vars, Ty) ->
                 FnBuilder -> LowerM {world} (List UOpId, FnBuilder)
lowerExprListH cb fc lenv items b0 = map (\(Element out _) => out) <$> lowerExprListProof cb fc lenv items b0

total
lowerExprVect : {0 n : Nat} -> (Term vs -> Ty -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))) ->
                Vect n (Term vs, Ty) -> FnBuilder -> Core (Either FrontErr (Vect n UOpId, FnBuilder))
lowerExprVect _ [] b = ok ([], b)
lowerExprVect evaluateOne ((arg,t) :: inputs) b =
  bindL (evaluateOne arg t b) $ \pair =>
  bindL (lowerExprVect evaluateOne inputs (snd pair)) $ \rest => ok (fst pair :: fst rest, snd rest)


isPureClosedData : Term vars -> Bool
isPureClosedData (PrimVal _ _)          = True
isPureClosedData (TType _ _)            = True
isPureClosedData (Ref _ (TyCon _) _)    = True
isPureClosedData (Ref _ (DataCon _ _) _)= True
isPureClosedData (Erased _ Placeholder) = True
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
lowerPartialApp : {0 world : CheckedWorld} -> LowerCallbacks world -> FC -> NameType -> Name -> Nat -> List (Term vars) ->
                  LocalEnv vars -> Ty -> FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerPartialApp cb fc nt fullN arity args lenv expTy b0 = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma
    | Nothing => failE (refuse RefUnsupported fc ("undefined symbol " ++ show fullN ++ " in partial application")
                          "ensure the callee is defined and imported")
  stepSupplied (begin !(toFullNames gd.type)) args lenv 0 (\_, lt => absurd lt) b0
  where
    stepSupplied : {0 vs : Scope} -> Past -> List (Term vars) ->
                   LocalEnv vs -> (n : Nat) -> (0 slots : Slots vs n) -> FnBuilder ->
                   Core (Either FrontErr (UOpId, FnBuilder))
    stepSupplied past [] extEnv n slots bCur = do
      let need = minus arity n
      ty <- declaredSpine need Env.empty (restOf past)
      EtaBody body _ <- pure (abstractRemaining fc nt fullN n slots need (weakenClosed extEnv ty))
        | MissingBinder => failE (refuse RefType fc ("partial application exceeds the declared type of " ++ show fullN)
                               "give the remaining parameters a concrete function type")
      lowerExprU cb fc extEnv body expTy bCur
    stepSupplied past (arg :: rest) extEnv n slots bCur = do
      Just (_ ** (rig, dom, cod, pass)) <- openPi past
        | _ => failE (refuse RefType fc ("cannot partially apply " ++ show fullN ++ " at non-function type " ++ show !(normaliseHead (restOf past)))
                        "check the callee's declared arity and type")
      let ph = Erased fc Placeholder
          pushVal : LocalVal -> ClosedTerm -> FnBuilder -> Core (Either FrontErr (UOpId, FnBuilder))
          pushVal lv tm bNext =
            let nm = MN (known Kx) 0 in
            pass tm >>= \next => stepSupplied {vs = nm :: vs} next rest (LCons {x = nm} lv extEnv)
              (S n) (extendSlots {x=nm} slots) bNext
      if isErased rig
        then let sVal = substStaticEnv lenv arg in pushVal (VStatic sVal) sVal bCur
        else bindL (bindStaticArg cb fc lenv rig dom arg bCur) $ \case
          Just (v, next) => pushVal v (staticValTerm v) next
          Nothing => do
            -- Only a rest that reads the argument asks for its term.
            rel <- if needsNext past then isRelevantInType 0 cod else pure False
            static <- if rel then not <$> hasRuntimeArg lenv arg else pure False
            let source = if static then substStaticEnv lenv arg else ph
                isBarePh = case source of Erased _ Placeholder => True; _ => False
            index <- if static then normaliseHead source else pure ph
            if not isBarePh && isPureClosedData source
              then pushVal (VStatic index) index bCur
              else bindL (lowerTypeTerm fc dom) $ \domTy =>
                   bindL (lowerExprU cb fc lenv arg domTy bCur) $ \(u, b1) =>
                     let refined : Maybe ClosedTerm
                         refined = if static then toMaybe (not (isStuckFunc index)) index else case arg of
                           Local _ _ idx p => case lookupLocal idx lenv p of
                             VRefined _ _ stm => Just stm
                             _                => Nothing
                           _ => Nothing
                     in pushVal (maybe (VRuntime u domTy) (VRefined u domTy) refined) (fromMaybe ph refined) b1

0 Emit : Nat -> Type
Emit n = Vect n UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)

-- Build the caller's environment in one pass. The child receives a
-- fresh name for each value in this order, after the World binder.
total
captureLayout : Vect n UOpId -> Vect n (Term vs, Ty) -> List (UOpId, Ty)
captureLayout [] [] = []
captureLayout (u :: us) ((_,t) :: xs) = (u,t) :: captureLayout us xs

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

public export
lowerWithIOVect : {0 world : CheckedWorld} -> {0 n : Nat} -> LowerCallbacks world -> FC -> LocalEnv vars -> Vect n (Term vars, Ty) ->
                  List (Term vars) -> Ty ->
                  (Vect n UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)) ->
                  FnBuilder -> LowerM {world} (UOpId, FnBuilder)
lowerWithIOVect cb fc lenv inputs [] expTy emit b =
  bindL (lowerExprVect (\tm, ty, acc => lowerExprU cb fc lenv tm ty acc) inputs b) $ \pair =>
  captureIO fc inputs expTy emit (ioMismatch fc) (fst pair) (snd pair)
lowerWithIOVect cb fc lenv inputs [world] _ emit b =
  bindL (lowerExprVect (\tm, ty, acc => lowerExprU cb fc lenv tm ty acc) inputs b) $ \pair =>
  bindL (lowerExprU cb fc lenv world TUnit (snd pair)) $ \unit => pure (emit (fst pair) (snd unit))
lowerWithIOVect _ fc _ _ (_ :: _ :: _) _ _ _ = failE (ioMismatch fc)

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
