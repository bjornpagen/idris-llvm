-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Monomorphic sum-type construction, non-regularity checks, type-function unions,
||| and closed type-term lowering into UOp `Ty`.
module Front.Lower.SumType

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.TT.Var
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.HasLength
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Front.Diag
import Front.Lower.Env
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.Types
import Front.Lower.Unify
import Front.Prims.Hooks
import Front.Prims.Types
import Libraries.Data.IntMap
import Data.SortedMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import System.File
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Types
import UOp.Wire

%default covering

||| Trust a complete proof only when its entire reference closure is
||| total, covering, strictly positive, and escape-hatch-free in `world`.
export
isProofTermTrusted : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                     {auto ls : Ref LSt (LowerState world)} -> ClosedTerm -> Core Bool
isProofTermTrusted tm = do
  st <- get LSt
  Just rawRoots <- resolveProofTermRoots st.checkedWorld tm | Nothing => pure False
  let roots = withWorldEq st {p = \w => List (DeclHandle w)} rawRoots
      startFn = withWorldEq st {p = \w => ProofClosureLedger w -> (rs : List (DeclHandle w)) -> Core (ClosureStep w rs)}
                            (startProofClosure st.checkedWorld)
  case !(startFn st.closureLedger roots) of
    ClosureTrusted ledger' _  => True <$ update LSt { closureLedger := ledger' }
    ClosureRejected ledger' _ => False <$ update LSt { closureLedger := ledger' }

||| Discover and cache a `CertifiedRep` by name via `resolveDeclW`.
discoverRepCert : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                  {auto ls : Ref LSt (LowerState world)} ->
                  Name -> Core (Either RepReject (Maybe (h : DeclHandle world ** CertifiedRep world h)))
discoverRepCert raw = do
  f <- toFullNames raw
  Just (tgd ** tdecl) <- resolveDeclW f | Nothing => pure (Right Nothing)
  let h = declarationHandle tdecl
  st0 <- get LSt
  case SortedMap.lookup h st0.repCache of
    Just NoRepCert => pure (Right Nothing)
    Just (HasRepCert entry) => pure (Right (Just entry))
    Nothing => do
      fam <- family f
      case fam.kind of
        Just _ => Right Nothing <$ update LSt { repCache $= SortedMap.insert h NoRepCert }
        Nothing => do
          let startFn = withWorldEq st0 {p = \w => ProofClosureLedger w -> (gd : GlobalDef) -> (d : Declaration w gd) -> Core (RepSealStep w (declarationHandle d))}
                                    (startSealRep st0.checkedWorld)
          case !(startFn st0.closureLedger tgd tdecl) of
            RepNotApplicable ledger' =>
              Right Nothing <$ update LSt { closureLedger := ledger', repCache $= SortedMap.insert h NoRepCert }
            RepSealed ledger' cert =>
              let entry = (declarationHandle tdecl ** cert) in
              Right (Just entry) <$ update LSt { closureLedger := ledger', repCache $= SortedMap.insert h (HasRepCert entry) }
            RepRejected ledger' err =>
              Left err <$ update LSt { closureLedger := ledger' }

-- Redirect only `CtorIso` families to their verified carrier `TyCon` and
-- projected arguments. `Retraction` families keep their nominal sum layout
-- and optimize round-trips via `CancelRoundTrip`.
export
carrierArg : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
             {auto ls : Ref LSt (LowerState world)} ->
             Name -> List ClosedTerm -> Core (Either RepReject (Maybe (Name, List ClosedTerm)))
carrierArg fullN args = case !(discoverRepCert fullN) of
  Left err => pure (Left err)
  Right Nothing => pure (Right Nothing)
  Right (Just (_ ** cert)) =>
    let spec = certifiedLayout cert in
    pure $ case spec.kind of
      Retraction _ => Right Nothing
      CtorIso _ =>
        if length args /= spec.familyArity then Left (RejPartialFamily fullN (length args))
        else case targetArgsFor spec.target args of
          Just (target, cArgs) => Right (Just (target, cArgs))
          Nothing => Left (RejMissingCarrier fullN)

traverseRep : (ClosedTerm -> Core (Either RepReject ClosedTerm)) -> List ClosedTerm -> Core (Either RepReject (List ClosedTerm))
traverseRep _ [] = pure (Right [])
traverseRep f (x :: xs) = case !(f x) of
  Left err => pure (Left err)
  Right y => map (y ::) <$> traverseRep f xs

||| Canonicalize any certified `CtorIso` family `F a ...` (including nested
||| occurrences inside container arguments such as `List (Packet Bool n)` or
||| `Packet (Packet Bool n) m`) so isomorphic representations share one carrier sum.
export
canonicalizeRepType : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                      {auto ls : Ref LSt (LowerState world)} ->
                      (ClosedTerm -> Core ClosedTerm) -> ClosedTerm -> Core (Either RepReject ClosedTerm)
canonicalizeRepType _ tm@(Erased _ _)  = pure (Right tm)
canonicalizeRepType _ tm@(PrimVal _ _) = pure (Right tm)
canonicalizeRepType _ tm@(TType _ _)   = pure (Right tm)
canonicalizeRepType _ tm@(Local {})    = pure (Right tm)
canonicalizeRepType normHead raw = do
  ty <- normHead raw
  case unwindApp ty of
    (Ref fc (TyCon ar) tn, args) => do
      fullN <- toFullNames tn
      case !(carrierArg fullN args) of
        Left rej => pure (Left rej)
        Right (Just (target, cArgs)) =>
          map (foldl (App fc) (Ref fc (TyCon (length cArgs)) target)) <$>
            traverseRep (canonicalizeRepType normHead) cArgs
        Right Nothing =>
          if isNil args then pure (Right ty)
          else map (foldl (App fc) (Ref fc (TyCon ar) fullN)) <$>
                 traverseRep (canonicalizeRepType normHead) args
    _ => pure (Right raw)

export
lookupRepCtor : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                {auto ls : Ref LSt (LowerState world)} ->
                (src : Name) -> Core (Either RepReject (Maybe (CtorProjection src)))
lookupRepCtor src = do
  Just (DeclaredCtor fullD _ _ _ _ (Just f)) <- constructorDecl src | _ => pure (Right Nothing)
  Nothing <- pure (classifyDataCon fullD) | _ => pure (Right Nothing)
  Right (Just (_ ** rep)) <- discoverRepCert f
    | Left err => pure (Left err)
    | Right Nothing => pure (Right Nothing)
  let spec = certifiedLayout rep
  pure $ case spec.kind of
    Retraction _ => Right Nothing
    CtorIso _ => case (spec.target, lookupCtorMap spec fullD) of
      (CarrierTyCon targetTy _, Just m) =>
        Right (Just (Project rep targetTy m.dstCtor m.dstTag m.srcErased m.dstErased m.liveFieldMap))
      (CarrierPrim _, _) => Right Nothing
      (_, Nothing) => Left (RejBadCtorTelescope fullD)

public export
data CarrierElision : (0 w : CheckedWorld) -> (0 gd : GlobalDef) -> {0 vs : Scope} -> (0 xs : List (Term vs)) -> Type where
  ElideIso        : {0 vs : Scope} -> {0 xs : List (Term vs)} -> Crossing w gd xs -> CarrierElision w gd xs
  CancelRoundTrip : {0 vs : Scope} -> {0 xs : List (Term vs)} -> {0 innerGd : GlobalDef} -> {0 innerArgs : List (Term vs)} ->
                    Crossing w gd xs -> Crossing w innerGd innerArgs ->
                    CarrierElision w gd xs

public export total
elidedTerm : {0 vs : Scope} -> {0 xs : List (Term vs)} -> CarrierElision w gd xs -> Term vs
elidedTerm (ElideIso c)          = selected c
elidedTerm (CancelRoundTrip _ c) = selected c

flipDir : BoundaryDirection -> BoundaryDirection
flipDir ToCarrier   = FromCarrier
flipDir FromCarrier = ToCarrier

carrierEndpoints : {0 ws : Scope} -> Nat -> Term ws -> Maybe (Maybe Name, Maybe Name, Nat)
carrierEndpoints ar = go 0 Nothing
  where
    headTy : Term us -> Maybe (Either PrimType Name)
    headTy tm = case unwindApp (stripWrap tm) of
      (Ref _ (TyCon _) n, _)   => Just (Right n)
      (PrimVal _ (PrT pt), []) => Just (Left pt)
      _                        => Nothing

    go : {0 us : Scope} -> Nat -> Maybe (Nat, Either PrimType Name) -> Term us -> Maybe (Maybe Name, Maybe Name, Nat)
    go d hit (Bind _ _ (Pi _ r _ dom) sc) =
      if isErased r then go (S d) hit sc
      else if isLinear r || isJust hit then Nothing
      else headTy dom >>= \dh => go (S d) (Just (d, dh)) sc
    go d (Just (opIdx, domH)) ret = do
      guard (d == ar)
      retH <- headTy ret
      let same = case (domH, retH) of (Right a, Right b) => exactNameEq a b; (Left a, Left b) => a == b; _ => False
          domN = either (const Nothing) Just domH
          retN = either (const Nothing) Just retH
      guard (not same && (isJust domN || isJust retN))
      pure (domN, retN, opIdx)
    go _ Nothing _ = Nothing

mayBeCrossingPi : Term ws -> Bool
mayBeCrossingPi = go False
  where
    go : Bool -> Term us -> Bool
    go seen (Bind _ _ (Pi _ r _ _) sc) =
      if isErased r then go seen sc else if isLinear r || seen then False else go True sc
    go _ _ = True

-- A non-structural traversal is real work, even with identical storage.
-- Declining elision when the callee itself is untrusted keeps it as an ordinary function.
export
tryCarrierIdentityCall : {0 world : CheckedWorld} -> {0 vs : Scope} -> {auto c : Ref Ctxt Defs} ->
                         {auto ls : Ref LSt (LowerState world)} ->
                         Maybe (Maybe Name, Maybe Name, Nat) -> (gd : GlobalDef) ->
                         Declaration world gd -> (actuals : List (Term vs)) ->
                         Core (Either RepReject (Maybe (CarrierElision world gd actuals)))
tryCarrierIdentityCall Nothing _ _ _ = pure (Right Nothing)
tryCarrierIdentityCall (Just (mDom, mRet, _)) gd decl actuals =
  case !(trySide mDom ToCarrier) of
    Right Nothing => trySide mRet FromCarrier
    res           => pure res
  where
    verifiedCrossing : {0 fam : DeclHandle world} ->
                       Name -> CertifiedRep world fam -> BoundaryDirection -> (g : GlobalDef) ->
                       Declaration world g -> (xs : List (Term vs)) ->
                       Core (Either RepReject (Maybe (Crossing world g xs)))
    verifiedCrossing famName cert dir g d xs = do
      Just law <- checkCrossing g d xs famName cert dir | Nothing => pure (Right Nothing)
      False <- pure (NatSet.elem (operandIndex (certifiedLayout cert) dir) g.eraseArgs)
        | True => pure (Left (RejOwnershipMismatch (declarationName d)))
      trusted <- isProofTermTrusted (Ref EmptyFC Func (declarationName d))
      pure (Right (toMaybe trusted law))

    trySide : Maybe Name -> BoundaryDirection -> Core (Either RepReject (Maybe (CarrierElision world gd actuals)))
    trySide Nothing _ = pure (Right Nothing)
    trySide (Just famName) dir = do
      Right (Just (_ ** cert)) <- discoverRepCert famName
        | Left rejection => pure (Left rejection)
        | Right Nothing => pure (Right Nothing)
      Right (Just outer) <- verifiedCrossing famName cert dir gd decl actuals
        | Left e => pure (Left e)
        | Right Nothing => pure (Right Nothing)
      case (certifiedLayout cert).kind of
        CtorIso _ => pure (Right (Just (ElideIso outer)))
        Retraction False => pure (Right Nothing)
        Retraction True => case unwindApp (stripWrap (selected outer)) of
          (Ref _ Func innerN, innerArgs) => do
            Just (innerGd ** innerDecl) <- resolveDeclW !(toFullNames innerN) | Nothing => pure (Right Nothing)
            map (map (CancelRoundTrip outer)) <$> verifiedCrossing famName cert (flipDir dir) innerGd innerDecl innerArgs
          _ => pure (Right Nothing)

||| Cached carrier-crossing endpoints per callee name (skips `unfoldPiSpine`
||| when the surface Pi telescope already has >= 2 non-erased or any linear binder).
export
carrierShapeFor : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                  {auto ls : Ref LSt (LowerState world)} ->
                  Name -> Nat -> ClosedTerm -> Core (Maybe (Maybe Name, Maybe Name, Nat))
carrierShapeFor _ Z _ = pure Nothing
carrierShapeFor fullN ar rawTy =
  if not (mayBeCrossingPi rawTy) then pure Nothing
  else cachedNameMap (.carrierShapes) (\f, s => { carrierShapes $= f } s) fullN $
         carrierEndpoints ar <$> (unfoldPiSpine Env.empty rawTy >>= toFullNames)

||| True iff `rawN` has the signature shape of a carrier crossing over a
||| certified representation family in `world`. Rewriting/unfolding must never
||| bypass `tryCarrierIdentityCall`.
export
isCertifiedCrossingHead : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                          {auto ls : Ref LSt (LowerState world)} ->
                          Name -> Core Bool
isCertifiedCrossingHead rawN = do
  fullN <- toFullNames rawN
  Just call <- fileCall fullN | Nothing => pure False
  PMDef _ args _ <- pure call.callee.definition | _ => pure False
  case !(carrierShapeFor fullN (length args) call.callee.type) of
    Nothing => pure False
    Just (mDom, mRet, _) =>
      let hasCert : Maybe Name -> Core Bool
          hasCert Nothing = pure False
          hasCert (Just famName) = do
            Right (Just _) <- discoverRepCert famName | _ => pure False
            pure True
      in if !(hasCert mDom) then pure True else hasCert mRet

||| Union arms are unique by lowered type. Different instantiations of Pair,
||| for example, share both a constructor name and a tag.
public export
unionMember : Ty -> SumInfo -> Maybe CtorInfo
unionMember ty info =
  let fields = if ty == TUnit then [] else [ty]
  in find (\ci => ci.fieldTys == fields) info.ctors

-- Consuming a receipt consumes its World, not its unrestricted payload.
-- A collapsed family inherits that restriction from any carrying branch.
data Representation = Whole Ty | Carried Ty

total
physical : Representation -> Ty
physical (Whole t)   = t
physical (Carried t) = t

total
commonRep : Representation -> List Representation -> Maybe Representation
commonRep rep [] = Just rep
commonRep r1 (r2 :: rs) =
  if physical r1 /= physical r2 then Nothing
  else commonRep (case (r1, r2) of (Whole t, Whole _) => Whole t; _ => Carried (physical r1)) rs

-- Only sums expose constructor cells for reuse. A linear string or
-- closure still transfers one owner. Captures retain their own obligations.
total
parameter : RigCount -> Representation -> (Ty, OwnershipMode)
parameter q (Whole t@(TSum _)) = (t, if isLinear q then Unique else Owned)
parameter _ r                  = (physical r, Owned)

lookupPmDef : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
              Name -> Core (Maybe (GlobalDef, (pmArgs : Scope ** Body pmArgs)))
lookupPmDef fullN = do
  Just (gd ** _) <- resolveDeclW fullN | Nothing => pure Nothing
  PMDef _ pmArgs body <- pure gd.definition | _ => pure Nothing
  pure (Just (gd, (pmArgs ** body)))

normHeadIn : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
normHeadIn env raw = case getFn raw of
  Ref _ Func _ => normaliseIn env raw
  Meta {}      => normaliseIn env raw
  _            => toFullNames raw

isUnitHead : {auto c : Ref Ctxt Defs} -> Term vs -> Core Bool
isUnitHead (PrimVal _ (PrT WorldType)) = pure True
isUnitHead ty = case unwindApp ty of
  (Ref _ (TyCon _) tn, []) => pure (classifyTyConName !(toFullNames tn) == Just STUnit)
  _ => pure False

public export
isUnitTokenType : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
isUnitTokenType raw = normaliseHead raw >>= isUnitHead

isUnitTokenTerm : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Env Term vs -> Term vs -> Core Bool
isUnitTokenTerm env raw = normHeadIn env raw >>= isUnitHead

-- Under the state lambda a caller's required parameter is one binder further out.
public export
data TokenScope : Scope -> Type where
  AtCall : LocalEnv vs -> TokenScope vs
  InBody : TokenScope vs
  UnderState : Nat -> TokenScope (x :: vs)

tokenFits : {auto c : Ref Ctxt Defs} -> TokenScope vs -> Term vs -> Core Bool
tokenFits (AtCall env) tm = isUnitTokenType (substStaticEnv env tm)
tokenFits (UnderState p) (Local _ _ i) = pure (ixNat i == S p)
tokenFits _ tm = isUnitHead tm

public export
condHoldsForTyArgs : {auto c : Ref Ctxt Defs} -> UnitTokenCond -> List ClosedTerm -> Core Bool
condHoldsForTyArgs TokAlwaysUnit _ = pure True
condHoldsForTyArgs (TokParamUnit tyP _) xs = maybe (pure False) isUnitTokenType (getAt tyP xs)

public export
condHoldsForFnArgs : {auto c : Ref Ctxt Defs} -> Maybe Nat -> TokenScope vars -> List (Term vars) -> Core Bool
condHoldsForFnArgs Nothing _ _ = pure True
condHoldsForFnArgs (Just i) scope xs = maybe (pure False) (tokenFits scope) (getAt i xs)

public export
condHoldsForDConArgs : {auto c : Ref Ctxt Defs} -> UnitTokenCond -> TokenScope vars -> List (Term vars) -> Core Bool
condHoldsForDConArgs TokAlwaysUnit = condHoldsForFnArgs Nothing
condHoldsForDConArgs (TokParamUnit _ p) = condHoldsForFnArgs (Just p)

matchParamRetArgs : Nat -> SortedMap Nat () -> List (Term vs) -> Maybe (List (Nat, Nat))
matchParamRetArgs dArity = go 0 []
  where
    go : Nat -> List (Nat, Nat) -> SortedMap Nat () -> List (Term vs) -> Maybe (List (Nat, Nat))
    go _ acc es [] = toMaybe (isNothing (SortedMap.leftMost es)) acc
    go tyP acc es (Local _ _ i :: rest) = do
      bp <- binderPos dArity (ixNat i)
      () <- SortedMap.lookup bp es
      go (S tyP) ((bp, tyP) :: acc) (SortedMap.delete bp es) rest
    go _ _ _ _ = Nothing

-- A computed Pi can reopen at an empty substitution. Its declaration slot
-- still follows every previous field. Only the consumer opens a domain.
ctorFields : {auto c : Ref Ctxt Defs} -> FC -> IntMap ClosedTerm -> ClosedTerm -> a ->
             (Nat -> Bool -> Lazy ClosedTerm -> Lazy (Core a) -> Core a) -> Core a
ctorFields fc bMap ty end step = go 0 [] ty
  where
    go : Nat -> SubstEnv vs [] -> Term vs -> Core a
    go p env tm = do
      Arrow sub rig dom sc <- piHead env tm | NonPi => pure end
      step p (isErased rig) (instantiateAll sub dom)
        (go (S p) (fromMaybe (Erased fc Placeholder) (lookup (cast p) bMap) :: sub) sc)

instantiateDConField : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Name -> List (Nat, Nat) -> Nat ->
                       List ClosedTerm -> Core (Maybe ClosedTerm)
instantiateDConField dconName paramBinds targetIdx tyArgs = do
  Just cTy <- constructorType dconName | Nothing => pure Nothing
  let bMap = foldl (\m, (bp, tyP) => maybe m (\t => insert (cast bp) t m) (getAt tyP tyArgs)) IntMap.empty paramBinds
  ctorFields EmptyFC bMap cTy Nothing (\p, _, dom, rest => if p == targetIdx then pure (Just (force dom)) else force rest)

-- A field stays in the scope of its declaration until the return type has
-- identified every parameter. The action and its receipt use the same rule.
data WrapperField : Type where
  FieldAt : {vs : Scope} -> Nat -> Env Term vs -> Term vs -> WrapperField

singleCtorTCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                 Name -> Core (Maybe (Name, Nat, Nat, List (Nat, Nat), WrapperField, Maybe WrapperField))
singleCtorTCon fullN = do
  Just (tgd ** _) <- resolveDeclW fullN | Nothing => pure Nothing
  TCon arity paramPos _ fl _ (Just [dcon]) _ <- pure tgd.definition | _ => pure Nothing
  False <- pure (fl.external || NatSet.size paramPos /= arity) | True => pure Nothing
  Just (DeclaredCtor fullD _ dArity _ cTy _) <- constructorDecl dcon | _ => pure Nothing
  True <- pure (dArity == arity + 1 || dArity == arity + 2) | False => pure Nothing
  let walk : {vs : Scope} -> Env Term vs -> Nat -> SortedMap Nat () -> Maybe WrapperField -> Maybe WrapperField ->
             Term vs -> Maybe (Name, Nat, Nat, List (Nat, Nat), WrapperField, Maybe WrapperField)
      walk env p es val tok (Bind _ _ b@(Pi _ rig _ dom) sc) =
        if isErased rig then walk (b :: env) (S p) (SortedMap.insert p () es) val tok sc
        else if isLinear rig
          then if isJust tok then Nothing else walk (b :: env) (S p) es val (Just (FieldAt p env dom)) sc
          else if isJust val then Nothing else walk (b :: env) (S p) es (Just (FieldAt p env dom)) tok sc
      walk _ p es (Just val) tok ret = do
        (Ref _ (TyCon _) n, args) <- pure (unwindApp ret) | _ => Nothing
        let expected = arity + (if isJust tok then 2 else 1)
        guard (p == dArity && dArity == expected && n == fullN && length args == arity)
        ps <- matchParamRetArgs dArity es args
        Just (fullD, arity, dArity, ps, val, tok)
      walk _ _ _ _ _ _ = Nothing
  pure (walk Env.empty 0 SortedMap.empty Nothing Nothing cTy)

classifyUnitDom : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Nat -> Env Term vs -> Term vs -> Core (Maybe (Maybe Nat))
classifyUnitDom pos _   (Local _ _ i) = pure (map Just (binderPos pos (ixNat i)))
classifyUnitDom _   env dom                 = (\u => if u then Just Nothing else Nothing) <$> isUnitTokenTerm env dom

unitCondition : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Nat -> List (Nat, Nat) ->
                Env Term vs -> Term vs -> Core (Maybe UnitTokenCond)
unitCondition d params env dom = case !(classifyUnitDom d env dom) of
  Just Nothing => pure (Just TokAlwaysUnit)
  Just (Just bp) => pure (map (\tyP => TokParamUnit tyP bp) (lookup bp params))
  Nothing => pure Nothing

mutual
  analyzeActionDom : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                     {vs : Scope} -> List Name -> Nat -> List (Nat, Nat) ->
                     Env Term vs -> Term vs -> Core (Maybe UnitTokenCond)
  analyzeActionDom visited depth paramBinds env rawDom = do
    dom <- normHeadIn env rawDom
    case dom of
      Bind _ _ b@(Pi _ rig _ pDom0) pCod0 => do
        True <- pure (isLinear rig) | False => pure Nothing
        pDom <- normHeadIn env pDom0
        (Ref _ (TyCon _) result, args) <- unwindApp <$> normHeadIn (b :: env) pCod0 | _ => pure Nothing
        Just token <- receiptCondition result (length args) | Nothing => pure Nothing
        case (pDom, token) of
          (Local _ _ idx, TokParamUnit p _) => do
            Just bp <- pure (binderPos depth (ixNat idx)) | Nothing => pure Nothing
            Just tyP <- pure (lookup bp paramBinds) | Nothing => pure Nothing
            Just (Local _ _ i) <- pure (getAt p args) | _ => pure Nothing
            pure (toMaybe (binderPos (S depth) (ixNat i) == Just bp) (TokParamUnit tyP bp))
          _ => do
            True <- isUnitHead pDom | False => pure Nothing
            case token of
              TokAlwaysUnit => pure (Just TokAlwaysUnit)
              TokParamUnit p _ => do
                Just arg <- pure (getAt p args) | Nothing => pure Nothing
                pure (toMaybe !(isUnitTokenTerm (b :: env) arg) TokAlwaysUnit)
      _ => do
        (Ref _ (TyCon _) tn, args) <- pure (unwindApp dom) | _ => pure Nothing
        fullT <- toFullNames tn
        if classifyTyConName fullT == Just STIO then pure (toMaybe (length args == 1) TokAlwaysUnit) else do
          Just innerSpec <- lookupWrapperTyVisited visited fullT | Nothing => pure Nothing
          True <- pure (isNothing innerSpec.wsTokIdx && length args == innerSpec.wsNumParams) | False => pure Nothing
          case innerSpec.wsTokenCond of
            TokAlwaysUnit => pure (Just TokAlwaysUnit)
            TokParamUnit innerTyP _ => do
              Just sArg <- pure (getAt innerTyP args) | Nothing => pure Nothing
              unitCondition depth paramBinds env sArg
    where
      receiptCondition : Name -> Nat -> Core (Maybe UnitTokenCond)
      receiptCondition n ar = case classifyTyConName n of
        Just STIORes => pure (toMaybe (ar == 1) TokAlwaysUnit)
        Just _ => pure Nothing
        Nothing => do
          Just spec <- lookupWrapperTyVisited visited n | Nothing => pure Nothing
          pure (toMaybe (isJust spec.wsTokIdx && ar == spec.wsNumParams) spec.wsTokenCond)

  lookupWrapperTyVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                           List Name -> Name -> Core (Maybe WrapperSpec)
  lookupWrapperTyVisited visited rawN = do
    fullN <- toFullNames rawN
    False <- pure (isJust (classifyTyConName fullN) || elem fullN visited) | True => pure Nothing
    cachedNameMap (.wrapperTyMap) (\f, s => { wrapperTyMap $= f } s) fullN $ do
      Just (dn, ar, dAr, ps, FieldAt v env val, mTok) <- singleCtorTCon fullN | _ => pure Nothing
      case mTok of
        Just (FieldAt t tEnv tok) => do
          False <- pure (t < v && NatSet.elem (minus (minus v 1) t) (freeIndicesSet 0 val)) | True => pure Nothing
          map (\cond => MkWrapperSpec fullN dn ar dAr v (Just t) ps cond False) <$> unitCondition t ps tEnv tok
        Nothing =>
          map (\cond => MkWrapperSpec fullN dn ar dAr v Nothing ps cond False) <$>
            analyzeActionDom (fullN :: visited) v ps env val

||| Classify a non-indexed single-constructor receipt (`IORes`, `STRes`) or
||| unit-state action wrapper (`Core`, `Control.Monad.ST.ST`, `Linear.ST.ST`).
public export
lookupWrapperTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                  Name -> Core (Maybe WrapperSpec)
lookupWrapperTy = lookupWrapperTyVisited []

public export
extractUnitReceiptVal : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                        ClosedTerm -> Core (Maybe ClosedTerm)
extractUnitReceiptVal rawTy = case unwindApp !(normaliseHead rawTy) of
  (Ref _ (TyCon _) tn, args) => do
    fullN <- toFullNames tn
    case classifyTyConName fullN of
      Just STIORes => pure (case args of [a] => Just a; _ => Nothing)
      Just _       => pure Nothing
      Nothing      => do
        Just spec <- lookupWrapperTy fullN | Nothing => pure Nothing
        True <- pure (isJust spec.wsTokIdx && length args == spec.wsNumParams) | False => pure Nothing
        if !(condHoldsForTyArgs spec.wsTokenCond args)
          then instantiateDConField spec.wsDCon spec.wsParams spec.wsValIdx args else pure Nothing
  _ => pure Nothing

unitActionField : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                  Name -> List ClosedTerm -> Core (Maybe ClosedTerm)
unitActionField n args = do
  Just spec <- lookupWrapperTy n | Nothing => pure Nothing
  True <- pure (isNothing spec.wsTokIdx && length args == spec.wsNumParams) | False => pure Nothing
  True <- condHoldsForTyArgs spec.wsTokenCond args | False => pure Nothing
  instantiateDConField spec.wsDCon spec.wsParams spec.wsValIdx args

||| Unified lookup of a receipt (`MkIORes`, `STRes`) or action wrapper
||| (`MkIO`, `Core`, `ST`) constructor.
public export
lookupWrapperCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   Name -> Core (Maybe WrapperSpec)
lookupWrapperCon rawD = do
  fullD <- toFullNames rawD
  case classifyDataCon fullD of
    Just DCMkIORes => pure (Just (MkWrapperSpec fullD fullD 1 3 1 (Just 2) [(0, 0)] TokAlwaysUnit True))
    Just DCMkIO    => pure (Just (MkWrapperSpec fullD fullD 1 2 1 Nothing [(0, 0)] TokAlwaysUnit True))
    _ => do
      Just (DeclaredCtor _ _ ar _ _ (Just tn)) <- constructorDecl fullD | _ => pure Nothing
      Just spec <- lookupWrapperTy tn | Nothing => pure Nothing
      pure (toMaybe (spec.wsDCon == fullD && ar == spec.wsDConArity) spec)

||| Unwrap a `MkIO` or certified action-wrapper constructor application, returning
||| its inner action term and optional parameter-index condition.
public export
unwrapIOCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
              {0 vs : Scope} -> Name -> List (Term vs) -> Core (Maybe (Term vs, UnitTokenCond))
unwrapIOCon dn dArgs = do
  Just ws <- lookupWrapperCon dn | Nothing => pure Nothing
  Nothing <- pure ws.wsTokIdx | _ => pure Nothing
  pure (if length dArgs == ws.wsDConArity then map (, ws.wsTokenCond) (getAt ws.wsValIdx dArgs) else Nothing)

||| If `rawTy` is a unit-state action (`PrimIO a`, `IO a`, `(1 st : ()) -> UnitReceipt a`,
||| or an instantiated `IONewtypeSpec` whose state parameter normalizes to unit),
||| return its inner result type `a`.
public export
extractUnitActionInnerTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                           ClosedTerm -> Core (Maybe ClosedTerm)
extractUnitActionInnerTy rawTy = case !(normaliseHead rawTy) of
  Bind _ _ (Pi _ rig _ dom) cod => do
    True <- pure (isLinear rig) | False => pure Nothing
    True <- isUnitTokenType dom | False => pure Nothing
    extractUnitReceiptVal (subst (Erased EmptyFC Placeholder) cod)
  ty => do
    (Ref _ (TyCon _) tn, args) <- pure (unwindApp ty) | _ => pure Nothing
    fullT <- toFullNames tn
    case classifyTyConName fullT of
      Just STIO => pure (case args of [a] => Just a; _ => Nothing)
      Just _    => pure Nothing
      Nothing   => unitActionField fullT args >>= maybe (pure Nothing) extractUnitActionInnerTy

public export
isUnitStateAction : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                    ClosedTerm -> Core Bool
isUnitStateAction ty = isJust <$> extractUnitActionInnerTy ty

extractAliasArgs : {0 vs : Scope} -> Nat -> Term vs -> Maybe (Name, Nat, List (Either Nat Bool))
extractAliasArgs extra (Bind _ _ (Lam {}) sc) = extractAliasArgs (S extra) sc
extractAliasArgs extra tm = case unwindApp tm of
  (Ref _ Func target, targetArgs) =>
    Just (target, extra, map classifyArg targetArgs)
  _ => Nothing
  where
    classifyArg : Term ws -> Either Nat Bool
    classifyArg (Local _ _ i) = Left (ixNat i)
    classifyArg (PrimVal _ (PrT WorldType)) = Right True
    classifyArg (Ref _ (TyCon _) tn) = Right (classifyTyConName tn == Just STUnit)
    classifyArg _ = Right False

mapAliasPos : Nat -> Nat -> List (Either Nat Bool) -> Nat -> Maybe Nat
mapAliasPos ar extra argIdxs tIdx =
  let totalAr = ar + extra; nSupplied = length argIdxs in
  if tIdx < nSupplied
    then case getAt tIdx argIdxs of
      Just (Left rawIdx) =>
        let pos = if rawIdx < extra then ar + minus extra (S rawIdx) else minus rawIdx extra
        in if pos < totalAr then Just pos else Nothing
      _ => Nothing
    else Just (totalAr + minus tIdx nSupplied)

mapAliasUnitPos : Nat -> Nat -> List (Either Nat Bool) -> Maybe Nat -> Maybe (Maybe Nat)
mapAliasUnitPos _ _ _ Nothing = Just Nothing
mapAliasUnitPos ar extra argIdxs (Just tIdx) =
  if tIdx < length argIdxs && getAt tIdx argIdxs == Just (Right True)
    then Just Nothing
    else Just <$> mapAliasPos ar extra argIdxs tIdx

||| Recognize a pure single-argument action unwrap (`runCore act`, `runSTAct act`),
||| a two-argument state-execution unwrap (`execST act st`), or an eta-expanded
||| forwarding alias to one.
lookupIOUnwrapFnVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                          List Name -> Name -> Core (Maybe IOUnwrapKind)
lookupIOUnwrapFnVisited visited rawF = do
  fullF <- toFullNames rawF
  False <- pure (elem fullF visited) | True => pure Nothing
  cachedNameMap (.ioUnwrapFnMap) (\f, s => { ioUnwrapFnMap $= f } s) fullF (compute fullF)
  where
    extractDomUnitParam : {vs : Scope} -> Nat -> Env Term vs -> WrapperSpec -> Term vs -> Core (Maybe (Maybe Nat))
    extractDomUnitParam pos env spec rawDom = case spec.wsTokenCond of
      TokAlwaysUnit => pure (Just Nothing)
      TokParamUnit tyP _ => do
        (Ref _ (TyCon _) tn, dArgs) <- unwindApp <$> normHeadIn env rawDom | _ => pure Nothing
        True <- (== spec.wsTyCon) <$> toFullNames tn | False => pure Nothing
        maybe (pure Nothing) (classifyUnitDom pos env) (getAt tyP dArgs)

    checkUnwrapType : {vs : Scope} -> Nat -> Nat -> Nat -> Maybe Nat -> Maybe WrapperSpec ->
                      Env Term vs -> Term vs -> Maybe (Maybe Nat) -> Maybe (Maybe Nat) -> Core (Maybe (Maybe Nat))
    checkUnwrapType _ Z _ Nothing (Just _) _ _ mActU _  = pure mActU
    checkUnwrapType _ Z _ Nothing Nothing  _ _ _ _      = pure (Just Nothing)
    checkUnwrapType _ Z _ (Just _) (Just _) _ _ (Just aU) (Just sU) = pure (if aU == sU then Just aU else Nothing)
    checkUnwrapType _ Z _ (Just _) (Just _) _ _ _ _     = pure Nothing
    checkUnwrapType _ Z _ (Just _) Nothing _ _ _ mStU   = pure mStU
    checkUnwrapType pos (S rem') actIdx mStIdx mSpec env rawTy mActU mStU = do
      Bind _ _ b@(Pi _ rig _ dom) cod <- (case rawTy of Bind _ _ (Pi {}) _ => pure rawTy; _ => normaliseIn env rawTy) | _ => pure Nothing
      if pos == actIdx
        then do
          False <- pure (isErased rig || isLinear rig) | True => pure Nothing
          Just aU <- maybe (pure (Just Nothing)) (\spec => extractDomUnitParam pos env spec dom) mSpec | Nothing => pure Nothing
          checkUnwrapType (S pos) rem' actIdx mStIdx mSpec (b :: env) cod (Just aU) mStU
        else if mStIdx == Just pos then do
          True <- pure (isLinear rig) | False => pure Nothing
          Just sU <- classifyUnitDom pos env dom | Nothing => pure Nothing
          checkUnwrapType (S pos) rem' actIdx mStIdx mSpec (b :: env) cod mActU (Just sU)
        else if not (isErased rig) then pure Nothing
        else checkUnwrapType (S pos) rem' actIdx mStIdx mSpec (b :: env) cod mActU mStU

    compute : Name -> Core (Maybe IOUnwrapKind)
    compute fullF = do
      Just (gdef, (pmArgs ** body)) <- lookupPmDef fullF | Nothing => pure Nothing
      let ar = length pmArgs
      mHit <- walkTree body $ \leaf, tree => case tree of
        Case idx _ _ [ConCase cn _ cargs (STerm _ rhs)] => do
          Just spec <- lookupWrapperCon cn | Nothing => pure Nothing
          True <- pure (isNothing spec.wsTokIdx && not spec.wsIsBuiltin) | False => pure Nothing
          let nArgs = length cargs
          True <- pure (nArgs == spec.wsDConArity && idx < ar) | False => pure Nothing
          case !(leafTerm leaf rhs) of
            Local _ _ rIdx => pure (if ixNat rIdx == spec.wsValIdx then Just (Left (idx, Nothing, spec)) else Nothing)
            App _ (Local _ _ fIdx) (Local _ _ stIx) =>
              let stVarIdx = ixNat stIx; stParam = minus stVarIdx nArgs in
              pure (if ixNat fIdx == spec.wsValIdx && stVarIdx >= nArgs && stParam < ar && stParam /= idx
                      then Just (Left (idx, Just stParam, spec)) else Nothing)
            _ => pure Nothing
        STerm _ rhs => map Right . extractAliasArgs 0 <$> leafTerm leaf rhs
        _ => pure Nothing
      case mHit of
        Nothing => pure Nothing
        Just hit => do
          gTy <- unfoldPiSpine Env.empty gdef.type >>= toFullNames
          case hit of
            Left (idx, mStParam, spec) => do
              Just mUnitP <- checkUnwrapType 0 ar idx mStParam (Just spec) Env.empty gTy Nothing Nothing | Nothing => pure Nothing
              pure (Just (maybe (IOUnwrap ar idx mUnitP) (\stParam => IOExec ar idx stParam mUnitP) mStParam))
            Right (target, extra, argIdxs) => do
              Just kind <- lookupIOUnwrapFnVisited (fullF :: visited) target | Nothing => pure Nothing
              let (uAr, act, state, unit) = case kind of
                    IOUnwrap size a u => (size, a, Nothing, u)
                    IOExec size a s u => (size, a, Just s, u)
              True <- pure (length argIdxs <= uAr) | False => pure Nothing
              Just pos <- pure (mapAliasPos ar extra argIdxs act) | Nothing => pure Nothing
              Just st <- pure (traverse (mapAliasPos ar extra argIdxs) state) | Nothing => pure Nothing
              False <- pure (st == Just pos) | True => pure Nothing
              Just mapped <- pure (mapAliasUnitPos ar extra argIdxs unit) | Nothing => pure Nothing
              let size = ar + extra + minus uAr (length argIdxs)
              Just required <- checkUnwrapType 0 size pos st Nothing Env.empty gTy Nothing Nothing | Nothing => pure Nothing
              pure $ maybe (Just (IOUnwrap size pos mapped)) (\s => toMaybe (required == mapped) (IOExec size pos s mapped)) st

public export
lookupIOUnwrapFn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   Name -> Core (Maybe IOUnwrapKind)
lookupIOUnwrapFn = lookupIOUnwrapFnVisited []

lookupExecArity : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                  Name -> Core (Maybe (Nat, Nat, Nat, Maybe Nat))
lookupExecArity rawF = do
  fullF <- toFullNames rawF
  case classifyKnownFn fullF of
    Just (FnControl CtrlToPrim) => pure (Just (3, 1, 2, Nothing))
    _ => (\case Just (IOExec ar a s u) => Just (ar, a, s, u); _ => Nothing) <$> lookupIOUnwrapFn fullF

||| An action at `actIdx` and a continuation at `kIdx`, all else erased.
export
checkRigs : {auto c : Ref Ctxt Defs} -> (linearAct : Bool) -> Nat -> Nat -> Nat -> ClosedTerm -> Core Bool
checkRigs linearAct ar actIdx kIdx ty = allPiArgs (\pos, rig, () => pure (if pos /= actIdx && pos /= kIdx then isErased rig
  else not (isErased rig) && (pos == actIdx && linearAct || not (isLinear rig)))) ty (replicate ar ())

||| Recognize a unit-state monadic bind (`PrimIO.io_bind`, `Prelude.IO.(>>=)`,
||| `Linear.ST.stBind`, or a forwarding implementation method to one).
lookupIOBindFnVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                        List Name -> Name -> Core (Maybe IOBindSpec)
lookupIOBindFnVisited visited rawF = do
  fullF <- toFullNames rawF
  False <- pure (elem fullF visited) | True => pure Nothing
  cachedNameMap (.ioBindFnMap) (\f, s => { ioBindFnMap $= f } s) fullF (compute fullF)
  where
    primitiveIOBind : Name -> GlobalDef -> Core Bool
    primitiveIOBind n decl = do
      let NS ns (UN (Basic _)) = n | _ => pure False
      let [_] = unsafeUnfoldNamespace ns | _ => pure False
      Just (FnControl CtrlIOBind) <- pure (classifyKnownFn n) | _ => pure False
      let MkFC (PhysicalIdrSrc source) _ _ = decl.location | _ => pure False
      st <- get LSt
      True <- pure (nsAsModuleIdent ns == source && not (isUserFCSet st.userModSet decl.location) && !(toFullNames decl.fullname) == n) | False => pure False
      allPiArgs (\pos, rig, () => pure (if pos < 2 then isErased rig else isLinear rig)) decl.type (replicate 4 ())

    unwrapWrapperCon : {0 vs : Scope} -> Nat -> Term vs -> Core (Maybe (Term vs, Maybe Nat))
    unwrapWrapperCon actIdx tm = do
      (Ref _ (DataCon _ _) dn, dArgs) <- pure (unwindApp tm) | _ => pure Nothing
      Just (fnTm, cond) <- unwrapIOCon dn dArgs | Nothing => pure Nothing
      case cond of
        TokAlwaysUnit => pure (Just (fnTm, Nothing))
        TokParamUnit _ dconP => case getAt dconP dArgs of
          Just (Local _ _ ix) => let pIdx = ixNat ix in pure (if pIdx < actIdx then Just (fnTm, Just pIdx) else Nothing)
          Just sArg => (\u => if u then Just (fnTm, Nothing) else Nothing) <$> isUnitTokenTerm Env.empty (closedPatArg sArg)
          Nothing => pure Nothing

    inspectReceiptHelper : Name -> Nat -> Core (Maybe (Nat, Nat))
    inspectReceiptHelper helperFn hAr = do
      Just (hdef, (hPmArgs ** hBody)) <- toFullNames helperFn >>= lookupPmDef | Nothing => pure Nothing
      True <- pure (length hPmArgs == hAr) | False => pure Nothing
      Just (scrutIdx, hKIdx) <- walkTree hBody (\leaf, tree => case tree of
        Case scrutIdx _ _ [ConCase rCn _ cargs (STerm _ hRhs)] => do
          Just ws <- lookupWrapperCon rCn | Nothing => pure Nothing
          Just tokIdx <- pure ws.wsTokIdx | Nothing => pure Nothing
          let nArgs = length cargs
          True <- pure (nArgs == ws.wsDConArity && scrutIdx < hAr) | False => pure Nothing
          (Ref _ Func exec2, e2Args) <- unwindApp <$> leafTerm leaf hRhs | _ => pure Nothing
          Just (e2Ar, e2Act, e2St, _) <- lookupExecArity exec2 | Nothing => pure Nothing
          True <- pure (length e2Args == e2Ar) | False => pure Nothing
          (Just (App _ (Local _ _ kIx) (Local _ _ vIdx)), Just (Local _ _ tIdx)) <- pure (getAt e2Act e2Args, getAt e2St e2Args) | _ => pure Nothing
          let kInH = ixNat kIx; hKIdx = minus kInH nArgs
          pure (if ixNat vIdx == ws.wsValIdx && ixNat tIdx == tokIdx && kInH >= nArgs && hKIdx < hAr && hKIdx /= scrutIdx
                  then Just (scrutIdx, hKIdx) else Nothing)
        _ => pure Nothing) | Nothing => pure Nothing
      (\okH => if okH then Just (scrutIdx, hKIdx) else Nothing) <$> checkRigs True hAr scrutIdx hKIdx hdef.type

    matchStructuralBind : {0 vs : Scope} -> Nat -> Term vs -> Core (Maybe (Maybe Nat))
    matchStructuralBind ar rhs = do
      True <- pure (ar >= 2) | False => pure Nothing
      let actIdx = minus ar 2; kIdx = minus ar 1
      Just (Bind _ _ (Lam _ stRig _ _) lamBody, mWrapU) <- unwrapWrapperCon actIdx rhs | _ => pure Nothing
      True <- pure (isLinear stRig) | False => pure Nothing
      (Ref _ Func helperFn, hArgs) <- pure (unwindApp lamBody) | _ => pure Nothing
      Just (scrutIdx, hKIdx) <- inspectReceiptHelper helperFn (length hArgs) | Nothing => pure Nothing
      (Just scrutTm, Just (Local _ _ kVar)) <- pure (getAt scrutIdx hArgs, getAt hKIdx hArgs) | _ => pure Nothing
      True <- pure (ixNat kVar == S kIdx) | False => pure Nothing
      (Ref _ Func exec1, e1Args) <- pure (unwindApp scrutTm) | _ => pure Nothing
      Just (e1Ar, e1Act, e1St, mE1U) <- lookupExecArity exec1 | Nothing => pure Nothing
      True <- pure (length e1Args == e1Ar) | False => pure Nothing
      (Just (Local _ _ actVar), Just (Local _ _ stVar)) <- pure (getAt e1Act e1Args, getAt e1St e1Args) | _ => pure Nothing
      True <- pure (ixNat actVar == S actIdx && ixNat stVar == 0) | False => pure Nothing
      case (mWrapU, mE1U) of
        (Nothing, Nothing) => pure (Just Nothing)
        (Just wP, Just eP) => case getAt eP e1Args of
          Just (Local _ _ eVar) => pure (if ixNat eVar == S wP then Just (Just wP) else Nothing)
          _ => pure Nothing
        _ => pure Nothing

    compute : Name -> Core (Maybe IOBindSpec)
    compute fullF = do
      Just (gdef ** _) <- resolveDeclW fullF | Nothing => pure Nothing
      if !(primitiveIOBind fullF gdef) then pure (Just (MkIOBindSpec 2 Nothing)) else do
        PMDef _ pmArgs body <- pure gdef.definition | _ => pure Nothing
        let ar = length pmArgs
        mRes <- walkTree body $ \leaf, tree => case tree of
          STerm _ rhs => do
            tm <- leafTerm leaf rhs
            maybe (map Right (extractAliasArgs 0 tm)) (Just . Left) <$> matchStructuralBind ar tm
          _ => pure Nothing
        case mRes of
          Nothing => pure Nothing
          Just (Left mUnitP) => admitted gdef ar mUnitP
          Just (Right (target, extra, argIdxs)) => do
            Just tSpec <- lookupIOBindFnVisited (fullF :: visited) target | Nothing => pure Nothing
            let size = S (S tSpec.actArgIdx)
            True <- pure (length argIdxs <= size) | False => pure Nothing
            Just actPos <- pure (mapAliasPos ar extra argIdxs tSpec.actArgIdx) | Nothing => pure Nothing
            Just kPos <- pure (mapAliasPos ar extra argIdxs (S tSpec.actArgIdx)) | Nothing => pure Nothing
            Just mappedU <- pure (mapAliasUnitPos ar extra argIdxs tSpec.mUnitParamIdx) | Nothing => pure Nothing
            let finalAr = ar + extra + minus size (length argIdxs)
            True <- pure (S actPos == kPos && S kPos == finalAr) | False => pure Nothing
            admitted gdef finalAr mappedU
      where
        admitted : GlobalDef -> Nat -> Maybe Nat -> Core (Maybe IOBindSpec)
        admitted def (S (S pos)) unit = (\ok => toMaybe ok (MkIOBindSpec pos unit)) <$> checkRigs False (S (S pos)) pos (S pos) def.type
        admitted _ _ _ = pure Nothing

public export
lookupIOBindFn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                 Name -> Core (Maybe IOBindSpec)
lookupIOBindFn = lookupIOBindFnVisited []

public export
data TransportSlot
  = TransportBlocked
  | AvailableFields (List (ClosedTerm, Ty))

||| A shared layout can contain tags excluded by the endpoint. A failed
||| reconstruction alone never authorizes a crash.
export
transportFields : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                  FC -> ClosedTerm -> CtorInfo -> Core (Either FrontErr TransportSlot)
transportFields fc sumTyTm ct = do
  Right carrier <- canonicalizeRepType normaliseHead sumTyTm
    | Left rej => failE (refuseSequenceRep fc rej)
  let mismatch = \why => refuse RefType fc ("cannot recover the field layout of " ++ show ct.ctorName ++ " (" ++ why ++ ")")
                   "supply a concrete constructor instance with the declared erasure and fields"
  (Ref _ (TyCon _) head, args) <- pure (unwindApp carrier) | _ => failE (mismatch "no type constructor")
  Just (DeclaredCtor _ _ ar _ cTy (Just parent)) <- constructorDecl ct.ctorName | _ => failE (mismatch "missing declaration")
  True <- pure (parent == !(toFullNames head) && ar == ct.arity) | False => failE (mismatch "declaration differs")
  used <- extractHoInstClosed parent args >>= relevantParamPos parent
  Just bMap <- bindersAt (LayoutIndex fc used) cTy (map bare args)
    | Nothing => do
        st <- get LSt
        let bad = mismatch "incompatible result indices"
        Just (_ ** decl) <- resolveDeclaration st.checkedWorld !(toFullNames ct.ctorName) | Nothing => failE bad
        True <- pure (excludesTag (declarationSpine st.checkedWorld decl) sumTyTm) | False => failE bad
        ok TransportBlocked
  (es, terms) <- ctorFields fc bMap cTy (the (List Bool, List ClosedTerm) ([], [])) $ \_, erased, dom, rest =>
    (\(bs, ts) => (erased :: bs, if erased then ts else force dom :: ts)) <$> force rest
  if es == ct.erasedPos && length terms == length ct.fieldTys
    then ok (AvailableFields (zip terms ct.fieldTys)) else failE (mismatch "erasure or field count differs")

-- A fresh sum ties the knot for any transparent heads above it. Keep
-- tracking the sum arguments across that boundary to detect growth.
-- Compare the same binder on both sides of a recursive field before
-- substituting the requested instance. Only a constructor path proves
-- strict growth. A type family can discard any of its arguments.
recursiveField : Name -> NatSet -> ClosedTerm -> Maybe FrontErr
recursiveField family used ty = fst (walk 0 [] ty)
  where
    arrayIndex : Nat -> Nat -> Term vs -> Bool
    arrayIndex slot d (Bind _ _ (Pi _ rig _ dom) sc) =
      let rest = arrayIndex slot (S d) sc in
      case getFnArgs dom of
        (Ref _ (TyCon _) f, Local _ _ k :: _) =>
          (not (isErased rig) && isArrayCoreTyCon f && binderPos d (ixNat k) == Just slot) || rest
        _ => rest
    arrayIndex _ _ _ = False

    carries : Nat -> Term vs -> Bool
    carries k t = case snocTail t of
      Just xs => carries k xs
      Nothing => case getFnArgs t of
        (Local _ _ i, [])        => k == ixNat i
        (Ref _ (TyCon _) _, args) => any (carries k) args
        _                        => False

    growing : {0 vs : Scope} -> SubstEnv vs [] -> Nat -> (Nat, Maybe Nat, Term vs) -> Maybe FrontErr
    growing env d (i, Just slot, x@(App {})) = do
      guard (slot < d && carries (minus d (S slot)) x)
      guard (NatSet.elem i used || arrayIndex slot 0 ty)
      let reason = case getFn x of
            Ref _ (DataCon _ _) _ => " has a shape whose rank no analysis fixes: "
            _ => " grows parameter to "
      Just (refuse RefPolymorphism (getLoc x) ("recursive layout of " ++ show family ++ reason ++ show (instantiateAll env x))
              "keep recursive data type parameters regular instead of growing them")
    growing _ _ _ = Nothing

    walk : {0 vs : Scope} -> Nat -> SubstEnv vs [] -> Term vs -> (Maybe FrontErr, List (Maybe Nat))
    walk d env (Bind _ n (Pi _ rig _ dom) sc) =
      let rest@(err, slots) = walk (S d) (Ref EmptyFC Bound n :: env) sc in
      if isErased rig || isJust err then rest else case getFnArgs dom of
        (Ref _ (TyCon _) f, args) => if f /= family then rest else
          (head' (mapMaybe (growing env d) (zip3 [0 .. length args] slots args)), slots)
        _ => rest
    walk d _ ret = (Nothing, map (\case Local _ _ k => binderPos d (ixNat k); _ => Nothing) (getArgs ret))

data Expansion = ReserveSum | OpenHead

withinLayout : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
               Expansion -> FC -> Name -> TypeArguments -> Lazy (Core (Either FrontErr a)) -> Core (Either FrontErr a)
withinLayout step fc n args body = do
  path@(sums, heads) <- (.layoutPath) <$> get LSt
  let active = case step of ReserveSum => sums; OpenHead => heads
      parents = fromMaybe [] (NameMap.lookup n active)
  False <- pure (any (\case Initial xs => xs == args; Extended xs => xs == args) parents)
    | True => failE (refuse RefPolymorphism fc ("recursive layout has no carrier in " ++ show n)
                        "specialize the index or use a recursive data constructor")
  Right visit <- pastWritten id n (\most => visitLayout most args parents)
    | Left _ => failE (refuse RefPolymorphism fc ("recursive layout grows in " ++ show n)
                        "keep recursive data type parameters regular instead of growing them")
  let next = NameMap.insert n (visit :: parents) active
  update LSt { layoutPath := case step of ReserveSum => (next, NameMap.empty); OpenHead => (sums, next) }
  result <- force body
  update LSt { layoutPath := path }
  pure result

-- Storage and transport share one walk from an already opened head.
-- Only a receipt changes ownership of the represented value.
payloadAt : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
            FC -> (a -> a) -> (ClosedTerm -> (ClosedTerm, List ClosedTerm) -> Core (Either FrontErr a)) ->
            ClosedTerm -> Core (Either FrontErr a)
payloadAt fc carry finish ty = do
  let app = unwindApp ty
      (Ref _ (TyCon _) full, args) = app | _ => finish ty app
  let descend : ClosedTerm -> Core (Either FrontErr a)
      descend field = withinLayout OpenHead fc full (map termKey args) (normaliseHead field >>= payloadAt fc carry finish)
  case classifyTyConName full of
    Just STIORes => case args of
      [a] => map carry <$> descend a
      _   => finish ty app
    Just _ => finish ty app
    Nothing => do
      Just spec <- lookupWrapperTy full | Nothing => finish ty app
      True <- pure (length args == spec.wsNumParams) | False => finish ty app
      True <- condHoldsForTyArgs spec.wsTokenCond args | False => finish ty app
      Just field <- instantiateDConField spec.wsDCon spec.wsParams spec.wsValIdx args | Nothing => finish ty app
      if isJust spec.wsTokIdx then map carry <$> descend field else descend field

export
transportPayload : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   FC -> ClosedTerm -> Core (Either FrontErr ClosedTerm)
transportPayload fc raw = normaliseHead raw >>= payloadAt fc id (\t, _ => ok t)

mutual
  lowerTypeFnUnion : FC -> Name -> List ClosedTerm -> ClosedTerm -> LowerM Representation
  lowerTypeFnUnion fc fn args origTy = do
    fullN <- toFullNames fn
    snapshot <- get LSt
    Just leavesFull <- layoutLeaves snapshot.checkedWorld fc fullN args | Nothing => failUnk
    bindL (withinLayout OpenHead fc fullN (map termKey args) (lowerAll leavesFull)) $ \case
      [] => failUnk
      x :: xs => case commonRep x xs of
        Just rep => ok rep
        Nothing => do
          -- A shared tag may convert across bounds only when every leaf
          -- with that storage licenses it. Keep the actual tag order.
          st <- get LSt
          ordinary <- catMaybes <$> traverse (plain st.sumReg) (zip leavesFull (x :: xs))
          let (units, rest) = partition (== TUnit) (distinct (map physical (x :: xs)))
              uniq = units ++ rest
              exact = SortedMap.fromList (map (\t => (t, ())) ordinary)
              canWiden = \t => isNothing (SortedMap.lookup t exact)
              numeric = filter canWiden uniq
          case registerUnionSum st.sumReg fullN uniq numeric of
            (sid, _, _, reg') => do
              update LSt { sumReg := reg' }
              ok (Whole (TSum sid))
    where
      failUnk : Core (Either FrontErr Representation)
      failUnk = failE (refuse RefUnsupported fc ("unsupported type expression: " ++ show origTy)
                  "use monomorphic primitive, function, lazy, or algebraic data types")

      plain : {0 w : CheckedWorld} -> SumRegistry w -> (ClosedTerm, Representation) -> Core (Maybe Ty)
      plain reg (raw, rep) = case physical rep of
        t@(TSum sid) => pure (toMaybe (maybe True (isNil . numbers) (lookupSumInfoReg sid reg)) t)
        t => case !(normaliseHead raw) of
          Ref _ (TyCon _) n => pure (toMaybe (classifyTyConName n /= Just STNat) t)
          ty => pure (toMaybe (isNothing !(finIndex ty)) t)

      lowerAll : List ClosedTerm -> Core (Either FrontErr (List Representation))
      lowerAll []        = ok []
      lowerAll (t :: ts) = bindL (representation fc t) $ \ty => bindL (lowerAll ts) $ \rs => ok (ty :: rs)

  lowerCtorFields : FC -> Name -> IntMap ClosedTerm -> ClosedTerm -> LowerM (List Ty)
  lowerCtorFields fc ctorName bindMap rawTy = ctorFields fc bindMap rawTy (Right []) field
    where
      field : Nat -> Bool -> Lazy ClosedTerm -> Lazy (Core (Either FrontErr (List Ty))) ->
              Core (Either FrontErr (List Ty))
      field _ True _ rest = force rest
      field p False dom rest = case !(normaliseHead dom) of
        TType _ _ => if isNonErasedBound bindMap p
          then map (TUnit ::) <$> force rest
          else failE (refuse RefDependentField (pickCallFc !(get LSt) fc (getLoc dom)) ("constructor " ++ show ctorName ++ " stores a non-erased Type field")
                      "mark type fields as quantity 0 or hoist them to data type parameters")
        ndom => case !(representationAt fc ndom) of
          Left (ErrDiag (MkDiag (MkRefusal RefPolymorphism what _) _)) =>
            failE (refuse RefDependentField (pickCallFc !(get LSt) fc (getLoc dom)) ("dependent field in constructor " ++ show ctorName ++ ": " ++ what)
                     "make the field type depend only on uniform data type parameters")
          Left e    => failE e
          Right rep => map (physical rep ::) <$> force rest

  -- Lower all constructors in declaration order (may register nested sums into `st.sumReg`).
  lowerCtorSpecs : FC -> Name -> NatSet -> List ClosedTerm -> (dcons : List Name) ->
                   LowerM (All (\_ => (Nat, Maybe (List Bool, List Ty))) dcons)
  lowerCtorSpecs _ _ _ _ [] = ok []
  lowerCtorSpecs fc parent paramPos tyArgs (cn :: cns) = do
    Just (DeclaredCtor fullC _ car _ cTy _) <- constructorDecl cn
      | Nothing => failE (refuse RefUnsupported fc ("missing data constructor " ++ show cn) "ensure all imported data constructors are available")
    mFields <- case !(bindersAt (LayoutIndex fc paramPos) cTy tyArgs) of
      Nothing   => ok (car, Nothing)
      Just bMap =>
        if any (uncurry rigidConflict) (instCtorEqWitnesses bMap cTy)
          then ok (car, Nothing)
          else case recursiveField parent paramPos cTy of
            Just err => failE err
            Nothing => let mask = ctorErasedMask cTy in
                       if length mask /= car
                         then failE (refuse RefType fc ("constructor arity mismatch for " ++ show fullC) "report internal sum layout mismatch")
                         else map (\fts => (car, Just (mask, fts))) <$> lowerCtorFields fc fullC bMap cTy
    bindL (pure mFields) $ \mf => bindL (lowerCtorSpecs fc parent paramPos tyArgs cns) $ \rest =>
      ok (mf :: rest)

  public export
  ensureSum : FC -> Name -> List ClosedTerm -> LowerM Nat
  ensureSum fc fullN rawArgs = do
    Nothing <- (if isNil rawArgs then (.nullarySum) <$> family fullN else pure Nothing)
      | Just sid => ok sid
    st0 <- get LSt
    Just (tdef ** tdecl) <- resolveDeclW fullN
      | Nothing => failE (refuse RefUnsupported fc ("unknown type constructor " ++ show fullN)
                            "import the module defining this data type")
    let declName = declarationName tdecl
    case tdef.definition of
      TCon ar _ _ fl _ (Just dcons) _ =>
        if fl.external then
          failE (refuse RefRawPointer fc ("external opaque type " ++ show declName ++ " is not supported")
                   "replace external host pointers with algebraic data types")
        else do
          (relPos, rawKeyArgs') <- if isNil rawArgs then pure (NatSet.empty, the (List ClosedTerm) []) else do
            rp <- extractHoInstClosed declName rawArgs >>= relevantParamPos declName
            rawKeyArgs <- maskPosList (\i => NatSet.elem i rp) (maskIndicesClosed True) 0 rawArgs
            ka <- traverse (\a => case getFn a of Ref _ Func _ => normaliseHead a; _ => pure a) rawKeyArgs
            pure (rp, ka)
          Right keyArgs <- traverseRep (canonicalizeRepType normaliseHead) rawKeyArgs'
            | Left rej => failE (refuseSequenceRep fc rej)
          if length keyArgs /= ar then
            failE (refuse RefPolymorphism fc ("wrong type argument count for " ++ show declName)
                     "supply all declared type arguments")
           else
            case reserveNominalSum st0.sumReg tdecl keyArgs of
              Nothing => failE (refuse RefType fc ("duplicate constructors in " ++ show declName)
                                  "ensure data constructor names are distinct")
              Just (Left existing) => ok existing
              Just (Right (sid, reg1)) => withinLayout ReserveSum fc declName (map termKey keyArgs) $ do
                st1 <- get LSt
                let userHook = isLNatTyCon declName && isUserFCSet st1.userModSet tdef.location
                when st1.traceLower $ coreLift (ignore $ fPutStrLn stderr ("[sum#" ++ show sid ++ "] " ++ show declName))
                update LSt { sumReg := reg1 }
                bindL (lowerCtorSpecs fc declName relPos keyArgs dcons) $ \specs => do
                  st2 <- get LSt
                  case finalizeNominalSum st2.sumReg sid tdecl keyArgs dcons specs of
                    Nothing => failE (refuse RefType fc ("nominal sum reservation expired for " ++ show declName)
                                        "report internal sum reservation conflict")
                    Just (regFin, cInfos) =>
                      if userHook && length (filter (not . isNil . (.fieldTys)) cInfos) > 1
                        then failE (refuse RefHook fc
                               ("in-place hook type " ++ show declName ++ " has more than one constructor with fields")
                               "an in-place type may have at most one constructor holding fields")
                        else do
                          update LSt { sumReg := regFin }
                          when (isNil keyArgs) $ note declName { nullarySum := Just sid }
                          ok sid
      _ => failE (refuse RefUnsupported fc ("expected concrete TCon for " ++ show declName)
                      "ensure type aliases normalize to concrete data types")

  -- Decide the entire telescope before allocating a signature. A single
  -- specialized binder makes the whole function a closed family. Otherwise
  -- each source binder produces exactly one closure, including erased ones.
  monomorphic : FC -> ClosedTerm -> LowerM (Maybe Ty)
  monomorphic fc (Bind _ _ (Pi _ rig _ dom) cod) =
    bindL (if isErased rig then Right <$> isRelevantInType 0 cod
           else bindL (isStaticDomain dom) $ \stat =>
             if stat then ok True else Right <$> isRelevantInType 0 cod) $ \specialize =>
      if specialize then ok Nothing else do
        next <- normaliseHead (subst (Erased fc Placeholder) cod)
        bindL (monomorphic fc next) $ \case
          Nothing => ok Nothing
          Just retTy =>
            bindL (if isErased rig then ok ErasedBinder else
                     map (uncurry RuntimeBinder) <$> lowerParameter fc rig dom) $ \arg =>
              bindL (ensureClosHandle arg retTy) $ \h => ok (Just (TClosure h.closId))
  monomorphic fc ty = map Just <$> lowerTypeTerm fc ty

  ensurePolySum : FC -> ClosedTerm -> LowerM Nat
  ensurePolySum fc rawTy = do
    masked <- maskIndicesClosed False rawTy
    st <- get LSt
    pn <- intern ("PolyFn_" ++ show (registryNextSum st.sumReg))
    let nm = UN (Basic pn)
    case registerPolySum st.sumReg masked (const nm) of
      Left sid => ok sid
      Right (sid, _, reg') => do
        put LSt ({ sumReg := reg'
                 , polyMems $= insert (cast sid) (0, Lin)
                 } st)
        ok sid

  public export
  lowerTypeTerm : FC -> ClosedTerm -> LowerM Ty
  lowerTypeTerm fc tm = map physical <$> representation fc tm

  export
  lowerParameter : FC -> RigCount -> ClosedTerm -> LowerM (Ty, OwnershipMode)
  lowerParameter fc q tm = map (parameter q) <$> representation fc tm

  representation : FC -> ClosedTerm -> LowerM Representation
  representation fc rawTy = normaliseHead rawTy >>= \ty => representationAt fc ty

  representationAt : FC -> ClosedTerm -> LowerM Representation
  representationAt fc ty = payloadAt fc (Carried . physical) (\t, app => atHead fc t app) ty

  atHead : FC -> ClosedTerm -> (ClosedTerm, List ClosedTerm) -> LowerM Representation
  atHead fc ty app =
    case ty of
      TType _ _          => ok (Whole TUnit)
      -- Unit would lose the value: conversions cannot tell it from Fin 1.
      Erased _ _         => failE (refuse RefPolymorphism fc "a value here has no known runtime type"
        "match the value that fixes this type first, or use a closed sum")
      PrimVal _ (PrT pt) => ok (Whole (primTypeToTy pt))
      TDelayed _ _ inner => map (Whole . TMemo) <$> lowerTypeTerm fc inner
      Bind _ _ (Pi {}) _ => bindL (monomorphic fc ty) $ \case
        Just fn => ok (Whole fn)
        Nothing => map (Whole . TSum) <$> ensurePolySum fc ty
      _ => case app of
        (Ref _ (TyCon arity) fullN, args) => do
          let missing : Lazy FrontErr
              missing = refuse RefPolymorphism fc ("missing or invalid argument of " ++ show fullN)
                          "supply the declared type arguments before requesting a layout"
              headArg : (Ty -> Ty) -> Core (Either FrontErr Ty)
              headArg f = case args of [a] => map f <$> lowerTypeTerm fc a; _ => failE (force missing)
          case classifyTyConName fullN of
            Just STFin       => case args of
              [nTm] => do
                mb <- closedNatBound nTm
                ok (Whole (maybe TBig finTyForBound mb))
              _ => failE (force missing)
            Just STIORes     => failE (force missing)
            Just STIO        => bindL (headArg id) $ \rTy => bindL (ensureClosHandle (RuntimeBinder TUnit Owned) rTy) $ \h => ok (Whole (TClosure h.closId))
            Just STArrayData => map Whole <$> headArg TIOArray
            Just STMut       => map Whole <$> headArg TIORef
            Just STRefuseFinalizer =>
              failE (refuse RefFinalizer fc ("GC finalizer pointer type " ++ show fullN ++ " is forbidden")
                "the runtime uses counted memory without GC finalizers")
            Just STRefuseThread =>
              failE (refuse RefThreads fc ("concurrency primitive type " ++ show fullN ++ " is not supported")
                "remove System.Concurrency thread primitives")
            Just con => case fixedDomainTy con arity args of
              Just t => ok (Whole t)
              Nothing => failE (force missing)
            Nothing => do
              Right target <- carrierArg fullN args | Left rej => failE (refuseSequenceRep fc rej)
              case target of
                Just (dstTy, cArgs) => map (Whole . TSum) <$> ensureSum fc dstTy cArgs
                Nothing             => map (Whole . TSum) <$> ensureSum fc fullN args
        (Ref _ Func fn, args) => lowerTypeFnUnion fc fn args ty
        (Local {}, _) =>
          failE (refuse RefPolymorphism fc ("unresolved polymorphic type variable in " ++ show ty)
            "instantiate polymorphic functions at concrete monomorphic types")
        (Meta {}, _) =>
          failE (refuse RefElaboration fc ("unsolved metavariable in type " ++ show ty)
            "provide explicit type annotations so all types resolve")
        _ =>
          failE (refuse RefUnsupported fc ("unsupported type expression: " ++ show ty)
            "use monomorphic primitive, function, lazy, or algebraic data types")
