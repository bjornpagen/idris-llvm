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
import Core.Termination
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

||| Shared covering driver for the single world-indexed, resumable
||| `Front.Builder` proof-closure auditor. Settles ONLY the exact `Unchecked`
||| dependency requested by `ClosureNeedsCheck` and resumes the same ledger.
export
driveProofClosure : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                    {auto ls : Ref LSt (LowerState world)} ->
                    (roots : List (DeclHandle world)) ->
                    Core (Maybe (TrustedClosure world roots))
driveProofClosure roots = do
  st <- get LSt
  let startFn : ProofClosureLedger world -> (rs : List (DeclHandle world)) -> Core (ClosureStep world rs)
      startFn = replace {p = \w => ProofClosureLedger w -> (rs : List (DeclHandle w)) -> Core (ClosureStep w rs)}
                        st.worldEq (startProofClosure st.checkedWorld)
  rawStep <- startFn st.closureLedger roots
  loop rawStep
  where
    loop : {0 rs : List (DeclHandle world)} -> ClosureStep world rs -> Core (Maybe (TrustedClosure world rs))
    loop (ClosureTrusted ledger' cert) = do
      update LSt { closureLedger := ledger' }
      pure (Just cert)
    loop (ClosureRejected ledger' _) = do
      update LSt { closureLedger := ledger' }
      pure Nothing
    loop (ClosureNeedsCheck fc nm pend) = do
      ignore (checkTotal fc nm)
      st <- get LSt
      let resumeFn : {0 rs' : List (DeclHandle world)} -> PendingClosure world rs' -> Core (ClosureStep world rs')
          resumeFn = replace {p = \w => {0 rs' : List (DeclHandle w)} -> PendingClosure w rs' -> Core (ClosureStep w rs')}
                             st.worldEq (resumeProofClosure st.checkedWorld)
      rawNext <- resumeFn pend
      loop rawNext

||| Trust a complete proof only when its entire reference closure is
||| total, covering, strictly positive, and escape-hatch-free in `world`.
export
isProofTermTrusted : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                     {auto ls : Ref LSt (LowerState world)} -> ClosedTerm -> Core Bool
isProofTermTrusted tm = do
  st <- get LSt
  Just rawRoots <- resolveProofTermRoots st.checkedWorld tm | Nothing => pure False
  let roots = withWorldEq st {p = \w => List (DeclHandle w)} rawRoots
  isJust <$> driveProofClosure roots

||| Discover and cache a `CertifiedSequence world (declarationHandle tdecl)`
||| directly by resolved declaration handle (zero `Eq Name` aliasing, zero
||| pre-scan of unrelated owner-module definitions).
export
discoverSequenceCertByDecl : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                             {auto ls : Ref LSt (LowerState world)} ->
                             (tgd : GlobalDef) -> (tdecl : Declaration world tgd) ->
                             Core (Either RepReject (Maybe (CertifiedSequence world (declarationHandle tdecl))))
discoverSequenceCertByDecl tgd tdecl = do
  let h = declarationHandle tdecl
  st0 <- get LSt
  case SortedMap.lookup h st0.seqCache of
    Just NoSeqRep => pure (Right Nothing)
    Just (HasSeqRep (h' ** cert)) => case decEq h' (declarationHandle tdecl) of
      Yes Refl => pure (Right (Just cert))
      No _     => pure (Left (RejNotOwnerScoped (declarationName tdecl)))
    Nothing => do
      f <- toFullNames (declarationName tdecl)
      fam <- family f
      case fam.kind of
        Just _ => do
          update LSt { seqCache $= SortedMap.insert h NoSeqRep }
          pure (Right Nothing)
        Nothing => do
          let startFn : ProofClosureLedger world -> (gd : GlobalDef) -> (d : Declaration world gd) -> Core (SeqSealStep world (declarationHandle d))
              startFn = replace {p = \w => ProofClosureLedger w -> (gd : GlobalDef) -> (d : Declaration w gd) -> Core (SeqSealStep w (declarationHandle d))}
                                st0.worldEq (startSealSequenceRep st0.checkedWorld)
          step <- startFn st0.closureLedger tgd tdecl
          loop (declarationHandle tdecl) step
  where
    loop : (h : DeclHandle world) -> SeqSealStep world h ->
           Core (Either RepReject (Maybe (CertifiedSequence world h)))
    loop h (SeqNotApplicable ledger') = do
      update LSt { closureLedger := ledger', seqCache $= SortedMap.insert h NoSeqRep }
      pure (Right Nothing)
    loop h (SeqSealed ledger' cert) = do
      update LSt { closureLedger := ledger', seqCache $= SortedMap.insert h (HasSeqRep (h ** cert)) }
      pure (Right (Just cert))
    loop _ (SeqRejected ledger' err) = do
      update LSt { closureLedger := ledger' }
      pure (Left err)
    loop h (SeqNeedsCheck fc nm pend) = do
      ignore (checkTotal fc nm)
      st <- get LSt
      let resumeFn : {0 fam : DeclHandle world} -> PendingSeqSeal world fam -> Core (SeqSealStep world fam)
          resumeFn = replace {p = \w => {0 fam : DeclHandle w} -> PendingSeqSeal w fam -> Core (SeqSealStep w fam)}
                             st.worldEq (resumeSealSequenceRep st.checkedWorld)
      next <- resumeFn pend
      loop h next

||| Discover and cache a `CertifiedSequence` by name via `resolveDeclW`.
export
discoverSequenceCert : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                       {auto ls : Ref LSt (LowerState world)} ->
                       Name -> Core (Either RepReject (Maybe (h : DeclHandle world ** CertifiedSequence world h)))
discoverSequenceCert raw = do
  f <- toFullNames raw
  Just (tgd ** tdecl) <- resolveDeclW f | Nothing => pure (Right Nothing)
  map (map (MkDPair (declarationHandle tdecl))) <$> discoverSequenceCertByDecl tgd tdecl

-- The outer sum and every nested element use the same saturation decision.
export
carrierArg : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
             {auto ls : Ref LSt (LowerState world)} ->
             Name -> List ClosedTerm -> Core (Either RepReject (Maybe (Name, ClosedTerm)))
carrierArg fullN args =
  if isExactListName fullN then pure (Right (case args of [a] => Just (seqListN, a); _ => Nothing))
  else case !(discoverSequenceCert fullN) of
    Left err => pure (Left err)
    Right Nothing => pure (Right Nothing)
    Right (Just _) => pure $ case args of
      [a, _] => Right (Just (seqListN, a))
      _ => Left (RejPartialFamily fullN (length args))

||| Canonicalize any certified sequence family `F a n` (or nested `List (F a n)`)
||| inside a carrier element type term so `Packet (Packet Bool n) m`,
||| `List (Packet Bool n)`, and `List (List Bool)` share one physical `List` sum.
export
canonicalizeSeqType : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                      {auto ls : Ref LSt (LowerState world)} ->
                      (ClosedTerm -> Core ClosedTerm) -> ClosedTerm -> Core (Either RepReject ClosedTerm)
canonicalizeSeqType normHead raw = do
  ty <- normHead raw
  case unwindApp ty of
    (Ref fc (TyCon _) tn, args) => do
      fullN <- toFullNames tn
      case !(carrierArg fullN args) of
        Left rej => pure (Left rej)
        Right (Just (target, a)) => map (App fc (Ref fc (TyCon 1) target)) <$> canonicalizeSeqType normHead a
        Right Nothing => pure (Right ty)
    _ => pure (Right raw)

export
lookupSequenceCtor : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                     {auto ls : Ref LSt (LowerState world)} ->
                     (src : Name) -> Core (Either RepReject (Maybe (CtorProjection src)))
lookupSequenceCtor src = do
  Just (DeclaredCtor fullD _ _ _ _ (Just f)) <- constructorDecl src | _ => pure (Right Nothing)
  Nothing <- pure (classifyDataCon fullD) | _ => pure (Right Nothing)
  Right (Just (_ ** rep)) <- discoverSequenceCert f
    | Left err => pure (Left err)
    | Right Nothing => pure (Right Nothing)
  let spec = certifiedLayout rep
      (h, t) = slots spec.sourceCons.order
  pure $ if fullD == spec.sourceNil then Right (Just (Project rep spec.carrier.carrierNil 0 [True]))
         else if fullD == spec.sourceCons.ctorName then
           Right (Just (Project rep spec.carrier.carrierCons.ctorName 1 (map (\i => i /= h && i /= t) [0..t])))
         else Left (RejBadCtorTelescope fullD)

-- A non-structural traversal is real work, even with identical storage.
-- Declining elision when the callee itself is untrusted keeps it as an ordinary function.
export
tryCarrierIdentityCall : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                         {auto ls : Ref LSt (LowerState world)} ->
                         Maybe (Name, BoundaryDirection) -> (gd : GlobalDef) ->
                         Declaration world gd -> (args : List (Term vs)) ->
                         Core (Either RepReject (Maybe (Crossing world gd args)))
tryCarrierIdentityCall Nothing _ _ _ = pure (Right Nothing)
tryCarrierIdentityCall (Just (famName, dir)) gd decl args = do
  Right (Just (_ ** cert)) <- discoverSequenceCert famName
    | Left rejection => pure (Left rejection)
    | Right Nothing => pure (Right Nothing)
  Just law <- checkCrossing gd decl args famName cert dir | Nothing => pure (Right Nothing)
  False <- pure (NatSet.elem (operandIndex dir) gd.eraseArgs) | True => pure (Left (RejOwnershipMismatch (declarationName decl)))
  True <- isProofTermTrusted (Ref EmptyFC Func (declarationName decl))
    | False => pure (Right Nothing)
  pure (Right (Just law))

||| True iff `rawN` has the signature shape of a carrier crossing over a
||| certified sequence family in `world`. Rewriting/unfolding must never bypass
||| `tryCarrierIdentityCall` and its `CarrierOutcome`.
export
isCertifiedCrossingHead : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                          {auto ls : Ref LSt (LowerState world)} ->
                          Name -> Core Bool
isCertifiedCrossingHead rawN = do
  fullN <- toFullNames rawN
  Just call <- fileCall fullN | Nothing => pure False
  PMDef _ args _ <- pure call.callee.definition | _ => pure False
  let ar = length args
  if ar /= 2 && ar /= 3 then pure False else do
    ty <- unfoldPiSpine Env.empty call.callee.type >>= toFullNames
    case carrierShapeOf ar ty of
      Nothing => pure False
      Just (famName, _, _) => do
        Right (Just _) <- discoverSequenceCert famName | _ => pure False
        pure True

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
physical (Whole t) = t
physical (Carried t) = t

-- Equal machine layouts need not grant the same ownership. A fresh sum
-- wrapper has its own storage, a collapsed family inherits only the claims
-- that every source branch makes about the same value.
data Agreement : List Representation -> Type where
  Separate : Agreement branches
  Common : (rep : Representation) ->
           (0 whole : (t : Ty) -> rep = Whole t -> All (Equal (Whole t)) branches) ->
           Agreement branches

total
mergeRep : (x,y : Representation) -> (0 same : physical x = physical y) ->
           (0 rest : (t : Ty) -> y = Whole t -> All (Equal (Whole t)) xs) ->
           Agreement (x :: xs)
mergeRep (Whole t) (Whole t) Refl rest = Common (Whole t) (\_, Refl => Refl :: rest t Refl)
mergeRep x _ _ _ = Common (Carried (physical x)) (\_, eq => case eq of Refl impossible)

total
agreement : (x : Representation) -> (xs : List Representation) -> Agreement (x :: xs)
agreement x [] = Common x (\_, eq => [sym eq])
agreement x (y :: xs) = case agreement y xs of
  Separate => Separate
  Common rep same => case decEqTy (physical x) (physical rep) of
    No _ => Separate
    Yes eq => mergeRep x rep eq same

-- One call cannot promise sole ownership of an environment introduced
-- later by defunctionalization. Captured values keep their own obligations.
total
sourceCell : Ty -> Bool
sourceCell (TClosure _) = False
sourceCell t = isManagedTy t

total
parameter : RigCount -> Representation -> (Ty, OwnershipMode)
parameter q (Whole t) = (t, if sourceCell t && isLinear q then Unique else Owned)
parameter _ (Carried t) = (t, Owned)

total
0 uniqueSource : (q : RigCount) -> (rep : Representation) ->
                 snd (parameter q rep) = Unique ->
                 (rep = Whole (physical rep), sourceCell (physical rep) && isLinear q = True)
uniqueSource _ (Carried _) Refl impossible
uniqueSource q (Whole t) eq with (sourceCell t && isLinear q) proof check
  _ | True = (Refl, Refl)
  _ | False = case eq of Refl impossible

total
0 callMode : (q : RigCount) -> (k : Nat) -> parameter q (Whole (TClosure k)) = (TClosure k, Owned)
callMode _ _ = Refl

lookupPmDef : {auto c : Ref Ctxt Defs} -> Name -> Core (Maybe (GlobalDef, (pmArgs : Scope ** Body pmArgs)))
lookupPmDef fullN = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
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
tokenFits (UnderState p) (Local _ _ i _) = pure (i == S p)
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
    go tyP acc es (Local _ _ dbIdx _ :: rest) = do
      bp <- binderPos dArity dbIdx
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
                 Name -> Nat -> Core (Maybe (Name, Nat, List (Nat, Nat), WrapperField, Maybe WrapperField))
singleCtorTCon fullN extraFields = do
  defs <- get Ctxt
  Just (TCon arity paramPos _ fl _ (Just [dcon]) _) <- lookupDefExact fullN defs.gamma | _ => pure Nothing
  False <- pure (fl.external || NatSet.size paramPos /= arity) | True => pure Nothing
  Just (DeclaredCtor fullD _ dArity _ cTy _) <- constructorDecl dcon | _ => pure Nothing
  True <- pure (dArity == arity + extraFields) | False => pure Nothing
  let walk : {vs : Scope} -> Env Term vs -> Nat -> SortedMap Nat () -> Maybe WrapperField -> Maybe WrapperField ->
             Term vs -> Maybe (Name, Nat, List (Nat, Nat), WrapperField, Maybe WrapperField)
      walk env p es val tok (Bind _ _ b@(Pi _ rig _ dom) sc) =
        if isErased rig then walk (b :: env) (S p) (SortedMap.insert p () es) val tok sc
        else if isLinear rig
          then if isJust tok then Nothing else walk (b :: env) (S p) es val (Just (FieldAt p env dom)) sc
          else if isJust val then Nothing else walk (b :: env) (S p) es (Just (FieldAt p env dom)) tok sc
      walk _ p es (Just val) tok ret = do
        (Ref _ (TyCon _) n, args) <- pure (unwindApp ret) | _ => Nothing
        guard (p == dArity && n == fullN && length args == arity)
        ps <- matchParamRetArgs dArity es args
        Just (fullD, arity, ps, val, tok)
      walk _ _ _ _ _ _ = Nothing
  pure (walk Env.empty 0 SortedMap.empty Nothing Nothing cTy)

lookupDConSpec : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                 (Name -> Core (Maybe a)) -> (a -> Name) -> (a -> Nat) -> Name -> Core (Maybe a)
lookupDConSpec lookupTy getDCon getAr rawD = do
  fullD <- toFullNames rawD
  False <- pure (isJust (classifyDataCon fullD)) | True => pure Nothing
  Just (DeclaredCtor _ _ ar _ _ (Just tn)) <- constructorDecl fullD | _ => pure Nothing
  Just spec <- lookupTy tn | Nothing => pure Nothing
  pure (toMaybe (getDCon spec == fullD && ar == getAr spec) spec)

classifyUnitDom : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Nat -> Env Term vs -> Term vs -> Core (Maybe (Maybe Nat))
classifyUnitDom pos _   (Local _ _ dbIdx _) = pure (map Just (binderPos pos dbIdx))
classifyUnitDom _   env dom                 = (\u => if u then Just Nothing else Nothing) <$> isUnitTokenTerm env dom

unitCondition : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Nat -> List (Nat, Nat) ->
                Env Term vs -> Term vs -> Core (Maybe UnitTokenCond)
unitCondition d params env dom = case !(classifyUnitDom d env dom) of
  Just Nothing => pure (Just TokAlwaysUnit)
  Just (Just bp) => pure (map (\tyP => TokParamUnit tyP bp) (lookup bp params))
  Nothing => pure Nothing

||| Classify a non-indexed single-constructor receipt pairing an unrestricted
||| payload with a linear state token (such as `Linear.ST.STRes`).
public export
lookupReceiptTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                  Name -> Core (Maybe ReceiptSpec)
lookupReceiptTy rawN = do
  fullN <- toFullNames rawN
  False <- pure (isJust (classifyTyConName fullN)) | True => pure Nothing
  cachedNameMap (.receiptTyMap) (\f, s => { receiptTyMap $= f } s) fullN $ do
    Just (dn, ar, ps, FieldAt v _ val, Just (FieldAt t env tok)) <- singleCtorTCon fullN 2 | _ => pure Nothing
    False <- pure (t < v && NatSet.elem (minus (minus v 1) t) (freeIndicesSet 0 val)) | True => pure Nothing
    map (MkReceiptSpec fullN dn ar (ar + 2) v t ps) <$> unitCondition t ps env tok

public export
lookupReceiptCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   Name -> Core (Maybe ReceiptSpec)
lookupReceiptCon = lookupDConSpec lookupReceiptTy (.dconName) (.dconArity)

public export
instantiateUnitReceipt : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                         Name -> List ClosedTerm -> Core (Maybe ClosedTerm)
instantiateUnitReceipt fullN args = case classifyTyConName fullN of
  Just STIORes => pure (case args of [a] => Just a; _ => Nothing)
  Just _       => pure Nothing
  Nothing      => do
    Just spec <- lookupReceiptTy fullN | Nothing => pure Nothing
    if length args == spec.numParams && !(condHoldsForTyArgs spec.tokenCond args)
      then instantiateDConField spec.dconName spec.paramBinds spec.valIdx args else pure Nothing

public export
extractUnitReceiptVal : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                        ClosedTerm -> Core (Maybe ClosedTerm)
extractUnitReceiptVal rawTy = do
  ty <- normaliseHead rawTy
  case unwindApp ty of
    (Ref _ (TyCon _) tn, args) => toFullNames tn >>= \fullN => instantiateUnitReceipt fullN args
    _ => pure Nothing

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
          (Local _ _ idx _, TokParamUnit p _) => do
            Just bp <- pure (binderPos depth idx) | Nothing => pure Nothing
            Just tyP <- pure (lookup bp paramBinds) | Nothing => pure Nothing
            Just (Local _ _ i _) <- pure (getAt p args) | _ => pure Nothing
            pure (toMaybe (binderPos (S depth) i == Just bp) (TokParamUnit tyP bp))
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
          Just innerSpec <- lookupIONewtypeTyVisited visited fullT | Nothing => pure Nothing
          True <- pure (length args == innerSpec.numParams) | False => pure Nothing
          case innerSpec.tokenCond of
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
          Just spec <- lookupReceiptTy n | Nothing => pure Nothing
          pure (toMaybe (ar == spec.numParams) spec.tokenCond)

  lookupIONewtypeTyVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                             List Name -> Name -> Core (Maybe IONewtypeSpec)
  lookupIONewtypeTyVisited visited rawN = do
    fullN <- toFullNames rawN
    False <- pure (isJust (classifyTyConName fullN) || elem fullN visited) | True => pure Nothing
    cachedNameMap (.ioNewtypeTyMap) (\f, s => { ioNewtypeTyMap $= f } s) fullN $ do
      Just (dn, ar, ps, FieldAt p env dom, Nothing) <- singleCtorTCon fullN 1 | _ => pure Nothing
      map (MkIONewtypeSpec fullN dn ar p ps) <$> analyzeActionDom (fullN :: visited) p ps env dom

||| Classify a non-indexed single-constructor wrapper over a unit-state action
||| (such as `Core.Core.Core`, `Control.Monad.ST.ST`, or `Linear.ST.ST`).
public export
lookupIONewtypeTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                    Name -> Core (Maybe IONewtypeSpec)
lookupIONewtypeTy = lookupIONewtypeTyVisited []

unitActionField : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                  Name -> List ClosedTerm -> Core (Maybe ClosedTerm)
unitActionField n args = do
  Just spec <- lookupIONewtypeTy n | Nothing => pure Nothing
  True <- pure (length args == spec.numParams) | False => pure Nothing
  True <- condHoldsForTyArgs spec.tokenCond args | False => pure Nothing
  instantiateDConField spec.dconName spec.paramBinds spec.fieldIdx args

public export
lookupIONewtypeCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                     Name -> Core (Maybe IONewtypeSpec)
lookupIONewtypeCon = lookupDConSpec lookupIONewtypeTy (.dconName) (S . (.numParams))

||| Unwrap a `MkIO` or certified `IONewtypeSpec` constructor application, returning
||| its inner action term and optional parameter-index condition.
public export
unwrapIOCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
              {0 vs : Scope} -> Name -> List (Term vs) -> Core (Maybe (Term vs, UnitTokenCond))
unwrapIOCon dn dArgs = do
  fullD <- toFullNames dn
  case (classifyDataCon fullD, dArgs) of
    (Just DCMkIO, [_, fnTm]) => pure (Just (fnTm, TokAlwaysUnit))
    _ => do
      Just spec <- lookupIONewtypeCon fullD | Nothing => pure Nothing
      pure (if length dArgs == S spec.numParams then map (, spec.tokenCond) (getAt spec.fieldIdx dArgs) else Nothing)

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
    classifyArg (Local _ _ i _) = Left i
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
    extractDomUnitParam : {vs : Scope} -> Nat -> Env Term vs -> IONewtypeSpec -> Term vs -> Core (Maybe (Maybe Nat))
    extractDomUnitParam pos env spec rawDom = case spec.tokenCond of
      TokAlwaysUnit => pure (Just Nothing)
      TokParamUnit tyP _ => do
        (Ref _ (TyCon _) tn, dArgs) <- unwindApp <$> normHeadIn env rawDom | _ => pure Nothing
        True <- (== spec.tyConName) <$> toFullNames tn | False => pure Nothing
        maybe (pure Nothing) (classifyUnitDom pos env) (getAt tyP dArgs)

    checkUnwrapType : {vs : Scope} -> Nat -> Nat -> Nat -> Maybe Nat -> Maybe IONewtypeSpec ->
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
          Just spec <- lookupIONewtypeCon cn | Nothing => pure Nothing
          let nArgs = length cargs
          True <- pure (nArgs == S spec.numParams && idx < ar) | False => pure Nothing
          case !(leafTerm leaf rhs) of
            Local _ _ rIdx _ => pure (if rIdx == spec.fieldIdx then Just (Left (idx, Nothing, spec)) else Nothing)
            App _ (Local _ _ fIdx _) (Local _ _ stVarIdx _) =>
              let stParam = minus stVarIdx nArgs in
              pure (if fIdx == spec.fieldIdx && stVarIdx >= nArgs && stParam < ar && stParam /= idx
                      then Just (Left (idx, Just stParam, spec)) else Nothing)
            _ => pure Nothing
        STerm _ rhs => map Right . extractAliasArgs 0 <$> leafTerm leaf rhs
        _ => pure Nothing
      case mHit of
        Nothing => pure Nothing
        Just (Left (idx, mStParam, spec)) => do
          gTy <- unfoldPiSpine Env.empty gdef.type >>= toFullNames
          Just mUnitP <- checkUnwrapType 0 ar idx mStParam (Just spec) Env.empty gTy Nothing Nothing | Nothing => pure Nothing
          pure (Just (maybe (IOUnwrap ar idx mUnitP) (\stParam => IOExec ar idx stParam mUnitP) mStParam))
        Just (Right (target, extra, argIdxs)) => do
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
          gTy <- unfoldPiSpine Env.empty gdef.type >>= toFullNames
          Just required <- checkUnwrapType 0 size pos st Nothing Env.empty gTy Nothing Nothing | Nothing => pure Nothing
          pure $ case st of
            Nothing => Just (IOUnwrap size pos mapped)
            Just s => toMaybe (required == mapped) (IOExec size pos s mapped)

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
      True <- pure (nsAsModuleIdent ns == source && not (isUserFC st.userMods decl.location) && !(toFullNames decl.fullname) == n) | False => pure False
      allPiArgs (\pos, rig, () => pure (if pos < 2 then isErased rig else isLinear rig)) decl.type (replicate 4 ())

    unwrapWrapperCon : {0 vs : Scope} -> Nat -> Term vs -> Core (Maybe (Term vs, Maybe Nat))
    unwrapWrapperCon actIdx tm = do
      (Ref _ (DataCon _ _) dn, dArgs) <- pure (unwindApp tm) | _ => pure Nothing
      Just (fnTm, cond) <- unwrapIOCon dn dArgs | Nothing => pure Nothing
      case cond of
        TokAlwaysUnit => pure (Just (fnTm, Nothing))
        TokParamUnit _ dconP => case getAt dconP dArgs of
          Just (Local _ _ pIdx _) => pure (if pIdx < actIdx then Just (fnTm, Just pIdx) else Nothing)
          Just sArg => (\u => if u then Just (fnTm, Nothing) else Nothing) <$> isUnitTokenTerm Env.empty (closedPatArg sArg)
          Nothing => pure Nothing

    inspectReceiptHelper : Name -> Nat -> Core (Maybe (Nat, Nat))
    inspectReceiptHelper helperFn hAr = do
      Just (hdef, (hPmArgs ** hBody)) <- toFullNames helperFn >>= lookupPmDef | Nothing => pure Nothing
      True <- pure (length hPmArgs == hAr) | False => pure Nothing
      Just (scrutIdx, hKIdx) <- walkTree hBody (\leaf, tree => case tree of
        Case scrutIdx _ _ [ConCase rCn _ cargs (STerm _ hRhs)] => do
          fullR <- toFullNames rCn
          Just (dAr, valIdx, tokIdx) <- (the (Core (Maybe (Nat, Nat, Nat))) $ case classifyDataCon fullR of
            Just DCMkIORes => pure (Just (3, 1, 2))
            _ => map (\s => (s.dconArity, s.valIdx, s.tokIdx)) <$> lookupReceiptCon fullR) | Nothing => pure Nothing
          let nArgs = length cargs
          True <- pure (nArgs == dAr && scrutIdx < hAr) | False => pure Nothing
          (Ref _ Func exec2, e2Args) <- unwindApp <$> leafTerm leaf hRhs | _ => pure Nothing
          Just (e2Ar, e2Act, e2St, _) <- lookupExecArity exec2 | Nothing => pure Nothing
          True <- pure (length e2Args == e2Ar) | False => pure Nothing
          (Just (App _ (Local _ _ kInH _) (Local _ _ vIdx _)), Just (Local _ _ tIdx _)) <- pure (getAt e2Act e2Args, getAt e2St e2Args) | _ => pure Nothing
          let hKIdx = minus kInH nArgs
          pure (if vIdx == valIdx && tIdx == tokIdx && kInH >= nArgs && hKIdx < hAr && hKIdx /= scrutIdx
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
      (Just scrutTm, Just (Local _ _ kVar _)) <- pure (getAt scrutIdx hArgs, getAt hKIdx hArgs) | _ => pure Nothing
      True <- pure (kVar == S kIdx) | False => pure Nothing
      (Ref _ Func exec1, e1Args) <- pure (unwindApp scrutTm) | _ => pure Nothing
      Just (e1Ar, e1Act, e1St, mE1U) <- lookupExecArity exec1 | Nothing => pure Nothing
      True <- pure (length e1Args == e1Ar) | False => pure Nothing
      (Just (Local _ _ actVar _), Just (Local _ _ stVar _)) <- pure (getAt e1Act e1Args, getAt e1St e1Args) | _ => pure Nothing
      True <- pure (actVar == S actIdx && stVar == 0) | False => pure Nothing
      case (mWrapU, mE1U) of
        (Nothing, Nothing) => pure (Just Nothing)
        (Just wP, Just eP) => case getAt eP e1Args of
          Just (Local _ _ eVar _) => pure (if eVar == S wP then Just (Just wP) else Nothing)
          _ => pure Nothing
        _ => pure Nothing

    compute : Name -> Core (Maybe IOBindSpec)
    compute fullF = do
      defs <- get Ctxt
      Just gdef <- lookupCtxtExact fullF defs.gamma | Nothing => pure Nothing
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
data TransportSlot : (0 w : CheckedWorld) -> (0 endpoint : ClosedTerm) -> (0 ct : CtorInfo) -> Type where
  TransportBlocked : (0 clash : ExcludedAt w endpoint ct) -> TransportSlot w endpoint ct
  AvailableFields : List (ClosedTerm, Ty) -> TransportSlot w endpoint ct

||| A shared layout can contain tags excluded by the endpoint. A failed
||| reconstruction alone never authorizes a crash.
export
transportFields : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                  FC -> (end : ClosedTerm) -> (ct : CtorInfo) -> Core (Either FrontErr (TransportSlot world end ct))
transportFields fc sumTyTm ct = do
  Right carrier <- canonicalizeSeqType normaliseHead sumTyTm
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
        Just (_ ** decl ** named) <- resolveNamedDecl st.checkedWorld ct.ctorName | Nothing => failE bad
        Just clash <- pure (checkTrue (excludesTag (declarationSpine st.checkedWorld decl) sumTyTm)) | Nothing => failE bad
        ok (withWorldEq st {p = \w => TransportSlot w sumTyTm ct} (TransportBlocked (ExcludedBy decl named clash)))
  (es, terms) <- ctorFields fc bMap cTy (the (List Bool, List ClosedTerm) ([], [])) $ \_, erased, dom, rest =>
    (\(bs, ts) => (erased :: bs, if erased then ts else force dom :: ts)) <$> force rest
  if es == ct.erasedPos && length terms == length ct.fieldTys
    then ok (AvailableFields (zip terms ct.fieldTys)) else failE (mismatch "erasure or field count differs")

-- A fresh sum ties the knot for any transparent heads above it. Keep
-- tracking the sum arguments across that boundary to detect growth.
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
  Nothing <- instantiateUnitReceipt full args | Just field => map carry <$> descend field
  Nothing <- unitActionField full args | Just field => descend field
  finish ty app

export
transportPayload : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   FC -> ClosedTerm -> Core (Either FrontErr ClosedTerm)
transportPayload fc raw = normaliseHead raw >>= payloadAt fc id (\t, _ => ok t)

-- Run every check, but keep the proofs (including index transports) at
-- quantity zero all the way to the sealed constructor layout.
certified : {0 p : Type} -> (0 evidence : p) -> Core (Either FrontErr (Proven p))
certified evidence = ok (Because evidence)

checkLeaves : {0 p : ClosedTerm -> Type} ->
              ((t : ClosedTerm) -> Core (Either FrontErr (Proven (p t)))) ->
              (ts : List ClosedTerm) -> Core (Either FrontErr (Proven (All p ts)))
checkLeaves _ [] = certified []
checkLeaves check (t :: ts) =
  bindL (check t) $ \(Because hd) =>
  bindL (checkLeaves check ts) $ \(Because tl) => certified (hd :: tl)

mutual
  lowerTypeFnUnion : FC -> Name -> List ClosedTerm -> ClosedTerm -> LowerM Representation
  lowerTypeFnUnion fc fn args origTy = do
    fullN <- toFullNames fn
    snapshot <- get LSt
    Just leavesFull <- layoutLeaves snapshot.checkedWorld fc fullN args | Nothing => failUnk
    bindL (withinLayout OpenHead fc fullN (map termKey args) (lowerAll leavesFull)) $ \case
      [] => failUnk
      x :: xs => case agreement x xs of
        Common rep _ => ok rep
        Separate => do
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
          else failE (refuse RefDependentField fc ("constructor " ++ show ctorName ++ " stores a non-erased Type field")
                      "mark type fields as quantity 0 or hoist them to data type parameters")
        ndom => case !(representationAt fc ndom) of
          Left (ErrDiag (MkDiag (MkRefusal RefPolymorphism what _) _)) =>
            failE (refuse RefDependentField fc ("dependent field in constructor " ++ show ctorName ++ ": " ++ what)
                     "make the field type depend only on uniform data type parameters")
          Left e    => failE e
          Right rep => map (physical rep ::) <$> force rest

  checkBoolEq : (b : Bool) -> Either (b = False) (b = True)
  checkBoolEq False = Left Refl
  checkBoolEq True  = Right Refl

  checkMaybeEq : (m : Maybe a) -> Either (m = Nothing) (Subset a (\v => m = Just v))
  checkMaybeEq Nothing  = Left Refl
  checkMaybeEq (Just v) = Right (Element v Refl)

  %inline
  observed : (v : a) -> Subset a (\x => v = x)
  observed v = Element v Refl

  resolveTyConHeadW : {0 world : CheckedWorld} -> (raw : ClosedTerm) ->
                      LowerM {world} (Maybe (tgd : GlobalDef ** tdecl : Declaration world tgd ** args : List ClosedTerm ** HeadDecl world raw args tdecl))
  resolveTyConHeadW raw = do
    st <- get LSt
    let f : (tm : ClosedTerm) -> Core (Maybe (tgd : GlobalDef ** tdecl : Declaration world tgd ** args : List ClosedTerm ** HeadDecl world tm args tdecl))
        f = replace {p = \w => (tm : ClosedTerm) -> Core (Maybe (tgd : GlobalDef ** tdecl : Declaration w tgd ** args : List ClosedTerm ** HeadDecl w tm args tdecl))}
                    st.worldEq (resolveTyConHead st.checkedWorld)
    Right <$> f raw

  stepAppliedAliasW : {0 world : CheckedWorld} -> (raw : ClosedTerm) ->
                      LowerM {world} (AliasStepResult world raw)
  stepAppliedAliasW raw = do
    st <- get LSt
    let f : (tm : ClosedTerm) -> Core (AliasStepResult world tm)
        f = replace {p = \w => (tm : ClosedTerm) -> Core (AliasStepResult w tm)}
                    st.worldEq (stepAppliedAlias st.checkedWorld)
    Right <$> f raw

  -- An open case function is not itself a rigid head. Exclusion needs a
  -- checked, nonempty split at the same index and a clash on every leaf.
  branchConflict : {0 world : CheckedWorld} -> (ty : ClosedTerm) -> (keyArgs : List ClosedTerm) ->
                   LowerM {world} (Maybe (CtorConflict world ty keyArgs))
  branchConflict {world} ty keyArgs = go (ctorAliasPairs ty keyArgs) (\prf => prf)
    where
      go : (pairs : List (ClosedTerm, ClosedTerm)) ->
           (0 embed : {0 p : (ClosedTerm, ClosedTerm)} -> Elem p pairs -> Elem p (ctorAliasPairs ty keyArgs)) ->
           Core (Either FrontErr (Maybe (CtorConflict world ty keyArgs)))
      go [] _ = ok Nothing
      go ((lhs, rhs) :: rest) embed =
        let more = \_ => go rest (\prf => embed (There prf))
        in case lhs of
          Erased {} => more ()
          _ => bindL (stepAppliedAliasW lhs) $ \case
            AliasBranch _ _ (x :: xs) split => case checkBoolEq (all (\leaf => rigidConflict leaf rhs) (x :: xs)) of
              Right clash => ok (Just (ConflictBranches (embed Here) split clash))
              Left _ => more ()
            _ => more ()

  -- The layout key opens aliases under nested type constructors. Replay a
  -- single reduction at the conflicting argument and lift its proof back
  -- through exactly those applications, retaining every sibling argument.
  stepConflict : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
                 (raw : ClosedTerm) -> (decl : Declaration world gd) -> (args : List ClosedTerm) ->
                 HeadDecl world raw args decl -> List ClosedTerm ->
                 LowerM {world} (Maybe (next : ClosedTerm ** AliasStep world raw next))
  stepConflict raw decl args hd keys = case clash 0 args keys of
    Nothing => ok Nothing
    Just (idx, target) => case checkMaybeEq (getAt idx args) of
      Left _ => ok Nothing
      Right (Element arg atIdx) =>
        let liftStep : (next : ClosedTerm ** AliasStep world arg next) ->
                       (next : ClosedTerm ** AliasStep world raw next)
            liftStep (next ** step) = stepAliasArg raw decl args hd idx next atIdx step
        in bindL (stepAppliedAliasW arg) $ \case
          AliasReduced _ _ next step => ok (Just (liftStep (next ** step)))
          AliasNotFunc => case tyConHead target of
            Just (tn, subKeys) => bindL (resolveTyConHeadW arg) $ \case
              Just (_ ** sub ** subArgs ** subHd) =>
                if declarationName sub == tn
                  then bindL (stepConflict arg sub subArgs subHd subKeys) (ok . map liftStep)
                  else ok Nothing
              Nothing => ok (map liftStep (stepNominalEta arg target))
            Nothing => ok Nothing
          _ => ok Nothing
    where
      clash : Nat -> List ClosedTerm -> List ClosedTerm -> Maybe (Nat, ClosedTerm)
      clash i (a :: as) (k :: ks) = if nominalConflict a k then Just (i, k) else clash (S i) as ks
      clash _ _ _ = Nothing

  resolveNamedDeclW : {0 world : CheckedWorld} -> (nm : Name) ->
                      LowerM {world} (Maybe (gd : GlobalDef ** decl : Declaration world gd ** NamedDecl world nm decl))
  resolveNamedDeclW nm = do
    st <- get LSt
    let f : (n : Name) -> Core (Maybe (gd : GlobalDef ** decl : Declaration world gd ** NamedDecl world n decl))
        f = replace {p = \w => (n : Name) -> Core (Maybe (gd : GlobalDef ** decl : Declaration w gd ** NamedDecl w n decl))}
                    st.worldEq (resolveNamedDecl st.checkedWorld)
    Right <$> f nm

  -- Proof-carrying nested sequence canonicalization mirroring `canonicalizeSeqType`
  -- using exact `DeclHandle world` identity (never `Eq Name` / `DecEq Name`).
  certifySeqCanon : {0 world : CheckedWorld} -> FC -> (raw : ClosedTerm) ->
                    LowerM {world} (Subset ClosedTerm (\canon => SeqCanon world raw canon))
  certifySeqCanon fc raw = bindL (resolveTyConHeadW raw) $ \case
    Nothing => ok (Element raw SeqCanonId)
    Just (tgd ** tdecl ** args ** hd) => case args of
      [a] => case checkBoolEq (isListDecl tdecl) of
        Right isList =>
          bindL (certifySeqCanon fc a) $ \(Element inner innerPrf) =>
            ok (Element _ (SeqCanonList {fc} hd isList innerPrf))
        Left _ => ok (Element raw SeqCanonId)
      [a, n] => do
        Right (Just cert) <- discoverSequenceCertByDecl tgd tdecl
          | Left rej => failE (refuseSequenceRep fc rej)
          | Right Nothing => ok (Element raw SeqCanonId)
        case checkBoolEq (isExactListName seqListN) of
          Left _ => failE (refuse RefType fc "missing canonical List name" "report internal sum layout mismatch")
          Right listOk =>
            bindL (certifySeqCanon fc a) $ \(Element inner innerPrf) =>
              ok (Element _ (SeqCanonSeq {fc} {listTy = seqListN} hd cert listOk innerPrf))
      _ => ok (Element raw SeqCanonId)

  -- One-shot certification of a lowered field domain against `SumRegistry world`.
  certifyField : {0 world : CheckedWorld} -> (bMap : IntMap ClosedTerm) ->
                 List Name -> List (Either (List KeyNode) (DeclHandle world), List (List KeyNode)) ->
                 (reg : SumRegistry world) -> ClosTable -> FC -> (pos : Nat) ->
                 (fDom : ClosedTerm) -> (fTy : Ty) -> LowerM {world} (Proven (FieldEvidence world reg bMap pos fDom fTy))
  certifyField bMap seen seenAliases reg tbl fc pos fDom fTy =
    let failEv : {0 t : Ty} -> String -> Core (Either FrontErr (Proven (FieldEvidence world reg bMap pos fDom t)))
        failEv why = failE (refuse RefType fc ("cannot certify constructor field layout (" ++ why ++ "): " ++ show fDom ++ " -> " ++ show fTy)
                              "report internal sum layout mismatch")
        asSum : (sid : Nat) -> (0 fTyEq : fTy = TSum sid) -> (canon : ClosedTerm) ->
                (0 projected : SeqCanon world fDom canon) -> Maybe (Proven (FieldEvidence world reg bMap pos fDom fTy))
        asSum sid fTyEq canon projected = do
          Right (Element (tn, args) headEq) <- pure (checkMaybeEq (tyConHead canon)) | Left _ => Nothing
          Right regOk <- pure (checkBoolEq (nominalMatches reg sid tn args)) | Left _ => Nothing
          Just (Because (rewrite fTyEq in FieldSum projected headEq regOk))
        trySeqOrSum : (sid : Nat) -> (0 same : fTy = TSum sid) ->
                      Core (Maybe (Proven (FieldEvidence world reg bMap pos fDom fTy)))
        trySeqOrSum sid same = do
          Nothing <- pure (asSum sid same fDom SeqCanonId) | hit => pure hit
          Right (Element canon projected) <- certifySeqCanon fc fDom | Left _ => pure Nothing
          pure (asSum sid same canon projected)
        tryWrapper : Core (Either FrontErr (Proven (FieldEvidence world reg bMap pos fDom fTy)))
        tryWrapper = bindL (resolveTyConHeadW fDom) $ \case
          Nothing => failEv "unrecognized field domain"
          Just (tgd ** tdecl ** args ** thd) =>
            let tn = declarationName tdecl
            in if elem tn seen then failEv "cyclic wrapper field" else
              case checkMaybeEq (isSingleCtorTCon tgd.definition) of
                Left _ => failEv "not a single-constructor wrapper"
                Right (Element dcon singleEq) => bindL (resolveNamedDeclW dcon) $ \case
                  Nothing => failEv "unknown wrapper DCon"
                  Just (dgd ** ddecl ** dcOk) =>
                    let trySlots : List Nat -> Core (Either FrontErr (Proven (FieldEvidence world reg bMap pos fDom fTy)))
                        trySlots [] = failEv "no matching wrapper field slot"
                        trySlots (sl :: sls) = case checkMaybeEq (nthLiveFieldDomain dgd.type args sl) of
                          Left _ => trySlots sls
                          Right (Element unwrapped slotOk) =>
                            bindL (certifyField bMap (tn :: seen) seenAliases reg tbl fc pos unwrapped fTy) $ \(Because innerEv) =>
                              certified (FieldWrapper tdecl thd singleEq ddecl dcOk slotOk innerEv)
                    in trySlots [0, 1, 2, 3]
        tryUndelayed : Core (Either FrontErr (Proven (FieldEvidence world reg bMap pos fDom fTy)))
        tryUndelayed = case observed fTy of
          Element (TSum sid) sumEq => trySeqOrSum sid sumEq >>= \case
            Just ev => ok ev
            Nothing => do
              Just info <- pure (lookupSumInfoReg sid reg) | Nothing => failEv "unknown sum"
              Nominal keys <- pure info.origin | _ => tryWrapper
              Right (Just (_ ** decl ** args ** hd)) <- resolveTyConHeadW fDom
                | _ => failEv "unrecognized field domain"
              True <- pure (info.tyName == declarationName decl) | False => tryWrapper
              let key = (Right (declarationHandle decl), map termKey args)
              False <- pure (elem key seenAliases) | True => failEv "cyclic nominal argument"
              bindL (stepConflict fDom decl args hd keys) $ \case
                Nothing => failEv "nominal sum argument mismatch"
                Just (next ** step) =>
                  bindL (certifyField bMap seen (key :: seenAliases) reg tbl fc pos next fTy) $ \(Because innerEv) =>
                    certified (FieldFuncAlias step innerEv)
          _ => tryWrapper
        tryFallback : Core (Either FrontErr (Proven (FieldEvidence world reg bMap pos fDom fTy)))
        tryFallback = case observed (stripWrap fDom) of
          Element (TDelayed _ _ inner) delEq => case fTy of
            TMemo innerTy =>
              bindL (certifyField bMap seen seenAliases reg tbl fc pos inner innerTy) $ \(Because innerEv) =>
                certified (FieldDelayed delEq innerEv)
            _ => tryUndelayed
          _ => tryUndelayed
        common : (ls : List ClosedTerm) -> (0 split : AliasUnion world fDom ls) ->
                 Core (Either FrontErr (Proven (FieldEvidence world reg bMap pos fDom fTy)))
        common [] _ = failEv "empty alias expansion"
        common ls@(_ :: _) split =
          bindL (checkLeaves {p = \leaf => FieldEvidence world reg bMap pos leaf fTy}
                   (\leaf => certifyField bMap seen seenAliases reg tbl fc pos leaf fTy) ls) $
            \(Because evs) => certified (FieldFuncCommon split IsNonEmpty evs)
        certifyLeafUnion : (unionTys : List Ty) -> (leaf : ClosedTerm) ->
                           Core (Either FrontErr (Proven (t : Ty ** (Elem t unionTys, FieldEvidence world reg bMap pos leaf t))))
        certifyLeafUnion unionTys leaf = tryAll unionTys (\prf => prf)
          where
            tryAll : (us : List Ty) -> (0 embed : {0 t : Ty} -> Elem t us -> Elem t unionTys) ->
                     Core (Either FrontErr (Proven (t : Ty ** (Elem t unionTys, FieldEvidence world reg bMap pos leaf t))))
            tryAll [] _ = failE (refuse RefType fc ("no union arm matches leaf " ++ show leaf) "report internal sum layout mismatch")
            tryAll (u :: us) embed = certifyField bMap seen seenAliases reg tbl fc pos leaf u >>= \case
              Right (Because ev) => certified (u ** (embed Here, ev))
              Left _ => tryAll us (\prf => embed (There prf))
    in case checkMaybeEq (domainPrimTy fDom) of
      Right (Element pTy okEq) => case decEqTy pTy fTy of
        Yes Refl => certified (FieldPrim okEq)
        No _     => failEv ("primitive mismatch, expected " ++ show pTy)
      Left _ => case checkMaybeEq (isFinDomain fDom) of
        Right (Element mBnd finEq) => case checkBoolEq (maybe (isFinLikeTy fTy) (\b => fTy == finTyForBound b) mBnd) of
          Right okB => certified (FieldFin finEq okB)
          Left _    => failEv "Fin bound mismatch"
        Left _ => case checkMaybeEq (ioHead fDom) of
          Right (Element inner ioEq) => case fTy of
            TClosure cid => case checkMaybeEq (lookupClosHandle cid tbl) of
              Right (Element h closEq) => case decEqClosBinder h.closBinder (RuntimeBinder TUnit Owned) of
                Yes bOk => bindL (certifyField bMap seen seenAliases reg tbl fc pos inner h.retTy) $ \(Because retEv) =>
                             certified (FieldIO ioEq closEq bOk retEv)
                No _ => failEv "IO closure binder mismatch"
              Left _ => failEv "missing IO closure handle"
            _ => tryWrapper
          Left _ => case checkMaybeEq (containerHead fDom) of
            Right (Element (False, inner) contEq) => case fTy of
              TIOArray innerTy => bindL (certifyField bMap seen seenAliases reg tbl fc pos inner innerTy) $ \(Because innerEv) =>
                certified (FieldContainer contEq innerEv)
              _ => failEv "ArrayData expected TIOArray"
            Right (Element (True, inner) contEq) => case fTy of
              TIORef innerTy => bindL (certifyField bMap seen seenAliases reg tbl fc pos inner innerTy) $ \(Because innerEv) =>
                certified (FieldContainer contEq innerEv)
              _ => failEv "Mut expected TIORef"
            Left _ => case checkBoolEq (isPiTerm (stripWrap fDom)) of
              Right piEq => case checkBoolEq (isCallableTy reg fTy) of
                Right callEq => certified (FieldPi piEq callEq)
                Left _       => failEv "Pi field requires closure or poly sum"
              Left _ => case checkBoolEq (isTTypeTerm (stripWrap fDom)) of
                Right tEq => case (checkBoolEq (isNonErasedBound bMap pos), decEqTy fTy TUnit) of
                  (Right bEq, Yes Refl) => certified (FieldType tEq bEq)
                  _ => failEv "Type field must be bound non-erased and lower to TUnit"
                Left _ => bindL (stepAppliedAliasW fDom) $ \case
                  AliasNotFunc => tryFallback
                  AliasInvalid why => failEv ("invalid type alias: " ++ why)
                  AliasReduced h args reduced step =>
                    let key = (h, map termKey args)
                    in if elem key seenAliases
                       then failEv "cyclic type alias"
                       else bindL (certifyField bMap seen (key :: seenAliases) reg tbl fc pos reduced fTy) $ \(Because innerEv) =>
                              certified (FieldFuncAlias step innerEv)
                  AliasNeedArg fdecl args hd idx arg atIdx =>
                    let key = (Right (declarationHandle fdecl), map termKey args)
                    in if elem key seenAliases
                       then failEv "cyclic type alias argument"
                       else bindL (stepAppliedAliasW arg) $ \case
                         AliasReduced _ _ arg' innerStep =>
                           let (reduced ** lifted) = stepAliasArg fDom fdecl args hd idx arg' atIdx innerStep
                           in bindL (certifyField bMap seen (key :: seenAliases) reg tbl fc pos reduced fTy) $ \(Because innerEv) =>
                                certified (FieldFuncAlias lifted innerEv)
                         _ => failEv "stuck type alias argument"
                  AliasBranch h args leaves uStep =>
                    let key = (Right h, map termKey args)
                    in if elem key seenAliases
                       then failEv "cyclic branching type alias"
                       else case observed fTy of
                         Element (TSum sid) sumEq => case lookupSumInfoReg sid reg of
                           Just sinfo =>
                             let unionTys = map (\ci => case ci.fieldTys of [t] => t; _ => TUnit) sinfo.ctors
                             in case checkBoolEq (unionMatches reg sid sinfo.tyName unionTys) of
                               Right regOk =>
                                 bindL (checkLeaves {p = \leaf => (t : Ty ** (Elem t unionTys, FieldEvidence world reg bMap pos leaf t))}
                                          (certifyLeafUnion unionTys) leaves) $ \(Because leafEvs) =>
                                   certified (rewrite sumEq in FieldFuncUnion uStep regOk leafEvs)
                               Left _ => common leaves uStep
                           Nothing => common leaves uStep
                         _ => common leaves uStep

  certifyTelescope : {0 world : CheckedWorld} -> (bMap : IntMap ClosedTerm) ->
                     (reg : SumRegistry world) -> ClosTable -> FC -> (pos : Nat) ->
                     {0 vs : Scope} -> (sub : SubstEnv vs []) ->
                     (tm : Term vs) -> (fts : List Ty) ->
                     LowerM {world} (Proven (TelescopeFields world reg bMap pos sub tm fts))
  -- A trailing proof is a binder even after the last physical field.
  certifyTelescope bMap reg tbl fc pos sub (Bind _ _ (Pi _ rig _ dom) sc) fields =
    case checkBoolEq (isErased rig) of
      Right erEq =>
        bindL (certifyTelescope bMap reg tbl fc (S pos) (fromMaybe (Erased EmptyFC Placeholder) (IntMap.lookup (cast pos) bMap) :: sub) sc fields) $ \(Because tl) =>
          certified (TFieldsSkip erEq tl)
      Left liveEq => case fields of
        [] => failE (refuse RefType fc "constructor telescope has more live fields than lowered layout" "report internal sum layout mismatch")
        fTy :: rest =>
          bindL (certifyField bMap [] [] reg tbl fc pos (instantiateAll sub dom) fTy) $ \(Because fEv) =>
          bindL (certifyTelescope bMap reg tbl fc (S pos) (fromMaybe (Erased EmptyFC Placeholder) (IntMap.lookup (cast pos) bMap) :: sub) sc rest) $ \(Because tl) =>
            certified (TFieldsLive liveEq fEv tl)
  certifyTelescope _ _ _ fc _ _ tm [] = case checkBoolEq (isPiTerm tm) of
    Left noMore => certified (TFieldsDone noMore)
    Right _ => failE (refuse RefType fc "constructor telescope has more live fields than lowered layout" "report internal sum layout mismatch")
  certifyTelescope _ _ _ fc _ _ _ (_ :: _) =
    failE (refuse RefType fc "constructor telescope ended before lowered field list" "report internal sum layout mismatch")

  certifyCtor : {0 world : CheckedWorld} -> (reg : SumRegistry world) -> ClosTable -> FC ->
                (keyArgs : List ClosedTerm) -> (dc : Name) -> Maybe (List Ty) ->
                LowerM {world} (CtorEvidence world reg keyArgs dc)
  certifyCtor reg tbl fc keyArgs dc mSpec = bindL (resolveNamedDeclW dc) $ \case
    Nothing => failE (refuse RefUnsupported fc ("missing data constructor declaration " ++ show dc) "ensure all imported data constructors are available")
    Just (cgd ** cdecl ** dcOk) => do
      let Element (DCon _ car _) dconEq = observed cgd.definition
        | _ => failE (refuse RefType fc ("expected DCon declaration for " ++ show dc) "ensure constructor belongs to checked world")
      st <- get LSt
      let observe = withWorldEq st
            {p = \w => (d : Declaration w cgd) -> Subset ClosedTerm (\t => declarationSpine w d = t)}
            (\d => Element (declarationSpine st.checkedWorld d) Refl)
          Element ty spine = observe cdecl
      case checkMaybeEq (bindCtorIndices ty keyArgs) of
        Left clashEq => case mSpec of
          Nothing => ok (CtorEvImpossible car cdecl dcOk dconEq spine (ConflictIndices clashEq))
          Just _ => failE (refuse RefType fc ("constructor index mismatch for " ++ show dc) "report internal sum layout mismatch")
        Right (Element bMap boundOk) => case mSpec of
          Nothing => case findElem (uncurry rigidConflict) (instCtorEqWitnesses bMap ty) of
            Just ((lhs, rhs) ** (hasEq, clashEq)) =>
              ok (CtorEvImpossible car cdecl dcOk dconEq spine (ConflictEqWitness boundOk hasEq clashEq))
            Nothing => bindL (branchConflict ty keyArgs) $ \case
              Just contra => ok (CtorEvImpossible car cdecl dcOk dconEq spine contra)
              Nothing => failE (refuse RefType fc ("cannot construct total conflict proof for impossible constructor " ++ show dc)
                                  "check GADT index contradiction proof")
          Just fts => do
            let Element mask maskEq = observed (ctorErasedMask ty)
            Yes arityOk <- pure (decEq (length mask) car)
              | No _ => failE (refuse RefType fc ("constructor arity mismatch for " ++ show dc) "report internal sum layout mismatch")
            bindL (certifyTelescope bMap reg tbl fc 0 [] ty fts) $ \(Because telPrf) =>
              ok (CtorEvLive car cdecl dcOk dconEq spine mask (sym maskEq) arityOk boundOk fts telPrf)

  certifyAllCtors : {0 world : CheckedWorld} -> (reg : SumRegistry world) -> ClosTable -> FC ->
                    (keyArgs : List ClosedTerm) -> (dcons : List Name) ->
                    All (\_ => Maybe (List Ty)) dcons ->
                    LowerM {world} (All (CtorEvidence world reg keyArgs) dcons)
  certifyAllCtors _ _ _ _ [] [] = ok []
  certifyAllCtors reg tbl fc keyArgs (dc :: dcs) (mSpec :: rest) =
    bindL (certifyCtor reg tbl fc keyArgs dc mSpec) $ \hd =>
    bindL (certifyAllCtors reg tbl fc keyArgs dcs rest) $ \tl =>
      ok (hd :: tl)

  -- Lower all constructors in declaration order (may register nested sums into `st.sumReg`),
  -- then certify every constructor in O(N) lockstep and seal the ONE `SumLayout`.
  lowerCtorSpecs : FC -> NatSet -> List ClosedTerm -> (dcons : List Name) -> LowerM (All (\_ => Maybe (List Ty)) dcons)
  lowerCtorSpecs _ _ _ [] = ok []
  lowerCtorSpecs fc paramPos tyArgs (cn :: cns) = do
    Just (DeclaredCtor fullC _ _ _ cTy _) <- constructorDecl cn
      | Nothing => failE (refuse RefUnsupported fc ("missing data constructor " ++ show cn) "ensure all imported data constructors are available")
    mFields <- case !(bindersAt (LayoutIndex fc paramPos) cTy tyArgs) of
      Nothing   => ok Nothing
      Just bMap => map Just <$> lowerCtorFields fc fullC bMap cTy
    bindL (pure mFields) $ \mf => bindL (lowerCtorSpecs fc paramPos tyArgs cns) $ \rest =>
      ok (mf :: rest)

  public export
  ensureSum : FC -> Name -> List ClosedTerm -> LowerM Nat
  ensureSum fc fullN rawArgs = do
    st0 <- get LSt
    Just (tdef ** tdecl) <- resolveDeclW fullN
      | Nothing => failE (refuse RefUnsupported fc ("unknown type constructor " ++ show fullN)
                            "import the module defining this data type")
    let declName = declarationName tdecl
    case observed tdef.definition of
      Element (TCon ar _ _ fl _ (Just dcons) _) tconEq =>
        case (checkBoolEq fl.external, checkBoolEq (distinctNames dcons)) of
          (Right _, _) => failE (refuse RefRawPointer fc ("external opaque type " ++ show declName ++ " is not supported")
                                   "replace external host pointers with algebraic data types")
          (_, Left _) => failE (refuse RefType fc ("duplicate constructors in " ++ show declName)
                                  "ensure data constructor names are distinct")
          (Left closedEq, Right uniqEq) => do
            relPos <- extractHoInstClosed declName rawArgs >>= relevantParamPos declName
            rawKeyArgs <- maskPosList (\i => NatSet.elem i relPos) (maskIndicesClosed True) 0 rawArgs
            keyArgs <- traverse (\a => case a of Erased _ _ => pure a; _ => normaliseHead a) rawKeyArgs
            case decEq (length keyArgs) ar of
              No _ => failE (refuse RefPolymorphism fc ("wrong type argument count for " ++ show declName)
                               "supply all declared type arguments")
              Yes arOk =>
                case reserveNominalSum st0.sumReg tdecl tconEq closedEq uniqEq keyArgs arOk of
                  Left existing => ok existing
                  Right (sid ** (reg1, pend)) => withinLayout ReserveSum fc declName (map termKey keyArgs) $ do
                    st1 <- get LSt
                    let userHook = isLNatTyCon declName && isUserFC st1.userMods tdef.location
                    when st1.traceLower $ coreLift (ignore $ fPutStrLn stderr ("[sum#" ++ show sid ++ "] " ++ show declName))
                    update LSt { sumReg := reg1 }
                    bindL (lowerCtorSpecs fc relPos keyArgs dcons) $ \specs => do
                      st2 <- get LSt
                      case checkBoolEq (isPendingAt st2.sumReg sid (declarationName tdecl) keyArgs) of
                        Left _ => failE (refuse RefType fc ("nominal sum reservation expired for " ++ show declName)
                                           "report internal sum reservation conflict")
                        Right stillPending =>
                          bindL (certifyAllCtors st2.sumReg st2.closTable fc keyArgs dcons specs) $ \evs => do
                            let (regFin, (cInfos ** _)) = finalizeNominalSum st2.sumReg pend tdecl stillPending dcons Refl evs
                            if userHook && length (filter (not . isNil . (.fieldTys)) cInfos) > 1
                              then failE (refuse RefHook fc
                                     ("in-place hook type " ++ show declName ++ " has more than one constructor with fields")
                                     "an in-place type may have at most one constructor holding fields")
                              else do
                                update LSt { sumReg := regFin }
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
              Just (listTy, a) <- pure target | Nothing => map (Whole . TSum) <$> ensureSum fc fullN args
              Right elem <- canonicalizeSeqType normaliseHead a | Left rej => failE (refuseSequenceRep fc rej)
              map (Whole . TSum) <$> ensureSum fc listTy [elem]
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
