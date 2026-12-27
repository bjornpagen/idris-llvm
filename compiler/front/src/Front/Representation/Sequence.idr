-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A resolved sequence declaration licenses one physical List layout. Each
||| forward still requires a saturated use of a verified conversion.
module Front.Representation.Sequence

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
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Data.List
import Data.Maybe
import Front.Diag
import Front.Lower.Audit
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.Unify
import Front.Prims.Types
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Idris.Snapshot
import UOp.Types

%default total

data ElimStepKind = OneLayerCase | InductiveStrict | InductiveDelayed

public export
data RepReject
  = RejNotOwnerScoped Name
  | RejUntrustedFamily Name
  | RejBadCtorTag Name Int Int
  | RejRetainedIndex Name
  | RejBadCtorTelescope Name
  | RejOwnershipMismatch Name
  | RejNonErasedMotive Name
  | RejBadElimBody Name
  | RejStrictnessMismatch Name
  | RejNonDescendingRec Name
  | RejAmbiguousRealization Name Name
  | RejMissingCarrier Name
  | RejPartialFamily Name Nat

public export
Show RepReject where
  show (RejNotOwnerScoped n) = "family " ++ show n ++ " lacks a module-owned declaration"
  show (RejUntrustedFamily n) = "declaration " ++ show n ++ " failed transitive totality/positivity audit"
  show (RejBadCtorTag n got exp) = "constructor " ++ show n ++ " has tag " ++ show got ++ ", required " ++ show exp
  show (RejRetainedIndex n) = "constructor " ++ show n ++ " retains runtime Nat index"
  show (RejBadCtorTelescope n) = "constructor " ++ show n ++ " requires runtime head then tail"
  show (RejOwnershipMismatch n) = show n ++ " requires an unrestricted runtime operand for the carrier"
  show (RejNonErasedMotive n) = "eliminator " ++ show n ++ " does not erase its motive"
  show (RejBadElimBody n) = "eliminator " ++ show n ++ " must match the family directly and implement its base and step methods"
  show (RejStrictnessMismatch n) = "eliminator " ++ show n ++ " delays its self-call where its step does not, or the reverse"
  show (RejNonDescendingRec n) = "eliminator " ++ show n ++ " fails strict structural descent"
  show (RejAmbiguousRealization a b) = "ambiguous sequence realizations: " ++ show a ++ " and " ++ show b
  show (RejMissingCarrier n) = "verified List carrier unavailable for " ++ show n
  show (RejPartialFamily n got) = "sequence family " ++ show n ++ " requires exact saturation (2 args), got " ++ show got

export total
refuseSequenceRep : FC -> RepReject -> FrontErr
refuseSequenceRep fc rej =
  refuse RefType fc ("invalid custom sequence representation: " ++ show rej)
    "satisfy the indexed-sequence representation contract or remove the malformed eliminator"

record ElimSig where
  constructor MkElimSig
  elimName : Name
  totalArgs, pPos, zPos, sPos, scrutPos : Nat
  stepMethod : (Nat, ElimStepKind)

-- Only this module seals layouts after checking their declaration closure.
export
data SequenceRep : Type where
  MkSequenceRep : Name -> SequenceLayout -> SequenceRep

listN : Name
listN = NS basicsNS (knownUN KList)

isTypeTerm : Term vs -> Bool
isTypeTerm tm = case stripWrap tm of TType _ _ => True; _ => False

isNatTy : Term vs -> Bool
isNatTy tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, []) => classifyTyConName tn == Just STNat
  _ => False

isZeroTerm : Term vs -> Bool
isZeroTerm tm = case stripWrap tm of
  Ref _ (DataCon 0 0) zn => classifyDataCon zn == Just DCZ
  PrimVal _ (BI 0) => True
  _ => False

isLocalPos : Nat -> Nat -> Term vs -> Bool
isLocalPos depth targetPos tm = targetPos < depth && isLocalIdx (minus depth (S targetPos)) tm

isSuccOf : Nat -> Nat -> Term vs -> Bool
isSuccOf depth targetPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (DataCon 1 1) sn, [arg]) => classifyDataCon sn == Just DCS && isLocalPos depth targetPos arg
  _ => False

isEtaLocalIdx : Nat -> Term vs -> Bool
isEtaLocalIdx want = peel 0
  where
    checkArgs : {0 ws : Scope} -> Nat -> List (Term ws) -> Bool
    checkArgs Z     []        = True
    checkArgs (S k) (a :: as) = isLocalIdx k a && checkArgs k as
    checkArgs _     _         = False

    peel : {0 ws : Scope} -> Nat -> Term ws -> Bool
    peel d (As _ _ _ p)           = peel d p
    peel d (Bind _ _ (Lam {}) sc) = peel (S d) sc
    peel d tm = let (h, args) = unwindApp tm in isLocalIdx (want + d) h && checkArgs d args

isFamilyApp : Name -> Nat -> Nat -> Nat -> Term vs -> Bool
isFamilyApp fam depth aPos idxPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [argA, argN]) => tn == fam && isLocalPos depth aPos argA && isLocalPos depth idxPos argN
  _ => False

isUnaryTyApp : Name -> Nat -> Nat -> Term vs -> Bool
isUnaryTyApp tyCon depth aPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [argA]) => tn == tyCon && isLocalPos depth aPos argA
  _ => False

isMotiveApp : Nat -> Nat -> (Term vs -> Bool) -> (Term vs -> Bool) -> Term vs -> Bool
isMotiveApp depth pPos checkK checkX tm = case unwindApp (stripWrap tm) of
  (h, [argK, argX]) => isLocalPos depth pPos h && checkK argK && checkX argX
  _ => False

%default covering

-- Keep layout defects until an eliminator claims the family.
emptyCase : Name -> ClosedTerm -> Bool
emptyCase f (Bind _ _ (Pi _ q _ a) t) = case unwindApp (stripWrap t) of
  (Ref _ (TyCon _) n, [x,z]) => isErased q && isTypeTerm a && n == f && isLocalPos 1 0 x && isZeroTerm z
  _ => False
emptyCase _ _ = False

stepCase : Name -> Name -> NatSet -> ClosedTerm -> Maybe (Either RepReject (ConsShape 4))
stepCase f n erased = go 0 Nothing Nothing Nothing Nothing Nothing
  where
    go : {0 vs : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat ->
         Maybe RepReject -> Term vs -> Maybe (Either RepReject (ConsShape 4))
    go d a k h t err (Bind _ _ (Pi _ q _ dom) sc) =
      let next = go (S d)
          field = if isLinear q then Just (RejOwnershipMismatch n) else err in
      if isTypeTerm dom && isErased q && isNothing a then next (Just d) k h t err sc
      else if isNatTy dom && isNothing k then next a (Just d) h t (if isErased q then err else Just (RejRetainedIndex n)) sc
      else do
        i <- a
        guard (not (isErased q))
        if isLocalPos d i dom && isNothing h then next a k (Just d) t field sc
          else if isNothing t && maybe False (\j => isFamilyApp f d i j dom) k then next a k h (Just d) field sc
          else Nothing
    go 4 (Just i) (Just j) (Just h) (Just t) err ret = do
      (Ref _ (TyCon _) fam, [x,s]) <- pure (unwindApp (stripWrap ret)) | _ => Nothing
      guard (fam == f && isLocalPos 4 i x && isSuccOf 4 j s)
      Just $ case err of
        Just e => Left e
        Nothing => if NatSet.elem h erased || NatSet.elem t erased then Left (RejBadCtorTelescope n)
          else case (i,j,h,t) of
            (1,0,2,3) => Right (MkConsShape n BeforeType)
            (0,1,2,3) => Right (MkConsShape n BeforeHead)
            (0,2,1,3) => Right (MkConsShape n BeforeTail)
            _ => Left (RejBadCtorTelescope n)
    go _ _ _ _ _ _ _ = Nothing

-- Verify carrier `Prelude.Basics.List` structurally (tag 0 = [], tag 1 = [a, Self], Owned, trusted)
verifyListCarrier : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Name -> Core (Either RepReject CarrierInfo)
verifyListCarrier fam = do
  let bad : Either RepReject CarrierInfo = Left (RejMissingCarrier fam)
  st <- get LSt
  Just (tdef ** _) <- resolveDeclaration st.world listN | Nothing => pure bad
  TCon 1 _ _ fl [] (Just [c0, c1]) _ <- pure tdef.definition | _ => pure bad
  False <- pure fl.external | True => pure bad
  Just (DeclaredCtor full0 0 1 _ (Bind _ _ (Pi _ q _ dom) end) _) <- constructorDecl c0 | _ => pure bad
  Just (DeclaredCtor full1 1 3 erased (Bind _ _ (Pi _ rA _ dA)
    (Bind _ _ (Pi _ rH _ dH) (Bind _ _ (Pi _ rT _ dT) ret))) _) <- constructorDecl c1 | _ => pure bad
  let owned : Nat -> RigCount -> Bool = \i,r => not (isErased r || isLinear r || NatSet.elem i erased)
  pure $ if isErased q && isTypeTerm dom && isUnaryTyApp listN 1 0 end &&
            isErased rA && isTypeTerm dA && owned 1 rH && isLocalPos 1 0 dH &&
            owned 2 rT && isUnaryTyApp listN 2 0 dT && isUnaryTyApp listN 3 0 ret
    then Right (MkCarrierInfo full0 (MkConsShape full1 ListOrder)) else bad

total
isMotiveType : Bool -> Name -> Nat -> Nat -> Term vs -> Bool
isMotiveType reqErasedK fam depth aPos (Bind _ _ (Pi _ rigK _ domK) (Bind _ _ (Pi _ _ _ domX) ret)) =
  (not reqErasedK || isErased rigK) && isNatTy domK && isFamilyApp fam (S depth) aPos depth domX && isTypeTerm ret
isMotiveType _ _ _ _ _ = False

-- A method or result must return an instantiation of the motive. Merely
-- accepting a predicate as an input claims nothing. Only count definitions
-- owned by the family's own producer module.
methods : {auto c : Ref Ctxt Defs} -> CheckedWorld -> ModuleIdent -> Namespace -> Name -> Core (List (Name, GlobalDef, ClosedTerm, ModuleIdent))
methods world ownerMod ns f = do
  defs <- get Ctxt
  flip mapMaybeM (sortBy contentOrder (foldlNames own [] defs.gamma.resolvedAs)) $ \n => do
    Just (Right (gd ** owner)) <- resolveBinding world n | _ => pure Nothing
    let True = producerModule owner == ownerMod | False => pure Nothing
    (PMDef {}, OwnDefinition) <- pure (gd.definition, gd.belongsTo) | _ => pure Nothing
    ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
    pure (toMaybe (claims 0 [] ty) (n,gd,ty,producerModule owner))
  where
    own : List Name -> Name -> Int -> List Name
    own acc n@(NS owner (UN (Basic _))) _ = if owner == ns then n :: acc else acc
    own acc _ _ = acc

    returnsMotive : {0 vs : Scope} -> Nat -> Nat -> Term vs -> Bool
    returnsMotive d p (Bind _ _ (Pi {}) sc) = returnsMotive (S d) p sc
    returnsMotive d p t = isMotiveApp d p (const True) (const True) t

    claims : {0 vs : Scope} -> Nat -> List Nat -> Term vs -> Bool
    claims d as (Bind _ _ (Pi _ _ _ t) sc) =
      (any (\a => isMotiveType False f d a t) as && returnsMotive (S d) d sc) ||
      claims (S d) (if isTypeTerm t then d :: as else as) sc
    claims _ _ _ = False

-- The length precedes the tail, which precedes its induction hypothesis.
-- Only the head can move freely. Keep its slot for the actual application.
total
classifyConsMethod : Name -> ConsShape 4 -> Nat -> Nat -> Nat -> Term vs -> Maybe (Nat, ElimStepKind)
classifyConsMethod fam consCon depth aPos pPos = go depth Nothing Nothing Nothing Nothing
  where
    isPCons : Nat -> Nat -> Nat -> Nat -> Term ws -> Bool
    isPCons d kP xP xsP = isMotiveApp d pPos (isSuccOf d kP) $ \c => case unwindApp (stripWrap c) of
      (Ref _ (DataCon 1 4) cn, args) =>
        cn == consCon.ctorName && maybe False (\(h,t) => isLocalPos d xP h && isLocalPos d xsP t) (fields consCon.order args)
      _ => False

    go : {0 ws : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat -> Maybe ElimStepKind ->
         Term ws -> Maybe (Nat, ElimStepKind)
    go d k h t ih (Bind _ _ (Pi _ r _ dom) sc) =
      if isErased r then if isNothing k && isNatTy dom then go (S d) (Just d) h t ih sc else Nothing
      else if isNothing h && isLocalPos d aPos dom then go (S d) k (Just d) t ih sc
      else do
        i <- k
        if isNothing t && isFamilyApp fam d aPos i dom then go (S d) k h (Just d) ih sc else do
          j <- t
          let (kind, ty) = case stripWrap dom of TDelayed _ _ x => (InductiveDelayed, x); _ => (InductiveStrict, dom)
          guard (isNothing ih && isMotiveApp d pPos (isLocalPos d i) (isLocalPos d j) ty)
          go (S d) k h t (Just kind) sc
    go d (Just k) (Just h) (Just t) ih ret =
      toMaybe (isPCons d k h t ret) (minus h depth, fromMaybe OneLayerCase ih)
    go _ _ _ _ _ _ = Nothing

classifyElimTelescope : Name -> Name -> ConsShape 4 -> Name -> ClosedTerm -> Either RepReject ElimSig
classifyElimTelescope fam nilCon consCon fnName ty =
  fromMaybe (Left (RejBadElimBody fnName)) (go 0 Nothing Nothing Nothing Nothing Nothing Nothing ty)
  where
    isNilApp : Nat -> Nat -> Term vs -> Bool
    isNilApp d aPos t = case unwindApp (stripWrap t) of
      (Ref _ (DataCon 0 1) cn, [argA]) => cn == nilCon && isLocalPos d aPos argA
      _ => False

    go : {0 vs : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe (Nat, Bool) ->
         Maybe Nat -> Maybe (Nat, (Nat, ElimStepKind)) -> Maybe Nat -> Term vs -> Maybe (Either RepReject ElimSig)
    go d mA mN mP mZ mS mX (Bind _ _ (Pi _ rig _ dom) sc) =
      if isErased rig && isTypeTerm dom && isNothing mA then go (S d) (Just d) mN mP mZ mS mX sc
      else if isErased rig && isNatTy dom && isNothing mN then go (S d) mA (Just d) mP mZ mS mX sc
      else do
        a <- mA
        let next = go (S d) mA mN
        if isNothing mP && isMotiveType True fam d a dom then next (Just (d,isErased rig)) mZ mS mX sc else do
          guard (not (isErased rig))
          if isNothing mX && maybe False (\n => isFamilyApp fam d a n dom) mN then next mP mZ mS (Just d) sc else do
            (p,_) <- mP
            if isNothing mZ && isMotiveApp d p isZeroTerm (isNilApp d a) dom then next mP (Just d) mS mX sc else do
              guard (isNothing mS)
              k <- classifyConsMethod fam consCon d a p dom
              next mP mZ (Just (d,k)) mX sc
    go d (Just aPos) (Just nPos) (Just (pPos, pErased)) (Just zPos) (Just (sPos, kind)) (Just xPos) ret =
      if not (isMotiveApp d pPos (isLocalPos d nPos) (isLocalPos d xPos) ret) then Nothing
      else if not pErased then Just (Left (RejNonErasedMotive fnName))
      else Just (Right (MkElimSig fnName d pPos zPos sPos xPos kind))
    go _ _ _ _ _ _ _ _ = Nothing

-- No default, let, hidden recursion or change to the motive/methods.
verifyElimBody : {auto c : Ref Ctxt Defs} -> Name -> ConsShape 4 -> ElimSig -> GlobalDef -> Core (Either RepReject ())
verifyElimBody z s sig gd = do
  PMDef _ args body <- pure gd.definition | _ => pure (Left bad)
  True <- pure (length args == sig.totalArgs) | False => pure (Left bad)
  matchTwoCtorCase body sig.scrutPos z s bad
    (\n,t => if isLocalIdx (n + sig.zPos) t then Right () else Left bad) step
  where
    bad : RepReject
    bad = RejBadElimBody sig.elimName

    recur : Nat -> Nat -> Term vs -> Either RepReject ()
    recur n t tm = do
      (Ref _ Func fn, args) <- pure (unwindApp (stripWrap tm)) | _ => Left bad
      True <- pure (fn == sig.elimName && length args == sig.totalArgs) | False => Left bad
      True <- pure (maybe False (isLocalIdx t) (getAt sig.scrutPos args)) | False => Left (RejNonDescendingRec fn)
      if all (\i => maybe False (isEtaLocalIdx (n + i)) (getAt i args)) [sig.pPos,sig.zPos,sig.sPos]
        then Right () else Left bad

    step : {0 vs : Scope} -> Nat -> Nat -> Nat -> Term vs -> Either RepReject ()
    step n h t tm = do
      let (f, args) = unwindApp (stripWrap tm)
          (slot, kind) = sig.stepMethod
      (before, x :: after) <- pure (splitAt slot args) | _ => Left bad
      _ :: xs :: rest <- pure (before ++ after) | _ => Left bad
      True <- pure (isLocalIdx (n + sig.sPos) f && isLocalIdx h x && isLocalIdx t xs) | False => Left bad
      case (kind, map stripWrap rest) of
        (OneLayerCase, []) => Right ()
        (InductiveDelayed, [TDelay _ _ _ ih]) => recur n t ih
        (InductiveStrict, [TDelay {}]) => Left (RejStrictnessMismatch sig.elimName)
        (InductiveStrict, [ih]) => recur n t ih
        (InductiveDelayed, [_]) => Left (RejStrictnessMismatch sig.elimName)
        _ => Left bad

discoverSequenceRep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      Name -> Core (Either RepReject (Maybe SequenceRep))
discoverSequenceRep raw = do
  f <- toFullNames raw
  st0 <- get LSt
  case NameMap.lookup f st0.seqCache of
    Just NoSeqRep       => pure (Right Nothing)
    Just (HasSeqRep sp) => pure (Right (Just (MkSequenceRep f sp)))
    Nothing => do
      res <- discoverUncached f
      case res of
        Right Nothing => update LSt { seqCache $= NameMap.insert f NoSeqRep }
        Right (Just (MkSequenceRep _ sp)) => update LSt { seqCache $= NameMap.insert f (HasSeqRep sp) }
        Left _ => pure ()
      pure res
  where
    discoverUncached : Name -> Core (Either RepReject (Maybe SequenceRep))
    discoverUncached f = do
      NS ns (UN (Basic _)) <- pure f | _ => pure (Right Nothing)
      fam <- family f
      let Nothing = fam.kind | Just _ => pure (Right Nothing)
      st <- get LSt
      let world = st.world
      Just (gd ** owner) <- resolveDeclaration world f | Nothing => pure (Left (RejNotOwnerScoped f))
      TCon 2 _ _ fl [] (Just [c0,c1]) _ <- pure gd.definition | _ => pure (Right Nothing)
      Bind _ _ (Pi _ _ _ domA) (Bind _ _ (Pi _ _ _ domN) ret) <- unfoldPiSpine Env.empty gd.type >>= toFullNames
        | _ => pure (Right Nothing)
      True <- pure (isTypeTerm domA && isNatTy domN && isTypeTerm ret && not fl.external) | False => pure (Right Nothing)
      Just x <- constructorDecl c0 | _ => pure (Left (RejUntrustedFamily f))
      Just y <- constructorDecl c1 | _ => pure (Left (RejUntrustedFamily f))
      (DeclaredCtor z zt 1 _ ztp _, DeclaredCtor s st 4 er stp _) <- pure (if x.ctorArity == 1 then (x,y) else (y,x))
        | _ => pure (Right Nothing)
      True <- pure (emptyCase f ztp) | False => pure (Right Nothing)
      Just step <- pure (stepCase f s er stp) | Nothing => pure (Right Nothing)
      [(n,elim,sig,origin)] <- methods world (producerModule owner) ns f
        | [] => pure (Right Nothing)
        | ((n,_,_,_) :: (m,_,_,_) :: _) => pure (Left (RejAmbiguousRealization n m))
      True <- pure (origin == producerModule owner) | False => pure (Left (RejNotOwnerScoped n))
      True <- pure (zt == 0) | False => pure (Left (RejBadCtorTag z zt 0))
      True <- pure (st == 1) | False => pure (Left (RejBadCtorTag s st 1))
      Right shape <- pure step | Left err => pure (Left err)
      Right e <- pure (classifyElimTelescope f z shape n sig) | Left err => pure (Left err)
      Right () <- verifyElimBody z shape e elim | Left err => pure (Left err)
      Right l <- verifyListCarrier f | Left err => pure (Left err)
      True <- allM (isProofTermTrusted . Ref EmptyFC Func) [f,z,s,listN,l.carrierNil,l.carrierCons.ctorName,n]
        | False => pure (Left (RejUntrustedFamily f))
      pure (Right (Just (MkSequenceRep f (Realization (producerKey owner) n z shape l))))

-- The outer sum and every nested element use the same saturation decision.
export
carrierArg : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
             Name -> List ClosedTerm -> Core (Either RepReject (Maybe (Name, ClosedTerm)))
carrierArg fullN args =
  if fullN == listN then pure (Right (case args of [a] => Just (listN,a); _ => Nothing))
  else case !(discoverSequenceRep fullN) of
    Left err => pure (Left err)
    Right Nothing => pure (Right Nothing)
    Right (Just _) => pure $ case args of
      [a,_] => Right (Just (listN,a))
      _ => Left (RejPartialFamily fullN (length args))

||| Canonicalize any certified sequence family `F a n` (or nested `List (F a n)`)
||| inside a carrier element type term so `Packet (Packet Bool n) m`,
||| `List (Packet Bool n)`, and `List (List Bool)` share one physical `List` sum.
export
canonicalizeSeqType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      (ClosedTerm -> Core ClosedTerm) -> ClosedTerm -> Core (Either RepReject ClosedTerm)
canonicalizeSeqType normHead raw = do
  ty <- normHead raw
  case unwindApp ty of
    (Ref fc (TyCon _) tn, args) => do
      fullN <- toFullNames tn
      case !(carrierArg fullN args) of
        Left rej => pure (Left rej)
        Right (Just (target,a)) => map (App fc (Ref fc (TyCon 1) target)) <$> canonicalizeSeqType normHead a
        Right Nothing => pure (Right ty)
    _ => pure (Right raw)

||| Resolve a data constructor to its certified `SequenceRep` and role when its
||| owning family lowers to `List`. Refuses malformed contracted families.
export
data CtorProjection : (0 source : Name) -> Type where
  Project : {0 source : Name} -> (0 rep : SequenceRep) -> Name -> Nat -> List Bool -> CtorProjection source

export
lookupSequenceCtor : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     (src : Name) -> Core (Either RepReject (Maybe (CtorProjection src)))
lookupSequenceCtor src = do
  Just (DeclaredCtor fullD _ _ _ _ (Just f)) <- constructorDecl src | _ => pure (Right Nothing)
  Nothing <- pure (classifyDataCon fullD) | _ => pure (Right Nothing)
  Right (Just rep@(MkSequenceRep _ spec)) <- discoverSequenceRep f
    | Left err => pure (Left err)
    | Right Nothing => pure (Right Nothing)
  let (h,t) = slots spec.sourceCons.order
  pure $ if fullD == spec.sourceNil then Right (Just (Project rep spec.carrier.carrierNil 0 [True]))
         else if fullD == spec.sourceCons.ctorName then
           Right (Just (Project rep spec.carrier.carrierCons.ctorName 1 (map (\i => i /= h && i /= t) [0..t])))
         else Left (RejBadCtorTelescope fullD)

-- A certified source must fit exactly the tag and payload of the selected sum.
export total
placeCtor : SumInfo -> (src : Name) -> Maybe (CtorProjection src) -> Maybe (CtorInfo, Name, List Bool)
placeCtor info src Nothing = do
  ci <- find (\c => c.ctorName == src) (Front.Builder.SumInfo.ctors info)
  Just (ci, src, ci.erasedPos)
placeCtor info src (Just (Project _ name tag mask)) = do
  guard (info.tyName == listN)
  ci <- getAt tag (Front.Builder.SumInfo.ctors info)
  let layout = if tag == 0 then [True] else [True,False,False]
  guard (ci.ctorName == name && ci.ctorId == tag && ci.ctorSum == info.sumId &&
         ci.arity == length layout && ci.erasedPos == layout && S (length ci.fieldTys) == ci.arity)
  Just (ci, src, mask)

-- Read the complete telescope once. A non-structural traversal is real work,
-- even if its domain and codomain use identical storage.
export
tryCarrierIdentityCall : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                         (gd : GlobalDef) -> Declaration w gd -> (args : List (Term vs)) ->
                         Core (Either RepReject (Maybe (Crossing w gd args)))
tryCarrierIdentityCall gd decl args = do
  PMDef _ xs _ <- pure gd.definition | _ => pure (Right Nothing)
  let ar = length xs
  True <- pure (ar == 2 || ar == 3) | False => pure (Right Nothing)
  ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
  Just (family, dir) <- pure (crossing ar 0 Nothing Nothing ty) | Nothing => pure (Right Nothing)
  Right (Just (MkSequenceRep fam layout)) <- discoverSequenceRep family
    | Left rejection => pure (Left rejection)
    | Right Nothing => pure (Right Nothing)
  Just law <- checkCrossing gd decl args fam layout dir | Nothing => pure (Right Nothing)
  False <- pure (NatSet.elem (operandIndex dir) gd.eraseArgs) | True => pure (Left (RejOwnershipMismatch (declarationName decl)))
  True <- isProofTermTrusted (Ref EmptyFC Func (declarationName decl))
    | False => pure (Left (RejUntrustedFamily fam))
  pure (Right (Just law))
  where
    crossing : {0 ws : Scope} -> Nat -> Nat -> Maybe Nat -> Maybe Nat -> Term ws -> Maybe (Name, BoundaryDirection)
    crossing ar d a n (Bind _ _ (Pi _ rig _ dom) sc) =
      if isErased rig && isTypeTerm dom && isNothing a then crossing ar (S d) (Just d) n sc
      else if isErased rig && isNatTy dom && isNothing n then crossing ar (S d) a (Just d) sc
      else do
        guard (not (isErased rig || isLinear rig) && S d == ar)
        i <- a
        case n of
          Just j => do
            (Ref _ (TyCon _) f, _) <- pure (unwindApp (stripWrap dom)) | _ => Nothing
            toMaybe (isFamilyApp f d i j dom && isUnaryTyApp listN ar i sc) (f,ToCarrier)
          Nothing => do
            (Ref _ (TyCon _) f, [t,_]) <- pure (unwindApp (stripWrap sc)) | _ => Nothing
            toMaybe (isUnaryTyApp listN d i dom && isLocalPos ar i t) (f,FromCarrier)
    crossing _ _ _ _ _ = Nothing
