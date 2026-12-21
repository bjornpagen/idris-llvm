-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked indexed-sequence representation discovery and boundary-identity
||| verification directly over elaborated `Core.Context.Defs` and
||| `Front.Lower.Audit`. No public seal constructors, source spelling checks,
||| hex digests, or purported inverse functions confer authority.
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
import Front.Lower.State
import Front.Lower.Unify
import Front.Prims.Types
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.WithDefault

%default covering

data ElimStepKind = OneLayerCase | InductiveStrict | InductiveDelayed

public export
data SequenceCtorRole = CtorNil | CtorCons

public export
Eq SequenceCtorRole where
  CtorNil == CtorNil = True
  CtorCons == CtorCons = True
  _ == _ = False

data BoundaryDirection = ToCarrier | FromCarrier

public export
data RepReject
  = RejNotOwnerScoped Name
  | RejUntrustedFamily Name
  | RejBadCtorTag Name Int Int
  | RejRetainedIndex Name
  | RejBadCtorTelescope Name String
  | RejOwnershipMismatch Name
  | RejNonErasedMotive Name
  | RejUntrustedEliminator Name
  | RejBadElimBody Name String
  | RejStrictnessMismatch Name String
  | RejNonDescendingRec Name
  | RejAmbiguousRealization Name Name
  | RejOrphanRealization Name Name
  | RejMissingCarrier Name
  | RejPartialFamily Name Nat

public export
Show RepReject where
  show (RejNotOwnerScoped n) = "family " ++ show n ++ " lacks a module-owned declaration"
  show (RejUntrustedFamily n) = "family or constructor " ++ show n ++ " failed transitive totality/positivity audit"
  show (RejBadCtorTag n got exp) = "constructor " ++ show n ++ " has tag " ++ show got ++ ", required " ++ show exp
  show (RejRetainedIndex n) = "constructor " ++ show n ++ " retains runtime Nat index"
  show (RejBadCtorTelescope n why) = "constructor " ++ show n ++ " telescope invalid: " ++ why
  show (RejOwnershipMismatch n) = "constructor " ++ show n ++ " requires linear ownership incompatible with Owned carrier"
  show (RejNonErasedMotive n) = "eliminator " ++ show n ++ " does not erase its motive"
  show (RejUntrustedEliminator n) = "eliminator " ++ show n ++ " failed transitive totality/coverage audit"
  show (RejBadElimBody n why) = "eliminator " ++ show n ++ " violates beta law: " ++ why
  show (RejStrictnessMismatch n why) = "eliminator " ++ show n ++ " violates strictness law: " ++ why
  show (RejNonDescendingRec n) = "eliminator " ++ show n ++ " fails strict structural descent"
  show (RejAmbiguousRealization a b) = "ambiguous sequence realizations: " ++ show a ++ " and " ++ show b
  show (RejOrphanRealization f e) = "orphan realization " ++ show e ++ " outside defining module of " ++ show f
  show (RejMissingCarrier n) = "verified List carrier unavailable for " ++ show n
  show (RejPartialFamily n got) = "sequence family " ++ show n ++ " requires exact saturation (2 args), got " ++ show got

export total
refuseSequenceRep : FC -> RepReject -> FrontErr
refuseSequenceRep fc rej =
  refuse RefType fc ("invalid custom sequence representation: " ++ show rej)
    "satisfy the indexed-sequence representation contract or remove the malformed eliminator"

record NilShape where
  constructor MkNilShape
  ctorName : Name
  ctorArity, aPos : Nat

record ConsShape where
  constructor MkConsShape
  ctorName : Name
  ctorArity, aPos, kPos, headPos, tailPos : Nat

record ElimSig where
  constructor MkElimSig
  elimName : Name
  totalArgs, aPos, nPos, pPos, zPos, sPos, scrutPos : Nat
  stepKind : ElimStepKind

record CarrierInfo where
  constructor MkCarrierInfo
  carrierTy, carrierNil, carrierCons : Name

||| Sealed representation witness. Its constructor is private to this module
||| and minted only after checking elaborated declarations, CaseTrees, strictness,
||| descent, ownership, owner scope, uniqueness, and `Front.Lower.Audit`.
export
data SequenceRep : Type where
  MkSequenceRep : Name -> NilShape -> ConsShape -> CarrierInfo -> SequenceRep

export total
carrierTyCon : SequenceRep -> Name
carrierTyCon (MkSequenceRep _ _ _ c) = c.carrierTy

export total
ctorRoleOf : SequenceRep -> Name -> Maybe SequenceCtorRole
ctorRoleOf (MkSequenceRep _ nilS consS _) n =
  if n == nilS.ctorName then Just CtorNil
  else if n == consS.ctorName then Just CtorCons
  else Nothing

export total
isPreludeList : Name -> Bool
isPreludeList n = case splitLeaf n of
  Just ([b, a], leaf) => a.text == "Prelude" && b.text == "Basics" && leaf.text == "List"
  _ => False

||| Carrier constructor name, source arity, and source erased-argument mask for a
||| certified sequence constructor role.
export total
sequenceCtorSpec : SequenceRep -> SequenceCtorRole -> (Name, Nat, List Bool)
sequenceCtorSpec (MkSequenceRep _ nilS _ c) CtorNil =
  (c.carrierNil, nilS.ctorArity, replicate nilS.ctorArity True)
sequenceCtorSpec (MkSequenceRep _ _ consS c) CtorCons =
  (c.carrierCons, consS.ctorArity, mask 0 consS.ctorArity)
  where
    mask : Nat -> Nat -> List Bool
    mask _ Z = []
    mask i (S rem) = (i /= consS.headPos && i /= consS.tailPos) :: mask (S i) rem

||| Project source constructor arguments onto the verified `List` carrier
||| constructor argument positions (`[a]` for `Nil`, `[a, head, tail]` for `(::)`).
export total
sequenceCarrierArgs : SequenceRep -> SequenceCtorRole -> List a -> Maybe (List a)
sequenceCarrierArgs (MkSequenceRep _ nilS _ _) CtorNil args = map (\a => [a]) (getAt nilS.aPos args)
sequenceCarrierArgs (MkSequenceRep _ _ consS _) CtorCons args =
  [| (\a, h, t => [a, h, t]) (getAt consS.aPos args) (getAt consS.headPos args) (getAt consS.tailPos args) |]

total
isTypeTerm : Term vs -> Bool
isTypeTerm tm = case stripWrap tm of TType _ _ => True; _ => False

total
isNatTy : Term vs -> Bool
isNatTy tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, []) => classifyTyConName tn == Just STNat
  _ => False

total
isZeroTerm : Term vs -> Bool
isZeroTerm tm = case stripWrap tm of
  Ref _ (DataCon 0 0) zn => classifyDataCon zn == Just DCZ
  PrimVal _ (BI 0) => True
  _ => False

total
isLocalPos : Nat -> Nat -> Term vs -> Bool
isLocalPos depth targetPos tm = case stripWrap tm of
  Local _ _ db _ => binderPos depth db == Just targetPos
  _ => False

total
isSuccOf : Nat -> Nat -> Term vs -> Bool
isSuccOf depth targetPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (DataCon 1 1) sn, [arg]) => classifyDataCon sn == Just DCS && isLocalPos depth targetPos arg
  _ => False

total
isLocalIdx : Nat -> Term vs -> Bool
isLocalIdx want tm = case stripWrap tm of Local _ _ i _ => i == want; _ => False

total
isEtaLocalIdx : Nat -> Term vs -> Bool
isEtaLocalIdx want = peel 0
  where
    checkArgs : {0 ws : Scope} -> Nat -> List (Term ws) -> Bool
    checkArgs Z     []        = True
    checkArgs (S k) (a :: as) = isLocalIdx k a && checkArgs k as
    checkArgs _     _         = False

    peel : {0 ws : Scope} -> Nat -> Term ws -> Bool
    peel d (As _ _ _ p)           = peel d p
    peel d (Erased _ (Dotted p))  = peel d p
    peel d (Bind _ _ (Lam {}) sc) = peel (S d) sc
    peel d tm = let (h, args) = unwindApp tm in isLocalIdx (want + d) h && checkArgs d args

total
isFamilyApp : Name -> Nat -> Nat -> Nat -> Term vs -> Bool
isFamilyApp fam depth aPos idxPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [argA, argN]) => tn == fam && isLocalPos depth aPos argA && isLocalPos depth idxPos argN
  _ => False

total
isUnaryTyApp : Name -> Nat -> Nat -> Term vs -> Bool
isUnaryTyApp tyCon depth aPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [argA]) => tn == tyCon && isLocalPos depth aPos argA
  _ => False

total
isMotiveApp : Nat -> Nat -> (Term vs -> Bool) -> (Term vs -> Bool) -> Term vs -> Bool
isMotiveApp depth pPos checkK checkX tm = case unwindApp (stripWrap tm) of
  (h, [argK, argX]) => isLocalPos depth pPos h && checkK argK && checkX argX
  (h, [argX]) => isLocalPos depth pPos h && checkX argX
  _ => False

total
ownerOfName : Name -> GlobalDef -> Maybe Namespace
ownerOfName (NS ns (UN (Basic _))) gd =
  let fcMod = case gd.location of
        MkFC (PhysicalIdrSrc m) _ _ => Just m
        MkVirtualFC (PhysicalIdrSrc m) _ _ => Just m
        _ => Nothing
  in if maybe True (== nsAsModuleIdent ns) fcMod then Just ns else Nothing
ownerOfName _ _ = Nothing

total
inOwnerNS : Namespace -> Name -> Bool
inOwnerNS owner (NS ns (UN (Basic _))) = ns == owner
inOwnerNS _ _ = False

checkFamilyKind : {0 vs : Scope} -> Term vs -> Bool
checkFamilyKind (Bind _ _ (Pi _ _ _ domA) (Bind _ _ (Pi _ _ _ domN) ret)) =
  isTypeTerm domA && isNatTy domN && isTypeTerm ret
checkFamilyKind _ = False

lookupDConTag : {auto c : Ref Ctxt Defs} -> Int -> Name -> Core (Either RepReject (Name, Nat, NatSet, ClosedTerm))
lookupDConTag wantTag cn = do
  defs <- get Ctxt; fullC <- toFullNames cn
  Just gd <- lookupCtxtExact fullC defs.gamma | Nothing => pure (Left (RejUntrustedFamily fullC))
  DCon tag ar _ <- pure gd.definition | _ => pure (Left (RejBadCtorTelescope fullC "not a data constructor"))
  if tag /= wantTag
    then pure (Left (RejBadCtorTag fullC tag wantTag))
    else Right . (fullC, ar, gd.eraseArgs,) <$> (unfoldPiSpine Env.empty gd.type >>= toFullNames)

-- Verify `Empty : {0 a : Type} -> F a Z` (tag 0, zero runtime fields)
checkNilCtorWithTag : {auto c : Ref Ctxt Defs} -> Int -> Name -> Name -> Core (Either RepReject NilShape)
checkNilCtorWithTag wantTag fam cn = do
  Right (fullC, ar, _, ty) <- lookupDConTag wantTag cn | Left err => pure (Left err)
  pure (go 0 Nothing ty ar fullC)
  where
    go : {0 vs : Scope} -> Nat -> Maybe Nat -> Term vs -> Nat -> Name -> Either RepReject NilShape
    go d mA (Bind _ _ (Pi _ rig _ dom) sc) ar nm =
      if not (isErased rig) then Left (RejBadCtorTelescope nm "nil constructor has a runtime field")
      else if isTypeTerm dom && isNothing mA then go (S d) (Just d) sc ar nm
      else Left (RejBadCtorTelescope nm "unexpected erased binder on nil constructor")
    go d (Just aPos) ret ar nm =
      if d /= ar then Left (RejBadCtorTelescope nm "arity mismatch")
      else case unwindApp (stripWrap ret) of
        (Ref _ (TyCon _) tn, [argA, argZ]) =>
          if tn == fam && isLocalPos d aPos argA && isZeroTerm argZ then Right (MkNilShape nm ar aPos)
          else Left (RejBadCtorTelescope nm "nil return type must be F a Z")
        _ => Left (RejBadCtorTelescope nm "nil return head is not family")
    go _ Nothing _ _ nm = Left (RejBadCtorTelescope nm "missing erased element type parameter")

-- Verify `Cons : {0 a : Type} -> {0 k : Nat} -> a -> F a k -> F a (S k)` (tag 1, exact [head, tail])
checkConsCtor : {auto c : Ref Ctxt Defs} -> Name -> Name -> Core (Either RepReject ConsShape)
checkConsCtor fam cn = do
  Right (fullC, ar, erSet, ty) <- lookupDConTag 1 cn | Left err => pure (Left err)
  pure (go 0 Nothing Nothing Nothing Nothing ty ar fullC erSet)
  where
    go : {0 vs : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat ->
         Term vs -> Nat -> Name -> NatSet -> Either RepReject ConsShape
    go d mA mK mH mT (Bind _ _ (Pi _ rig _ dom) sc) ar nm erSet =
      if isErased rig then
        if isTypeTerm dom && isNothing mA then go (S d) (Just d) mK mH mT sc ar nm erSet
        else if isNatTy dom && isNothing mK then go (S d) mA (Just d) mH mT sc ar nm erSet
        else Left (RejBadCtorTelescope nm "unexpected erased binder on cons constructor")
      else if isNatTy dom then Left (RejRetainedIndex nm)
      else if isLinear rig then Left (RejOwnershipMismatch nm)
      else case (mA, mK, mH, mT) of
        (Just aPos, _, Nothing, Nothing) =>
          if isLocalPos d aPos dom then go (S d) mA mK (Just d) Nothing sc ar nm erSet
          else Left (RejBadCtorTelescope nm "first runtime field must be element type a (rejects swapped fields)")
        (Just aPos, Just kPos, Just _, Nothing) =>
          if isFamilyApp fam d aPos kPos dom then go (S d) mA mK mH (Just d) sc ar nm erSet
          else Left (RejBadCtorTelescope nm "second runtime field must be recursive tail F a k")
        _ => Left (RejBadCtorTelescope nm "unexpected runtime field count or order on cons")
    go d (Just aPos) (Just kPos) (Just hPos) (Just tPos) ret ar nm erSet =
      if d /= ar then Left (RejBadCtorTelescope nm "arity mismatch")
      else if NatSet.elem hPos erSet || NatSet.elem tPos erSet then Left (RejBadCtorTelescope nm "runtime field marked erased")
      else case unwindApp (stripWrap ret) of
        (Ref _ (TyCon _) tn, [argA, argS]) =>
          if tn == fam && isLocalPos d aPos argA && isSuccOf d kPos argS then Right (MkConsShape nm ar aPos kPos hPos tPos)
          else Left (RejBadCtorTelescope nm "cons return type must be F a (S k)")
        _ => Left (RejBadCtorTelescope nm "cons return head is not family")
    go _ _ _ _ _ _ _ nm _ = Left (RejBadCtorTelescope nm "incomplete cons telescope")

-- Verify carrier `Prelude.Basics.List` structurally (tag 0 = [], tag 1 = [a, Self], Owned, trusted)
verifyListCarrier : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Name -> Core (Either RepReject CarrierInfo)
verifyListCarrier fam = do
  ns <- mkNS ["Prelude", "Basics"]
  listId <- intern "List"
  let listN = NS ns (UN (Basic listId))
  defs <- get Ctxt
  Just tdef <- lookupCtxtExact listN defs.gamma | Nothing => pure (Left (RejMissingCarrier fam))
  TCon 1 _ _ fl [] (Just [c0, c1]) _ <- pure tdef.definition | _ => pure (Left (RejMissingCarrier fam))
  if fl.external then pure (Left (RejMissingCarrier fam)) else do
    True <- isProofTermTrusted (Ref EmptyFC (TyCon 1) listN) | False => pure (Left (RejMissingCarrier fam))
    full0 <- toFullNames c0; full1 <- toFullNames c1
    Just gd0 <- lookupCtxtExact full0 defs.gamma | Nothing => pure (Left (RejMissingCarrier fam))
    Just gd1 <- lookupCtxtExact full1 defs.gamma | Nothing => pure (Left (RejMissingCarrier fam))
    (DCon 0 1 _, DCon 1 3 _) <- pure (gd0.definition, gd1.definition) | _ => pure (Left (RejMissingCarrier fam))
    ty0 <- unfoldPiSpine Env.empty gd0.type >>= toFullNames
    ty1 <- unfoldPiSpine Env.empty gd1.type >>= toFullNames
    pure (if isListNil listN ty0 && isListCons listN ty1
            then Right (MkCarrierInfo listN full0 full1)
            else Left (RejMissingCarrier fam))
  where
    isListNil : {0 vs : Scope} -> Name -> Term vs -> Bool
    isListNil ln (Bind _ _ (Pi _ rig _ dom) ret) = isErased rig && isTypeTerm dom && isUnaryTyApp ln 1 0 ret
    isListNil _ _ = False

    isListCons : {0 vs : Scope} -> Name -> Term vs -> Bool
    isListCons ln (Bind _ _ (Pi _ rA _ dA) (Bind _ _ (Pi _ rH _ dH) (Bind _ _ (Pi _ rT _ dT) ret))) =
      isErased rA && isTypeTerm dA && not (isErased rH) && not (isLinear rH) && isLocalPos 1 0 dH
      && not (isErased rT) && not (isLinear rT) && isUnaryTyApp ln 2 0 dT && isUnaryTyApp ln 3 0 ret
    isListCons _ _ = False

total
isMotiveType : Bool -> Name -> Nat -> Nat -> Term vs -> Bool
isMotiveType reqErasedK fam depth aPos (Bind _ _ (Pi _ rigK _ domK) (Bind _ _ (Pi _ _ _ domX) ret)) =
  (not reqErasedK || isErased rigK) && isNatTy domK && isFamilyApp fam (S depth) aPos depth domX && isTypeTerm ret
isMotiveType _ _ _ _ _ = False

ownerPublicPMDefs : {auto c : Ref Ctxt Defs} -> Namespace -> Core (List (Name, GlobalDef, ClosedTerm))
ownerPublicPMDefs ownerNS = do
  defs <- get Ctxt
  go defs (sortBy contentOrder (filter (inOwnerNS ownerNS) (keys defs.gamma.resolvedAs))) []
  where
    go : Defs -> List Name -> List (Name, GlobalDef, ClosedTerm) -> Core (List (Name, GlobalDef, ClosedTerm))
    go _ [] acc = pure (reverse acc)
    go defs (nm :: rest) acc = case !(lookupCtxtExact nm defs.gamma) of
      Just gd => case (gd.definition, gd.belongsTo, collapseDefault gd.visibility /= Private) of
        (PMDef {}, OwnDefinition, True) => do
          fullN <- toFullNames nm; ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
          go defs rest ((fullN, gd, ty) :: acc)
        _ => go defs rest acc
      Nothing => go defs rest acc

hasCandidateEliminator : Name -> List (Name, GlobalDef, ClosedTerm) -> Bool
hasCandidateEliminator fam = any (\(_, _, ty) => hasMotive 0 Nothing ty)
  where
    hasMotive : {0 vs : Scope} -> Nat -> Maybe Nat -> Term vs -> Bool
    hasMotive d mA (Bind _ _ (Pi _ rig _ dom) sc) =
      if isErased rig && isTypeTerm dom && isNothing mA then hasMotive (S d) (Just d) sc
      else maybe False (\aPos => isMotiveType False fam d aPos dom) mA || hasMotive (S d) mA sc
    hasMotive _ _ _ = False

total
classifyConsMethod : Name -> Name -> Nat -> Nat -> Nat -> Term vs -> Maybe ElimStepKind
classifyConsMethod fam consCon depth aPos pPos
  (Bind _ _ (Pi _ rK _ dK) (Bind _ _ (Pi _ rX _ dX) (Bind _ _ (Pi _ rXs _ dXs) rest))) =
  let kP = depth; xP = S depth; xsP = S (S depth); dAfter = S (S (S depth)) in
  if not (isErased rK && isNatTy dK && not (isErased rX) && isLocalPos xP aPos dX
          && not (isErased rXs) && isFamilyApp fam xsP aPos kP dXs)
    then Nothing
    else case rest of
      Bind _ _ (Pi _ rIH _ dIH) ret =>
        if isErased rIH then Nothing
        else case stripWrap dIH of
          TDelayed _ _ inner =>
            if isMotiveApp dAfter pPos (isLocalPos dAfter kP) (isLocalPos dAfter xsP) inner && isPCons (S dAfter) kP xP xsP ret
              then Just InductiveDelayed else Nothing
          _ =>
            if isMotiveApp dAfter pPos (isLocalPos dAfter kP) (isLocalPos dAfter xsP) dIH && isPCons (S dAfter) kP xP xsP ret
              then Just InductiveStrict else Nothing
      ret => if isPCons dAfter kP xP xsP ret then Just OneLayerCase else Nothing
  where
    isPCons : Nat -> Nat -> Nat -> Nat -> Term ws -> Bool
    isPCons d kP xP xsP = isMotiveApp d pPos (isSuccOf d kP) $ \c => case unwindApp (stripWrap c) of
      (Ref _ (DataCon 1 _) cn, args) =>
        cn == consCon && case reverse args of
          (tArg :: hArg :: _) => isLocalPos d xP hArg && isLocalPos d xsP tArg
          _ => False
      _ => False
classifyConsMethod _ _ _ _ _ _ = Nothing

classifyElimTelescope : Name -> Name -> Name -> Name -> ClosedTerm -> Maybe (Either RepReject ElimSig)
classifyElimTelescope fam nilCon consCon fnName = go 0 Nothing Nothing Nothing Nothing Nothing Nothing
  where
    isNilApp : Nat -> Nat -> Term vs -> Bool
    isNilApp d aPos t = case unwindApp (stripWrap t) of
      (Ref _ (DataCon 0 _) cn, [argA]) => cn == nilCon && isLocalPos d aPos argA
      (Ref _ (DataCon 0 _) cn, []) => cn == nilCon
      _ => False

    go : {0 vs : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe (Nat, Bool) ->
         Maybe Nat -> Maybe (Nat, ElimStepKind) -> Maybe Nat -> Term vs -> Maybe (Either RepReject ElimSig)
    go d mA mN mP mZ mS mX (Bind _ _ (Pi _ rig _ dom) sc) =
      if isErased rig && isTypeTerm dom && isNothing mA then go (S d) (Just d) mN mP mZ mS mX sc
      else if isErased rig && isNatTy dom && isNothing mN then go (S d) mA (Just d) mP mZ mS mX sc
      else case mA of
        Nothing => Nothing
        Just aPos => case (mP, mZ, mS) of
          (Nothing, _, _) =>
            if isMotiveType True fam d aPos dom then go (S d) mA mN (Just (d, isErased rig)) mZ mS mX sc else Nothing
          (Just (pPos, _), Nothing, _) =>
            if not (isErased rig) && isMotiveApp d pPos isZeroTerm (isNilApp d aPos) dom
              then go (S d) mA mN mP (Just d) mS mX sc else Nothing
          (Just (pPos, _), Just _, Nothing) =>
            case (not (isErased rig), classifyConsMethod fam consCon d aPos pPos dom) of
              (True, Just kind) => go (S d) mA mN mP mZ (Just (d, kind)) mX sc
              _ => Nothing
          (Just _, Just _, Just _) => case (mN, mX) of
            (Just nPos, Nothing) =>
              if not (isErased rig) && isFamilyApp fam d aPos nPos dom then go (S d) mA mN mP mZ mS (Just d) sc else Nothing
            _ => Nothing
    go d (Just aPos) (Just nPos) (Just (pPos, pErased)) (Just zPos) (Just (sPos, kind)) (Just xPos) ret =
      if not (isMotiveApp d pPos (isLocalPos d nPos) (isLocalPos d xPos) ret) then Nothing
      else if not pErased then Just (Left (RejNonErasedMotive fnName))
      else Just (Right (MkElimSig fnName d aPos nPos pPos zPos sPos xPos kind))
    go _ _ _ _ _ _ _ _ = Nothing

-- Shared strict two-branch constructor CaseTree verifier (no lets, defaults, or swapped tags).
matchTwoCtorCase : {auto c : Ref Ctxt Defs} -> {0 pmArgs : Scope} ->
                   Body pmArgs -> Nat -> Name -> Name -> Nat -> Nat -> Nat -> (String -> e) ->
                   ({0 vs : Scope} -> Nat -> Term vs -> Either e ()) ->
                   ({0 vs : Scope} -> Nat -> Nat -> Nat -> Term vs -> Either e ()) -> Core (Either e ())
matchTwoCtorCase body scrutPos nilCon consCon consAr hPos tPos mkErr checkNil checkCons =
  walkTree body $ \leaf, tree => case tree of
    Case idx _ _ [a1, a2] =>
      if idx /= scrutPos then pure (Left (mkErr "does not scrutinize sequence parameter directly"))
      else do
        Right r1 <- checkAlt leaf a1 | Left err => pure (Left err)
        Right r2 <- checkAlt leaf a2 | Left err => pure (Left err)
        pure (if r1 /= r2 then Right () else Left (mkErr "duplicate constructor branch"))
    _ => pure (Left (mkErr "body must be a direct 2-branch constructor case without lets or defaults"))
  where
    checkAlt : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> CaseAlt' t vs -> Core (Either e SequenceCtorRole)
    checkAlt leaf (ConCase cn tag cargs (STerm _ rhs)) = do
      fullC <- toFullNames cn
      rtm <- leafTerm leaf rhs >>= toFullNames
      let nCargs = length cargs
      if fullC == nilCon && tag == 0
        then pure (map (const CtorNil) (checkNil nCargs rtm))
        else if fullC == consCon && tag == 1 then
          let skipped = minus consAr nCargs in
          if hPos >= skipped && tPos >= skipped
            then pure (map (const CtorCons) (checkCons nCargs (minus hPos skipped) (minus tPos skipped) rtm))
            else pure (Left (mkErr "cons pattern skipped runtime field"))
        else pure (Left (mkErr ("unexpected constructor or swapped tag in arm: " ++ show fullC)))
    checkAlt _ _ = pure (Left (mkErr "non-constructor or nested case arm forbidden"))

-- Verify eliminator CaseTree strictly matches beta laws, strictness, descent,
-- exact tag/field order, and has zero extra/discarded lets or self-calls.
verifyElimBody : {auto c : Ref Ctxt Defs} -> NilShape -> ConsShape -> ElimSig -> GlobalDef -> Core (Either RepReject ())
verifyElimBody nilS consS sig gd = do
  PMDef _ pmArgs body <- pure gd.definition
    | _ => pure (Left (RejBadElimBody sig.elimName "eliminator is not a pattern-matching definition"))
  if length pmArgs /= sig.totalArgs
    then pure (Left (RejBadElimBody sig.elimName "pattern-matching arity disagrees with telescope"))
    else matchTwoCtorCase body sig.scrutPos nilS.ctorName consS.ctorName consS.ctorArity consS.headPos consS.tailPos
           (RejBadElimBody sig.elimName)
           (\nCargs, rtm =>
             if isLocalIdx (nCargs + sig.zPos) rtm then Right ()
             else Left (RejBadElimBody sig.elimName "nil arm must return z directly"))
           checkConsRhs
  where
    isSelfRecOn : Nat -> Nat -> Term vs -> Either RepReject ()
    isSelfRecOn nCargs tailVar tm = case unwindApp (stripWrap tm) of
      (Ref _ Func fn, args) =>
        if fn /= sig.elimName then Left (RejBadElimBody sig.elimName "recursive hypothesis calls foreign function")
        else if length args /= sig.totalArgs then Left (RejBadElimBody sig.elimName "recursive call arity mismatch")
        else case (getAt sig.pPos args, getAt sig.zPos args, getAt sig.sPos args, getAt sig.scrutPos args) of
          (Just pA, Just zA, Just sA, Just scA) =>
            if not (isLocalIdx tailVar scA) then Left (RejNonDescendingRec sig.elimName)
            else if isEtaLocalIdx (nCargs + sig.pPos) pA && isEtaLocalIdx (nCargs + sig.zPos) zA && isEtaLocalIdx (nCargs + sig.sPos) sA
              then Right ()
              else Left (RejBadElimBody sig.elimName "recursive call alters motive or methods")
          _ => Left (RejBadElimBody sig.elimName "missing recursive call arguments")
      _ => Left (RejBadElimBody sig.elimName "recursive hypothesis is not a direct self-call")

    checkConsRhs : {0 vs : Scope} -> Nat -> Nat -> Nat -> Term vs -> Either RepReject ()
    checkConsRhs nCargs headVar tailVar raw = case stripWrap raw of
      Bind _ _ (Let {}) _ => Left (RejStrictnessMismatch sig.elimName "extra let binding forbidden in cons arm")
      Bind _ _ (PLet {}) _ => Left (RejStrictnessMismatch sig.elimName "extra plet binding forbidden in cons arm")
      tm => case unwindApp tm of
        (h, args) =>
          if not (isLocalIdx (nCargs + sig.sPos) h)
            then Left (RejBadElimBody sig.elimName "cons arm must directly apply step method s")
            else case drop 1 args of
              (hA :: tA :: rest) =>
                if not (isLocalIdx headVar hA && isLocalIdx tailVar tA)
                  then Left (RejBadElimBody sig.elimName "cons arm must pass (head, tail) in exact order")
                  else case (sig.stepKind, rest) of
                    (OneLayerCase, []) => Right ()
                    (InductiveStrict, [ihA]) => case stripWrap ihA of
                      TDelay {} => Left (RejStrictnessMismatch sig.elimName "strict inductive step received delayed hypothesis")
                      _ => isSelfRecOn nCargs tailVar ihA
                    (InductiveDelayed, [ihA]) => case stripWrap ihA of
                      TDelay _ _ _ inner => isSelfRecOn nCargs tailVar inner
                      _ => Left (RejStrictnessMismatch sig.elimName "delayed inductive step eagerly forced recursive call")
                    _ => Left (RejBadElimBody sig.elimName "cons arm step application arity mismatch")
              _ => Left (RejBadElimBody sig.elimName "cons arm step application arity mismatch")

discoverEliminator : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     List (Name, GlobalDef, ClosedTerm) -> Name -> NilShape -> ConsShape ->
                     Core (Either RepReject (Maybe ElimSig))
discoverEliminator pubDefs fam nilS consS =
  case scan pubDefs [] of
    Left err => pure (Left err)
    Right [] => pure (Right Nothing)
    Right [(only, gd)] => do
      True <- isProofTermTrusted (Ref EmptyFC Func only.elimName) | False => pure (Left (RejUntrustedEliminator only.elimName))
      Right () <- verifyElimBody nilS consS only gd | Left err => pure (Left err)
      pure (Right (Just only))
    Right ((a, _) :: (b, _) :: _) => pure (Left (RejAmbiguousRealization a.elimName b.elimName))
  where
    scan : List (Name, GlobalDef, ClosedTerm) -> List (ElimSig, GlobalDef) -> Either RepReject (List (ElimSig, GlobalDef))
    scan [] acc = Right (reverse acc)
    scan ((fullN, gd, ty) :: rest) acc = case classifyElimTelescope fam nilS.ctorName consS.ctorName fullN ty of
      Nothing => scan rest acc
      Just (Left rej) => Left rej
      Just (Right sig) => scan rest ((sig, gd) :: acc)

||| Discover and certify a unique owner-scoped indexed-sequence realization for
||| `tyConName` directly from the elaborated `Core.Context.Defs` and
||| `Front.Lower.Audit`.
export
discoverSequenceRep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      Name -> Core (Either RepReject (Maybe SequenceRep))
discoverSequenceRep rawTy = do
  fullT <- toFullNames rawTy
  if isJust (classifyTyConName fullT) then pure (Right Nothing) else do
    defs <- get Ctxt
    Just tdef <- lookupCtxtExact fullT defs.gamma | Nothing => pure (Right Nothing)
    TCon 2 _ _ fl [] (Just [c0, c1]) _ <- pure tdef.definition | _ => pure (Right Nothing)
    if fl.external then pure (Right Nothing) else do
      famTy <- unfoldPiSpine Env.empty tdef.type >>= toFullNames
      if not (checkFamilyKind famTy) then pure (Right Nothing) else do
        Just ownerNS <- pure (ownerOfName fullT tdef) | Nothing => pure (Left (RejNotOwnerScoped fullT))
        pubDefs <- ownerPublicPMDefs ownerNS
        Right nilS <- checkNilCtorWithTag 0 fullT c0
          | Left err =>
              if not (hasCandidateEliminator fullT pubDefs) then pure (Right Nothing)
              else case !(checkNilCtorWithTag 1 fullT c1) of
                Right sn => pure (Left (RejBadCtorTag sn.ctorName 1 0))
                Left _ => pure (Left err)
        Right consS <- checkConsCtor fullT c1
          | Left err => pure (if hasCandidateEliminator fullT pubDefs then Left err else Right Nothing)
        Right (Just _) <- discoverEliminator pubDefs fullT nilS consS
          | Left err => pure (Left err)
          | Right Nothing => pure (Right Nothing)
        okFam <- isProofTermTrusted (Ref EmptyFC (TyCon 2) fullT)
        okNil <- isProofTermTrusted (Ref EmptyFC (DataCon 0 nilS.ctorArity) nilS.ctorName)
        okCons <- isProofTermTrusted (Ref EmptyFC (DataCon 1 consS.ctorArity) consS.ctorName)
        if not (okFam && okNil && okCons) then pure (Left (RejUntrustedFamily fullT)) else do
          Right carrier <- verifyListCarrier fullT | Left err => pure (Left err)
          pure (Right (Just (MkSequenceRep fullT nilS consS carrier)))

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
      case !(discoverSequenceRep fullN) of
        Left rej => pure (Left rej)
        Right (Just rep) => case args of
          [a, _] => map (\a' => App fc (Ref fc (TyCon 1) (carrierTyCon rep)) a') <$> canonicalizeSeqType normHead a
          _ => pure (Left (RejPartialFamily fullN (length args)))
        Right Nothing => case (isPreludeList fullN, args) of
          (True, [a]) => map (\a' => App fc (Ref fc (TyCon 1) fullN) a') <$> canonicalizeSeqType normHead a
          _ => pure (Right ty)
    _ => pure (Right raw)

||| Resolve a data constructor to its certified `SequenceRep` and role when its
||| owning family lowers to `List`. Refuses malformed contracted families.
export
lookupSequenceCtor : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     Name -> Core (Either RepReject (Maybe (SequenceRep, SequenceCtorRole)))
lookupSequenceCtor rawD = do
  fullD <- toFullNames rawD
  if isJust (classifyDataCon fullD) then pure (Right Nothing) else do
    defs <- get Ctxt
    Just cdef <- lookupCtxtExact fullD defs.gamma | Nothing => pure (Right Nothing)
    DCon tag _ _ <- pure cdef.definition | _ => pure (Right Nothing)
    if tag /= 0 && tag /= 1 then pure (Right Nothing) else do
      Just rawTyCon <- pure (peelRetTyCon cdef.type) | Nothing => pure (Right Nothing)
      fullT <- toFullNames rawTyCon
      if isJust (classifyTyConName fullT) || isPreludeList fullT then pure (Right Nothing) else do
        Right (Just rep) <- discoverSequenceRep fullT
          | Left rej => pure (Left rej)
          | Right Nothing => pure (Right Nothing)
        pure (Right (map (\role => (rep, role)) (ctorRoleOf rep fullD)))
  where
    peelRetTyCon : {0 vs : Scope} -> Term vs -> Maybe Name
    peelRetTyCon (Bind _ _ (Pi {}) sc) = peelRetTyCon sc
    peelRetTyCon tm = case fst (unwindApp (stripWrap tm)) of Ref _ (TyCon _) tn => Just tn; _ => Nothing

||| Fast-path live-lowering check: if `fnName` is a verified one-layer carrier
||| identity between a certified `SequenceRep` family and `List`, return
||| `Right (Just (arity, scrutPos))`. Refuses malformed contracted families.
export
tryCarrierIdentityCall : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                         Name -> Core (Either RepReject (Maybe (Nat, Nat)))
tryCarrierIdentityCall rawFn = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact rawFn defs.gamma | Nothing => pure (Right Nothing)
  PMDef _ pmArgs body <- pure gd.definition | _ => pure (Right Nothing)
  let ar = length pmArgs
  if ar < 2 || ar > 3 then pure (Right Nothing) else do
    Just (dTn, dLen, scPos, rTn, rLen) <- pure (quickSig 0 Nothing gd.type ar) | Nothing => pure (Right Nothing)
    dFull <- toFullNames dTn; rFull <- toFullNames rTn
    let isCand : Name -> Nat -> Bool
        isCand n l = l == 2 && not (isPreludeList n) && isNothing (classifyTyConName n)
        mFam = if isPreludeList rFull && isCand dFull dLen then Just (dFull, ToCarrier)
               else if isPreludeList dFull && isCand rFull rLen then Just (rFull, FromCarrier)
               else Nothing
    case mFam of
      Nothing => pure (Right Nothing)
      Just (famN, dir) => case !(discoverSequenceRep famN) of
        Left rej => pure (Left rej)
        Right Nothing => pure (Right Nothing)
        Right (Just rep@(MkSequenceRep fam _ _ carrier)) => do
          fn <- toFullNames rawFn
          True <- isProofTermTrusted (Ref EmptyFC Func fn) | False => pure (Right Nothing)
          ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
          if not (checkIdSig fam carrier.carrierTy dir ar scPos ty) then pure (Right Nothing)
            else (\ok => Right (if ok then Just (ar, scPos) else Nothing)) <$> verifyIdBody rep fn dir ar scPos body
  where
    tyConHead : Term vs -> Maybe (Name, Nat)
    tyConHead tm = case unwindApp (stripWrap tm) of
      (Ref _ (TyCon _) tn, args) => Just (tn, length args)
      _ => Nothing

    quickSig : {0 vs : Scope} -> Nat -> Maybe (Nat, Name, Nat) -> Term vs -> Nat -> Maybe (Name, Nat, Nat, Name, Nat)
    quickSig d mSc (Bind _ _ (Pi _ rig _ dom) sc) ar =
      if isErased rig then quickSig (S d) mSc sc ar
      else if isLinear rig || isJust mSc then Nothing
      else tyConHead dom >>= \(dTn, dLen) => quickSig (S d) (Just (d, dTn, dLen)) sc ar
    quickSig d (Just (scPos, dTn, dLen)) ret ar =
      if d /= ar then Nothing else map (\(rTn, rLen) => (dTn, dLen, scPos, rTn, rLen)) (tyConHead ret)
    quickSig _ _ _ _ = Nothing

    checkIdSig : Name -> Name -> BoundaryDirection -> Nat -> Nat -> ClosedTerm -> Bool
    checkIdSig fam listTy dir ar wantSc = go 0 Nothing Nothing False
      where
        go : {0 vs : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Bool -> Term vs -> Bool
        go d mA mN gotSc (Bind _ _ (Pi _ rig _ dom) sc) =
          if isErased rig && isTypeTerm dom && isNothing mA then go (S d) (Just d) mN gotSc sc
          else if isErased rig && isNatTy dom && isNothing mN then go (S d) mA (Just d) gotSc sc
          else if not (isErased rig) && not (isLinear rig) && not gotSc && d == wantSc then
            case (dir, mA, mN) of
              (ToCarrier, Just aPos, Just nPos) => isFamilyApp fam d aPos nPos dom && go (S d) mA mN True sc
              (FromCarrier, Just aPos, Nothing) => isUnaryTyApp listTy d aPos dom && go (S d) mA mN True sc
              _ => False
          else False
        go d (Just aPos) _ True ret = d == ar && case dir of
          ToCarrier => isUnaryTyApp listTy d aPos ret
          FromCarrier => case unwindApp (stripWrap ret) of
            (Ref _ (TyCon _) tn, [argA, _]) => tn == fam && isLocalPos d aPos argA
            _ => False
        go _ _ _ _ _ = False

    verifyIdBody : {0 pmArgs : Scope} -> SequenceRep -> Name -> BoundaryDirection -> Nat -> Nat -> Body pmArgs -> Core Bool
    verifyIdBody (MkSequenceRep _ nilS consS carrier) fn dir ar scIdx body =
      case dir of
        ToCarrier => run nilS.ctorName consS.ctorName consS.ctorArity consS.headPos consS.tailPos carrier.carrierNil carrier.carrierCons
        FromCarrier => run carrier.carrierNil carrier.carrierCons 3 1 2 nilS.ctorName consS.ctorName
      where
        run : Name -> Name -> Nat -> Nat -> Nat -> Name -> Name -> Core Bool
        run srcNil srcCons srcAr srcH srcT dstNil dstCons =
          either (const False) (const True) <$> matchTwoCtorCase body scIdx srcNil srcCons srcAr srcH srcT id
            (\_, rtm => case unwindApp (stripWrap rtm) of
              (Ref _ (DataCon 0 _) outC, _) => if outC == dstNil then Right () else Left ""
              _ => Left "")
            (\_, headVar, tailVar, rtm => case stripWrap rtm of
              Bind _ _ (Let {}) _ => Left ""
              Bind _ _ (PLet {}) _ => Left ""
              tm => case unwindApp tm of
                (Ref _ (DataCon 1 _) outC, outArgs) => case (outC == dstCons, reverse outArgs) of
                  (True, outTail :: outHead :: _) =>
                    let selfOk = case unwindApp (stripWrap outTail) of
                          (Ref _ Func callee, args) => callee == fn && length args == ar && maybe False (isLocalIdx tailVar) (getAt scIdx args)
                          _ => False
                    in if isLocalIdx headVar outHead && selfOk then Right () else Left ""
                  _ => Left ""
                _ => Left "")
