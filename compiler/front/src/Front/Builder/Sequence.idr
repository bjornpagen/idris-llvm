-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| General Theocharis-Brady `CertifiedRep` bridge and CheckedWorld proof closure.
module Front.Builder.Sequence

import Core.Case.CaseTree
import Core.Context
import Core.Name.Ident
import Core.Normalise.Run
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap
import Front.Diag
import Front.Lower.Env
import Front.Prims.Types
import Idris.Snapshot
import Libraries.Data.NameMap
import UOp.Types

%default total

public export data BoundaryDirection = ToCarrier | FromCarrier
public export data CallDest = DestExpr | DestTail

public export
Eq BoundaryDirection where
  ToCarrier   == ToCarrier   = True
  FromCarrier == FromCarrier = True
  _ == _ = False

public export
Eq CallDest where
  DestExpr == DestExpr = True
  DestTail == DestTail = True
  _ == _ = False

public export
data TargetArg : Type where
  SrcArg   : (srcPos : Nat) -> TargetArg
  WrapApp  : (head : Name) -> (args : List TargetArg) -> TargetArg
  ConstArg : (closed : ClosedTerm) -> TargetArg

public export
data CarrierTarget : Type where
  CarrierTyCon : (targetName : Name) -> (argMap : List TargetArg) -> CarrierTarget
  CarrierPrim  : (primTy : Ty) -> CarrierTarget

public export
record CtorMap where
  constructor MkCtorMap
  srcCtor, dstCtor     : Name
  srcTag, dstTag       : Nat
  srcErased, dstErased : List Bool
  liveFieldMap         : List (Nat, Nat)

public export
data RepKind : Type where
  CtorIso    : (ctorMaps : List CtorMap) -> RepKind
  Retraction : (crashFree : Bool) -> RepKind

public export
record RepLayout where
  constructor MkRepLayout
  familyKey            : Digest
  familyName           : Name
  familyArity          : Nat
  toFn                 : Name
  toArity, toOpIdx     : Nat
  fromFn               : Name
  fromArity, fromOpIdx : Nat
  target               : CarrierTarget
  kind                 : RepKind

export operandIndex : RepLayout -> BoundaryDirection -> Nat
operandIndex l ToCarrier   = l.toOpIdx
operandIndex l FromCarrier = l.fromOpIdx

export crossingFn : RepLayout -> BoundaryDirection -> Name
crossingFn l ToCarrier   = l.toFn
crossingFn l FromCarrier = l.fromFn

export crossingArity : RepLayout -> BoundaryDirection -> Nat
crossingArity l ToCarrier   = l.toArity
crossingArity l FromCarrier = l.fromArity

export
lookupCtorMap : RepLayout -> Name -> Maybe CtorMap
lookupCtorMap l src = case l.kind of
  Retraction _ => Nothing
  CtorIso maps => find (\m => m.srcCtor == src) maps

export
targetArgsFor : CarrierTarget -> List ClosedTerm -> Maybe (Name, List ClosedTerm)
targetArgsFor (CarrierPrim _) _ = Nothing
targetArgsFor (CarrierTyCon tn argMap) srcArgs = (tn,) <$> buildList argMap
  where
    build : TargetArg -> Maybe ClosedTerm
    buildList : List TargetArg -> Maybe (List ClosedTerm)

    build (SrcArg i)      = getAt i srcArgs
    build (ConstArg t)    = Just t
    build (WrapApp h sub) = foldl (App EmptyFC) (Ref EmptyFC (TyCon (length sub)) h) <$> buildList sub

    buildList []        = Just []
    buildList (x :: xs) = [| build x :: buildList xs |]

export isLocalIdx : Nat -> Term vs -> Bool
isLocalIdx want tm = case stripWrap tm of Local _ _ i _ => i == want; _ => False

public export
data RepReject
  = RejUntrustedFamily Name | RejBadCtorTag Name Int Int
  | RejBadCtorTelescope Name | RejOwnershipMismatch Name
  | RejBadRepBody Name | RejBadProofTerm Name | RejAmbiguousRealization Name Name
  | RejMissingCarrier Name | RejPartialFamily Name Nat

public export
Show RepReject where
  show (RejUntrustedFamily n)        = "declaration " ++ show n ++ " failed transitive totality/positivity audit"
  show (RejBadCtorTag n got exp)     = "constructor " ++ show n ++ " has tag " ++ show got ++ ", required " ++ show exp
  show (RejBadCtorTelescope n)       = "constructor " ++ show n ++ " telescope does not match carrier"
  show (RejOwnershipMismatch n)      = show n ++ " requires an unrestricted runtime operand for the carrier"
  show (RejBadRepBody n)             = "representation map " ++ show n ++ " does not match its declared layout"
  show (RejBadProofTerm n)           = "round-trip proof " ++ show n ++ " failed CheckedWorld audit"
  show (RejAmbiguousRealization a b) = "ambiguous sequence realizations: " ++ show a ++ " and " ++ show b
  show (RejMissingCarrier n)         = "verified carrier unavailable for " ++ show n
  show (RejPartialFamily n got)      = "representation family " ++ show n ++ " requires exact saturation, got " ++ show got

export
refuseSequenceRep : FC -> RepReject -> FrontErr
refuseSequenceRep fc rej = refuse RefType fc ("invalid custom representation: " ++ show rej)
  "satisfy the CertifiedRep contract or remove the malformed representation witness"

||| Structural name equality that never ignores `DN` display names or bare `Resolved`.
public export
exactNameEq : Name -> Name -> Bool
exactNameEq (NS ns1 n1) (NS ns2 n2)                  = ns1 == ns2 && exactNameEq n1 n2
exactNameEq (UN (Basic i1)) (UN (Basic i2))          = identId i1 == identId i2
exactNameEq (UN (Field i1)) (UN (Field i2))          = identId i1 == identId i2
exactNameEq (UN Underscore) (UN Underscore)          = True
exactNameEq (MN i1 k1) (MN i2 k2)                    = identId i1 == identId i2 && k1 == k2
exactNameEq (PV n1 k1) (PV n2 k2)                    = k1 == k2 && exactNameEq n1 n2
exactNameEq (DN d1 n1) (DN d2 n2)                    = identId d1 == identId d2 && exactNameEq n1 n2
exactNameEq (Nested (a1, b1) n1) (Nested (a2, b2) n2) = a1 == a2 && b1 == b2 && exactNameEq n1 n2
exactNameEq (CaseBlock n1 o1) (CaseBlock n2 o2)      = o1 == o2 && exactNameEq n1 n2
exactNameEq (WithBlock n1 o1) (WithBlock n2 o2)      = o1 == o2 && exactNameEq n1 n2
exactNameEq _ _                                      = False

public export data ClosureGrade = GradeSig | GradeBody
data SlotAudit = SlotTrusted | SlotRejected

export
data ProofClosureLedger : (0 w : CheckedWorld) -> Type where
  MkClosureLedger : SortedMap (DeclHandle w) SlotAudit -> ProofClosureLedger w

export
emptyClosureLedger : ProofClosureLedger w
emptyClosureLedger = MkClosureLedger SortedMap.empty

export
data TrustedClosure : (0 w : CheckedWorld) -> (0 roots : List (DeclHandle w)) -> Type where
  MkTrustedClosure : TrustedClosure w seeds

public export
data ClosureStep : (0 w : CheckedWorld) -> (0 seeds : List (DeclHandle w)) -> Type where
  ClosureTrusted  : ProofClosureLedger w -> TrustedClosure w seeds -> ClosureStep w seeds
  ClosureRejected : ProofClosureLedger w -> Name -> ClosureStep w seeds

mutual
  mentionsList : ClosureGrade -> List (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  mentionsList _ [] acc = acc
  mentionsList g (t :: ts) acc = mentionsTerm g t (mentionsList g ts acc)

  mentionsPi : ClosureGrade -> PiInfo (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  mentionsPi g (DefImplicit t) acc = mentionsTerm g t acc
  mentionsPi _ _ acc = acc

  mentionsBinder : ClosureGrade -> Binder (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  mentionsBinder g (Lam _ _ p t) acc  = mentionsPi g p (mentionsTerm g t acc)
  mentionsBinder g (Pi _ _ p t) acc   = mentionsPi g p (mentionsTerm g t acc)
  mentionsBinder g (PVar _ _ p t) acc = mentionsPi g p (mentionsTerm g t acc)
  mentionsBinder g (Let _ _ v t) acc  = mentionsTerm g v (mentionsTerm g t acc)
  mentionsBinder g (PLet _ _ v t) acc = mentionsTerm g v (mentionsTerm g t acc)
  mentionsBinder g (PVTy _ _ t) acc   = mentionsTerm g t acc

  mentionsTerm : ClosureGrade -> Term xs -> Maybe (NameMap ()) -> Maybe (NameMap ())
  mentionsTerm _ (Ref _ _ n) acc              = map (NameMap.insert n ()) acc
  mentionsTerm g (Bind _ _ b sc) acc          = mentionsBinder g b (mentionsTerm g sc acc)
  mentionsTerm g (App _ f a) acc              = mentionsTerm g f (mentionsTerm g a acc)
  mentionsTerm g (As _ _ a t) acc             = mentionsTerm g a (mentionsTerm g t acc)
  mentionsTerm g (TDelayed _ _ t) acc         = mentionsTerm g t acc
  mentionsTerm g (TDelay _ _ ty t) acc        = mentionsTerm g ty (mentionsTerm g t acc)
  mentionsTerm g (TForce _ _ t) acc           = mentionsTerm g t acc
  mentionsTerm GradeBody (Meta {}) _          = Nothing
  mentionsTerm GradeSig (Meta _ n _ ts) acc   = mentionsList GradeSig ts (map (NameMap.insert n ()) acc)
  mentionsTerm GradeBody (Erased {}) _        = Nothing
  mentionsTerm GradeSig (Erased _ (Dotted t)) acc = mentionsTerm GradeSig t acc
  mentionsTerm _ _ acc                        = acc

defTrusted : GlobalDef -> Bool
defTrusted gd = case gd.definition of
  PMDef {}   => case (gd.totality.isCovering, gd.totality.isTerminating) of
                  (IsCovering, IsTerminating) => isJust gd.refersToM
                  _ => False
  TCon {}    => case gd.totality.isTerminating of IsTerminating => True; _ => False
  DCon {}    => isTrustedTotal gd
  Builtin op => primIsPureTotal op && isTrustedTotal gd
  _          => False

isForbiddenHatch : Name -> Bool
isForbiddenHatch n =
  exactNameEq n (NS builtinNS (knownUN Kassert_total)) || exactNameEq n (NS builtinNS (knownUN Kassert_smaller)) ||
  case n of NS ns (UN (Basic i)) => ns == builtinNS && i.text == "assert_linear"; _ => False

resolveDepsInWorld : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> List Name -> Core (Either Name (List (DeclHandle w)))
resolveDepsInWorld w = go []
  where
    go : List (DeclHandle w) -> List Name -> Core (Either Name (List (DeclHandle w)))
    go acc [] = pure (Right (reverse acc))
    go acc (n :: ns) = do
      fullN <- toFullNames n
      if isForbiddenHatch fullN then pure (Left fullN) else do
        Just bound <- resolveBinding w fullN | Nothing => pure (Left fullN)
        case bound of
          Left (_ ** prim) => if primIsPureTotal prim then go acc ns else pure (Left fullN)
          Right (_ ** decl) => go (declarationHandle decl :: acc) ns

export signatureRefs : GlobalDef -> Maybe (List Name)
signatureRefs gd = keys <$> mentionsTerm GradeSig gd.type (Just NameMap.empty)

closureDeps : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> Name -> GlobalDef -> Core (Either Name (List (DeclHandle w)))
closureDeps w name gd = case signatureRefs gd of
  Nothing => pure (Left name)
  Just types =>
    let extras = case gd.definition of TCon _ _ _ _ mut dcs _ => mut ++ fromMaybe [] dcs; _ => []
    in resolveDepsInWorld w (map fst (refersTo gd) ++ extras ++ types)

walkClosure : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> {0 roots : List (DeclHandle w)} ->
              ProofClosureLedger w -> Nat -> List (DeclHandle w) -> SortedMap (DeclHandle w) SlotAudit -> Core (ClosureStep w roots)
walkClosure _ _ _ [] trial = pure (ClosureTrusted (MkClosureLedger trial) MkTrustedClosure)
walkClosure w ledger@(MkClosureLedger m) rem (h :: hs) trial = case SortedMap.lookup h trial of
  Just SlotTrusted => walkClosure w ledger rem hs trial
  prior => do
    (gd ** decl ** _) <- resolveHandle w h
    fullN <- toFullNames (declarationName decl)
    Nothing <- pure prior | Just _ => pure (ClosureRejected ledger fullN)
    let rej : ProofClosureLedger w = MkClosureLedger (SortedMap.insert h SlotRejected m)
    case rem of
      Z => pure (ClosureRejected ledger fullN)
      S r => do
        False <- pure (gd.isEscapeHatch || any (usesAssertion . snd) (refersTo gd) || isForbiddenHatch fullN)
          | True => pure (ClosureRejected rej fullN)
        True <- pure (defTrusted gd) | False => pure (ClosureRejected rej fullN)
        Right deps <- closureDeps w fullN gd | Left bad => pure (ClosureRejected rej bad)
        walkClosure w ledger r (deps ++ hs) (SortedMap.insert h SlotTrusted trial)

export
resolveProofTermRoots : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} -> (w : CheckedWorld) -> Term vs -> Core (Maybe (List (DeclHandle w)))
resolveProofTermRoots w tm = case keys <$> mentionsTerm GradeBody tm (Just NameMap.empty) of
  Nothing => pure Nothing
  Just ns => either (const Nothing) Just <$> resolveDepsInWorld w ns

export startProofClosure : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> ProofClosureLedger w ->
                           (roots : List (DeclHandle w)) -> Core (ClosureStep w roots)
startProofClosure w ledger@(MkClosureLedger settled) roots = walkClosure w ledger (worldSlotCount w) roots settled

||| Sealed representation certificate tied to a checked world and declaration handle.
||| Constructor is private: issued solely by `startSealRep`.
export
data CertifiedRep : (0 w : CheckedWorld) -> (0 fam : DeclHandle w) -> Type where
  MkCertifiedRep : (layout : RepLayout) -> CertifiedRep w fam

export
certifiedLayout : CertifiedRep w fam -> RepLayout
certifiedLayout (MkCertifiedRep l) = l

public export
data RepSealStep : (0 w : CheckedWorld) -> (0 fam : DeclHandle w) -> Type where
  RepNotApplicable : ProofClosureLedger w -> RepSealStep w fam
  RepSealed        : ProofClosureLedger w -> CertifiedRep w fam -> RepSealStep w fam
  RepRejected      : ProofClosureLedger w -> RepReject -> RepSealStep w fam

stripPiLets : ClosedTerm -> ClosedTerm
stripPiLets = go []
  where
    go : {0 vs : Scope} -> SubstEnv vs [] -> Term vs -> ClosedTerm
    go s (As _ _ _ p) = go s p
    go s (Bind _ _ (Let _ _ v _) sc) = go (instantiateAll s v :: s) sc
    go s tm = instantiateAll s tm

returnHead : Term vs -> Maybe Name
returnHead (Bind _ _ (Pi {}) sc) = returnHead sc
returnHead tm = case unwindApp (stripWrap tm) of (Ref _ (TyCon _) n, _) => Just n; _ => Nothing

headFunc : Term vs -> Maybe Name
headFunc tm = case unwindApp (stripWrap tm) of (Ref _ Func n, _) => Just n; _ => Nothing

export
carrierShapeOf : {0 ws : Scope} -> Nat -> Term ws -> Maybe (Name, BoundaryDirection, Nat)
carrierShapeOf ar = go 0 Nothing
  where
    headTy : Term us -> Maybe Name
    headTy tm = case unwindApp (stripWrap tm) of (Ref _ (TyCon _) n, _) => Just n; _ => Nothing

    go : {0 us : Scope} -> Nat -> Maybe (Nat, Name) -> Term us -> Maybe (Name, BoundaryDirection, Nat)
    go d hit (Bind _ _ (Pi _ r _ dom) sc) =
      if isErased r then go (S d) hit sc
      else if isLinear r || isJust hit then Nothing
      else go (S d) ((d,) <$> headTy dom) sc
    go d (Just (opIdx, domN)) ret = do
      guard (d == ar)
      retN <- headTy ret
      guard (not (exactNameEq domN retN))
      pure (domN, ToCarrier, opIdx)
    go _ Nothing _ = Nothing

compileTargetArg : Nat -> ClosedTerm -> Maybe TargetArg
compileTargetArg famAr = go []
  where
    go : List TargetArg -> ClosedTerm -> Maybe TargetArg
    go acc (As _ _ _ p) = go acc p
    go acc (App _ f a) = go [] a >>= \ta => go (ta :: acc) f
    go [] (Ref _ Bound (MN _ k)) = let i : Nat = cast k in toMaybe (i < famAr) (SrcArg i)
    go args@(_ :: _) (Ref _ (TyCon _) h) = Just (WrapApp h args)
    go args (Ref _ (DataCon _ _) h) = Just (WrapApp h args)
    go [] tm = Just (ConstArg tm)
    go _ _ = Nothing

classifyTarget : Nat -> ClosedTerm -> Maybe CarrierTarget
classifyTarget famAr dst = case unwindApp (stripWrap dst) of
  (PrimVal _ (PrT pt), []) => Just (CarrierPrim (primTypeToTy pt))
  (Ref _ (TyCon ar) tn, args) =>
    if length args == ar then CarrierTyCon tn <$> traverse (compileTargetArg famAr) args else Nothing
  _ => Nothing

scanCtor : {0 vs : Scope} -> Term vs -> Nat -> Maybe (List Bool)
scanCtor _ Z = Just []
scanCtor (Bind _ _ (Pi _ r _ _) sc) (S k) = if isLinear r then Nothing else (isErased r ::) <$> scanCtor sc k
scanCtor _ (S k) = Just (replicate (S k) False)

livePositions : List Bool -> List Nat
livePositions = go 0
  where
    go : Nat -> List Bool -> List Nat
    go _ [] = []
    go i (False :: xs) = i :: go (S i) xs
    go i (True :: xs) = go (S i) xs

flipMap : CtorMap -> CtorMap
flipMap m = MkCtorMap m.dstCtor m.srcCtor m.dstTag m.srcTag m.dstErased m.srcErased (map (\(a, b) => (b, a)) m.liveFieldMap)

verifyCtorIso : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> (famN : Name) ->
                (srcDcons, dstDcons : List Name) -> (toGd : GlobalDef) -> (toOp : Nat) ->
                (fromGd : GlobalDef) -> (fromOp : Nat) -> Core (Either RepReject (List CtorMap))
verifyCtorIso w famN srcDcons dstDcons toGd toOp fromGd fromOp =
  if length srcDcons /= length dstDcons then pure (Left (RejMissingCarrier famN)) else do
    dstInfo <- traverse loadCtor dstDcons
    Right maps <- pairCtors srcDcons (catMaybes dstInfo) | Left e => pure (Left e)
    Right () <- checkBody toGd toOp maps | Left e => pure (Left e)
    Right () <- checkBody fromGd fromOp (map flipMap maps) | Left e => pure (Left e)
    pure (Right maps)
  where
    loadCtor : Name -> Core (Maybe (Name, Int, List Bool, List Nat))
    loadCtor n = do
      Just (gd ** d) <- resolveDeclaration w n | Nothing => pure Nothing
      let DCon tag ar _ = gd.definition | _ => pure Nothing
      pure ((\e => (declarationName d, tag, e, livePositions e)) <$> scanCtor (stripPiLets gd.type) ar)

    pairCtors : List Name -> List (Name, Int, List Bool, List Nat) -> Core (Either RepReject (List CtorMap))
    pairCtors [] _ = pure (Right [])
    pairCtors (sc :: scs) dsts = do
      Just (sgd ** sd) <- resolveDeclaration w sc | Nothing => pure (Left (RejUntrustedFamily famN))
      DCon st sar _ <- pure sgd.definition | _ => pure (Left (RejBadCtorTelescope sc))
      Just sE <- pure (scanCtor (stripPiLets sgd.type) sar) | Nothing => pure (Left (RejOwnershipMismatch sc))
      let sLive = livePositions sE
          Just (dn, dt, dE, dLive) = find (\(_, _, _, dl) => length dl == length sLive) dsts
            | Nothing => pure (Left (RejBadCtorTelescope sc))
      if st /= dt then pure (Left (RejBadCtorTag sc st dt)) else do
        Right rest <- pairCtors scs (filter (\(n', _, _, _) => not (exactNameEq n' dn)) dsts) | Left e => pure (Left e)
        pure (Right (MkCtorMap !(toFullNames (declarationName sd)) !(toFullNames dn) (cast st) (cast dt) sE dE (zip sLive dLive) :: rest))

    fieldOk : Name -> Nat -> Nat -> Nat -> Term vs -> Bool
    fieldOk fnN ar opIdx sIdx rhsArg =
      isLocalIdx sIdx rhsArg || case unwindApp (stripWrap rhsArg) of
        (Ref _ Func c, rs) => exactNameEq c fnN && length rs == ar && maybe False (isLocalIdx sIdx) (getAt opIdx rs)
        _ => False

    checkBody : GlobalDef -> Nat -> List CtorMap -> Core (Either RepReject ())
    checkBody gd opIdx maps = do
      PMDef _ args body <- pure gd.definition | _ => pure (Left (RejBadRepBody gd.fullname))
      fnN <- toFullNames gd.fullname
      walkTree body $ \leaf, tree => case tree of
        Case idx _ _ alts =>
          if idx /= opIdx || length alts /= length maps then pure (Left (RejBadRepBody fnN))
          else (\oks => if all id oks then Right () else Left (RejBadRepBody fnN)) <$> traverse (checkAlt leaf (length args) fnN) alts
        _ => pure (Left (RejBadRepBody fnN))
      where
        checkAlt : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> Nat -> Name -> CaseAlt' t vs -> Core Bool
        checkAlt leaf ar fnN (ConCase cn tag cargs (STerm _ rhs)) = do
          fullC <- toFullNames cn; rtm <- leafTerm leaf rhs >>= toFullNames
          let Just m = find (\x => x.srcTag == cast tag && exactNameEq x.srcCtor fullC) maps | Nothing => pure False
              (h, rArgs) = unwindApp (stripWrap rtm)
              sAr = length m.srcErased; wAr = length m.dstErased
              argsOk = all (\(sP, dP) => maybe False (fieldOk fnN ar opIdx (minus sAr (S sP))) (getAt dP rArgs)) m.liveFieldMap
          pure $ case h of
            Ref _ (DataCon dt dar) dn => cast dt == m.dstTag && dar == wAr && exactNameEq dn m.dstCtor &&
                                         length rArgs == wAr && length cargs == sAr && argsOk
            _ => False
        checkAlt _ _ _ _ = pure False

record RepWitnessCand (0 w : CheckedWorld) where
  constructor MkRepWitness
  rwName, rwTo, rwFrom : Name
  rwTarget             : CarrierTarget
  rwProofRoots         : Maybe (List (DeclHandle w))

findWitnesses : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> Name -> Nat -> ModuleIdent -> Core (List (RepWitnessCand w))
findWitnesses w famN famAr ownerMod = moduleDeclarations w ownerMod >>= foldlC checkDecl []
  where
    peelRec : ClosedTerm -> Maybe (ClosedTerm, ClosedTerm)
    peelRec = go 0 []
      where
        go : {0 vs : Scope} -> Nat -> SubstEnv vs [] -> Term vs -> Maybe (ClosedTerm, ClosedTerm)
        go d s (Bind _ _ (Pi _ r _ dom) sc) =
          if isErased r then go (S d) (Ref EmptyFC Bound (MN (known Kx) (cast d)) :: s) sc
          else case sc of
            Bind _ _ (Pi {}) (Bind _ _ (Pi {}) (Bind _ _ (Pi {}) _)) =>
              case dom of
                Bind _ _ (Pi _ _ _ sDom) sRet =>
                  Just (instantiateAll s sDom, instantiateAll (Erased EmptyFC Placeholder :: s) sRet)
                _ => Nothing
            _ => Nothing
        go _ _ _ = Nothing

    checkDecl : List (RepWitnessCand w) -> (gd : GlobalDef ** Declaration w gd) -> Core (List (RepWitnessCand w))
    checkDecl acc (gd ** decl) = do
      let (PMDef _ _ body) = gd.definition | _ => pure acc
      let (Just recN) = returnHead (stripPiLets gd.type) | _ => pure acc
      Just (rgd ** _) <- resolveDeclaration w recN | Nothing => pure acc
      let TCon _ _ _ _ _ (Just [rc]) _ = rgd.definition | _ => pure acc
      Just (cgd ** _) <- resolveDeclaration w rc | Nothing => pure acc
      let Just (srcDom, dstRet) = peelRec (stripPiLets cgd.type) | Nothing => pure acc
      let (Ref _ (TyCon _) srcH, _) = unwindApp (stripWrap srcDom) | _ => pure acc
      True <- pure (exactNameEq srcH famN) | False => pure acc
      let (Just target) = classifyTarget famAr dstRet | Nothing => pure acc
      walkTree body $ \leaf, tree => case tree of
        STerm _ rhs => case unwindApp (stripWrap !(leafTerm leaf rhs >>= toFullNames)) of
          (Ref _ (DataCon 0 _) _, args) => case reverse args of
            (tf :: ft :: fromTm :: toTm :: _) => case (headFunc toTm, headFunc fromTm) of
              (Just toN, Just fromN) => do
                ftR <- resolveProofTermRoots w ft
                tfR <- resolveProofTermRoots w tf
                pure (MkRepWitness !(toFullNames (declarationName decl)) !(toFullNames toN) !(toFullNames fromN) target [| ftR ++ tfR |] :: acc)
              _ => pure acc
            _ => pure acc
          _ => pure acc
        _ => pure acc

export
startSealRep : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> ProofClosureLedger w ->
               (tgd : GlobalDef) -> (tdecl : Declaration w tgd) -> Core (RepSealStep w (declarationHandle tdecl))
startSealRep w ledger tgd tdecl = do
  TCon famAr _ _ fl [] (Just srcDcons) _ <- pure tgd.definition | _ => pure (RepNotApplicable ledger)
  if fl.external then pure (RepNotApplicable ledger) else do
    famN <- toFullNames (declarationName tdecl)
    case sortBy (\a, b => contentOrder a.rwName b.rwName) !(findWitnesses w famN famAr (producerModule tdecl)) of
      [] => pure (RepNotApplicable ledger)
      (a :: b :: _) => pure (RepRejected ledger (RejAmbiguousRealization a.rwName b.rwName))
      [rw] => do
        Just (toGd ** toDecl) <- resolveDeclaration w rw.rwTo | Nothing => pure (RepRejected ledger (RejBadRepBody rw.rwTo))
        Just (fromGd ** fromDecl) <- resolveDeclaration w rw.rwFrom | Nothing => pure (RepRejected ledger (RejBadRepBody rw.rwFrom))
        let (PMDef _ toArgs _, PMDef _ fromArgs _) = (toGd.definition, fromGd.definition)
              | _ => pure (RepRejected ledger (RejBadRepBody rw.rwTo))
        let toAr = length toArgs
            fromAr = length fromArgs
            toOp = minus toAr 1
            fromOp = minus fromAr 1
        Just proofRoots <- pure rw.rwProofRoots | Nothing => pure (RepRejected ledger (RejBadProofTerm rw.rwName))
        Right (kind, extra) <- (case rw.rwTarget of
          CarrierPrim _ => pure (Right (Retraction True, the (List (DeclHandle w)) []))
          CarrierTyCon dstN _ => do
            Just (dgd ** dd) <- resolveDeclaration w dstN | Nothing => pure (Left (RejMissingCarrier famN))
            case dgd.definition of
              TCon _ _ _ dfl [] (Just dstDcons) _ =>
                if dfl.external then pure (Right (Retraction False, [declarationHandle dd]))
                else case !(verifyCtorIso w famN srcDcons dstDcons toGd toOp fromGd fromOp) of
                  Right maps => pure (Right (CtorIso maps, [declarationHandle dd]))
                  Left e@(RejBadCtorTag {})       => pure (Left e)
                  Left e@(RejOwnershipMismatch {}) => pure (Left e)
                  Left _                           => pure (Right (Retraction True, [declarationHandle dd]))
              _ => pure (Right (Retraction False, [declarationHandle dd])))
          | Left err => pure (RepRejected ledger err)
        let roots = [declarationHandle tdecl, declarationHandle toDecl, declarationHandle fromDecl] ++ extra ++ proofRoots
        pure $ case !(startProofClosure w ledger roots) of
          ClosureRejected l' _ => RepRejected l' (RejUntrustedFamily famN)
          ClosureTrusted l' _  => RepSealed l' (MkCertifiedRep (MkRepLayout (producerKey tdecl) famN famAr rw.rwTo toAr toOp rw.rwFrom fromAr fromOp rw.rwTarget kind))

export indexOpts : Evaluation
indexOpts = MkEvaluation TotalDefinitions RunsAllPrimitives RemovesAs

export
layoutEquation : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> Declaration w gd -> Core (Maybe (ps : Scope ** Body ps))
layoutEquation w decl = do
  let def = declarationDef decl
  PMDef _ ps body <- pure def.definition | _ => pure Nothing
  False <- pure (unfolds !(get Ctxt) indexOpts def) | True => pure (Just (ps ** body))
  MkTotality (NotTerminating (BadCall (n :: ns))) IsCovering <- pure def.totality | _ => pure Nothing
  False <- pure (def.isEscapeHatch || isForbiddenHatch (declarationName decl) || any (usesAssertion . snd) (refersTo def)) | True => pure Nothing
  True <- pure (typeAt ps def.type) | False => pure Nothing
  True <- allM nominal (n :: ns) | False => pure Nothing
  inert <- walkTree body (\leaf, tree => case tree of STerm _ rhs => shape True <$> leafTerm leaf rhs; _ => pure False)
  pure (toMaybe inert (ps ** body))
  where
    typeAt : Scope -> Term vs -> Bool
    typeAt [] (TType {}) = True
    typeAt (_ :: ps) (Bind _ _ (Pi {}) sc) = typeAt ps sc
    typeAt _ _ = False
    nominal : Name -> Core Bool
    nominal n = maybe (pure False) (\(d ** _) => pure (case d.definition of TCon {} => not d.isEscapeHatch; _ => False)) !(resolveDeclaration w !(toFullNames n))
    shape : Bool -> Term vs -> Bool
    shape _ (Ref _ (TyCon _) _) = True
    shape _ (App _ f a) = shape True f && shape False a
    shape False (Local {}) = True
    shape False (PrimVal {}) = True
    shape _ _ = False
