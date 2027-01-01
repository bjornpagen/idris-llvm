-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| General Theocharis-Brady `CertifiedRep` bridge and CheckedWorld proof closure.
module Front.Builder.Sequence

import Core.Case.CaseTree
import Core.Context
import Core.Name.Ident
import Core.Normalise.Run
import Data.Either
import Data.List
import Data.Maybe
import Data.Nat
import Data.SortedMap
import Front.Diag
import Front.Lower.Env
import Front.Prims.Types
import Idris.Snapshot
import Libraries.Data.IntMap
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
isLocalIdx want tm = case stripWrap tm of Local _ _ i => ixNat i == want; _ => False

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

-- Index only the possible source, destination and declaration. A bucket
-- match alone proves nothing about a representation or its producer.
Candidates : CheckedWorld -> Type
Candidates w = NameMap (List (Name, ClosedTerm, DeclHandle w))

export
data ProofClosureLedger : (0 w : CheckedWorld) -> Type where
  MkClosureLedger : IntMap SlotAudit -> SortedMap ModuleIdent (Candidates w) -> ProofClosureLedger w

export
emptyClosureLedger : ProofClosureLedger w
emptyClosureLedger = MkClosureLedger IntMap.empty SortedMap.empty

public export
data ClosureStep : (0 w : CheckedWorld) -> (0 seeds : List (DeclHandle w)) -> Type where
  ClosureTrusted  : ProofClosureLedger w -> ClosureStep w seeds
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

export
resolveProofTermRoots : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} -> (w : CheckedWorld) -> Term vs -> Core (Maybe (List (DeclHandle w)))
resolveProofTermRoots w tm = case keys <$> mentionsTerm GradeBody tm (Just NameMap.empty) of
  Nothing => pure Nothing
  Just ns => either (const Nothing) Just <$> resolveDepsInWorld w ns

export startProofClosure : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> ProofClosureLedger w ->
                           (roots : List (DeclHandle w)) -> Core (ClosureStep w roots)
startProofClosure w ledger@(MkClosureLedger settled owners) roots = walk (worldSlotCount w) roots settled
  where
    walk : Nat -> List (DeclHandle w) -> IntMap SlotAudit -> Core (ClosureStep w roots)
    walk _ [] trial = pure (ClosureTrusted (MkClosureLedger trial owners))
    walk rem (h :: hs) trial = case IntMap.lookup (getSlot h) trial of
      Just SlotTrusted => walk rem hs trial
      prior => do
        (gd ** decl ** _) <- resolveHandle w h
        fullN <- toFullNames (declarationName decl)
        Nothing <- pure prior | Just _ => pure (ClosureRejected ledger fullN)
        let rej : ProofClosureLedger w = MkClosureLedger (IntMap.insert (getSlot h) SlotRejected settled) owners
        case rem of
          Z => pure (ClosureRejected ledger fullN)
          S r => do
            False <- pure (gd.isEscapeHatch || any (usesAssertion . snd) (refersTo gd) || isForbiddenHatch fullN)
              | True => pure (ClosureRejected rej fullN)
            True <- pure (defTrusted gd) | False => pure (ClosureRejected rej fullN)
            Right deps <- closureDeps w fullN gd | Left bad => pure (ClosureRejected rej bad)
            walk r (deps ++ hs) (IntMap.insert (getSlot h) SlotTrusted trial)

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

flipMap : CtorMap -> CtorMap
flipMap m = MkCtorMap m.dstCtor m.srcCtor m.dstTag m.srcTag m.dstErased m.srcErased (map (\(a, b) => (b, a)) m.liveFieldMap)

verifyCtorIso : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> (famN : Name) ->
                (srcDcons, dstDcons : List Name) -> (toGd : GlobalDef) -> (toOp : Nat) ->
                (fromGd : GlobalDef) -> (fromOp : Nat) -> Core (Either RepReject (List CtorMap))
verifyCtorIso w famN srcDcons dstDcons toGd toOp fromGd fromOp =
  if length srcDcons /= length dstDcons then pure (Left (RejMissingCarrier famN)) else do
    Right srcs <- sequence <$> traverse loadCtor srcDcons | Left e => pure (Left e)
    dsts <- rights <$> traverse loadCtor dstDcons
    Right maps <- pure (pairCtors dsts srcs) | Left e => pure (Left e)
    Right () <- checkBody toGd toOp maps | Left e => pure (Left e)
    Right () <- checkBody fromGd fromOp (map flipMap maps) | Left e => pure (Left e)
    pure (Right maps)
  where
    loadCtor : Name -> Core (Either RepReject (Name, Int, List Bool, List Nat))
    loadCtor n = do
      Just (gd ** d) <- resolveDeclaration w n | Nothing => pure (Left (RejUntrustedFamily famN))
      DCon tag ar _ <- pure gd.definition | _ => pure (Left (RejBadCtorTelescope n))
      Just erased <- pure (scanCtor (stripPiLets gd.type) ar) | Nothing => pure (Left (RejOwnershipMismatch n))
      pure (Right (!(toFullNames (declarationName d)), tag, erased, findIndices not erased))

    -- The carrier's constructors say which tags are required, in their order.
    pairCtors : (dsts, srcs : List (Name, Int, List Bool, List Nat)) -> Either RepReject (List CtorMap)
    pairCtors [] [] = Right []
    pairCtors [] ((sn, _) :: _) = Left (RejBadCtorTelescope sn)
    pairCtors ((dn, dt, dE, dLive) :: dsts) srcs = do
      let Just (sn, st, sE, sLive) = find (\(_, _, _, live) => length live == length dLive) srcs
            | Nothing => Left (RejBadCtorTelescope dn)
      if st /= dt then Left (RejBadCtorTag sn st dt) else
        (MkCtorMap sn dn (cast st) (cast dt) sE dE (zip sLive dLive) ::) <$>
          pairCtors dsts (filter (\(n, _) => not (exactNameEq n sn)) srcs)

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
              argsOk = all (\(sP, dP) => maybe False (fieldOk fnN ar opIdx sP) (getAt dP rArgs)) m.liveFieldMap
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

findWitnesses : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> ProofClosureLedger w -> Name -> Nat -> ModuleIdent ->
                Core (ProofClosureLedger w, List (RepWitnessCand w))
findWitnesses w ledger@(MkClosureLedger settled owners) famN famAr owner = do
  (next, index) <- case SortedMap.lookup owner owners of
    Just index => pure (ledger, index)
    Nothing => do
      index <- moduleDeclarations w owner >>= foldlC classify NameMap.empty
      pure (MkClosureLedger settled (SortedMap.insert owner index owners), index)
  (next,) <$> foldlC checkDecl [] (reverse (fromMaybe [] (NameMap.lookup famN index)))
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

    classify : Candidates w -> (gd : GlobalDef ** Declaration w gd) -> Core (Candidates w)
    classify acc (gd ** decl) = do
      let PMDef {} = gd.definition | _ => pure acc
      let (Just recN) = returnHead (stripPiLets gd.type) | _ => pure acc
      Just (rgd ** _) <- resolveDeclaration w recN | Nothing => pure acc
      let TCon _ _ _ _ _ (Just [rc]) _ = rgd.definition | _ => pure acc
      Just (cgd ** _) <- resolveDeclaration w rc | Nothing => pure acc
      let Just (srcDom, dstRet) = peelRec (stripPiLets cgd.type) | Nothing => pure acc
      let (Ref _ (TyCon _) srcH, _) = unwindApp (stripWrap srcDom) | _ => pure acc
      pure (NameMap.insertWith (++) srcH [(srcH, dstRet, declarationHandle decl)] acc)

    checkDecl : List (RepWitnessCand w) -> (Name, ClosedTerm, DeclHandle w) -> Core (List (RepWitnessCand w))
    checkDecl acc (srcH, dstRet, h) = do
      True <- pure (exactNameEq srcH famN) | False => pure acc
      let (Just target) = classifyTarget famAr dstRet | Nothing => pure acc
      (gd ** decl ** _) <- resolveHandle w h
      let PMDef _ _ body = gd.definition | _ => pure acc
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
    (ledger, candidates) <- findWitnesses w ledger famN famAr (producerModule tdecl)
    case sortBy (\a, b => contentOrder a.rwName b.rwName) candidates of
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
          ClosureTrusted l'    => RepSealed l' (MkCertifiedRep (MkRepLayout famN famAr rw.rwTo toAr toOp rw.rwFrom fromAr fromOp rw.rwTarget kind))

export indexOpts : Evaluation
indexOpts = MkEvaluation TotalDefinitions RunsAllPrimitives RemovesAs
