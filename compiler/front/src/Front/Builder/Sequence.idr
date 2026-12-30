-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Certify the indexed family, its eliminator and their trusted declaration closure.
module Front.Builder.Sequence

import Core.Case.CaseTree
import Core.Context
import Core.Name.Ident
import Core.Normalise.Run
import Data.List
import Data.List1
import Data.List.Elem
import Data.List.HasLength
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Front.Diag
import Front.Lower.Env
import Front.Prims.Types
import Hash.KT128
import Idris.Snapshot
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Data.SortedMap
import Libraries.Data.IntMap

%default total

-- Inserting the erased length never exchanges the two live fields.
public export
data ConsOrder : Nat -> Type where
  ListOrder : ConsOrder 3
  BeforeType : ConsOrder 4
  BeforeHead : ConsOrder 4
  BeforeTail : ConsOrder 4

public export
Eq (ConsOrder ar) where
  ListOrder  == ListOrder  = True
  BeforeType == BeforeType = True
  BeforeHead == BeforeHead = True
  BeforeTail == BeforeTail = True
  _ == _ = False

public export
record ConsShape (arity : Nat) where
  constructor MkConsShape
  ctorName : Name
  order : ConsOrder arity

public export
record CarrierInfo where
  constructor MkCarrierInfo
  carrierNil : Name
  carrierCons : ConsShape 3

||| Sealed layout metadata for a certified indexed-sequence realization.
||| Constructor `Realization` is private to `Front.Builder.Sequence`.
export
data SequenceLayout : Type where
  Realization : (familyKey : Digest) -> (eliminator : Name) -> (sourceNil : Name) ->
                (sourceCons : ConsShape 4) -> (carrier : CarrierInfo) -> SequenceLayout

export
(.familyKey) : SequenceLayout -> Digest
(.familyKey) (Realization k _ _ _ _) = k

export
(.eliminator) : SequenceLayout -> Name
(.eliminator) (Realization _ e _ _ _) = e

export
(.sourceNil) : SequenceLayout -> Name
(.sourceNil) (Realization _ _ z _ _) = z

export
(.sourceCons) : SequenceLayout -> ConsShape 4
(.sourceCons) (Realization _ _ _ s _) = s

export
(.carrier) : SequenceLayout -> CarrierInfo
(.carrier) (Realization _ _ _ _ c) = c

public export
data BoundaryDirection = ToCarrier | FromCarrier

public export
Eq BoundaryDirection where
  ToCarrier   == ToCarrier   = True
  FromCarrier == FromCarrier = True
  _ == _ = False

public export
operandIndex : BoundaryDirection -> Nat
operandIndex ToCarrier = 2
operandIndex FromCarrier = 1

public export
data CallDest = DestExpr | DestTail

public export
Eq CallDest where
  DestExpr == DestExpr = True
  DestTail == DestTail = True
  _ == _ = False

export
slots : ConsOrder ar -> (Nat, Nat)
slots ListOrder  = (1,2)
slots BeforeType = (2,3)
slots BeforeHead = (2,3)
slots BeforeTail = (1,3)

export
fields : ConsOrder ar -> List a -> Maybe (a, a)
fields order args = do
  let (h,t) = slots order
  guard (length args == S t)
  [| MkPair (getAt h args) (getAt t args) |]

-- Conversion and elimination require the same two distinct arms.
export
matchTwoCtorCase : {auto c : Ref Ctxt Defs} -> {0 pmArgs : Scope} ->
                   Body pmArgs -> Nat -> Name -> ConsShape ar -> e ->
                   ({0 vs : Scope} -> Nat -> Term vs -> Either e ()) ->
                   ({0 vs : Scope} -> Nat -> Nat -> Nat -> Term vs -> Either e ()) -> Core (Either e ())
matchTwoCtorCase body scrutPos nilCon shape wrong checkNil checkCons =
  walkTree body $ \leaf, tree => case tree of
    Case idx _ _ [a1, a2] => do
      True <- pure (idx == scrutPos) | False => pure (Left wrong)
      Right r1 <- checkAlt leaf a1 | Left err => pure (Left err)
      Right r2 <- checkAlt leaf a2 | Left err => pure (Left err)
      pure (if r1 /= r2 then Right () else Left wrong)
    _ => pure (Left wrong)
  where
    checkAlt : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> CaseAlt' t vs -> Core (Either e Int)
    checkAlt leaf (ConCase cn tag cargs (STerm _ rhs)) = do
      fullC <- toFullNames cn
      rtm <- leafTerm leaf rhs >>= toFullNames
      let nCargs = length cargs
      pure $ map (const tag) $
        if fullC == nilCon && tag == 0 && nCargs == 1 then checkNil nCargs rtm
        else if fullC == shape.ctorName && tag == 1 then
          let (h,t) = slots shape.order in if nCargs == S t then checkCons nCargs h t rtm else Left wrong
        else Left wrong
    checkAlt _ _ = pure (Left wrong)

export
isLocalIdx : Nat -> Term vs -> Bool
isLocalIdx want tm = case stripWrap tm of Local _ _ i _ => i == want; _ => False

public export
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

export
seqListN : Name
seqListN = NS basicsNS (knownUN KList)

export
isSeqTypeTerm : Term vs -> Bool
isSeqTypeTerm tm = case stripWrap tm of TType _ _ => True; _ => False

export
isSeqNatTy : Term vs -> Bool
isSeqNatTy tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, []) => classifyTyConName tn == Just STNat
  _ => False

isSeqZeroTerm : Term vs -> Bool
isSeqZeroTerm tm = case stripWrap tm of
  Ref _ (DataCon 0 0) zn => classifyDataCon zn == Just DCZ
  PrimVal _ (BI 0) => True
  _ => False

export
isSeqLocalPos : Nat -> Nat -> Term vs -> Bool
isSeqLocalPos depth targetPos tm = targetPos < depth && isLocalIdx (minus depth (S targetPos)) tm

isSeqSuccOf : Nat -> Nat -> Term vs -> Bool
isSeqSuccOf depth targetPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (DataCon 1 1) sn, [arg]) => classifyDataCon sn == Just DCS && isSeqLocalPos depth targetPos arg
  _ => False

isEtaLocalIdxSeq : Nat -> Term vs -> Bool
isEtaLocalIdxSeq want = peel 0
  where
    checkArgs : {0 ws : Scope} -> Nat -> List (Term ws) -> Bool
    checkArgs Z     []        = True
    checkArgs (S k) (a :: as) = isLocalIdx k a && checkArgs k as
    checkArgs _     _         = False

    peel : {0 ws : Scope} -> Nat -> Term ws -> Bool
    peel d (As _ _ _ p)           = peel d p
    peel d (Bind _ _ (Lam {}) sc) = peel (S d) sc
    peel d tm = let (h, args) = unwindApp tm in isLocalIdx (want + d) h && checkArgs d args

export
isSeqFamilyApp : Name -> Nat -> Nat -> Nat -> Term vs -> Bool
isSeqFamilyApp fam depth aPos idxPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [argA, argN]) => tn == fam && isSeqLocalPos depth aPos argA && isSeqLocalPos depth idxPos argN
  _ => False

export
isSeqUnaryTyApp : Name -> Nat -> Nat -> Term vs -> Bool
isSeqUnaryTyApp tyCon depth aPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [argA]) => tn == tyCon && isSeqLocalPos depth aPos argA
  _ => False

export
carrierShapeOf : {0 ws : Scope} -> Nat -> Term ws -> Maybe (Name, BoundaryDirection, Nat)
carrierShapeOf ar = go 0 Nothing Nothing
  where
    go : {0 us : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Term us -> Maybe (Name, BoundaryDirection, Nat)
    go d a n (Bind _ _ (Pi _ rig _ dom) sc) =
      if isErased rig && isSeqTypeTerm dom && isNothing a then go (S d) (Just d) n sc
      else if isErased rig && isSeqNatTy dom && isNothing n then go (S d) a (Just d) sc
      else do
        guard (not (isErased rig || isLinear rig) && S d == ar)
        i <- a
        case n of
          Just j => do
            (Ref _ (TyCon _) f, _) <- pure (unwindApp (stripWrap dom)) | _ => Nothing
            toMaybe (isSeqFamilyApp f d i j dom && isSeqUnaryTyApp seqListN ar i sc) (f, ToCarrier, i)
          Nothing => do
            (Ref _ (TyCon _) f, [t, _]) <- pure (unwindApp (stripWrap sc)) | _ => Nothing
            toMaybe (isSeqUnaryTyApp seqListN d i dom && isSeqLocalPos ar i t) (f, FromCarrier, i)
    go _ _ _ _ = Nothing

export
isSeqMotiveApp : Nat -> Nat -> (Term vs -> Bool) -> (Term vs -> Bool) -> Term vs -> Bool
isSeqMotiveApp depth pPos checkK checkX tm = case unwindApp (stripWrap tm) of
  (h, [argK, argX]) => isSeqLocalPos depth pPos h && checkK argK && checkX argX
  _ => False

export
isSeqMotiveType : Bool -> Name -> Nat -> Nat -> Term vs -> Bool
isSeqMotiveType reqErasedK fam depth aPos (Bind _ _ (Pi _ rigK _ domK) (Bind _ _ (Pi _ _ _ domX) ret)) =
  (not reqErasedK || isErased rigK) && isSeqNatTy domK && isSeqFamilyApp fam (S depth) aPos depth domX && isSeqTypeTerm ret
isSeqMotiveType _ _ _ _ _ = False

seqEmptyCase : Name -> ClosedTerm -> Bool
seqEmptyCase f (Bind _ _ (Pi _ q _ a) t) = case unwindApp (stripWrap t) of
  (Ref _ (TyCon _) n, [x, z]) => isErased q && isSeqTypeTerm a && n == f && isSeqLocalPos 1 0 x && isSeqZeroTerm z
  _ => False
seqEmptyCase _ _ = False

seqStepCase : Name -> Name -> NatSet -> ClosedTerm -> Maybe (Either RepReject (ConsShape 4))
seqStepCase f n erased = go 0 Nothing Nothing Nothing Nothing Nothing
  where
    go : {0 vs : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat ->
         Maybe RepReject -> Term vs -> Maybe (Either RepReject (ConsShape 4))
    go d a k h t err (Bind _ _ (Pi _ q _ dom) sc) =
      let field = if isLinear q then Just (RejOwnershipMismatch n) else err in
      if isSeqTypeTerm dom && isErased q && isNothing a then go (S d) (Just d) k h t err sc
      else if isSeqNatTy dom && isNothing k then go (S d) a (Just d) h t (if isErased q then err else Just (RejRetainedIndex n)) sc
      else do
        i <- a
        guard (not (isErased q))
        if isSeqLocalPos d i dom && isNothing h then go (S d) a k (Just d) t field sc
          else if isNothing t && maybe False (\j => isSeqFamilyApp f d i j dom) k then go (S d) a k h (Just d) field sc
          else Nothing
    go 4 (Just i) (Just j) (Just h) (Just t) err ret = do
      (Ref _ (TyCon _) fam, [x, s]) <- pure (unwindApp (stripWrap ret)) | _ => Nothing
      guard (fam == f && isSeqLocalPos 4 i x && isSeqSuccOf 4 j s)
      Just $ case err of
        Just e => Left e
        Nothing => if NatSet.elem h erased || NatSet.elem t erased then Left (RejBadCtorTelescope n)
          else case (i, j, h, t) of
            (1, 0, 2, 3) => Right (MkConsShape n BeforeType)
            (0, 1, 2, 3) => Right (MkConsShape n BeforeHead)
            (0, 2, 1, 3) => Right (MkConsShape n BeforeTail)
            _ => Left (RejBadCtorTelescope n)
    go _ _ _ _ _ _ _ = Nothing

record SeqElimSig where
  constructor MkSeqElimSig
  elimName : Name
  totalArgs, pPos, zPos, sPos, scrutPos : Nat
  stepMethod : (Nat, ElimStepKind)

seqClassifyConsMethod : Name -> ConsShape 4 -> Nat -> Nat -> Nat -> Term vs -> Maybe (Nat, ElimStepKind)
seqClassifyConsMethod fam consCon depth aPos pPos = go depth Nothing Nothing Nothing Nothing
  where
    isPCons : Nat -> Nat -> Nat -> Nat -> Term ws -> Bool
    isPCons d kP xP xsP = isSeqMotiveApp d pPos (isSeqSuccOf d kP) $ \c => case unwindApp (stripWrap c) of
      (Ref _ (DataCon 1 4) cn, args) =>
        cn == consCon.ctorName && maybe False (\(h, t) => isSeqLocalPos d xP h && isSeqLocalPos d xsP t) (fields consCon.order args)
      _ => False

    go : {0 ws : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat -> Maybe ElimStepKind ->
         Term ws -> Maybe (Nat, ElimStepKind)
    go d k h t ih (Bind _ _ (Pi _ r _ dom) sc) =
      if isErased r then if isNothing k && isSeqNatTy dom then go (S d) (Just d) h t ih sc else Nothing
      else if isLinear r then Nothing
      else if isNothing h && isSeqLocalPos d aPos dom then go (S d) k (Just d) t ih sc
      else do
        i <- k
        if isNothing t && isSeqFamilyApp fam d aPos i dom then go (S d) k h (Just d) ih sc else do
          j <- t
          (kind, ty) <- case stripWrap dom of
                          TDelayed _ LLazy x => Just (InductiveDelayed, x)
                          TDelayed {}        => Nothing
                          _                  => Just (InductiveStrict, dom)
          guard (isNothing ih && isSeqMotiveApp d pPos (isSeqLocalPos d i) (isSeqLocalPos d j) ty)
          go (S d) k h t (Just kind) sc
    go d (Just k) (Just h) (Just t) ih ret =
      toMaybe (isPCons d k h t ret) (minus h depth, fromMaybe OneLayerCase ih)
    go _ _ _ _ _ _ = Nothing

seqClassifyElimTelescope : Name -> Name -> ConsShape 4 -> Name -> ClosedTerm -> Either RepReject SeqElimSig
seqClassifyElimTelescope fam nilCon consCon fnName ty =
  fromMaybe (Left (RejBadElimBody fnName)) (go 0 Nothing Nothing Nothing Nothing Nothing Nothing ty)
  where
    isNilApp : Nat -> Nat -> Term vs -> Bool
    isNilApp d aPos t = case unwindApp (stripWrap t) of
      (Ref _ (DataCon 0 1) cn, [argA]) => cn == nilCon && isSeqLocalPos d aPos argA
      _ => False

    go : {0 vs : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe (Nat, Bool) ->
         Maybe Nat -> Maybe (Nat, (Nat, ElimStepKind)) -> Maybe Nat -> Term vs -> Maybe (Either RepReject SeqElimSig)
    go d mA mN mP mZ mS mX (Bind _ _ (Pi _ rig _ dom) sc) =
      if isErased rig && isSeqTypeTerm dom && isNothing mA then go (S d) (Just d) mN mP mZ mS mX sc
      else if isErased rig && isSeqNatTy dom && isNothing mN then go (S d) mA (Just d) mP mZ mS mX sc
      else do
        a <- mA
        if isNothing mP && isSeqMotiveType True fam d a dom then go (S d) mA mN (Just (d, isErased rig)) mZ mS mX sc else do
          guard (not (isErased rig || isLinear rig))
          if isNothing mX && maybe False (\n => isSeqFamilyApp fam d a n dom) mN then go (S d) mA mN mP mZ mS (Just d) sc else do
            (p, _) <- mP
            if isNothing mZ && isSeqMotiveApp d p isSeqZeroTerm (isNilApp d a) dom then go (S d) mA mN mP (Just d) mS mX sc else do
              guard (isNothing mS)
              k <- seqClassifyConsMethod fam consCon d a p dom
              go (S d) mA mN mP mZ (Just (d, k)) mX sc
    go d (Just aPos) (Just nPos) (Just (pPos, pErased)) (Just zPos) (Just (sPos, kind)) (Just xPos) ret =
      if not (isSeqMotiveApp d pPos (isSeqLocalPos d nPos) (isSeqLocalPos d xPos) ret) then Nothing
      else if not pErased then Just (Left (RejNonErasedMotive fnName))
      else Just (Right (MkSeqElimSig fnName d pPos zPos sPos xPos kind))
    go _ _ _ _ _ _ _ _ = Nothing

seqVerifyElimBody : {auto c : Ref Ctxt Defs} -> Name -> ConsShape 4 -> SeqElimSig -> GlobalDef -> Core (Either RepReject ())
seqVerifyElimBody z s sig gd = do
  PMDef _ args body <- pure gd.definition | _ => pure (Left bad)
  True <- pure (length args == sig.totalArgs) | False => pure (Left bad)
  matchTwoCtorCase body sig.scrutPos z s bad
    (\n, t => if isLocalIdx (n + sig.zPos) t then Right () else Left bad) step
  where
    bad : RepReject
    bad = RejBadElimBody sig.elimName

    recur : Nat -> Nat -> Term vs -> Either RepReject ()
    recur n t tm = do
      (Ref _ Func fn, args) <- pure (unwindApp (stripWrap tm)) | _ => Left bad
      True <- pure (fn == sig.elimName && length args == sig.totalArgs) | False => Left bad
      True <- pure (maybe False (isLocalIdx t) (getAt sig.scrutPos args)) | False => Left (RejNonDescendingRec fn)
      if all (\i => maybe False (isEtaLocalIdxSeq (n + i)) (getAt i args)) [sig.pPos, sig.zPos, sig.sPos]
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
        (InductiveDelayed, [TDelay _ (MkDelaying LLazy _) _ ih]) => recur n t ih
        (InductiveDelayed, [TDelay {}]) => Left (RejStrictnessMismatch sig.elimName)
        (InductiveStrict, [TDelay {}]) => Left (RejStrictnessMismatch sig.elimName)
        (InductiveStrict, [ih]) => recur n t ih
        (InductiveDelayed, [_]) => Left (RejStrictnessMismatch sig.elimName)
        _ => Left bad

verifySeqListCarrier : Name -> GlobalDef -> GlobalDef -> GlobalDef -> Name -> Name -> Name -> Name -> ClosedTerm -> ClosedTerm -> Either RepReject CarrierInfo
verifySeqListCarrier fam lgd lnilGd lconsGd c0 c1 full0 full1 lnilTy lconsTy = do
  let bad : Either RepReject CarrierInfo = Left (RejMissingCarrier fam)
  TCon 1 _ _ fl [] (Just [_, _]) _ <- pure lgd.definition | _ => bad
  False <- pure fl.external | True => bad
  DCon 0 1 _ <- pure lnilGd.definition | _ => bad
  DCon 1 3 _ <- pure lconsGd.definition | _ => bad
  Bind _ _ (Pi _ q _ dom) end <- pure lnilTy | _ => bad
  Bind _ _ (Pi _ rA _ dA) (Bind _ _ (Pi _ rH _ dH) (Bind _ _ (Pi _ rT _ dT) ret)) <- pure lconsTy | _ => bad
  let owned : Nat -> RigCount -> Bool = \i, r => not (isErased r || isLinear r || NatSet.elem i lconsGd.eraseArgs)
  if ((full0 == c0 && full1 == c1) || (full0 == c1 && full1 == c0))
     && isErased q && isSeqTypeTerm dom && isSeqUnaryTyApp seqListN 1 0 end
     && isErased rA && isSeqTypeTerm dA
     && owned 1 rH && isSeqLocalPos 1 0 dH
     && owned 2 rT && isSeqUnaryTyApp seqListN 2 0 dT
     && isSeqUnaryTyApp seqListN 3 0 ret
    then Right (MkCarrierInfo full0 (MkConsShape full1 ListOrder))
    else bad

||| Exact structural check for `Prelude.Basics.List` (never ignores `DN` display names).
public export
isExactListName : Name -> Bool
isExactListName (NS ns (UN (Basic idn))) = ns == basicsNS && identId idn == identId (known KList)
isExactListName _ = False

public export
isListDecl : Declaration w gd -> Bool
isListDecl = isExactListName . declarationName

||| Sealed witness tying a `Name` to the exact resolved `Declaration w gd` in `CheckedWorld w`.
export
data NamedDecl : (0 w : CheckedWorld) -> (0 nm : Name) ->
                 {0 gd : GlobalDef} -> (0 decl : Declaration w gd) -> Type where
  MkNamedDecl : NamedDecl w nm decl

||| Sealed sequence-to-List representation certificate tied to a checked world
||| and exact declaration handle (`DeclHandle w`, never display-name `Eq`).
||| Constructor is private: issued solely by `startSealSequenceRep`.
export
data CertifiedSequence : (0 w : CheckedWorld) -> (0 fam : DeclHandle w) -> Type where
  MkCertifiedSequence : (layout : SequenceLayout) -> CertifiedSequence w fam

export
certifiedLayout : CertifiedSequence w fam -> SequenceLayout
certifiedLayout (MkCertifiedSequence l) = l

-- Structurally peel outer `As` and `Let` bindings on a declaration's type
-- telescope (total, zero fuel).
stripPiLets : ClosedTerm -> ClosedTerm
stripPiLets = go []
  where
    go : {0 vs : Scope} -> SubstEnv vs [] -> Term vs -> ClosedTerm
    go σ@_ (As _ _ _ p) = go σ p
    go σ@_ (Bind _ _ (Let _ _ val _) sc) = go (instantiateAll σ val :: σ) sc
    go σ@_ tm = instantiateAll σ tm

seqReturnsMotive : {0 vs : Scope} -> Nat -> Nat -> Term vs -> Bool
seqReturnsMotive d p (Bind _ _ (Pi {}) sc) = seqReturnsMotive (S d) p sc
seqReturnsMotive d p t = isSeqMotiveApp d p (const True) (const True) t

seqClaims : {0 vs : Scope} -> Name -> Nat -> List Nat -> Term vs -> Bool
seqClaims f d as (Bind _ _ (Pi _ _ _ t) sc) =
  (any (\a => isSeqMotiveType False f d a t) as && seqReturnsMotive (S d) d sc) ||
  seqClaims f (S d) (if isSeqTypeTerm t then d :: as else as) sc
seqClaims _ _ _ _ = False

-- Root proofs cannot contain an unresolved or erased term. A declaration's
-- type may contain either, so its signature scan follows their dependencies.
public export
data ClosureGrade = GradeSig | GradeBody

data SlotAudit = SlotTrusted | SlotRejected

||| Structural name equality that NEVER ignores `DN` display names and NEVER
||| treats bare session-local `Resolved` context indices as declaration identity.
public export
exactNameEq : Name -> Name -> Bool
exactNameEq (NS ns1 n1) (NS ns2 n2) = ns1 == ns2 && exactNameEq n1 n2
exactNameEq (UN (Basic i1)) (UN (Basic i2)) = identId i1 == identId i2
exactNameEq (UN (Field i1)) (UN (Field i2)) = identId i1 == identId i2
exactNameEq (UN Underscore) (UN Underscore) = True
exactNameEq (MN i1 k1) (MN i2 k2) = identId i1 == identId i2 && k1 == k2
exactNameEq (PV n1 k1) (PV n2 k2) = k1 == k2 && exactNameEq n1 n2
exactNameEq (DN d1 n1) (DN d2 n2) = identId d1 == identId d2 && exactNameEq n1 n2
exactNameEq (Nested (a1, b1) n1) (Nested (a2, b2) n2) = a1 == a2 && b1 == b2 && exactNameEq n1 n2
exactNameEq (CaseBlock n1 o1) (CaseBlock n2 o2) = o1 == o2 && exactNameEq n1 n2
exactNameEq (WithBlock n1 o1) (WithBlock n2 o2) = o1 == o2 && exactNameEq n1 n2
exactNameEq _ _ = False

||| World-indexed settled proof-closure ledger keyed strictly by `DeclHandle w`.
||| Constructor is private: tentative cycle nodes are NEVER committed until every
||| reachable edge succeeds. No mutable `defs.gamma` context indices enter here.
export
data ProofClosureLedger : (0 w : CheckedWorld) -> Type where
  MkClosureLedger : SortedMap (DeclHandle w) SlotAudit -> ProofClosureLedger w

export
emptyClosureLedger : ProofClosureLedger w
emptyClosureLedger = MkClosureLedger SortedMap.empty

||| Sealed witness that every reachable body and signature dependency of `roots`
||| is total, covering, strictly positive, and escape-hatch-free in `w`.
export
data TrustedClosure : (0 w : CheckedWorld) -> (0 roots : List (DeclHandle w)) -> Type where
  MkTrustedClosure : TrustedClosure w seeds

public export
data ClosureStep : (0 w : CheckedWorld) -> (0 seeds : List (DeclHandle w)) -> Type where
  ClosureTrusted  : ProofClosureLedger w -> TrustedClosure w seeds -> ClosureStep w seeds
  ClosureRejected : ProofClosureLedger w -> Name -> ClosureStep w seeds

mutual
  seqMentionsList : ClosureGrade -> List (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  seqMentionsList _   []        acc = acc
  seqMentionsList src (t :: ts) acc = seqMentionsTerm src t (seqMentionsList src ts acc)

  seqMentionsPiInfo : ClosureGrade -> PiInfo (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  seqMentionsPiInfo src (DefImplicit t) acc = seqMentionsTerm src t acc
  seqMentionsPiInfo _   _               acc = acc

  seqMentionsBinder : ClosureGrade -> Binder (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  seqMentionsBinder src (Lam _ _ pi ty)  acc = seqMentionsPiInfo src pi (seqMentionsTerm src ty acc)
  seqMentionsBinder src (Let _ _ v ty)   acc = seqMentionsTerm src v (seqMentionsTerm src ty acc)
  seqMentionsBinder src (Pi _ _ pi ty)   acc = seqMentionsPiInfo src pi (seqMentionsTerm src ty acc)
  seqMentionsBinder src (PVar _ _ pi ty) acc = seqMentionsPiInfo src pi (seqMentionsTerm src ty acc)
  seqMentionsBinder src (PLet _ _ v ty)  acc = seqMentionsTerm src v (seqMentionsTerm src ty acc)
  seqMentionsBinder src (PVTy _ _ ty)    acc = seqMentionsTerm src ty acc

  seqMentionsErased : ClosureGrade -> WhyErased (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  seqMentionsErased src (Dotted t) acc = seqMentionsTerm src t acc
  seqMentionsErased _   _          acc = acc

  seqMentionsTerm : ClosureGrade -> Term xs -> Maybe (NameMap ()) -> Maybe (NameMap ())
  seqMentionsTerm _   (Ref _ _ n)       acc = map (NameMap.insert n ()) acc
  seqMentionsTerm src (Bind _ _ b sc)   acc = seqMentionsBinder src b (seqMentionsTerm src sc acc)
  seqMentionsTerm src (App _ f a)       acc = seqMentionsTerm src f (seqMentionsTerm src a acc)
  seqMentionsTerm src (As _ _ a t)      acc = seqMentionsTerm src a (seqMentionsTerm src t acc)
  seqMentionsTerm src (TDelayed _ _ t)  acc = seqMentionsTerm src t acc
  seqMentionsTerm src (TDelay _ _ ty t) acc = seqMentionsTerm src ty (seqMentionsTerm src t acc)
  seqMentionsTerm src (TForce _ _ t)    acc = seqMentionsTerm src t acc
  seqMentionsTerm src (Meta _ n _ ts)   acc = case src of
    GradeBody => Nothing
    GradeSig  => seqMentionsList src ts (map (NameMap.insert n ()) acc)
  seqMentionsTerm src (Erased _ what)   acc = case src of
    GradeBody => Nothing
    GradeSig  => seqMentionsErased src what acc
  seqMentionsTerm _   (Local {})        acc = acc
  seqMentionsTerm _   (PrimVal {})      acc = acc
  seqMentionsTerm _   (TType {})        acc = acc

seqMentions : ClosureGrade -> Term vs -> Maybe (NameMap ())
seqMentions src tm = seqMentionsTerm src tm (Just NameMap.empty)

-- `Idris.Snapshot.loadRoot` settles `totality.isTerminating` on `TCon`, `DCon`,
-- and `PMDef` before freezing `CheckedWorld`; residual `Unchecked` fails closed.
seqCheckDefStatus : GlobalDef -> Bool
seqCheckDefStatus gd = case gd.definition of
  PMDef {} => case (gd.totality.isCovering, gd.refersToM, gd.totality.isTerminating) of
    (IsCovering, Just _, IsTerminating) => True
    _ => False
  TCon {} => case gd.totality.isTerminating of
    IsTerminating => True
    _ => False
  DCon {} => isTrustedTotal gd
  Builtin op => primIsPureTotal op && isTrustedTotal gd
  _ => False

rejectOnly : ProofClosureLedger w -> DeclHandle w -> ProofClosureLedger w
rejectOnly (MkClosureLedger settled) h = MkClosureLedger (SortedMap.insert h SlotRejected settled)

isForbiddenHatchName : Name -> Bool
isForbiddenHatchName n =
  exactNameEq n (NS builtinNS (knownUN Kassert_total)) ||
  exactNameEq n (NS builtinNS (knownUN Kassert_smaller)) ||
  (case n of
     NS ns (UN (Basic ident)) => ns == builtinNS && ident.text == "assert_linear"
     _ => False)

||| Resolve every dependency name strictly through `CheckedWorld`'s `resolveBinding`,
||| handling BOTH its explicit primitive side and its checked declaration side.
resolveDepsInWorld : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> List Name ->
                     Core (Either Name (List (DeclHandle w)))
resolveDepsInWorld w = go []
  where
    go : List (DeclHandle w) -> List Name -> Core (Either Name (List (DeclHandle w)))
    go acc [] = pure (Right (reverse acc))
    go acc (n :: ns) = do
      fullN <- toFullNames n
      if isForbiddenHatchName fullN then pure (Left fullN) else do
        Just bound <- resolveBinding w fullN | Nothing => pure (Left fullN)
        case bound of
          Left (_ ** prim) =>
            if primIsPureTotal prim then go acc ns else pure (Left fullN)
          Right (_ ** decl) =>
            go (declarationHandle decl :: acc) ns

-- Local admission and proof closure both visit every signature reference,
-- including defaults and dotted terms absent from the runtime call graph.
export
signatureRefs : GlobalDef -> Maybe (List Name)
signatureRefs gd = keys <$> seqMentions GradeSig gd.type

closureDeps : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> Name -> GlobalDef ->
              Core (Either Name (List (DeclHandle w)))
closureDeps w name gd = case signatureRefs gd of
  Nothing => pure (Left name)
  Just types =>
    let tconExtras = case gd.definition of
          TCon _ _ _ _ mut (Just dcs) _ => mut ++ dcs
          TCon _ _ _ _ mut Nothing _    => mut
          _ => []
    in resolveDepsInWorld w (map fst (refersTo gd) ++ tconExtras ++ types)

-- The trial map starts at the settled map and gains one entry per newly
-- visited slot. A back edge skips that entry. Only an empty worklist can
-- commit the trial, so a later rejection invalidates the whole pending cycle.
walkClosure : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> {0 roots : List (DeclHandle w)} ->
              ProofClosureLedger w -> Nat -> List (DeclHandle w) ->
              SortedMap (DeclHandle w) SlotAudit -> Core (ClosureStep w roots)
walkClosure _ _ _ [] trial = pure (ClosureTrusted (MkClosureLedger trial) MkTrustedClosure)
walkClosure w ledger rem (h :: hs) trial = case SortedMap.lookup h trial of
  Just SlotTrusted => walkClosure w ledger rem hs trial
  prior => do
    (gd ** decl ** _) <- resolveHandle w h
    fullN <- toFullNames (declarationName decl)
    Nothing <- pure prior | Just _ => pure (ClosureRejected ledger fullN)
    case rem of
      Z => pure (ClosureRejected ledger fullN)
      S r => do
        False <- pure (gd.isEscapeHatch || any (usesAssertion . snd) (refersTo gd) || isForbiddenHatchName fullN)
          | True => pure (ClosureRejected (rejectOnly ledger h) fullN)
        True <- pure (seqCheckDefStatus gd)
          | False => pure (ClosureRejected (rejectOnly ledger h) fullN)
        Right deps <- closureDeps w fullN gd
          | Left bad => pure (ClosureRejected (rejectOnly ledger h) bad)
        walkClosure w ledger r (deps ++ hs) (SortedMap.insert h SlotTrusted trial)

||| Extract checked `DeclHandle w` roots from a proof term via `resolveBinding w`.
||| Returns `Nothing` if any referenced name is unresolved, an untrusted primitive,
||| or contains `Meta`/`Erased` in body position.
export
resolveProofTermRoots : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> ClosedTerm ->
                        Core (Maybe (List (DeclHandle w)))
resolveProofTermRoots w tm = case keys <$> seqMentions GradeBody tm of
  Nothing => pure Nothing
  Just ns => do
    Right hs <- resolveDepsInWorld w ns | Left _ => pure Nothing
    pure (Just hs)

||| Start the sole world-indexed synchronous proof-closure audit.
export
startProofClosure : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) ->
                    ProofClosureLedger w -> (roots : List (DeclHandle w)) ->
                    Core (ClosureStep w roots)
startProofClosure w ledger@(MkClosureLedger settled) roots =
  walkClosure w ledger (worldSlotCount w) roots settled

public export
data SeqSealStep : (0 w : CheckedWorld) -> (0 fam : DeclHandle w) -> Type where
  SeqNotApplicable : ProofClosureLedger w -> SeqSealStep w fam
  SeqSealed        : ProofClosureLedger w -> CertifiedSequence w fam -> SeqSealStep w fam
  SeqRejected      : ProofClosureLedger w -> RepReject -> SeqSealStep w fam

wrapSeqClosure : {0 w : CheckedWorld} -> {0 fam : DeclHandle w} -> {0 roots : List (DeclHandle w)} ->
                 Digest -> Name -> Name -> ConsShape 4 -> CarrierInfo -> Name ->
                 ClosureStep w roots -> SeqSealStep w fam
wrapSeqClosure fk en z shape carrier _ (ClosureTrusted ledger' _) =
  SeqSealed ledger' (MkCertifiedSequence (Realization fk en z shape carrier))
wrapSeqClosure _ _ _ _ _ f (ClosureRejected ledger' _) =
  SeqRejected ledger' (RejUntrustedFamily f)

||| Sole issuer of `CertifiedSequence`: resolves constructors, ALL owner-module
||| eliminator candidates, `Prelude.Basics.List` carrier, and the shared
||| `ProofClosureLedger` strictly from `(w, tdecl)`. Unrelated ordinary families
||| return `SeqNotApplicable` with 0 proof-closure visits.
export
startSealSequenceRep : {auto c : Ref Ctxt Defs} ->
                       (w : CheckedWorld) -> ProofClosureLedger w ->
                       (tgd : GlobalDef) -> (tdecl : Declaration w tgd) ->
                       Core (SeqSealStep w (declarationHandle tdecl))
startSealSequenceRep w ledger tgd tdecl = do
  f <- toFullNames (declarationName tdecl)
  NS ns (UN (Basic _)) <- pure f | _ => pure (SeqNotApplicable ledger)
  if isExactListName f || isJust (classifyTyConName f) then pure (SeqNotApplicable ledger) else do
    TCon 2 _ _ fl [] (Just [rawC0, rawC1]) _ <- pure tgd.definition | _ => pure (SeqNotApplicable ledger)
    if fl.external then pure (SeqNotApplicable ledger) else do
      tTy <- toFullNames (stripPiLets tgd.type)
      Bind _ _ (Pi _ _ _ domA) (Bind _ _ (Pi _ _ _ domN) ret) <- pure tTy | _ => pure (SeqNotApplicable ledger)
      True <- pure (isSeqTypeTerm domA && isSeqNatTy domN && isSeqTypeTerm ret) | False => pure (SeqNotApplicable ledger)
      c0 <- toFullNames rawC0
      c1 <- toFullNames rawC1
      Just (gd0 ** d0) <- resolveDeclaration w c0 | Nothing => pure (SeqRejected ledger (RejUntrustedFamily f))
      Just (gd1 ** d1) <- resolveDeclaration w c1 | Nothing => pure (SeqRejected ledger (RejUntrustedFamily f))
      (DCon _ ar0 _, DCon _ ar1 _) <- pure (gd0.definition, gd1.definition) | _ => pure (SeqNotApplicable ledger)
      let ((zgd ** zdecl), (sgd ** sdecl)) : ((gd : GlobalDef ** Declaration w gd), (gd : GlobalDef ** Declaration w gd)) =
            if ar0 == 1 && ar1 == 4 then ((gd0 ** d0), (gd1 ** d1))
            else if ar1 == 1 && ar0 == 4 then ((gd1 ** d1), (gd0 ** d0))
            else ((gd0 ** d0), (gd1 ** d1))
      (DCon zt 1 _, DCon st 4 _) <- pure (zgd.definition, sgd.definition) | _ => pure (SeqNotApplicable ledger)
      z <- toFullNames (declarationName zdecl)
      s <- toFullNames (declarationName sdecl)
      zTy <- toFullNames (stripPiLets zgd.type)
      sTy <- toFullNames (stripPiLets sgd.type)
      True <- pure (seqEmptyCase f zTy) | False => pure (SeqNotApplicable ledger)
      Just step <- pure (seqStepCase f s sgd.eraseArgs sTy) | Nothing => pure (SeqNotApplicable ledger)
      modDecls <- moduleDeclarations w (producerModule tdecl)
      candidates <- findMethods (producerModule tdecl) f modDecls
      case sortBy (\a, b => contentOrder (fst a) (fst b)) candidates of
        [] => pure (SeqNotApplicable ledger)
        ((n1, _) :: (n2, _) :: _) => pure (SeqRejected ledger (RejAmbiguousRealization n1 n2))
        [(en, (egd ** (edecl, eTy)))] => do
          True <- pure (producerModule edecl == producerModule tdecl) | False => pure (SeqRejected ledger (RejNotOwnerScoped en))
          True <- pure (zt == 0) | False => pure (SeqRejected ledger (RejBadCtorTag z zt 0))
          True <- pure (st == 1) | False => pure (SeqRejected ledger (RejBadCtorTag s st 1))
          Right shape <- pure step | Left err => pure (SeqRejected ledger err)
          Right sig <- pure (seqClassifyElimTelescope f z shape en eTy) | Left err => pure (SeqRejected ledger err)
          Right () <- seqVerifyElimBody z shape sig egd | Left err => pure (SeqRejected ledger err)
          Just (lgd ** ldecl) <- resolveDeclaration w seqListN | Nothing => pure (SeqRejected ledger (RejMissingCarrier f))
          True <- pure (isListDecl ldecl) | False => pure (SeqRejected ledger (RejMissingCarrier f))
          TCon 1 _ _ _ [] (Just [rawLC0, rawLC1]) _ <- pure lgd.definition | _ => pure (SeqRejected ledger (RejMissingCarrier f))
          lc0 <- toFullNames rawLC0
          lc1 <- toFullNames rawLC1
          Just (lgd0 ** ld0) <- resolveDeclaration w lc0 | Nothing => pure (SeqRejected ledger (RejMissingCarrier f))
          Just (lgd1 ** ld1) <- resolveDeclaration w lc1 | Nothing => pure (SeqRejected ledger (RejMissingCarrier f))
          let ((lnilGd ** lnilDecl), (lconsGd ** lconsDecl)) : ((gd : GlobalDef ** Declaration w gd), (gd : GlobalDef ** Declaration w gd)) =
                case (lgd0.definition, lgd1.definition) of
                  (DCon 0 1 _, DCon 1 3 _) => ((lgd0 ** ld0), (lgd1 ** ld1))
                  _ => ((lgd1 ** ld1), (lgd0 ** ld0))
          lnilN <- toFullNames (declarationName lnilDecl)
          lconsN <- toFullNames (declarationName lconsDecl)
          lnilTy <- toFullNames (stripPiLets lnilGd.type)
          lconsTy <- toFullNames (stripPiLets lconsGd.type)
          Right carrier <- pure (verifySeqListCarrier f lgd lnilGd lconsGd lc0 lc1 lnilN lconsN lnilTy lconsTy)
            | Left err => pure (SeqRejected ledger err)
          let roots = [declarationHandle tdecl, declarationHandle zdecl, declarationHandle sdecl,
                       declarationHandle ldecl, declarationHandle lnilDecl, declarationHandle lconsDecl,
                       declarationHandle edecl]
          clStep <- startProofClosure w ledger roots
          pure (wrapSeqClosure (producerKey tdecl) en z shape carrier f clStep)
  where
    findMethods : ModuleIdent -> Name -> List (gd : GlobalDef ** Declaration w gd) ->
                  Core (List (Name, (gd : GlobalDef ** (Declaration w gd, ClosedTerm))))
    findMethods _ _ [] = pure []
    findMethods ownerMod f ((gd ** edecl) :: rest) = do
      en <- toFullNames (declarationName edecl)
      tl <- findMethods ownerMod f rest
      case en of
        NS _ (UN (Basic _)) =>
          if producerModule edecl == ownerMod
            then case (gd.definition, gd.belongsTo) of
              (PMDef {}, OwnDefinition) => do
                eTy <- toFullNames (stripPiLets gd.type)
                pure (if seqClaims f 0 [] eTy then (en, (gd ** (edecl, eTy))) :: tl else tl)
              _ => pure tl
            else pure tl
        _ => pure tl

-- Every actual computation over indices uses this policy.
export
indexOpts : Evaluation
indexOpts = MkEvaluation TotalDefinitions RunsAllPrimitives RemovesAs

-- A declaration may describe a nonpositive carrier without calling it.
-- Such an equation supplies a layout only when its sole leaf is a type
-- constructor spine. No function (including the alias itself) can occur.
export
layoutEquation : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) ->
                 Declaration w gd -> Core (Maybe (ps : Scope ** Body ps))
layoutEquation w decl = do
  let def = declarationDef decl
  PMDef _ ps body <- pure def.definition | _ => pure Nothing
  False <- pure (unfolds !(get Ctxt) indexOpts def) | True => pure (Just (ps ** body))
  MkTotality (NotTerminating (BadCall (n :: ns))) IsCovering <- pure def.totality
    | _ => pure Nothing
  False <- pure (def.isEscapeHatch || isForbiddenHatchName (declarationName decl) ||
                 any (usesAssertion . snd) (refersTo def)) | True => pure Nothing
  True <- pure (typeAt ps def.type) | False => pure Nothing
  True <- allM nominal (n :: ns) | False => pure Nothing
  inert <- walkTree body (\leaf, tree => case tree of
    STerm _ rhs => shape True <$> leafTerm leaf rhs
    _ => pure False)
  pure (toMaybe inert (ps ** body))
  where
    typeAt : Scope -> Term vs -> Bool
    typeAt [] (TType {}) = True
    typeAt (_ :: ps) (Bind _ _ (Pi {}) sc) = typeAt ps sc
    typeAt _ _ = False

    nominal : Name -> Core Bool
    nominal n = do
      Just (d ** _) <- resolveDeclaration w !(toFullNames n) | Nothing => pure False
      pure (case d.definition of TCon {} => not d.isEscapeHatch; _ => False)

    shape : Bool -> Term vs -> Bool
    shape _ (Ref _ (TyCon _) _) = True
    shape _ (App _ f a) = shape True f && shape False a
    shape False (Local {}) = True
    shape False (PrimVal {}) = True
    shape _ _ = False

||| Resolve a `Name` directly to its checked `Declaration w gd`.
export
resolveNamedDecl : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> (nm : Name) ->
                   Core (Maybe (gd : GlobalDef ** decl : Declaration w gd ** NamedDecl w nm decl))
resolveNamedDecl w nm = do
  full <- toFullNames nm
  Just (gd ** decl) <- resolveDeclaration w full | Nothing => pure Nothing
  pure (Just (gd ** decl ** MkNamedDecl))
