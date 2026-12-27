-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Thin consumer over the single sealed, resumable
||| `Front.Builder.{startSealSequenceRep,resumeSealSequenceRep}` issuer and
||| shared `ProofClosureLedger`. Zero duplicated validation or F×D scans.
module Front.Representation.Sequence

import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Termination
import Core.TT
import Core.TT.Binder
import Core.TT.Term
import Data.List
import Data.Maybe
import Data.SortedMap
import Decidable.Equality
import Front.Builder
import Front.Diag
import Front.Lower.Audit
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.Unify
import Front.Prims.Types
import Libraries.Data.NatSet
import Idris.Snapshot
import UOp.Types

%default total

||| Sealed sequence-to-List representation certificate tied to a checked world
||| and exact `DeclHandle w`. Issued exclusively by `Front.Builder`.
public export
SequenceRep : (0 w : CheckedWorld) -> (0 fam : DeclHandle w) -> Type
SequenceRep = CertifiedSequence

listN : Name
listN = NS basicsNS (knownUN KList)

export total
refuseSequenceRep : FC -> RepReject -> FrontErr
refuseSequenceRep fc rej =
  refuse RefType fc ("invalid custom sequence representation: " ++ show rej)
    "satisfy the indexed-sequence representation contract or remove the malformed eliminator"

%default covering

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
  if isExactListName fullN then pure (Right (case args of [a] => Just (listN, a); _ => Nothing))
  else case !(discoverSequenceCert fullN) of
    Left err => pure (Left err)
    Right Nothing => pure (Right Nothing)
    Right (Just _) => pure $ case args of
      [a, _] => Right (Just (listN, a))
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

||| Resolve a data constructor to its certified `CertifiedSequence` and role when
||| its owning family lowers to `List`. Refuses malformed contracted families.
export
data CtorProjection : (0 source : Name) -> Type where
  Project : {0 w : CheckedWorld} -> {0 fam : DeclHandle w} -> {0 source : Name} ->
            (0 rep : CertifiedSequence w fam) -> Name -> Nat -> List Bool -> CtorProjection source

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

-- A certified source must fit exactly the tag and payload of the selected sum.
export total
placeCtor : SumInfo -> (src : Name) -> Maybe (CtorProjection src) -> Maybe (CtorInfo, Name, List Bool)
placeCtor info src Nothing = do
  ci <- find (\c => c.ctorName == src) info.ctors
  Just (ci, src, ci.erasedPos)
placeCtor info src (Just (Project _ name tag mask)) = do
  guard (isExactListName info.tyName)
  ci <- getAt tag info.ctors
  let layout = if tag == 0 then [True] else [True, False, False]
  guard (ci.ctorName == name && ci.ctorId == tag && ci.ctorSum == info.sumId &&
         ci.arity == length layout && ci.erasedPos == layout && S (length ci.fieldTys) == ci.arity)
  Just (ci, src, mask)

-- Read the complete telescope once. A non-structural traversal is real work,
-- even if its domain and codomain use identical storage.
export
tryCarrierIdentityCall : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                         {auto ls : Ref LSt (LowerState world)} ->
                         (gd : GlobalDef) -> Declaration world gd -> (args : List (Term vs)) ->
                         Core (Either RepReject (Maybe (Crossing world gd args)))
tryCarrierIdentityCall gd decl args = do
  PMDef _ xs _ <- pure gd.definition | _ => pure (Right Nothing)
  let ar = length xs
  True <- pure (ar == 2 || ar == 3) | False => pure (Right Nothing)
  ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
  Just (famName, dir) <- pure (crossing ar 0 Nothing Nothing ty) | Nothing => pure (Right Nothing)
  Right (Just (certH ** cert)) <- discoverSequenceCert famName
    | Left rejection => pure (Left rejection)
    | Right Nothing => pure (Right Nothing)
  Just law <- checkCrossing gd decl args famName cert dir | Nothing => pure (Right Nothing)
  False <- pure (NatSet.elem (operandIndex dir) gd.eraseArgs) | True => pure (Left (RejOwnershipMismatch (declarationName decl)))
  True <- isProofTermTrusted (Ref EmptyFC Func (declarationName decl))
    | False => pure (Left (RejUntrustedFamily famName))
  pure (Right (Just law))
  where
    crossing : {0 ws : Scope} -> Nat -> Nat -> Maybe Nat -> Maybe Nat -> Term ws -> Maybe (Name, BoundaryDirection)
    crossing ar d a n (Bind _ _ (Pi _ rig _ dom) sc) =
      if isErased rig && isSeqTypeTerm dom && isNothing a then crossing ar (S d) (Just d) n sc
      else if isErased rig && isSeqNatTy dom && isNothing n then crossing ar (S d) a (Just d) sc
      else do
        guard (not (isErased rig || isLinear rig) && S d == ar)
        i <- a
        case n of
          Just j => do
            (Ref _ (TyCon _) f, _) <- pure (unwindApp (stripWrap dom)) | _ => Nothing
            toMaybe (isSeqFamilyApp f d i j dom && isSeqUnaryTyApp listN ar i sc) (f, ToCarrier)
          Nothing => do
            (Ref _ (TyCon _) f, [t, _]) <- pure (unwindApp (stripWrap sc)) | _ => Nothing
            toMaybe (isSeqUnaryTyApp listN d i dom && isSeqLocalPos ar i t) (f, FromCarrier)
    crossing _ _ _ _ _ = Nothing
