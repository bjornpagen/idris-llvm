-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Thin consumer over the single sealed `Front.Builder.sealSequenceRep`
||| issuer. Zero duplicated family, eliminator, carrier, or trust validation.
module Front.Representation.Sequence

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
import Front.Builder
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

||| Sealed sequence-to-List representation certificate tied to a checked world
||| and family name. Issued exclusively by `Front.Builder.sealSequenceRep`.
public export
SequenceRep : (0 w : CheckedWorld) -> (0 fam : Name) -> Type
SequenceRep = CertifiedSequence

listN : Name
listN = NS basicsNS (knownUN KList)

export total
refuseSequenceRep : FC -> RepReject -> FrontErr
refuseSequenceRep fc rej =
  refuse RefType fc ("invalid custom sequence representation: " ++ show rej)
    "satisfy the indexed-sequence representation contract or remove the malformed eliminator"

%default covering

-- Populate `Unchecked` termination/positivity flags in `defs.gamma` prior to
-- calling the sole `Front.Builder.sealSequenceRep` issuer. Passes zero Booleans
-- or evidence into the seal.
settleUncheckedClosure : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                         {auto ls : Ref LSt (LowerState world)} -> Name -> Core ()
settleUncheckedClosure f = do
  Just (tgd ** tdecl) <- resolveDeclW f | Nothing => pure ()
  TCon 2 _ _ fl [] (Just [c0, c1]) _ <- pure tgd.definition | _ => pure ()
  True <- pure (not fl.external) | False => pure ()
  st <- get LSt
  rawDecls <- moduleDeclarations st.checkedWorld (producerModule tdecl)
  let modDecls = withWorldEq st {p = \w => List (gd : GlobalDef ** Declaration w gd)} rawDecls
      modNames = map (\(gd ** d) => declarationName d) modDecls
  traverse_ (\nm => ignore (isProofTermTrusted (Ref EmptyFC Func nm))) (f :: c0 :: c1 :: listN :: modNames)

||| Discover and cache a `CertifiedSequence world fam` strictly via the sole
||| sealed issuer `Front.Builder.sealSequenceRep`.
export
discoverSequenceCert : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
                       {auto ls : Ref LSt (LowerState world)} ->
                       Name -> Core (Either RepReject (Maybe (fam : Name ** CertifiedSequence world fam)))
discoverSequenceCert raw = do
  f <- toFullNames raw
  st0 <- get LSt
  case NameMap.lookup f st0.seqCache of
    Just NoSeqRep         => pure (Right Nothing)
    Just (HasSeqRep cert) => pure (Right (Just cert))
    Nothing => do
      fam <- family f
      case fam.kind of
        Just _  => do
          update LSt { seqCache $= NameMap.insert f NoSeqRep }
          pure (Right Nothing)
        Nothing => do
          settleUncheckedClosure f
          st1 <- get LSt
          rawRes <- sealSequenceRep st1.checkedWorld f
          let res = withWorldEq st1 {p = \w => Either RepReject (Maybe (CertifiedSequence w f))} rawRes
          case res of
            Right Nothing     => do
              update LSt { seqCache $= NameMap.insert f NoSeqRep }
              pure (Right Nothing)
            Right (Just cert) => do
              update LSt { seqCache $= NameMap.insert f (HasSeqRep (f ** cert)) }
              pure (Right (Just (f ** cert)))
            Left err => pure (Left err)

-- The outer sum and every nested element use the same saturation decision.
export
carrierArg : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
             {auto ls : Ref LSt (LowerState world)} ->
             Name -> List ClosedTerm -> Core (Either RepReject (Maybe (Name, ClosedTerm)))
carrierArg fullN args =
  if fullN == listN then pure (Right (case args of [a] => Just (listN, a); _ => Nothing))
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
  Project : {0 w : CheckedWorld} -> {0 fam : Name} -> {0 source : Name} ->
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
  guard (info.tyName == listN)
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
  Right (Just (certFam ** cert)) <- discoverSequenceCert famName
    | Left rejection => pure (Left rejection)
    | Right Nothing => pure (Right Nothing)
  Just law <- checkCrossing gd decl args certFam Refl cert dir | Nothing => pure (Right Nothing)
  False <- pure (NatSet.elem (operandIndex dir) gd.eraseArgs) | True => pure (Left (RejOwnershipMismatch (declarationName decl)))
  True <- isProofTermTrusted (Ref EmptyFC Func (declarationName decl))
    | False => pure (Left (RejUntrustedFamily certFam))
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
