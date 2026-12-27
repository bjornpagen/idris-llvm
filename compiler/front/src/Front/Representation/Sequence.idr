-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A resolved sequence declaration licenses one physical List layout. Each
||| forward still requires a saturated use of a verified conversion.
module Front.Representation.Sequence

import Algebra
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
import Decidable.Equality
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

-- A method or result must return an instantiation of the motive. Merely
-- accepting a predicate as an input claims nothing. Only count definitions
-- owned by the family's own producer module.
methods : {0 world : CheckedWorld} -> {auto c : Ref Ctxt Defs} ->
          {auto ls : Ref LSt (LowerState world)} ->
          ModuleIdent -> Namespace -> Name ->
          Core (List (Name, (gd : GlobalDef ** Declaration world gd)))
methods ownerMod ns f = do
  defs <- get Ctxt
  flip mapMaybeM (sortBy contentOrder (foldlNames own [] defs.gamma.resolvedAs)) $ \n => do
    Just (Right (gd ** owner)) <- resolveBindW n | _ => pure Nothing
    let True = producerModule owner == ownerMod | False => pure Nothing
    (PMDef {}, OwnDefinition) <- pure (gd.definition, gd.belongsTo) | _ => pure Nothing
    ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
    pure (toMaybe (claims 0 [] ty) (n, (gd ** owner)))
  where
    own : List Name -> Name -> Int -> List Name
    own acc n@(NS owner (UN (Basic _))) _ = if owner == ns then n :: acc else acc
    own acc _ _ = acc

    returnsMotive : {0 vs : Scope} -> Nat -> Nat -> Term vs -> Bool
    returnsMotive d p (Bind _ _ (Pi {}) sc) = returnsMotive (S d) p sc
    returnsMotive d p t = isSeqMotiveApp d p (const True) (const True) t

    claims : {0 vs : Scope} -> Nat -> List Nat -> Term vs -> Bool
    claims d as (Bind _ _ (Pi _ _ _ t) sc) =
      (any (\a => isSeqMotiveType False f d a t) as && returnsMotive (S d) d sc) ||
      claims (S d) (if isSeqTypeTerm t then d :: as else as) sc
    claims _ _ _ = False

||| Discover and seal a `CertifiedSequence world fam` when `raw` is a
||| module-owned indexed sequence family with a unique trusted eliminator and
||| verified `Prelude.Basics.List` carrier. Unrelated ordinary families return
||| `Right Nothing`.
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
      res <- discoverUncached f
      case res of
        Right Nothing     => update LSt { seqCache $= NameMap.insert f NoSeqRep }
        Right (Just cert) => update LSt { seqCache $= NameMap.insert f (HasSeqRep cert) }
        Left _            => pure ()
      pure res
  where
    discoverUncached : Name -> Core (Either RepReject (Maybe (fam : Name ** CertifiedSequence world fam)))
    discoverUncached f = do
      NS ns (UN (Basic _)) <- pure f | _ => pure (Right Nothing)
      fam <- family f
      let Nothing = fam.kind | Just _ => pure (Right Nothing)
      if f == listN then pure (Right Nothing) else do
        Just (tgd ** tdecl) <- resolveDeclW f | Nothing => pure (Left (RejNotOwnerScoped f))
        TCon 2 _ _ fl [] (Just [c0, c1]) _ <- pure tgd.definition | _ => pure (Right Nothing)
        True <- pure (not fl.external) | False => pure (Right Nothing)
        tTy <- unfoldPiSpine Env.empty tgd.type >>= toFullNames
        Bind _ _ (Pi _ _ _ domA) (Bind _ _ (Pi _ _ _ domN) ret) <- pure tTy
          | _ => pure (Right Nothing)
        True <- pure (isSeqTypeTerm domA && isSeqNatTy domN && isSeqTypeTerm ret)
          | False => pure (Right Nothing)
        Just (gd0 ** d0) <- resolveDeclW c0 | Nothing => pure (Left (RejUntrustedFamily f))
        Just (gd1 ** d1) <- resolveDeclW c1 | Nothing => pure (Left (RejUntrustedFamily f))
        (DCon _ ar0 _, DCon _ ar1 _) <- pure (gd0.definition, gd1.definition)
          | _ => pure (Right Nothing)
        ((zgd ** zdecl), (sgd ** sdecl)) <- pure $
          if ar0 == 1 && ar1 == 4 then ((gd0 ** d0), (gd1 ** d1))
          else if ar1 == 1 && ar0 == 4 then ((gd1 ** d1), (gd0 ** d0))
          else ((gd0 ** d0), (gd1 ** d1))
        case (zgd.definition, sgd.definition) of
          (DCon _ 1 _, DCon _ 4 _) => do
            [(en, (egd ** edecl))] <- methods (producerModule tdecl) ns f
              | [] => pure (Right Nothing)
              | ((n, _) :: (m, _) :: _) => pure (Left (RejAmbiguousRealization n m))
            True <- pure (producerModule edecl == producerModule tdecl)
              | False => pure (Left (RejNotOwnerScoped en))
            Just (lgd ** ldecl) <- resolveDeclW listN | Nothing => pure (Left (RejMissingCarrier f))
            TCon 1 _ _ _ [] (Just [lc0, lc1]) _ <- pure lgd.definition
              | _ => pure (Left (RejMissingCarrier f))
            Just (lgd0 ** ld0) <- resolveDeclW lc0 | Nothing => pure (Left (RejMissingCarrier f))
            Just (lgd1 ** ld1) <- resolveDeclW lc1 | Nothing => pure (Left (RejMissingCarrier f))
            ((lnilGd ** lnilDecl), (lconsGd ** lconsDecl)) <- pure $
              case (lgd0.definition, lgd1.definition) of
                (DCon 0 1 _, DCon 1 3 _) => ((lgd0 ** ld0), (lgd1 ** ld1))
                _ => ((lgd1 ** ld1), (lgd0 ** ld0))
            case decEq (declarationName tdecl) f of
              No _ => pure (Left (RejNotOwnerScoped f))
              Yes sameFam => do
                Right (Just cert) <- sealSequenceRep tgd tdecl sameFam zgd zdecl sgd sdecl egd edecl lgd ldecl lnilGd lnilDecl lconsGd lconsDecl
                  | Left err => pure (Left err)
                  | Right Nothing => pure (Right Nothing)
                let layout = certifiedLayout cert
                zN <- toFullNames (declarationName zdecl)
                sN <- toFullNames (declarationName sdecl)
                True <- allM (isProofTermTrusted . Ref EmptyFC Func)
                          [f, zN, sN, listN, layout.carrier.carrierNil, layout.carrier.carrierCons.ctorName, en]
                  | False => pure (Left (RejUntrustedFamily f))
                pure (Right (Just (f ** cert)))
          _ => pure (Right Nothing)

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
                         (gd : GlobalDef) -> Declaration w gd -> (args : List (Term vs)) ->
                         Core (Either RepReject (Maybe (Crossing w gd args)))
tryCarrierIdentityCall gd decl args = do
  PMDef _ xs _ <- pure gd.definition | _ => pure (Right Nothing)
  let ar = length xs
  True <- pure (ar == 2 || ar == 3) | False => pure (Right Nothing)
  ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
  Just (famName, dir) <- pure (crossing ar 0 Nothing Nothing ty) | Nothing => pure (Right Nothing)
  Right (Just (certFam ** cert)) <- discoverSequenceCert famName
    | Left rejection => pure (Left rejection)
    | Right Nothing => pure (Right Nothing)
  let layout = certifiedLayout cert
  Just law <- checkCrossing gd decl args certFam layout dir | Nothing => pure (Right Nothing)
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
