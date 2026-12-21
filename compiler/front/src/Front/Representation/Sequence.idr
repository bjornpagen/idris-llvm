-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A resolved sequence declaration licenses one physical List layout. Each
||| forward still requires a saturated use of a verified conversion.
module Front.Representation.Sequence

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Directory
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
import Data.IORef
import Data.SortedMap
import Data.Maybe
import Front.Diag
import Front.Lower.Audit
import Front.Lower.State
import Front.Lower.Unify
import Front.Prims.Types
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Hash.KT128
import Idris.ProcessIdr

%default total

data ElimStepKind = OneLayerCase | InductiveStrict | InductiveDelayed

public export
data SequenceCtorRole = CtorNil | CtorCons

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
  | RejMissingCarrier Name
  | RejPartialFamily Name Nat

public export
Show RepReject where
  show (RejNotOwnerScoped n) = "family " ++ show n ++ " lacks a module-owned declaration"
  show (RejUntrustedFamily n) = "declaration " ++ show n ++ " failed transitive totality/positivity audit"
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
  show (RejMissingCarrier n) = "verified List carrier unavailable for " ++ show n
  show (RejPartialFamily n got) = "sequence family " ++ show n ++ " requires exact saturation (2 args), got " ++ show got

export total
refuseSequenceRep : FC -> RepReject -> FrontErr
refuseSequenceRep fc rej =
  refuse RefType fc ("invalid custom sequence representation: " ++ show rej)
    "satisfy the indexed-sequence representation contract or remove the malformed eliminator"

-- The erased index can sit between the two fields. Project only a saturated application.
fields : ConsShape -> List a -> Maybe (a, a)
fields s args = if length args /= s.ctorArity then Nothing
                else [| MkPair (getAt s.headPos args) (getAt s.tailPos args) |]

record ElimSig where
  constructor MkElimSig
  elimName : Name
  totalArgs, pPos, zPos, sPos, scrutPos : Nat
  stepKind : ElimStepKind

-- Only this module seals layouts after checking their declaration closure.
export
data SequenceRep : Type where
  MkSequenceRep : Name -> Name -> ConsShape -> CarrierInfo -> SequenceRep

export total
carrierTyCon : SequenceRep -> Name
carrierTyCon (MkSequenceRep _ _ _ c) = c.carrierTy

export total
isPreludeList : Name -> Bool
isPreludeList n = case splitLeaf n of
  Just ([b, a], leaf) => a.text == "Prelude" && b.text == "Basics" && leaf.text == "List"
  _ => False

export total
sequenceCtorSpec : SequenceRep -> SequenceCtorRole -> (Name, Nat, List Bool)
sequenceCtorSpec (MkSequenceRep _ _ _ c) CtorNil = (c.carrierNil, 1, [True])
sequenceCtorSpec (MkSequenceRep _ _ s c) CtorCons =
  (c.carrierCons.ctorName, s.ctorArity, map (\i => i /= s.headPos && i /= s.tailPos) [0,1,2,3])

export total
sequenceCarrierArgs : SequenceRep -> SequenceCtorRole -> List a -> Maybe (List a)
sequenceCarrierArgs _ CtorNil args = case args of [_] => Just args; _ => Nothing
sequenceCarrierArgs (MkSequenceRep _ _ consS _) CtorCons args =
  [| (\a, (h,t) => [a,h,t]) (getAt consS.aPos args) (fields consS args) |]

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
isLocalPos depth targetPos tm = case stripWrap tm of
  Local _ _ db _ => binderPos depth db == Just targetPos
  _ => False

isSuccOf : Nat -> Nat -> Term vs -> Bool
isSuccOf depth targetPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (DataCon 1 1) sn, [arg]) => classifyDataCon sn == Just DCS && isLocalPos depth targetPos arg
  _ => False

isLocalIdx : Nat -> Term vs -> Bool
isLocalIdx want tm = case stripWrap tm of Local _ _ i _ => i == want; _ => False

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
  (h, [argX]) => isLocalPos depth pPos h && checkX argX
  _ => False

sourceOf : FC -> Maybe ModuleIdent
sourceOf (MkFC (PhysicalIdrSrc m) _ _) = Just m
sourceOf (MkVirtualFC (PhysicalIdrSrc m) _ _) = Just m
sourceOf _ = Nothing
%default covering

-- Only completed transitive checks enter the lowering snapshot.
authenticate : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> ModuleIdent -> Core Digest
authenticate m = do
  seen <- seqCache <$> get LSt
  case lookup m seen.modules of
    Just (Just d) => pure d
    _ => do
      defs <- get Ctxt
      table <- coreLift (newIORef seen.modules)
      d <- installedKey defs.files defs.gamma.idents !ttcSearchDirectories table EmptyFC m
      verified <- coreLift (readIORef table)
      update LSt { seqCache->modules := verified }
      pure d

-- Include default terms, dotted patterns and both sides of aliases. A meta
-- has no declaration to authenticate, even when its argument list is empty.
typeRefs : Term vs -> Maybe (List Name)
typeRefs (Meta {}) = Nothing
typeRefs (Ref _ _ n) = Just [n]
typeRefs (Bind _ _ b sc) = [| (++) (map concat (traverse typeRefs (toList b))) (typeRefs sc) |]
typeRefs (App _ f a) = [| (++) (typeRefs f) (typeRefs a) |]
typeRefs (As _ _ x y) = [| (++) (typeRefs x) (typeRefs y) |]
typeRefs (TDelay _ _ t a) = [| (++) (typeRefs t) (typeRefs a) |]
typeRefs (TDelayed _ _ t) = typeRefs t
typeRefs (TForce _ _ t) = typeRefs t
typeRefs (Erased _ (Dotted t)) = typeRefs t
typeRefs _ = Just []

trusted : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> List Name -> Core Bool
trusted = visit NameMap.empty
  where
    visit : NameMap () -> List Name -> Core Bool
    visit _ [] = pure True
    visit seen (raw :: work) = do
      n <- toFullNames raw
      Nothing <- pure (lookup n seen) | Just _ => visit seen work
      Just gd <- lookupCtxtExact n (!(get Ctxt)).gamma | Nothing => pure False
      False <- pure (n == NS builtinNS (knownUN Kassert_total) || findSetTotal gd.flags == Just PartialOK)
        | True => pure False
      Just refs <- pure (typeRefs gd.type) | Nothing => pure False
      True <- isProofTermTrusted (Ref EmptyFC Func n) | False => pure False
      maybe (pure ()) (\m => const () <$> authenticate m) (sourceOf gd.location)
      let next = insert n () seen
      let rest = refs ++ keys (refersTo gd) ++ work
      case gd.definition of
        TCon _ _ _ fl _ cs _ => if fl.external then pure False else visit next (fromMaybe [] cs ++ rest)
        _ => visit next rest

checkFamilyKind : {0 vs : Scope} -> Term vs -> Bool
checkFamilyKind (Bind _ _ (Pi _ _ _ domA) (Bind _ _ (Pi _ _ _ domN) ret)) =
  isTypeTerm domA && isNatTy domN && isTypeTerm ret
checkFamilyKind _ = False

-- First recognize the unordered telescope. Keep layout defects as evidence
-- until a motive is found, so an unrelated tree stays an ordinary ADT.
ctor : {auto c : Ref Ctxt Defs} -> Name -> Core (Maybe (Name, Int, Nat, NatSet, ClosedTerm))
ctor raw = do
  n <- toFullNames raw
  Just gd <- lookupCtxtExact n (!(get Ctxt)).gamma | Nothing => pure Nothing
  DCon tag ar _ <- pure gd.definition | _ => pure Nothing
  ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
  pure (Just (n, tag, ar, gd.eraseArgs, ty))

emptyCase : Name -> ClosedTerm -> Bool
emptyCase f (Bind _ _ (Pi _ q _ a) t) = case unwindApp (stripWrap t) of
  (Ref _ (TyCon _) n, [x,z]) => isErased q && isTypeTerm a && n == f && isLocalPos 1 0 x && isZeroTerm z
  _ => False
emptyCase _ _ = False

stepCase : Name -> Name -> NatSet -> ClosedTerm -> Maybe (Either RepReject ConsShape)
stepCase f n erased = go 0 Nothing Nothing Nothing Nothing Nothing
  where
    go : {0 vs : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat ->
         Maybe RepReject -> Term vs -> Maybe (Either RepReject ConsShape)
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
        Nothing => if h > t || NatSet.elem h erased || NatSet.elem t erased
                     then Left (RejBadCtorTelescope n "requires runtime head then tail")
                     else Right (MkConsShape n 4 i h t)
    go _ _ _ _ _ _ _ = Nothing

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
    Just (full0, 0, 1, _, ty0) <- ctor c0 | _ => pure (Left (RejMissingCarrier fam))
    Just (full1, 1, 3, erased, ty1) <- ctor c1 | _ => pure (Left (RejMissingCarrier fam))
    pure (if isListNil listN ty0 && isListCons listN ty1 && not (any (\i => NatSet.elem i erased) [1,2])
            then Right (MkCarrierInfo listN full0 (MkConsShape full1 3 0 1 2))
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

-- Index names once, forcing lazy definitions only for the requested owner.
-- Private methods participate in uniqueness just like exported ones.
methods : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
          Namespace -> Name -> Core (List (Name, GlobalDef, ClosedTerm))
methods ns f = do
  defs <- get Ctxt
  index <- case (!(get LSt)).seqCache.owners of
    Just table => pure table
    Nothing => do
      let table = foldl add SortedMap.empty (keys defs.gamma.resolvedAs)
      update LSt { seqCache->owners := Just table }
      pure table
  scan defs (sortBy contentOrder (fromMaybe [] (lookup ns index))) []
  where
    add : SortedMap Namespace (List Name) -> Name -> SortedMap Namespace (List Name)
    add m n@(NS owner (UN (Basic _))) = insert owner (n :: fromMaybe [] (lookup owner m)) m
    add m _ = m

    motive : {0 vs : Scope} -> Nat -> List Nat -> Term vs -> Bool
    motive d as (Bind _ _ (Pi _ _ _ t) sc) =
      any (\a => isMotiveType False f d a t) as || motive (S d) (if isTypeTerm t then d :: as else as) sc
    motive _ _ _ = False

    scan : Defs -> List Name -> List (Name, GlobalDef, ClosedTerm) -> Core (List (Name, GlobalDef, ClosedTerm))
    scan _ [] acc = pure (reverse acc)
    scan defs (n :: rest) acc = do
      Just gd <- lookupCtxtExact n defs.gamma | Nothing => throw (GenericMsg EmptyFC ("missing declaration " ++ show n))
      (PMDef {}, OwnDefinition) <- pure (gd.definition, gd.belongsTo) | _ => scan defs rest acc
      ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
      scan defs rest (if motive 0 [] ty then (n,gd,ty) :: acc else acc)

total
classifyConsMethod : Name -> ConsShape -> Nat -> Nat -> Nat -> Term vs -> Maybe ElimStepKind
classifyConsMethod fam consCon depth aPos pPos
  (Bind _ _ (Pi _ rK _ dK) (Bind _ _ (Pi _ rX _ dX) (Bind _ _ (Pi _ rXs _ dXs) rest))) =
  let kP = depth; xP = S depth; xsP = S (S depth); dAfter = S (S (S depth)) in
  if not (isErased rK && isNatTy dK && not (isErased rX) && isLocalPos xP aPos dX
          && not (isErased rXs) && isFamilyApp fam xsP aPos kP dXs)
    then Nothing
    else case rest of
      Bind _ _ (Pi _ r _ ih) ret => do
        let (step, t) = case stripWrap ih of TDelayed _ _ x => (InductiveDelayed, x); _ => (InductiveStrict, ih)
        guard (not (isErased r) && isMotiveApp dAfter pPos (isLocalPos dAfter kP) (isLocalPos dAfter xsP) t)
        guard (isPCons (S dAfter) kP xP xsP ret)
        Just step
      ret => if isPCons dAfter kP xP xsP ret then Just OneLayerCase else Nothing
  where
    isPCons : Nat -> Nat -> Nat -> Nat -> Term ws -> Bool
    isPCons d kP xP xsP = isMotiveApp d pPos (isSuccOf d kP) $ \c => case unwindApp (stripWrap c) of
      (Ref _ (DataCon 1 _) cn, args) =>
        cn == consCon.ctorName && maybe False (\(h,t) => isLocalPos d xP h && isLocalPos d xsP t) (fields consCon args)
      _ => False
classifyConsMethod _ _ _ _ _ _ = Nothing

classifyElimTelescope : Name -> Name -> ConsShape -> Name -> ClosedTerm -> Maybe (Either RepReject ElimSig)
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
      else do
        a <- mA
        let next = go (S d) mA mN
        case (mP,mZ,mS,mX) of
          (Nothing,_,_,_) => if isMotiveType True fam d a dom then next (Just (d,isErased rig)) mZ mS mX sc else Nothing
          (Just (p,_),Nothing,_,_) => do
            guard (not (isErased rig) && isMotiveApp d p isZeroTerm (isNilApp d a) dom)
            next mP (Just d) mS mX sc
          (Just (p,_),_,Nothing,_) => do
            guard (not (isErased rig))
            k <- classifyConsMethod fam consCon d a p dom
            next mP mZ (Just (d,k)) mX sc
          (_,_,_,Nothing) => do
            n <- mN
            guard (not (isErased rig) && isFamilyApp fam d a n dom)
            next mP mZ mS (Just d) sc
          _ => Nothing
    go d (Just aPos) (Just nPos) (Just (pPos, pErased)) (Just zPos) (Just (sPos, kind)) (Just xPos) ret =
      if not (isMotiveApp d pPos (isLocalPos d nPos) (isLocalPos d xPos) ret) then Nothing
      else if not pErased then Just (Left (RejNonErasedMotive fnName))
      else Just (Right (MkElimSig fnName d pPos zPos sPos xPos kind))
    go _ _ _ _ _ _ _ _ = Nothing

-- Shared strict two-branch constructor CaseTree verifier (no lets, defaults, or swapped tags).
matchTwoCtorCase : {auto c : Ref Ctxt Defs} -> {0 pmArgs : Scope} ->
                   Body pmArgs -> Nat -> Name -> ConsShape -> (String -> e) ->
                   ({0 vs : Scope} -> Nat -> Term vs -> Either e ()) ->
                   ({0 vs : Scope} -> Nat -> Nat -> Nat -> Term vs -> Either e ()) -> Core (Either e ())
matchTwoCtorCase body scrutPos nilCon shape mkErr checkNil checkCons =
  walkTree body $ \leaf, tree => case tree of
    Case idx _ _ [a1, a2] =>
      if idx /= scrutPos then pure (Left (mkErr "does not scrutinize sequence parameter directly"))
      else do
        Right r1 <- checkAlt leaf a1 | Left err => pure (Left err)
        Right r2 <- checkAlt leaf a2 | Left err => pure (Left err)
        pure (if r1 /= r2 then Right () else Left (mkErr "duplicate constructor branch"))
    _ => pure (Left (mkErr "body must be a direct 2-branch constructor case without lets or defaults"))
  where
    checkAlt : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> CaseAlt' t vs -> Core (Either e Int)
    checkAlt leaf (ConCase cn tag cargs (STerm _ rhs)) = do
      fullC <- toFullNames cn
      rtm <- leafTerm leaf rhs >>= toFullNames
      let nCargs = length cargs
      if fullC == nilCon && tag == 0
        then pure (map (const tag) (checkNil nCargs rtm))
        else if fullC == shape.ctorName && tag == 1 && nCargs <= shape.ctorArity then
          let skipped = minus shape.ctorArity nCargs in
          if shape.headPos >= skipped && shape.tailPos >= skipped
            then pure (map (const tag) (checkCons nCargs (minus shape.headPos skipped) (minus shape.tailPos skipped) rtm))
            else pure (Left (mkErr "cons pattern skipped runtime field"))
        else pure (Left (mkErr ("unexpected constructor or swapped tag in arm: " ++ show fullC)))
    checkAlt _ _ = pure (Left (mkErr "non-constructor or nested case arm forbidden"))

-- No default, let, hidden recursion or change to the motive/methods.
verifyElimBody : {auto c : Ref Ctxt Defs} -> Name -> ConsShape -> ElimSig -> GlobalDef -> Core (Either RepReject ())
verifyElimBody z s sig gd = do
  PMDef _ args body <- pure gd.definition | _ => pure (Left (bad "expected a pattern definition"))
  True <- pure (length args == sig.totalArgs) | False => pure (Left (bad "wrong arity"))
  matchTwoCtorCase body sig.scrutPos z s bad
    (\n,t => if isLocalIdx (n + sig.zPos) t then Right () else Left (bad "expected base method")) step
  where
    bad : String -> RepReject
    bad = RejBadElimBody sig.elimName

    recur : Nat -> Nat -> Term vs -> Either RepReject ()
    recur n t tm = do
      (Ref _ Func fn, args) <- pure (unwindApp (stripWrap tm)) | _ => Left (bad "expected direct self-call")
      True <- pure (fn == sig.elimName && length args == sig.totalArgs) | False => Left (bad "wrong callee or arity")
      True <- pure (maybe False (isLocalIdx t) (getAt sig.scrutPos args)) | False => Left (RejNonDescendingRec fn)
      if all (\i => maybe False (isEtaLocalIdx (n + i)) (getAt i args)) [sig.pPos,sig.zPos,sig.sPos]
        then Right () else Left (bad "recursive call alters motive or methods")

    step : {0 vs : Scope} -> Nat -> Nat -> Nat -> Term vs -> Either RepReject ()
    step n h t tm = do
      (f,_ :: x :: xs :: rest) <- pure (unwindApp (stripWrap tm)) | _ => Left (bad "expected direct step application")
      True <- pure (isLocalIdx (n + sig.sPos) f && isLocalIdx h x && isLocalIdx t xs)
        | False => Left (bad "step must receive head then tail")
      case (sig.stepKind, map stripWrap rest) of
        (OneLayerCase, []) => Right ()
        (InductiveDelayed, [TDelay _ _ _ ih]) => recur n t ih
        (InductiveStrict, [TDelay {}]) => Left (RejStrictnessMismatch sig.elimName "unexpected delay")
        (InductiveStrict, [ih]) => recur n t ih
        (InductiveDelayed, [_]) => Left (RejStrictnessMismatch sig.elimName "expected delay")
        _ => Left (bad "step application arity mismatch")

export
discoverSequenceRep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      Name -> Core (Either RepReject (Maybe SequenceRep))
discoverSequenceRep raw = do
  f <- toFullNames raw
  cache <- seqCache <$> get LSt
  Nothing <- pure (lookup f cache.ordinary) | Just _ => pure (Right Nothing)
  NS ns (UN (Basic _)) <- pure f | _ => pure (Right Nothing)
  Nothing <- pure (classifyTyConName f) | _ => pure (Right Nothing)
  let owner = nsAsModuleIdent ns
  let list = nsAsModuleIdent !(mkNS ["Prelude", "Basics"])
  case (lookup owner cache.modules, lookup list cache.modules) of
    (Just (Just a), Just (Just b)) => case lookup (f,a,b) cache.layouts of
      Just (z,s,l) => pure (Right (Just (MkSequenceRep f z s l)))
      Nothing => classify f ns owner list
    _ => classify f ns owner list
  where
    ordinary : Name -> Core (Either RepReject (Maybe SequenceRep))
    ordinary f = update LSt { seqCache->ordinary $= insert f () } >> pure (Right Nothing)

    classify : Name -> Namespace -> ModuleIdent -> ModuleIdent -> Core (Either RepReject (Maybe SequenceRep))
    classify f ns owner list = do
      Just gd <- lookupCtxtExact f (!(get Ctxt)).gamma | Nothing => ordinary f
      TCon 2 _ _ fl [] (Just [c0,c1]) _ <- pure gd.definition | _ => ordinary f
      ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
      True <- pure (checkFamilyKind ty && not fl.external) | False => ordinary f
      Just x@(_,_,arity,_,_) <- ctor c0 | _ => pure (Left (RejUntrustedFamily f))
      Just y <- ctor c1 | _ => pure (Left (RejUntrustedFamily f))
      ((z,zt,1,_,ztp),(s,st,4,er,stp)) <- pure (if arity == 1 then (x,y) else (y,x))
        | _ => ordinary f
      True <- pure (emptyCase f ztp) | False => ordinary f
      Just step <- pure (stepCase f s er stp) | Nothing => ordinary f
      [(n,elim,sig)] <- methods ns f
        | [] => ordinary f
        | ((n,_,_) :: (m,_,_) :: _) => pure (Left (RejAmbiguousRealization n m))
      True <- pure (sourceOf gd.location == Just owner) | False => pure (Left (RejNotOwnerScoped f))
      True <- pure (sourceOf elim.location == Just owner) | False => pure (Left (RejNotOwnerScoped n))
      True <- pure (zt == 0) | False => pure (Left (RejBadCtorTag z zt 0))
      True <- pure (st == 1) | False => pure (Left (RejBadCtorTag s st 1))
      Right shape <- pure step | Left err => pure (Left err)
      Just (Right e) <- pure (classifyElimTelescope f z shape n sig)
        | Just (Left err) => pure (Left err)
        | Nothing => pure (Left (RejBadElimBody n "invalid motive, methods or argument order"))
      Right () <- verifyElimBody z shape e elim | Left err => pure (Left err)
      Right l <- verifyListCarrier f | Left err => pure (Left err)
      True <- trusted [f,l.carrierTy,n] | False => pure (Left (RejUntrustedEliminator n))
      a <- authenticate owner
      b <- authenticate list
      update LSt { seqCache->layouts $= insert (f,a,b) (z,shape,l) }
      pure (Right (Just (MkSequenceRep f z shape l)))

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
  Nothing <- pure (classifyDataCon fullD) | _ => pure (Right Nothing)
  Just gd <- lookupCtxtExact fullD (!(get Ctxt)).gamma | Nothing => pure (Right Nothing)
  DCon tag _ _ <- pure gd.definition | _ => pure (Right Nothing)
  True <- pure (tag == 0 || tag == 1) | False => pure (Right Nothing)
  Just f <- pure (peelRetTyCon gd.type) | Nothing => pure (Right Nothing)
  Right (Just rep@(MkSequenceRep _ z s _)) <- discoverSequenceRep f
    | Left err => pure (Left err)
    | Right Nothing => pure (Right Nothing)
  pure $ Right $ if tag == 0 && fullD == z then Just (rep,CtorNil)
                 else if tag == 1 && fullD == s.ctorName then Just (rep,CtorCons) else Nothing
  where
    peelRetTyCon : {0 vs : Scope} -> Term vs -> Maybe Name
    peelRetTyCon (Bind _ _ (Pi {}) sc) = peelRetTyCon sc
    peelRetTyCon tm = case fst (unwindApp (stripWrap tm)) of Ref _ (TyCon _) tn => Just tn; _ => Nothing

||| A conversion discharges this occurrence only. Callers cannot reuse
||| argument coordinates to peel another application.
export
data CarrierUse : Scope -> Type where
  Forward : Name -> SequenceRep -> BoundaryDirection -> Term vs -> CarrierUse vs

export total
forwarded : CarrierUse vs -> Term vs
forwarded (Forward _ _ _ x) = x

export
tryCarrierIdentityCall : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                         Name -> List (Term vs) -> Core (Either RepReject (Maybe (CarrierUse vs)))
tryCarrierIdentityCall fn actuals = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fn defs.gamma | Nothing => pure (Right Nothing)
  PMDef _ pmArgs body <- pure gd.definition | _ => pure (Right Nothing)
  let ar = length pmArgs
  if ar < 2 || ar > 3 || length actuals /= ar then pure (Right Nothing) else do
    Just (family, other, dir, pos) <- pure (candidate 0 Nothing gd.type) | Nothing => pure (Right Nothing)
    True <- isPreludeList <$> toFullNames other | False => pure (Right Nothing)
    Right (Just rep@(MkSequenceRep fam _ _ carrier)) <- discoverSequenceRep family
      | Left rej => pure (Left rej)
      | Right Nothing => pure (Right Nothing)
    Just x <- pure (getAt pos actuals) | Nothing => pure (Right Nothing)
    False <- pure (NatSet.elem pos gd.eraseArgs) | True => pure (Right Nothing)
    Just m <- pure (sourceOf gd.location) | Nothing => pure (Left (RejNotOwnerScoped fn))
    d <- authenticate m
    case lookup (fn,d) (!(get LSt)).seqCache.conversions of
      Just p => pure (Right (if p == Just pos then Just (Forward fn rep dir x) else Nothing))
      Nothing => do
        ty <- unfoldPiSpine Env.empty gd.type >>= toFullNames
        True <- pure (checkIdSig fam carrier.carrierTy dir ar pos ty) | False => pure (Right Nothing)
        Right () <- verifyIdBody rep dir ar pos body
          | Left () => update LSt { seqCache->conversions $= insert (fn,d) Nothing } >> pure (Right Nothing)
        True <- trusted [fn] | False => pure (Left (RejUntrustedFamily fn))
        update LSt { seqCache->conversions $= insert (fn,d) (Just pos) }
        pure (Right (Just (Forward fn rep dir x)))
  where
    candidate : {0 ws : Scope} -> Nat -> Maybe (Nat, Name, Nat) -> Term ws -> Maybe (Name, Name, BoundaryDirection, Nat)
    candidate d sel (Bind _ _ (Pi _ q _ dom) sc) =
      if isErased q then candidate (S d) sel sc
      else case (sel, unwindApp (stripWrap dom)) of
        (Nothing, Ref _ (TyCon _) n, args) => if isLinear q then Nothing else candidate (S d) (Just (d,n,length args)) sc
        _ => Nothing
    candidate _ (Just (pos,n,k)) ret = case (k, unwindApp (stripWrap ret)) of
      (2, Ref _ (TyCon _) m, [_]) => Just (n,m,ToCarrier,pos)
      (1, Ref _ (TyCon _) m, [_,_]) => Just (m,n,FromCarrier,pos)
      _ => Nothing
    candidate _ Nothing _ = Nothing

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

    verifyIdBody : {0 pmArgs : Scope} -> SequenceRep -> BoundaryDirection -> Nat -> Nat -> Body pmArgs -> Core (Either () ())
    verifyIdBody (MkSequenceRep _ nilS consS carrier) dir ar scIdx body =
      case dir of
        ToCarrier => run nilS consS carrier.carrierNil carrier.carrierCons
        FromCarrier => run carrier.carrierNil carrier.carrierCons nilS consS
      where
        run : Name -> ConsShape -> Name -> ConsShape -> Core (Either () ())
        run srcNil srcCons dstNil dstCons = matchTwoCtorCase body scIdx srcNil srcCons (const ())
          (\_, rhs => case unwindApp (stripWrap rhs) of
            (Ref _ (DataCon 0 _) cn, _) => if cn == dstNil then Right () else Left ()
            _ => Left ())
          (\_, h, t, rhs => do
            (Ref _ (DataCon 1 _) cn, args) <- pure (unwindApp (stripWrap rhs)) | _ => Left ()
            Just (x,xs) <- pure (fields dstCons args) | Nothing => Left ()
            (Ref _ Func callee, rec) <- pure (unwindApp (stripWrap xs)) | _ => Left ()
            if cn == dstCons.ctorName && isLocalIdx h x && callee == fn && length rec == ar
               && maybe False (isLocalIdx t) (getAt scIdx rec) then Right () else Left ())
