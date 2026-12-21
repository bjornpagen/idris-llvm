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
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.String
import Front.Diag
import Front.Lower.Env
import Front.Lower.RelParam
import Front.Lower.State
import Front.Lower.Types
import Front.Lower.Unify
import Front.Prims.Hooks
import Front.Prims.Types
import Front.Representation.Sequence
import Libraries.Data.IntMap
import Data.SortedMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import System.File
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Types

%default covering

collectTyFnLeaves : {0 t : Scoped} -> {0 vs : Scope} -> FC -> Leaves t -> LocalEnv vs ->
                    List ClosedTerm -> CaseTree' t vs -> Core (List ClosedTerm)
collectTyFnLeaves fc leaf lenv extra (STerm _ rhs) = do
  tm0 <- leafTerm leaf rhs
  let tm = replace {p = Term} (appendNilRightNeutral vs) tm0
  pure [foldl (\acc, a => App fc acc a) (substStaticEnv lenv tm) extra]
collectTyFnLeaves fc leaf lenv extra (Case _ _ _ alts) =
  concat <$> traverse goAlt alts
  where
    goAlt : CaseAlt' t vs -> Core (List ClosedTerm)
    goAlt (ConCase _ _ cargs sc) =
      collectTyFnLeaves fc leaf (prependErased cargs lenv) extra sc
    goAlt (DelayCase _ _ sc) =
      collectTyFnLeaves fc leaf (LCons VErased (LCons VErased lenv)) extra sc
    goAlt (ConstCase _ sc) = collectTyFnLeaves fc leaf lenv extra sc
    goAlt (DefaultCase sc) = collectTyFnLeaves fc leaf lenv extra sc
collectTyFnLeaves _ _ _ _ _ = pure []

mentionsFnName : Name -> Term vs -> Bool
mentionsFnName target (Ref _ Func n)            = n == target
mentionsFnName target (App _ f a)               = mentionsFnName target f || mentionsFnName target a
mentionsFnName target (Bind _ _ (Pi _ _ _ d) s) = mentionsFnName target d || mentionsFnName target s
mentionsFnName target (TDelayed _ _ t)          = mentionsFnName target t
mentionsFnName _ _                              = False

dedupTys : List Ty -> List Ty
dedupTys = go []
  where
    go : List Ty -> List Ty -> List Ty
    go acc []        = let rev = reverse acc in filter (== TUnit) rev ++ filter (/= TUnit) rev
    go acc (t :: ts) = if elem t acc then go acc ts else go (t :: acc) ts

typeArgPositions : {0 vs : Scope} -> Nat -> Term vs -> NatSet
typeArgPositions i (Bind _ _ (Pi _ _ _ (TType _ _)) sc) = NatSet.insert i (typeArgPositions (S i) sc)
typeArgPositions i (Bind _ _ (Pi {}) sc)                = typeArgPositions (S i) sc
typeArgPositions _ _                                    = NatSet.empty

||| Reject non-regular recursive data types whose constructor instantiates the
||| type constructor at strictly larger arguments.
checkNonRegularData : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} ->
                      {auto ls : Ref LSt LowerState} ->
                      FC -> Name -> NatSet -> List Name -> Core (Either FrontErr ())
checkNonRegularData _ _ _ [] = pure (Right ())
checkNonRegularData fc tyN paramPos (cn :: cns) = do
  defs <- get Ctxt
  fullC <- toFullNames cn
  Just cdef <- lookupCtxtExact fullC defs.gamma | Nothing => checkNonRegularData fc tyN paramPos cns
  cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
  case checkCtor [] 0 (peelRetArgs 0 cTy) cTy of
    Just msg => pure (Left (refuse RefPolymorphism fc msg
                  "keep recursive data type parameters regular instead of growing them"))
    Nothing  => checkNonRegularData fc tyN paramPos cns
  where
    peelRetArgs : {vs : Scope} -> Nat -> Term vs -> List (Nat, Maybe Nat)
    peelRetArgs d (Bind _ nm (Pi {}) sc) = peelRetArgs {vs = nm :: vs} (S d) sc
    peelRetArgs d retTm =
      let (_, rArgs) = unwindApp retTm
      in zipWith (\i, a => (i, case a of Local _ _ k _ => Just (minus (minus d 1) k); _ => Nothing)) [0 .. length rArgs] rArgs

    stripIdx : List Char -> List Char
    stripIdx [] = []; stripIdx ('[' :: cs) = stripIdx (drop 1 (dropWhile (/= ']') cs)); stripIdx (c :: cs) = c :: stripIdx cs

    mentionsSnoc : {0 ws : Scope} -> Term ws -> Bool
    mentionsSnoc (Ref _ _ n) = classifyDataCon n == Just DCSnoc
    mentionsSnoc (App _ f x) = mentionsSnoc f || mentionsSnoc x
    mentionsSnoc _           = False

    checkArgs : {vs : Scope} -> Nat -> List (Nat, Maybe Nat) -> Nat -> List (Term vs) -> Maybe String
    checkArgs _ _ _ [] = Nothing
    checkArgs depth retBinds idx (a :: as) =
      let growsParam = case lookup idx retBinds of
                         Just (Just bPos) => termSize a > 1 && bPos < depth && elem (minus (minus depth 1) bPos) (freeIndicesTerm 0 a)
                         _ => False
      in if growsParam
           then let s = pack (stripIdx (unpack (show a))) in
                if mentionsSnoc a then Just ("non-regular recursive type " ++ show tyN ++ " has a shape whose rank no analysis fixes: " ++ s)
                else if NatSet.elem idx paramPos then Just ("non-regular recursive data type " ++ show tyN ++ " grows parameter to " ++ s)
                else checkArgs depth retBinds (S idx) as
           else checkArgs depth retBinds (S idx) as

    findGrowth : {vs : Scope} -> Nat -> List (Nat, Maybe Nat) -> Term vs -> Maybe String
    findGrowth depth retBinds tm@(App {}) = case unwindApp tm of
      (Ref _ (TyCon _) tn, args) => if tn == tyN then checkArgs depth retBinds 0 args else head' (mapMaybe (findGrowth depth retBinds) args)
      (h, args) => findGrowth depth retBinds h <|> head' (mapMaybe (findGrowth depth retBinds) args)
    findGrowth depth retBinds (Bind _ nm (Pi _ rig _ dom) sc) =
      (if isErased rig then Nothing else findGrowth depth retBinds dom) <|> findGrowth {vs = nm :: vs} (S depth) retBinds sc
    findGrowth _ _ _ = Nothing

    checkCtor : (vs : Scope) -> Nat -> List (Nat, Maybe Nat) -> Term vs -> Maybe String
    checkCtor vs d retBinds (Bind _ nm (Pi _ rig _ dom) sc) =
      (if isErased rig then Nothing else findGrowth {vs} d retBinds dom) <|> checkCtor (nm :: vs) (S d) retBinds sc
    checkCtor _ _ _ _ = Nothing

||| Union arms are unique by lowered type. Different instantiations of Pair,
||| for example, share both a constructor name and a tag.
public export
unionMember : Ty -> SumInfo -> Maybe CtorInfo
unionMember ty info =
  let fields = if ty == TUnit then [] else [ty]
  in find (\ci => ci.fieldTys == fields) info.ctors

grows : TypeArguments -> TypeArguments -> Bool
grows before after = go False before after
  where
    go : Bool -> TypeArguments -> TypeArguments -> Bool
    go larger [] [] = larger
    go larger (x :: xs) (y :: ys) =
      if x == y then go larger xs ys else properSubterm x y && go True xs ys
    go _ _ _ = False

-- An input container can hold a tree whose children use the same
-- container at a larger type. The first embedding records that change.
-- Only another extension of that very chain witnesses repeated growth.
-- Exact cycles have already closed through the reserved layout.
visitLayout : TypeArguments -> List LayoutVisit -> Maybe LayoutVisit
visitLayout args = walk (Initial args)
  where
    walk : LayoutVisit -> List LayoutVisit -> Maybe LayoutVisit
    walk visit [] = Just visit
    walk visit (Initial old :: rest) =
      walk (if grows old args then Extended args else visit) rest
    walk visit (Extended old :: rest) =
      if grows old args then Nothing else walk visit rest

-- A linear receipt consumes its World. MkIORes stores an unrestricted
-- result, so the surviving value has no claim on exclusive storage.
-- Keep that distinction until the parameter and its layout agree.
data Representation = Whole Ty | Receipt Ty | Mixed Ty

total
physical : Representation -> Ty
physical (Whole t) = t
physical (Receipt t) = t
physical (Mixed t) = t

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
mergeRep (Receipt t) (Receipt _) _ _ = Common (Receipt t) (\_, eq => case eq of Refl impossible)
mergeRep x _ _ _ = Common (Mixed (physical x)) (\_, eq => case eq of Refl impossible)

total
agreement : (x : Representation) -> (xs : List Representation) -> Agreement (x :: xs)
agreement x [] = Common x (\_, eq => [sym eq])
agreement x (y :: xs) = case agreement y xs of
  Separate => Separate
  Common rep same => case decEqTy (physical x) (physical rep) of
    No _ => Separate
    Yes eq => mergeRep x rep eq same

total
parameter : RigCount -> Representation -> (Ty, OwnershipMode)
parameter q (Whole t) = (t, if isLinear q && isManagedTy t then Unique else Owned)
parameter _ (Receipt t) = (t, Owned)
parameter _ (Mixed t) = (t, Owned)

total
0 uniqueSource : (q : RigCount) -> (rep : Representation) ->
                 snd (parameter q rep) = Unique ->
                 (rep = Whole (physical rep), isLinear q && isManagedTy (physical rep) = True)
uniqueSource _ (Receipt _) Refl impossible
uniqueSource _ (Mixed _) Refl impossible
uniqueSource q (Whole t) eq with (isLinear q && isManagedTy t) proof check
  _ | True = (Refl, Refl)
  _ | False = case eq of Refl impossible

-- Check whether a closed type-function application pattern in a constructor's
-- return type (e.g. `KnotTy k` in `SKnot`) has at least one branch that can
-- match the concrete scrutinee argument `val`.
closedPatArg : Term vs -> ClosedTerm
closedPatArg tm =
  case freeIndicesTerm 0 tm of
    [] => case tm of
      Ref fc nt n => Ref fc nt n
      PrimVal fc c => PrimVal fc c
      TType fc u => TType fc u
      App fc f a => App fc (closedPatArg f) (closedPatArg a)
      As _ _ _ p => closedPatArg p
      Erased _ (Dotted p) => closedPatArg p
      _ => Erased EmptyFC Placeholder
    _ => Erased EmptyFC Placeholder

mutual
  leafMatchesVal : ClosedTerm -> ClosedTerm -> Bool
  leafMatchesVal rawP rawV = case (stripWrap rawP, stripWrap rawV) of
    (Erased _ _, _) => True
    (_, Erased _ _) => True
    (PrimVal _ c1, PrimVal _ c2) => c1 == c2
    (PrimVal _ _, Ref _ (TyCon _) _) => False
    (Ref _ (TyCon _) _, PrimVal _ _) => False
    (TDelayed _ r1 a, TDelayed _ r2 b) => if r1 == r2 then leafMatchesVal a b else compatible r1 r2
    (pat, val) => case (unwindApp pat, unwindApp val) of
      ((Ref _ (TyCon _) pn, pArgs), (Ref _ (TyCon _) vn, vArgs)) =>
        pn == vn && length pArgs == length vArgs && listMatches pArgs vArgs
      ((Ref _ (DataCon ptag _) _, pArgs), (Ref _ (DataCon vtag _) _, vArgs)) =>
        ptag == vtag && length pArgs == length vArgs && listMatches pArgs vArgs
      ((Ref _ (TyCon _) _, _), (Ref _ (DataCon _ _) _, _)) => False
      ((Ref _ (DataCon _ _) _, _), (Ref _ (TyCon _) _, _)) => False
      ((Ref _ (TyCon _) _, _), (Bind _ _ (Pi {}) _, _)) => False
      ((Bind _ _ (Pi {}) _, _), (Ref _ (TyCon _) _, _)) => False
      _ => True

  listMatches : List ClosedTerm -> List ClosedTerm -> Bool
  listMatches [] [] = True
  listMatches (p :: ps) (v :: vs) = leafMatchesVal p v && listMatches ps vs
  listMatches _ _ = True

tyFnPatternsMatch : {auto c : Ref Ctxt Defs} -> FC -> NatSet -> List ClosedTerm -> ClosedTerm -> Core Bool
tyFnPatternsMatch fc paramPos tyArgs = peel
  where
    checkOne : {0 vs : Scope} -> Term vs -> ClosedTerm -> Core Bool
    checkList : {0 vs : Scope} -> List (Term vs) -> List ClosedTerm -> Core Bool

    checkOne rawP rawV = case (stripWrap rawP, stripWrap rawV) of
      (_, Erased _ _) => pure True
      (pat, val) => do
        val' <- normaliseHead val
        let (ph, pArgs) = unwindApp pat
            (vh, vArgs) = unwindApp val'
        case ph of
          Ref _ Func fn => do
            fullN <- toFullNames fn; defs <- get Ctxt
            Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure True
            case gdef.definition of
              PMDef _ pmArgs body =>
                if length pArgs < length pmArgs then pure True else do
                  let (pAs, extra) = splitAt (length pmArgs) (map closedPatArg pArgs)
                      toVal = \a => case a of Erased _ _ => VErased; _ => VStatic a
                  Just env0 <- pure (prependLocalsExact pmArgs (map toVal pAs) LNil) | Nothing => pure True
                  let initEnv : LocalEnv pmArgs = replace {p = LocalEnv} (appendNilRightNeutral pmArgs) env0
                  leaves <- walkTree body (\leaf, tree => collectTyFnLeaves fc leaf initEnv extra tree)
                  leavesFull <- traverse (\t => normaliseHead t >>= toFullNames) leaves
                  pure (isNil leavesFull || any (mentionsFnName fullN) leavesFull || any (\lf => leafMatchesVal lf val') leavesFull)
              _ => pure True
          Ref _ (TyCon _) pn => case vh of
            Ref _ (TyCon _) vn => if pn == vn && length pArgs == length vArgs then checkList pArgs vArgs else pure False
            _ => pure True
          Ref _ (DataCon ptag _) _ => case vh of
            Ref _ (DataCon vtag _) _ => if ptag == vtag && length pArgs == length vArgs then checkList pArgs vArgs else pure False
            _ => pure True
          _ => pure True

    checkList [] [] = pure True
    checkList (p :: ps) (v :: vs) = do
      okP <- checkOne p v
      if okP then checkList ps vs else pure False
    checkList _ _ = pure True

    goArgs : {0 vs : Scope} -> Nat -> List (Term vs) -> Core Bool
    goArgs _ [] = pure True
    goArgs idx (rArg :: rest) =
      if NatSet.elem idx paramPos
        then case getAt idx tyArgs of
               Just val => do
                 okArg <- checkOne rArg val
                 if okArg then goArgs (S idx) rest else pure False
               Nothing => goArgs (S idx) rest
        else goArgs (S idx) rest

    peel : {0 vs : Scope} -> Term vs -> Core Bool
    peel (Bind _ _ (Pi {}) sc) = peel sc
    peel tm                    = goArgs 0 (snd (unwindApp (stripWrap tm)))

normHeadIn : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
normHeadIn env raw = case getFn raw of
  Ref _ Func _ => normaliseIn env raw
  Meta {}      => normaliseIn env raw
  _            => toFullNames raw

cachedLookup : {auto ls : Ref LSt LowerState} ->
               (LowerState -> NameMap a) ->
               ((NameMap a -> NameMap a) -> LowerState -> LowerState) ->
               Name -> Core a -> Core a
cachedLookup getMap updMap key compute = do
  st <- get LSt
  case NameMap.lookup key (getMap st) of
    Just cached => pure cached
    Nothing => do
      res <- compute
      update LSt (updMap (NameMap.insert key res))
      pure res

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

isUnitAt : {auto c : Ref Ctxt Defs} -> Maybe Nat -> (a -> ClosedTerm) -> List a -> Core Bool
isUnitAt Nothing _ _ = pure True
isUnitAt (Just i) toCl xs = maybe (pure False) (isUnitTokenType . toCl) (getAt i xs)

public export
condHoldsForTyArgs : {auto c : Ref Ctxt Defs} -> UnitTokenCond -> List ClosedTerm -> Core Bool
condHoldsForTyArgs TokAlwaysUnit _ = pure True
condHoldsForTyArgs (TokParamUnit tyP _) xs = isUnitAt (Just tyP) id xs

public export
condHoldsForDConArgs : {auto c : Ref Ctxt Defs} -> UnitTokenCond -> LocalEnv vars -> List (Term vars) -> Core Bool
condHoldsForDConArgs TokAlwaysUnit _ _ = pure True
condHoldsForDConArgs (TokParamUnit _ dconP) lenv xs = isUnitAt (Just dconP) (substStaticEnv lenv) xs

public export
condHoldsForFnArgs : {auto c : Ref Ctxt Defs} -> Maybe Nat -> LocalEnv vars -> List (Term vars) -> Core Bool
condHoldsForFnArgs mP lenv = isUnitAt mP (substStaticEnv lenv)

matchParamRetArgs : Nat -> List Nat -> List (Term vs) -> Maybe (List (Nat, Nat))
matchParamRetArgs dArity erasedPos retArgs = go 0 [] retArgs
  where
    go : Nat -> List (Nat, Nat) -> List (Term vs) -> Maybe (List (Nat, Nat))
    go _ acc [] = Just acc
    go tyP acc (Local _ _ dbIdx _ :: rest) = do
      bp <- binderPos dArity dbIdx
      if elem bp erasedPos && isNothing (lookup bp acc)
        then go (S tyP) ((bp, tyP) :: acc) rest
        else Nothing
    go _ _ _ = Nothing

dconRetTyCon : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Name)
dconRetTyCon ty = case !(normaliseHead ty) of
  Bind _ _ (Pi {}) cod => dconRetTyCon (subst (Erased EmptyFC Placeholder) cod)
  t => case fst (unwindApp t) of
    Ref _ (TyCon _) tn => Just <$> toFullNames tn
    _ => pure Nothing

instantiateDConField : {auto c : Ref Ctxt Defs} -> Name -> List (Nat, Nat) -> Nat ->
                       List ClosedTerm -> Core (Maybe ClosedTerm)
instantiateDConField dconName paramBinds targetIdx tyArgs = do
  defs <- get Ctxt
  Just cdef <- lookupCtxtExact dconName defs.gamma | Nothing => pure Nothing
  cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
  peel 0 cTy
  where
    peel : Nat -> ClosedTerm -> Core (Maybe ClosedTerm)
    peel pos ty = do
      Bind _ _ (Pi _ _ _ dom) cod <- normaliseHead ty | _ => pure Nothing
      if pos == targetIdx
        then pure (Just dom)
        else let sub = fromMaybe (Erased EmptyFC Placeholder) (lookup pos paramBinds >>= flip getAt tyArgs)
             in peel (S pos) (subst sub cod)

singleCtorTCon : {auto c : Ref Ctxt Defs} -> Name -> Nat -> Core (Maybe (Name, Nat, Nat, ClosedTerm))
singleCtorTCon fullN extraFields = do
  defs <- get Ctxt
  Just tdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
  TCon arity paramPos _ fl _ (Just [dcon]) _ <- pure tdef.definition | _ => pure Nothing
  if fl.external || NatSet.size paramPos /= arity then pure Nothing else do
    fullD <- toFullNames dcon
    Just cdef <- lookupCtxtExact fullD defs.gamma | Nothing => pure Nothing
    DCon _ dArity _ <- pure cdef.definition | _ => pure Nothing
    if dArity /= arity + extraFields then pure Nothing else do
      cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
      pure (Just (fullD, arity, dArity, cTy))

lookupDConSpec : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 (LowerState -> NameMap (Maybe a)) ->
                 ((NameMap (Maybe a) -> NameMap (Maybe a)) -> LowerState -> LowerState) ->
                 (Name -> Core (Maybe a)) -> (a -> Name) -> (a -> Nat) -> Name -> Core (Maybe a)
lookupDConSpec getMap updMap lookupTy getDCon getAr rawD = do
  fullD <- toFullNames rawD
  if isJust (classifyDataCon fullD)
    then pure Nothing
    else cachedLookup getMap updMap fullD $ do
    defs <- get Ctxt
    Just cdef <- lookupCtxtExact fullD defs.gamma | Nothing => pure Nothing
    DCon _ dArity _ <- pure cdef.definition | _ => pure Nothing
    Just tn <- dconRetTyCon cdef.type | Nothing => pure Nothing
    Just spec <- lookupTy tn | Nothing => pure Nothing
    pure (if getDCon spec == fullD && dArity == getAr spec then Just spec else Nothing)

classifyUnitDom : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Nat -> Env Term vs -> Term vs -> Core (Maybe (Maybe Nat))
classifyUnitDom pos _   (Local _ _ dbIdx _) = pure (map Just (binderPos pos dbIdx))
classifyUnitDom _   env dom                 = (\u => if u then Just Nothing else Nothing) <$> isUnitTokenTerm env dom

checkRetParams : {auto c : Ref Ctxt Defs} -> Name -> Nat -> Nat -> List Nat -> Term vs -> Core (Maybe (List (Nat, Nat)))
checkRetParams fullN arity dArity erased ret = case unwindApp ret of
  (Ref _ (TyCon _) retTn, retArgs) =>
    if !(toFullNames retTn) == fullN && length retArgs == arity
      then pure (matchParamRetArgs dArity erased retArgs) else pure Nothing
  _ => pure Nothing

||| Classify a non-indexed single-constructor receipt pairing an unrestricted
||| payload with a linear state token (such as `Linear.ST.STRes`).
public export
lookupReceiptTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  Name -> Core (Maybe ReceiptSpec)
lookupReceiptTy rawN = do
  fullN <- toFullNames rawN
  if isJust (classifyTyConName fullN)
    then pure Nothing
    else cachedLookup (.receiptTyMap) (\f, s => { receiptTyMap $= f } s) fullN $ do
      Just (fullD, arity, dArity, cTy) <- singleCtorTCon fullN 2 | Nothing => pure Nothing
      walkBinders fullN fullD arity dArity Env.empty 0 [] Nothing Nothing cTy
  where
    walkBinders : {vs : Scope} -> Name -> Name -> Nat -> Nat -> Env Term vs -> Nat ->
                  List Nat -> Maybe (Nat, NatSet) -> Maybe (Nat, Core (Maybe (Maybe Nat))) ->
                  Term vs -> Core (Maybe ReceiptSpec)
    walkBinders fullN fullD arity dArity env pos erased mVal mTok (Bind _ _ b@(Pi _ rig _ dom) cod) =
      if isErased rig then walkBinders fullN fullD arity dArity (b :: env) (S pos) (pos :: erased) mVal mTok cod
      else if isLinear rig then case mTok of
        Just _ => pure Nothing
        Nothing =>
          walkBinders fullN fullD arity dArity (b :: env) (S pos) erased mVal (Just (pos, classifyUnitDom pos env dom)) cod
      else case mVal of
        Just _ => pure Nothing
        Nothing => walkBinders fullN fullD arity dArity (b :: env) (S pos) erased (Just (pos, freeIndicesSet 0 dom)) mTok cod
    walkBinders fullN fullD arity dArity _ pos erased (Just (valIdx, valFree)) (Just (tokIdx, tokCheck)) ret =
      if pos /= dArity || length erased /= arity || (tokIdx < valIdx && NatSet.elem (minus (minus valIdx 1) tokIdx) valFree)
        then pure Nothing
        else do
          Just pBinds <- checkRetParams fullN arity dArity erased ret | Nothing => pure Nothing
          case !tokCheck of
            Just Nothing   => pure (Just (MkReceiptSpec fullN fullD arity dArity valIdx tokIdx pBinds TokAlwaysUnit))
            Just (Just bp) => pure (map (\tyP => MkReceiptSpec fullN fullD arity dArity valIdx tokIdx pBinds (TokParamUnit tyP bp)) (lookup bp pBinds))
            Nothing => pure Nothing
    walkBinders _ _ _ _ _ _ _ _ _ _ = pure Nothing

public export
lookupReceiptCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Name -> Core (Maybe ReceiptSpec)
lookupReceiptCon = lookupDConSpec (.receiptConMap) (\f, s => { receiptConMap $= f } s) lookupReceiptTy (.dconName) (.dconArity)

public export
instantiateUnitReceipt : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                         Name -> List ClosedTerm -> Core (Maybe ClosedTerm)
instantiateUnitReceipt fullN args =
  case classifyTyConName fullN of
    Just STIORes => pure $ case args of (a :: _) => Just a; [] => Nothing
    Just _       => pure Nothing
    Nothing => case !(lookupReceiptTy fullN) of
      Just spec =>
        if length args == spec.numParams && !(condHoldsForTyArgs spec.tokenCond args)
          then instantiateDConField spec.dconName spec.paramBinds spec.valIdx args
          else pure Nothing
      Nothing => pure Nothing

public export
extractUnitReceiptVal : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                        ClosedTerm -> Core (Maybe ClosedTerm)
extractUnitReceiptVal rawTy = do
  ty <- normaliseHead rawTy
  case unwindApp ty of
    (Ref _ (TyCon _) tn, args) => toFullNames tn >>= \fullN => instantiateUnitReceipt fullN args
    _ => pure Nothing

mutual
  analyzeActionDom : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     {vs : Scope} -> List Name -> Nat -> List (Nat, Nat) ->
                     Env Term vs -> Term vs -> Core (Maybe UnitTokenCond)
  analyzeActionDom visited depth paramBinds env rawDom = do
    dom <- normHeadIn env rawDom
    case dom of
      Bind _ _ b@(Pi _ rig _ pDom0) pCod0 => do
        pDom <- normHeadIn env pDom0
        case pDom of
          PrimVal _ (PrT WorldType) => pure (Just TokAlwaysUnit)
          _ => if not (isLinear rig) then pure Nothing
               else do
                 pCod <- normHeadIn (b :: env) pCod0
                 let (rHead, rArgs) = unwindApp pCod
                 case rHead of
                   Ref _ (TyCon _) rTn => do
                     rFull <- toFullNames rTn
                     case pDom of
                       Local _ _ dbIdx _ =>
                         case binderPos depth dbIdx >>= \bp => map (\tyP => (bp, tyP)) (lookup bp paramBinds) of
                           Nothing => pure Nothing
                           Just (bp, tyP) => case !(lookupReceiptTy rFull) of
                             Just rSpec => case rSpec.tokenCond of
                               TokParamUnit rTyP _ =>
                                 case getAt rTyP rArgs of
                                   Just (Local _ _ rDb _) =>
                                     pure (if binderPos (S depth) rDb == Just bp
                                             then Just (TokParamUnit tyP bp)
                                             else Nothing)
                                   _ => pure Nothing
                               TokAlwaysUnit => pure Nothing
                             Nothing => pure Nothing
                       _ =>
                         if !(isUnitTokenTerm env pDom)
                           then case classifyTyConName rFull of
                             Just STIORes => pure (Just TokAlwaysUnit)
                             Just _       => pure Nothing
                             Nothing => case !(lookupReceiptTy rFull) of
                               Just rSpec => case rSpec.tokenCond of
                                 TokAlwaysUnit => pure (Just TokAlwaysUnit)
                                 TokParamUnit rTyP _ => maybe (pure Nothing) (\sArg => (\u => if u then Just TokAlwaysUnit else Nothing) <$> isUnitTokenTerm (b :: env) sArg) (getAt rTyP rArgs)
                               Nothing => pure Nothing
                           else pure Nothing
                   _ => pure Nothing
      _ => case unwindApp dom of
        (Ref _ (TyCon _) tn, args) => do
          fullT <- toFullNames tn
          if classifyTyConName fullT == Just STIO then pure (Just TokAlwaysUnit)
            else case !(lookupIONewtypeTyVisited visited fullT) of
              Just innerSpec => case innerSpec.tokenCond of
                TokAlwaysUnit => pure (Just TokAlwaysUnit)
                TokParamUnit innerTyP _ => case getAt innerTyP args of
                  Nothing => pure Nothing
                  Just sArg => case !(classifyUnitDom depth env sArg) of
                    Just Nothing   => pure (Just TokAlwaysUnit)
                    Just (Just bp) => pure (map (\tyP => TokParamUnit tyP bp) (lookup bp paramBinds))
                    Nothing        => pure Nothing
              Nothing => pure Nothing
        _ => pure Nothing

  lookupIONewtypeTyVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                             List Name -> Name -> Core (Maybe IONewtypeSpec)
  lookupIONewtypeTyVisited visited rawN = do
    fullN <- toFullNames rawN
    if isJust (classifyTyConName fullN) || elem fullN visited
      then pure Nothing
      else cachedLookup (.ioNewtypeTyMap) (\f, s => { ioNewtypeTyMap $= f } s) fullN $ do
        Just (fullD, arity, dArity, cTy) <- singleCtorTCon fullN 1 | Nothing => pure Nothing
        walkBinders fullN fullD arity dArity Env.empty 0 [] Nothing cTy
    where
      walkBinders : {vs : Scope} -> Name -> Name -> Nat -> Nat -> Env Term vs -> Nat ->
                    List Nat -> Maybe (Nat, List (Nat, Nat) -> Core (Maybe UnitTokenCond)) ->
                    Term vs -> Core (Maybe IONewtypeSpec)
      walkBinders fullN fullD arity dArity env pos erased mField (Bind _ _ b@(Pi _ rig _ dom) cod) =
        if isErased rig
          then walkBinders fullN fullD arity dArity (b :: env) (S pos) (pos :: erased) mField cod
          else if isLinear rig
            then pure Nothing
            else case mField of
              Just _ => pure Nothing
              Nothing =>
                let checkDom : List (Nat, Nat) -> Core (Maybe UnitTokenCond)
                    checkDom pBinds = analyzeActionDom (fullN :: visited) pos pBinds env dom
                in walkBinders fullN fullD arity dArity (b :: env) (S pos) erased (Just (pos, checkDom)) cod
      walkBinders fullN fullD arity dArity _ pos erased (Just (fieldIdx, checkDom)) ret =
        if pos /= dArity || length erased /= arity then pure Nothing else do
          Just pBinds <- checkRetParams fullN arity dArity erased ret | Nothing => pure Nothing
          map (MkIONewtypeSpec fullN fullD arity fieldIdx pBinds) <$> checkDom pBinds
      walkBinders _ _ _ _ _ _ _ _ _ = pure Nothing

||| Classify a non-indexed single-constructor wrapper over a unit-state action
||| (such as `Core.Core.Core`, `Control.Monad.ST.ST`, or `Linear.ST.ST`).
public export
lookupIONewtypeTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Name -> Core (Maybe IONewtypeSpec)
lookupIONewtypeTy = lookupIONewtypeTyVisited []

public export
instantiateIONewtypeField : {auto c : Ref Ctxt Defs} -> IONewtypeSpec -> List ClosedTerm -> Core (Maybe ClosedTerm)
instantiateIONewtypeField spec args =
  if length args /= spec.numParams then pure Nothing
  else instantiateDConField spec.dconName spec.paramBinds spec.fieldIdx args

public export
lookupIONewtypeCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     Name -> Core (Maybe IONewtypeSpec)
lookupIONewtypeCon = lookupDConSpec (.ioNewtypeConMap) (\f, s => { ioNewtypeConMap $= f } s) lookupIONewtypeTy (.dconName) (S . (.numParams))

||| Unwrap a `MkIO` or certified `IONewtypeSpec` constructor application, returning
||| its inner action term and optional parameter-index condition.
public export
unwrapIOCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
              {0 vs : Scope} -> Name -> List (Term vs) -> Core (Maybe (Term vs, UnitTokenCond))
unwrapIOCon dn dArgs = do
  fullD <- toFullNames dn
  case (classifyDataCon fullD, dArgs) of
    (Just DCMkIO, [_, fnTm]) => pure (Just (fnTm, TokAlwaysUnit))
    _ => case !(lookupIONewtypeCon fullD) of
      Just spec => if length dArgs == S spec.numParams
        then pure (map (, spec.tokenCond) (getAt spec.fieldIdx dArgs)) else pure Nothing
      Nothing => pure Nothing

||| If `rawTy` is a unit-state action (`PrimIO a`, `IO a`, `(1 st : ()) -> UnitReceipt a`,
||| or an instantiated `IONewtypeSpec` whose state parameter normalizes to unit),
||| return its inner result type `a`.
public export
extractUnitActionInnerTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                           ClosedTerm -> Core (Maybe ClosedTerm)
extractUnitActionInnerTy rawTy = do
  ty <- normaliseHead rawTy
  case ty of
    Bind _ _ (Pi _ rig _ dom) cod => do
      d <- normaliseHead dom
      case d of
        PrimVal _ (PrT WorldType) => do
          r <- normaliseHead (subst (Erased EmptyFC Placeholder) cod)
          extractUnitReceiptVal r
        _ =>
          if isLinear rig && !(isUnitTokenType d)
            then do
              r <- normaliseHead (subst (Erased EmptyFC Placeholder) cod)
              extractUnitReceiptVal r
            else pure Nothing
    _ => case unwindApp ty of
      (Ref _ (TyCon _) tn, args) => do
        fullT <- toFullNames tn
        case classifyTyConName fullT of
          Just STIO => pure $ case args of (a :: _) => Just a; [] => Nothing
          Just _    => pure Nothing
          Nothing   => case !(lookupIONewtypeTy fullT) of
            Just spec =>
              if !(condHoldsForTyArgs spec.tokenCond args)
                then case !(instantiateIONewtypeField spec args) of
                       Just fieldTy => extractUnitActionInnerTy fieldTy
                       Nothing      => pure Nothing
                else pure Nothing
            Nothing => pure Nothing
      _ => pure Nothing

public export
isUnitStateAction : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    ClosedTerm -> Core Bool
isUnitStateAction ty = isJust <$> extractUnitActionInnerTy ty

public export
retTypeOfCall : {auto c : Ref Ctxt Defs} -> ClosedTerm -> List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
retTypeOfCall curTy [] _ = pure (Just curTy)
retTypeOfCall curTy (a :: as) lenv = do
  Bind _ _ (Pi _ rig _ _) cod <- normaliseHead curTy | _ => pure Nothing
  let sub = if isErased rig then substStaticEnv lenv a else Erased EmptyFC Placeholder
  retTypeOfCall (subst sub cod) as lenv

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
lookupIOUnwrapFnVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                          List Name -> Name -> Core (Maybe IOUnwrapKind)
lookupIOUnwrapFnVisited visited rawF = do
  fullF <- toFullNames rawF
  if elem fullF visited
    then pure Nothing
    else cachedLookup (.ioUnwrapFnMap) (\f, s => { ioUnwrapFnMap $= f } s) fullF (compute fullF)
  where
    extractDomUnitParam : {vs : Scope} -> Nat -> Env Term vs -> IONewtypeSpec -> Term vs -> Core (Maybe (Maybe Nat))
    extractDomUnitParam pos env spec rawDom = case spec.tokenCond of
      TokAlwaysUnit => pure (Just Nothing)
      TokParamUnit tyP _ => case unwindApp !(normHeadIn env rawDom) of
        (Ref _ (TyCon _) tn, dArgs) =>
          if !(toFullNames tn) == spec.tyConName
            then maybe (pure Nothing) (classifyUnitDom pos env) (getAt tyP dArgs) else pure Nothing
        _ => pure Nothing

    checkUnwrapType : {vs : Scope} -> Nat -> Nat -> Nat -> Maybe Nat -> Maybe IONewtypeSpec ->
                      Env Term vs -> Term vs -> Maybe (Maybe Nat) -> Maybe (Maybe Nat) ->
                      Core (Maybe (Maybe Nat))
    checkUnwrapType pos rem actIdx mStIdx mSpec env rawTy mActU mStU =
      case rem of
        Z => case (mStIdx, mSpec) of
          (Nothing, Just _)  => pure mActU
          (Nothing, Nothing) => pure (Just Nothing)
          (Just _, Just _)   => pure (case (mActU, mStU) of (Just aU, Just sU) => if aU == sU then Just aU else Nothing; _ => Nothing)
          (Just _, Nothing)  => pure mStU
        S rem' => do
          ty <- case rawTy of Bind _ _ (Pi {}) _ => pure rawTy; _ => normaliseIn env rawTy
          Bind _ _ b@(Pi _ rig _ dom) cod <- pure ty | _ => pure Nothing
          if pos == actIdx
            then if isErased rig || isLinear rig then pure Nothing else do
              Just aU <- maybe (pure (Just Nothing)) (\spec => extractDomUnitParam pos env spec dom) mSpec | Nothing => pure Nothing
              checkUnwrapType (S pos) rem' actIdx mStIdx mSpec (b :: env) cod (Just aU) mStU
            else if mStIdx == Just pos then
              if not (isLinear rig) then pure Nothing else do
                Just sU <- classifyUnitDom pos env dom | Nothing => pure Nothing
                checkUnwrapType (S pos) rem' actIdx mStIdx mSpec (b :: env) cod mActU (Just sU)
            else if not (isErased rig) then pure Nothing
            else checkUnwrapType (S pos) rem' actIdx mStIdx mSpec (b :: env) cod mActU mStU

    compute : Name -> Core (Maybe IOUnwrapKind)
    compute fullF = do
      defs <- get Ctxt
      Just gdef <- lookupCtxtExact fullF defs.gamma | Nothing => pure Nothing
      PMDef _ pmArgs body <- pure gdef.definition | _ => pure Nothing
      let ar = length pmArgs
      mHit <- walkTree body $ \leaf, tree => case tree of
        Case idx _ _ [ConCase cn _ cargs (STerm _ rhs)] => do
          Just spec <- lookupIONewtypeCon cn | Nothing => pure Nothing
          let nArgs = length cargs
              skipped = minus (S spec.numParams) nArgs
          if nArgs >= 1 && nArgs <= S spec.numParams && spec.fieldIdx >= skipped && idx < ar
            then do
              let fieldPos = minus spec.fieldIdx skipped
              rhsTm <- leafTerm leaf rhs
              case rhsTm of
                Local _ _ rIdx _ =>
                  pure (if rIdx == fieldPos then Just (Left (idx, Nothing, spec)) else Nothing)
                App _ (Local _ _ fIdx _) (Local _ _ stVarIdx _) =>
                  if fIdx == fieldPos && stVarIdx >= nArgs
                    then let stParam = minus stVarIdx nArgs
                         in pure (if stParam < ar && stParam /= idx
                                    then Just (Left (idx, Just stParam, spec))
                                    else Nothing)
                    else pure Nothing
                _ => pure Nothing
            else pure Nothing
        STerm _ rhs => do
          tm <- leafTerm leaf rhs
          pure (map Right (extractAliasArgs 0 tm))
        _ => pure Nothing
      case mHit of
        Nothing => pure Nothing
        Just (Left (idx, mStParam, spec)) => do
          gTy <- unfoldPiSpine Env.empty gdef.type >>= toFullNames
          Just mUnitP <- checkUnwrapType 0 ar idx mStParam (Just spec) Env.empty gTy Nothing Nothing
            | Nothing => pure Nothing
          pure $ case mStParam of
            Nothing      => Just (IOUnwrap ar idx mUnitP)
            Just stParam => Just (IOExec ar idx stParam mUnitP)
        Just (Right (target, extra, argIdxs)) => do
          Just kind <- lookupIOUnwrapFnVisited (fullF :: visited) target | Nothing => pure Nothing
          let totalAr = ar + extra; nSupplied = length argIdxs
              finishAlias : Nat -> Nat -> Maybe Nat -> Maybe Nat -> (Nat -> Maybe Nat -> IOUnwrapKind) -> Core (Maybe IOUnwrapKind)
              finishAlias uAr pos mStPos mappedU mk = do
                let finalAr = totalAr + minus uAr nSupplied
                gTy <- unfoldPiSpine Env.empty gdef.type >>= toFullNames
                maybe Nothing (\_ => Just (mk finalAr mappedU)) <$> checkUnwrapType 0 finalAr pos mStPos Nothing Env.empty gTy Nothing Nothing
          case kind of
            IOUnwrap uAr uIdx uUnitP =>
              if nSupplied > uAr then pure Nothing
                else case (mapAliasPos ar extra argIdxs uIdx, mapAliasUnitPos ar extra argIdxs uUnitP) of
                  (Just pos, Just mappedU) => finishAlias uAr pos Nothing mappedU (\fAr, mU => IOUnwrap fAr pos mU)
                  _ => pure Nothing
            IOExec uAr uAct uSt uUnitP =>
              if nSupplied > uAr then pure Nothing
                else case (mapAliasPos ar extra argIdxs uAct, mapAliasPos ar extra argIdxs uSt, mapAliasUnitPos ar extra argIdxs uUnitP) of
                  (Just actPos, Just stPos, Just mappedU) =>
                    if actPos == stPos then pure Nothing else finishAlias uAr actPos (Just stPos) mappedU (\fAr, mU => IOExec fAr actPos stPos mU)
                  _ => pure Nothing

public export
lookupIOUnwrapFn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Name -> Core (Maybe IOUnwrapKind)
lookupIOUnwrapFn = lookupIOUnwrapFnVisited []

lookupExecArity : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  Name -> Core (Maybe (Nat, Nat, Nat, Maybe Nat))
lookupExecArity rawF = do
  fullF <- toFullNames rawF
  case classifyKnownFn fullF of
    Just (FnControl CtrlToPrim) => pure (Just (3, 1, 2, Nothing))
    _ => case !(lookupIOUnwrapFn fullF) of
      Just (IOExec ar actIdx stIdx mUnitP) => pure (Just (ar, actIdx, stIdx, mUnitP))
      _ => pure Nothing

||| Recognize a unit-state monadic bind (`PrimIO.io_bind`, `Prelude.IO.(>>=)`,
||| `Linear.ST.stBind`, or a forwarding implementation method to one).
lookupIOBindFnVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                        List Name -> Name -> Core (Maybe IOBindSpec)
lookupIOBindFnVisited visited rawF = do
  fullF <- toFullNames rawF
  if elem fullF visited
    then pure Nothing
    else cachedLookup (.ioBindFnMap) (\f, s => { ioBindFnMap $= f } s) fullF (compute fullF)
  where
    checkRigsWith : Bool -> Nat -> Nat -> Nat -> Nat -> ClosedTerm -> Core Bool
    checkRigsWith _ _ Z _ _ _ = pure True
    checkRigsWith allowLinFirst pos (S rem) firstIdx kIdx rawTy = do
      Bind _ _ (Pi _ rig _ _) cod <- normaliseHead rawTy | _ => pure False
      let okHere = if pos == firstIdx then not (isErased rig) && (allowLinFirst || not (isLinear rig))
                   else if pos == kIdx then not (isErased rig) && not (isLinear rig)
                   else isErased rig
      if not okHere then pure False
        else checkRigsWith allowLinFirst (S pos) rem firstIdx kIdx (subst (Erased EmptyFC Placeholder) cod)

    primitiveIOBind : Name -> GlobalDef -> Core Bool
    primitiveIOBind n decl = do
      let NS ns (UN (Basic _)) = n | _ => pure False
      let [_] = unsafeUnfoldNamespace ns | _ => pure False
      Just (FnControl CtrlIOBind) <- pure (classifyKnownFn n) | _ => pure False
      let MkFC (PhysicalIdrSrc source) _ _ = decl.location | _ => pure False
      st <- get LSt
      True <- pure (nsAsModuleIdent ns == source && not (isUserFC st.userMods decl.location)
                    && !(toFullNames decl.fullname) == n) | False => pure False
      checkRigsWith False 0 4 2 3 decl.type

    unwrapWrapperCon : {0 vs : Scope} -> Nat -> Term vs -> Core (Maybe (Term vs, Maybe Nat))
    unwrapWrapperCon actIdx tm = case unwindApp tm of
      (Ref _ (DataCon _ _) dn, dArgs) => case !(unwrapIOCon dn dArgs) of
        Just (fnTm, TokAlwaysUnit) => pure (Just (fnTm, Nothing))
        Just (fnTm, TokParamUnit _ dconP) => case getAt dconP dArgs of
          Just (Local _ _ pIdx _) => pure (if pIdx < actIdx then Just (fnTm, Just pIdx) else Nothing)
          Just sArg => (\u => if u then Just (fnTm, Nothing) else Nothing) <$> isUnitTokenTerm Env.empty (closedPatArg sArg)
          Nothing => pure Nothing
        Nothing => pure Nothing
      _ => pure Nothing

    inspectReceiptHelper : Name -> Nat -> Core (Maybe (Nat, Nat))
    inspectReceiptHelper helperFn hAr = do
      defs <- get Ctxt
      helperFull <- toFullNames helperFn
      Just hdef <- lookupCtxtExact helperFull defs.gamma | Nothing => pure Nothing
      PMDef _ hPmArgs hBody <- pure hdef.definition | _ => pure Nothing
      if length hPmArgs /= hAr
        then pure Nothing
        else do
          mRes <- walkTree hBody $ \leaf, tree => case tree of
            Case scrutIdx _ _ [ConCase rCn _ cargs (STerm _ hRhs)] => do
              fullR <- toFullNames rCn
              mInfo <- case classifyDataCon fullR of
                Just DCMkIORes => pure (Just (3, 1, 2))
                _ => map (\s => (s.dconArity, s.valIdx, s.tokIdx)) <$> lookupReceiptCon fullR
              case mInfo of
                Nothing => pure Nothing
                Just (dAr, valIdx, tokIdx) =>
                  let nArgs = length cargs
                      skipped = minus dAr nArgs
                  in if nArgs >= 2 && nArgs <= dAr && valIdx >= skipped && tokIdx >= skipped && scrutIdx < hAr
                       then do
                         let valPos = minus valIdx skipped
                             tokPos = minus tokIdx skipped
                         rhsTm <- leafTerm leaf hRhs
                         case unwindApp rhsTm of
                           (Ref _ Func exec2, e2Args) => do
                             Just (e2Ar, e2Act, e2St, _) <- lookupExecArity exec2 | Nothing => pure Nothing
                             if length e2Args /= e2Ar
                               then pure Nothing
                               else case (getAt e2Act e2Args, getAt e2St e2Args) of
                                 (Just (App _ (Local _ _ kInH _) (Local _ _ vIdx _)), Just (Local _ _ tIdx _)) =>
                                   if vIdx == valPos && tIdx == tokPos && kInH >= nArgs
                                     then let hKIdx = minus kInH nArgs
                                          in pure (if hKIdx < hAr && hKIdx /= scrutIdx then Just (scrutIdx, hKIdx) else Nothing)
                                     else pure Nothing
                                 _ => pure Nothing
                           _ => pure Nothing
                       else pure Nothing
            _ => pure Nothing
          case mRes of
            Just (scrutIdx, hKIdx) => (\okH => if okH then Just (scrutIdx, hKIdx) else Nothing) <$> checkRigsWith True 0 hAr scrutIdx hKIdx hdef.type
            Nothing => pure Nothing

    matchStructuralBind : {0 vs : Scope} -> Nat -> Term vs -> Core (Maybe (Maybe Nat))
    matchStructuralBind ar rhs =
      if ar < 2 then pure Nothing
      else do
        let actIdx = minus ar 2
            kIdx   = minus ar 1
        Just (Bind _ _ (Lam _ stRig _ _) lamBody, mWrapU) <- unwrapWrapperCon actIdx rhs | _ => pure Nothing
        if not (isLinear stRig)
          then pure Nothing
          else case unwindApp lamBody of
            (Ref _ Func helperFn, hArgs) => do
              Just (scrutIdx, hKIdx) <- inspectReceiptHelper helperFn (length hArgs) | Nothing => pure Nothing
              case (getAt scrutIdx hArgs, getAt hKIdx hArgs) of
                (Just scrutTm, Just (Local _ _ kVar _)) =>
                  if kVar /= S kIdx
                    then pure Nothing
                    else case unwindApp scrutTm of
                      (Ref _ Func exec1, e1Args) => do
                        Just (e1Ar, e1Act, e1St, mE1U) <- lookupExecArity exec1 | Nothing => pure Nothing
                        if length e1Args /= e1Ar
                          then pure Nothing
                          else case (getAt e1Act e1Args, getAt e1St e1Args) of
                            (Just (Local _ _ actVar _), Just (Local _ _ stVar _)) =>
                              if actVar == S actIdx && stVar == 0
                                then case (mWrapU, mE1U) of
                                  (Nothing, Nothing) => pure (Just Nothing)
                                  (Just wP, Just eP) =>
                                    case getAt eP e1Args of
                                      Just (Local _ _ eVar _) => pure (if eVar == S wP then Just (Just wP) else Nothing)
                                      _ => pure Nothing
                                  _ => pure Nothing
                                else pure Nothing
                            _ => pure Nothing
                      _ => pure Nothing
                _ => pure Nothing
            _ => pure Nothing

    compute : Name -> Core (Maybe IOBindSpec)
    compute fullF = do
      defs <- get Ctxt
      Just gdef <- lookupCtxtExact fullF defs.gamma | Nothing => pure Nothing
      if !(primitiveIOBind fullF gdef)
        then pure (Just (MkIOBindSpec 4 2 3 Nothing))
        else do
          PMDef _ pmArgs body <- pure gdef.definition | _ => pure Nothing
          let ar = length pmArgs
          mRes <- walkTree body $ \leaf, tree => case tree of
            STerm _ rhs => do
              tm <- leafTerm leaf rhs
              case !(matchStructuralBind ar tm) of
                Just mUnitP => pure (Just (Left mUnitP))
                Nothing     => pure (map Right (extractAliasArgs 0 tm))
            _ => pure Nothing
          case mRes of
            Nothing => pure Nothing
            Just (Left mUnitP) =>
              let actIdx = minus ar 2; kIdx = minus ar 1 in
              (\okR => if okR then Just (MkIOBindSpec ar actIdx kIdx mUnitP) else Nothing) <$> checkRigsWith False 0 ar actIdx kIdx gdef.type
            Just (Right (target, extra, argIdxs)) => do
              Just tSpec <- lookupIOBindFnVisited (fullF :: visited) target | Nothing => pure Nothing
              let totalAr = ar + extra; nSupplied = length argIdxs
              if nSupplied > tSpec.bindArity then pure Nothing
                else case (mapAliasPos ar extra argIdxs tSpec.actArgIdx,
                           mapAliasPos ar extra argIdxs tSpec.contArgIdx,
                           mapAliasUnitPos ar extra argIdxs tSpec.mUnitParamIdx) of
                  (Just actPos, Just kPos, Just mappedU) =>
                    let finalAr = totalAr + minus tSpec.bindArity nSupplied in
                    if finalAr >= 2 && actPos == minus finalAr 2 && kPos == minus finalAr 1
                      then (\okR => if okR then Just (MkIOBindSpec finalAr actPos kPos mappedU) else Nothing) <$> checkRigsWith False 0 finalAr actPos kPos gdef.type
                      else pure Nothing
                  _ => pure Nothing

public export
lookupIOBindFn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 Name -> Core (Maybe IOBindSpec)
lookupIOBindFn = lookupIOBindFnVisited []

mutual
  lowerTypeFnUnion : FC -> Name -> List ClosedTerm -> ClosedTerm -> LowerM Representation
  lowerTypeFnUnion fc fn args origTy = do
    fullN <- toFullNames fn
    defs <- get Ctxt
    Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => failUnk
    case gdef.definition of
      PMDef _ pmArgs body =>
        if length args < length pmArgs then failUnk
        else do
          let (pArgs, extra) = splitAt (length pmArgs) args
          let toVal = \a => case a of Erased _ _ => VErased; _ => VStatic a
          Just env0 <- pure (prependLocalsExact pmArgs (map toVal pArgs) LNil) | Nothing => failUnk
          let initEnv : LocalEnv pmArgs = replace {p = LocalEnv} (appendNilRightNeutral pmArgs) env0
          leaves <- walkTree body (\leaf, tree => collectTyFnLeaves fc leaf initEnv extra tree)
          leavesFull <- traverse toFullNames leaves
          if isNil leavesFull || any (mentionsFnName fullN) leavesFull
            then failUnk
            else bindL (lowerAll leavesFull) $ \branchTys =>
            case branchTys of
              [] => failUnk
              x :: xs => case agreement x xs of
                Common rep _ => ok rep
                Separate => do
                  let uniq = dedupTys (map physical branchTys)
                  let key : SumKey = Right (fullN, Left uniq)
                  st <- get LSt
                  case lookup key st.sumIdMap of
                    Just sid => ok (Whole (TSum sid))
                    Nothing => do
                      let sid = st.nextSum
                      let mkC = \cid, t => if t == TUnit then MkCtorInfo sid fullN cid 0 [] [] False
                                           else MkCtorInfo sid fullN cid 1 [False] [t] False
                      let cInfos = zipWith mkC [0 .. length uniq] uniq
                      put LSt ({ nextSum := S sid
                               , sumIdMap $= insert key sid
                               , sumInfos $= insert (cast sid) (MkSumInfo sid fullN cInfos True)
                               } st)
                      ok (Whole (TSum sid))
      _ => failUnk
    where
      failUnk : Core (Either FrontErr Representation)
      failUnk = failE (refuse RefUnsupported fc ("unsupported type expression: " ++ show origTy)
                  "use monomorphic primitive, function, lazy, or algebraic data types")

      lowerAll : List ClosedTerm -> Core (Either FrontErr (List Representation))
      lowerAll []        = ok []
      lowerAll (t :: ts) = bindL (representation fc t) $ \ty => bindL (lowerAll ts) $ \rs => ok (ty :: rs)

  -- A stored field needs a concrete layout even under a lazy wrapper.
  -- Type arguments inside a known head may still be phantom.
  storedFieldType : FC -> Name -> Nat -> ClosedTerm -> LowerM ClosedTerm
  storedFieldType fc ctor pos raw = do
    ty <- normaliseHead raw
    case ty of
      Erased _ (Dotted inner) => storedFieldType fc ctor pos inner
      Erased _ _ =>
        failE (refuse RefDependentField fc
               ("the stored field at argument " ++ show (S pos) ++ " of " ++ show ctor ++
                " has no known runtime type")
               "bind the field type in the constructor result or use a closed sum")
      TDelayed loc reason inner =>
        map (TDelayed loc reason) <$> storedFieldType fc ctor pos inner
      _ => ok ty

  lowerCtorFields : FC -> Name -> IntMap ClosedTerm -> Nat -> ClosedTerm -> LowerM (List Bool, List Ty)
  lowerCtorFields fc ctorName bindMap pos rawTy = do
    ty <- normaliseTypeTerm rawTy
    case ty of
      Bind _ _ (Pi _ rig _ dom) cod =>
        let substVal = fromMaybe (Erased fc Placeholder) (lookup (cast pos) bindMap)
            cont = \isE, mTy => bindL (lowerCtorFields fc ctorName bindMap (S pos) (subst substVal cod)) $ \(es, fs) =>
                                  ok (isE :: es, maybe fs (:: fs) mTy)
        in if isErased rig then cont True Nothing
           else bindL (storedFieldType fc ctorName pos dom) $ \ndom =>
             case ndom of
               TType _ _ =>
                 if isJust (lookup (cast pos) bindMap)
                   then cont False (Just TUnit)
                   else failE (refuse RefDependentField fc
                        ("constructor " ++ show ctorName ++ " stores a non-erased Type field")
                        "mark type fields as quantity 0 or hoist them to data type parameters")
               _ => do
                 rTy <- lowerTypeTerm fc ndom
                 case rTy of
                   Left (ErrDiag d) =>
                     if d.kind == RefPolymorphism
                       then failE (refuse RefDependentField fc
                              ("dependent field in constructor " ++ show ctorName ++ ": " ++ d.what)
                              "make the field type depend only on uniform data type parameters")
                       else failE (ErrDiag d)
                   Left e    => failE e
                   Right fTy => cont False (Just fTy)
      _ => ok ([], [])

  lowerCtors : FC -> Nat -> NatSet -> List ClosedTerm -> Nat -> List Name -> LowerM (List CtorInfo)
  lowerCtors _ _ _ _ _ [] = ok []
  lowerCtors fc sid paramPos tyArgs cid (cn :: cns) = do
    defs <- get Ctxt
    fullC <- toFullNames cn
    Just cdef <- lookupCtxtExact fullC defs.gamma
      | Nothing => failE (refuse RefUnsupported fc ("missing constructor " ++ show fullC)
                            "ensure all imported data constructors are available")
    let DCon _ ar _ = cdef.definition
      | _ => failE (refuse RefType fc ("expected a data constructor for " ++ show fullC)
                      "check this data declaration")
    cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
    let impCtor = MkCtorInfo sid fullC cid ar [] [] True
    mFields <- case binderParamMap paramPos tyArgs cTy of
      Nothing   => ok Nothing
      Just bMap => if !(tyFnPatternsMatch fc paramPos tyArgs cTy)
                     then map Just <$> lowerCtorFields fc fullC bMap 0 cTy else ok Nothing
    bindL (pure mFields) $ \mf => bindL (lowerCtors fc sid paramPos tyArgs (S cid) cns) $ \rest =>
      ok (maybe impCtor (\(es, fs) => MkCtorInfo sid fullC cid ar es fs False) mf :: rest)

  public export
  ensureSum : FC -> Name -> List ClosedTerm -> LowerM Nat
  ensureSum fc fullN rawArgs = do
    defs <- get Ctxt
    Just tdef <- lookupCtxtExact fullN defs.gamma
      | Nothing => failE (refuse RefUnsupported fc ("unknown type constructor " ++ show fullN)
                            "import the module defining this data type")
    case tdef.definition of
      TCon _ _ _ fl _ mCons _ =>
        if fl.external
          then failE (refuse RefRawPointer fc ("external opaque type " ++ show fullN ++ " is not supported")
                 "replace external host pointers with algebraic data types")
          else do
            hoInst <- extractHoInstClosed fullN rawArgs
            relPos <- relevantParamPos fullN hoInst
            keyArgs <- maskNonParams 0 relPos rawArgs
            let args = map termKey keyArgs
                key : SumKey = Right (fullN, Right args)
            st <- get LSt
            case lookup key st.sumIdMap of
              Just sid => ok sid
              Nothing => do
                let parents = fromMaybe [] (NameMap.lookup fullN st.openSums)
                Just visit <- pure (visitLayout args parents)
                  | Nothing => failE (refuse RefPolymorphism fc ("recursive layout grows in " ++ show fullN)
                                  "keep recursive data type parameters regular instead of growing them")
                let sid = st.nextSum
                let dcons = fromMaybe [] mCons
                when st.traceLower $ coreLift (ignore $ fPutStrLn stderr ("[sum#" ++ show sid ++ "] " ++ show fullN))
                Right () <- checkNonRegularData fc fullN (typeArgPositions 0 tdef.type) dcons
                  | Left err => failE err
                put LSt ({ nextSum := S sid
                         , sumIdMap $= insert key sid
                         , openSums $= NameMap.insert fullN (visit :: parents)
                         , sumInfos $= insert (cast sid) (MkSumInfo sid fullN [] False)
                         } st)
                fields <- lowerCtors fc sid relPos keyArgs 0 dcons
                later <- get LSt
                let done = { openSums := st.openSums } later
                Right cInfos <- pure fields | Left err => put LSt done >> failE err
                let payloadCtors = filter (\ci => not (isNil ci.fieldTys)) cInfos
                if isLNatTyCon fullN && isUserFC done.userMods tdef.location && length payloadCtors > 1
                  then put LSt done >> failE (refuse RefHook fc
                         ("in-place hook type " ++ show fullN ++ " has more than one constructor with fields")
                         "an in-place type may have at most one constructor holding fields")
                  else do
                    put LSt ({ sumInfos $= insert (cast sid) (MkSumInfo sid fullN cInfos False) } done)
                    ok sid
      _ => failE (refuse RefUnsupported fc ("expected TCon for " ++ show fullN)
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
    let key : SumKey = Left (termKey masked)
    st <- get LSt
    case lookup key st.sumIdMap of
      Just sid => ok sid
      Nothing => do
        let sid = st.nextSum
        pn <- intern ("PolyFn_" ++ show sid)
        let nm = UN (Basic pn)
        put LSt ({ nextSum := S sid
                 , sumIdMap $= insert key sid
                 , sumInfos $= insert (cast sid) (MkSumInfo sid nm [] False)
                 , polyTys $= insert (cast sid) masked
                 , polyMems $= insert (cast sid) []
                 } st)
        ok sid

  public export
  lowerTypeTerm : FC -> ClosedTerm -> LowerM Ty
  lowerTypeTerm fc tm = map physical <$> representation fc tm

  export
  lowerParameter : FC -> RigCount -> ClosedTerm -> LowerM (Ty, OwnershipMode)
  lowerParameter fc q tm = map (parameter q) <$> representation fc tm

  representation : FC -> ClosedTerm -> LowerM Representation
  representation fc rawTy = do
    ty <- normaliseHead rawTy
    case ty of
      TType _ _          => ok (Whole TUnit)
      Erased _ _         => ok (Whole TUnit)
      PrimVal _ (PrT pt) => ok (Whole (primTypeToTy pt))
      TDelayed _ _ inner => map (Whole . TMemo) <$> lowerTypeTerm fc inner
      Bind _ _ (Pi {}) _ => bindL (monomorphic fc ty) $ \case
        Just fn => ok (Whole fn)
        Nothing => map (Whole . TSum) <$> ensurePolySum fc ty
      _ => case unwindApp ty of
        (Ref _ (TyCon _) tn, args) => do
          fullN <- toFullNames tn
          let headArg : (Ty -> Ty) -> Core (Either FrontErr Ty)
              headArg f = case args of (a :: _) => map f <$> lowerTypeTerm fc a; [] => ok (f TUnit)
          case classifyTyConName fullN of
            Just STUnit      => ok (Whole TUnit)
            Just STBool      => ok (Whole TBool)
            Just STNat       => ok (Whole TBig)
            Just STFin       => case args of
              [nTm] => do
                mb <- closedNatBound nTm
                ok (Whole (maybe TBig finTyForBound mb))
              _ => ok (Whole TBig)
            Just STIORes     => map Receipt <$> headArg id
            Just STIO        => bindL (headArg id) $ \rTy => bindL (ensureClosHandle (RuntimeBinder TUnit Owned) rTy) $ \h => ok (Whole (TClosure h.closId))
            Just STArrayData => map Whole <$> headArg TIOArray
            Just STMut       => map Whole <$> headArg TIORef
            Just STBuffer    => ok (Whole TBuffer)
            Just STOSClock   => ok (Whole (TInt W64 Signed))
            Just STHandle    => ok (Whole (TInt W64 Signed))
            Just STRefuseFinalizer =>
              failE (refuse RefFinalizer fc ("GC finalizer pointer type " ++ show fullN ++ " is forbidden")
                "the runtime uses counted memory without GC finalizers")
            Just STRefuseThread =>
              failE (refuse RefThreads fc ("concurrency primitive type " ++ show fullN ++ " is not supported")
                "remove System.Concurrency thread primitives")
            Nothing => case !(instantiateUnitReceipt fullN args) of
              Just valTy => map Receipt <$> lowerTypeTerm fc valTy
              Nothing => case !(lookupIONewtypeTy fullN) of
                Just spec =>
                  if !(condHoldsForTyArgs spec.tokenCond args)
                    then case !(instantiateIONewtypeField spec args) of
                           Just fieldTy => representation fc fieldTy
                           Nothing      => map (Whole . TSum) <$> ensureSum fc fullN args
                    else map (Whole . TSum) <$> ensureSum fc fullN args
                Nothing =>
                  let lowerListArg : Name -> ClosedTerm -> Core (Either FrontErr Representation)
                      lowerListArg listTy a = do
                        Right a' <- canonicalizeSeqType normaliseHead a | Left rej => failE (refuseSequenceRep fc rej)
                        map (Whole . TSum) <$> ensureSum fc listTy [a']
                  in case !(discoverSequenceRep fullN) of
                    Left rej => failE (refuseSequenceRep fc rej)
                    Right (Just rep) => case args of
                      [a, _] => lowerListArg (carrierTyCon rep) a
                      _ => failE (refuseSequenceRep fc (RejPartialFamily fullN (length args)))
                    Right Nothing =>
                      if isPreludeList fullN then case args of
                        [a] => lowerListArg fullN a
                        _   => map (Whole . TSum) <$> ensureSum fc fullN args
                      else map (Whole . TSum) <$> ensureSum fc fullN args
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
