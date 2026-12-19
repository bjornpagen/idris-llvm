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
import Front.Prims.Types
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
  leafMatchesVal (As _ _ _ p) v = leafMatchesVal p v
  leafMatchesVal p (As _ _ _ v) = leafMatchesVal p v
  leafMatchesVal (Erased _ (Dotted p)) v = leafMatchesVal p v
  leafMatchesVal p (Erased _ (Dotted v)) = leafMatchesVal p v
  leafMatchesVal (Erased _ _) _ = True
  leafMatchesVal _ (Erased _ _) = True
  leafMatchesVal (PrimVal _ c1) (PrimVal _ c2) = c1 == c2
  leafMatchesVal (PrimVal _ _) (Ref _ (TyCon _) _) = False
  leafMatchesVal (Ref _ (TyCon _) _) (PrimVal _ _) = False
  leafMatchesVal (TDelayed _ r1 a) (TDelayed _ r2 b) =
    if r1 == r2 then leafMatchesVal a b else compatible r1 r2
  leafMatchesVal pat val =
    let (ph, pArgs) = unwindApp pat
        (vh, vArgs) = unwindApp val
    in case (ph, vh) of
         (Ref _ (TyCon _) pn, Ref _ (TyCon _) vn) =>
           pn == vn && length pArgs == length vArgs && listMatches pArgs vArgs
         (Ref _ (DataCon ptag _) _, Ref _ (DataCon vtag _) _) =>
           ptag == vtag && length pArgs == length vArgs && listMatches pArgs vArgs
         (Ref _ (TyCon _) _, Ref _ (DataCon _ _) _) => False
         (Ref _ (DataCon _ _) _, Ref _ (TyCon _) _) => False
         (Ref _ (TyCon _) _, Bind _ _ (Pi {}) _) => False
         (Bind _ _ (Pi {}) _, Ref _ (TyCon _) _) => False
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

    checkOne (As _ _ _ p) val = checkOne p val
    checkOne pat (As _ _ _ v) = checkOne pat v
    checkOne (Erased _ (Dotted p)) val = checkOne p val
    checkOne pat (Erased _ (Dotted v)) = checkOne pat v
    checkOne _ (Erased _ _) = pure True
    checkOne pat val = do
      val' <- normaliseHead val
      let (ph, pArgs) = unwindApp pat
          (vh, vArgs) = unwindApp val'
      case ph of
        Ref _ Func fn => do
          fullN <- toFullNames fn
          defs <- get Ctxt
          Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure True
          case gdef.definition of
            PMDef _ pmArgs body =>
              if length pArgs < length pmArgs then pure True
              else do
                let cArgs = map closedPatArg pArgs
                    (pAs, extra) = splitAt (length pmArgs) cArgs
                    toVal = \a => case a of Erased _ _ => VErased; _ => VStatic a
                Just env0 <- pure (prependLocalsExact pmArgs (map toVal pAs) LNil) | Nothing => pure True
                let initEnv : LocalEnv pmArgs = replace {p = LocalEnv} (appendNilRightNeutral pmArgs) env0
                leaves <- walkTree body (\leaf, tree => collectTyFnLeaves fc leaf initEnv extra tree)
                leavesFull <- traverse (\t => normaliseHead t >>= toFullNames) leaves
                if isNil leavesFull || any (mentionsFnName fullN) leavesFull
                  then pure True
                  else pure (any (\lf => leafMatchesVal lf val') leavesFull)
            _ => pure True
        Ref _ (TyCon _) pn =>
          case vh of
            Ref _ (TyCon _) vn =>
              if pn == vn && length pArgs == length vArgs then checkList pArgs vArgs else pure False
            _ => pure True
        Ref _ (DataCon ptag _) _ =>
          case vh of
            Ref _ (DataCon vtag _) _ =>
              if ptag == vtag && length pArgs == length vArgs then checkList pArgs vArgs else pure False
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
    peel (As _ _ _ p) = peel p
    peel (Erased _ (Dotted p)) = peel p
    peel tm = goArgs 0 (snd (unwindApp tm))

mutual
  isIOHeadWithVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                        List Name -> ClosedTerm -> Core Bool
  isIOHeadWithVisited visited rawTy = do
    ty <- normaliseHead rawTy
    case ty of
      Bind _ _ (Pi _ _ _ dom) _ => do
        d <- normaliseHead dom
        pure $ case d of PrimVal _ (PrT WorldType) => True; _ => False
      _ => case fst (unwindApp ty) of
        Ref _ (TyCon _) tn => do
          fullT <- toFullNames tn
          if classifyTyConName fullT == Just STIO
            then pure True
            else isJust <$> lookupIONewtypeTyVisited visited fullT
        _ => pure False

  lookupIONewtypeTyVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                             List Name -> Name -> Core (Maybe IONewtypeSpec)
  lookupIONewtypeTyVisited visited rawN = do
    fullN <- toFullNames rawN
    if isJust (classifyTyConName fullN) || elem fullN visited
      then pure Nothing
      else do
        st <- get LSt
        case NameMap.lookup fullN st.ioNewtypeTyMap of
          Just cached => pure cached
          Nothing => do
            res <- compute fullN
            st' <- get LSt
            put LSt ({ ioNewtypeTyMap $= NameMap.insert fullN res } st')
            pure res
    where
      checkRetArgs : Nat -> Nat -> List (Term vs) -> Bool
      checkRetArgs _ _ [] = True
      checkRetArgs expected Z _ = False
      checkRetArgs expected (S rem) (Local _ _ idx _ :: rest) =
        idx == expected && checkRetArgs (minus expected 1) rem rest
      checkRetArgs _ _ _ = False

      walkParams : {vs : Scope} -> Name -> Name -> Nat -> Nat -> Term vs -> ClosedTerm -> Core (Maybe IONewtypeSpec)
      walkParams fullN fullD arity Z (Bind _ _ (Pi _ rig _ _) cod) (Bind _ _ (Pi _ _ _ domClosed) _) =
        if isErased rig || isLinear rig
          then pure Nothing
          else case cod of
            Bind _ _ (Pi {}) _ => pure Nothing
            _ => case unwindApp cod of
              (Ref _ (TyCon _) retTn, retArgs) => do
                retFull <- toFullNames retTn
                if retFull == fullN && length retArgs == arity && checkRetArgs arity arity retArgs
                  then do
                    okIO <- isIOHeadWithVisited (fullN :: visited) domClosed
                    pure (if okIO then Just (MkIONewtypeSpec fullN fullD arity) else Nothing)
                  else pure Nothing
              _ => pure Nothing
      walkParams fullN fullD arity (S rem) (Bind _ _ (Pi _ rig _ _) cod) (Bind _ _ (Pi _ _ _ _) codClosed) =
        if not (isErased rig)
          then pure Nothing
          else walkParams fullN fullD arity rem cod (subst (Erased EmptyFC Placeholder) codClosed)
      walkParams _ _ _ _ _ _ = pure Nothing

      compute : Name -> Core (Maybe IONewtypeSpec)
      compute fullN = do
        defs <- get Ctxt
        Just tdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
        TCon arity paramPos _ fl _ (Just [dcon]) _ <- pure tdef.definition | _ => pure Nothing
        if fl.external || NatSet.size paramPos /= arity
          then pure Nothing
          else do
            fullD <- toFullNames dcon
            Just cdef <- lookupCtxtExact fullD defs.gamma | Nothing => pure Nothing
            DCon _ dArity _ <- pure cdef.definition | _ => pure Nothing
            if dArity /= S arity
              then pure Nothing
              else do
                cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
                walkParams fullN fullD arity arity cTy cTy

||| Classify a non-indexed single-constructor wrapper over `PrimIO`/`IO`
||| (such as `Core.Core.Core`) so it uses the same zero-wrapper representation
||| and direct IO calling convention as `PrimIO.IO`.
public export
lookupIONewtypeTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Name -> Core (Maybe IONewtypeSpec)
lookupIONewtypeTy = lookupIONewtypeTyVisited []

public export
instantiateIONewtypeField : {auto c : Ref Ctxt Defs} -> IONewtypeSpec -> List ClosedTerm -> Core (Maybe ClosedTerm)
instantiateIONewtypeField spec args =
  if length args /= spec.numParams then pure Nothing
  else do
    defs <- get Ctxt
    Just cdef <- lookupCtxtExact spec.dconName defs.gamma | Nothing => pure Nothing
    cTy <- unfoldPiSpine Env.empty cdef.type >>= toFullNames
    peel args cTy
  where
    peel : List ClosedTerm -> ClosedTerm -> Core (Maybe ClosedTerm)
    peel [] ty = do
      Bind _ _ (Pi _ _ _ dom) _ <- normaliseHead ty | _ => pure Nothing
      pure (Just dom)
    peel (a :: as) ty = do
      Bind _ _ (Pi {}) cod <- normaliseHead ty | _ => pure Nothing
      peel as (subst a cod)

public export
lookupIONewtypeCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     Name -> Core (Maybe IONewtypeSpec)
lookupIONewtypeCon rawD = do
  fullD <- toFullNames rawD
  if isJust (classifyDataCon fullD)
    then pure Nothing
    else do
    st <- get LSt
    case NameMap.lookup fullD st.ioNewtypeConMap of
      Just cached => pure cached
      Nothing => do
        res <- compute fullD
        st' <- get LSt
        put LSt ({ ioNewtypeConMap $= NameMap.insert fullD res } st')
        pure res
  where
    retTyCon : ClosedTerm -> Core (Maybe Name)
    retTyCon ty = case !(normaliseHead ty) of
      Bind _ _ (Pi {}) cod => retTyCon (subst (Erased EmptyFC Placeholder) cod)
      t => case fst (unwindApp t) of
        Ref _ (TyCon _) tn => Just <$> toFullNames tn
        _ => pure Nothing

    compute : Name -> Core (Maybe IONewtypeSpec)
    compute fullD = do
      defs <- get Ctxt
      Just cdef <- lookupCtxtExact fullD defs.gamma | Nothing => pure Nothing
      DCon _ dArity _ <- pure cdef.definition | _ => pure Nothing
      Just tn <- retTyCon cdef.type | Nothing => pure Nothing
      Just spec <- lookupIONewtypeTy tn | Nothing => pure Nothing
      pure (if spec.dconName == fullD && dArity == S spec.numParams then Just spec else Nothing)

||| Recognize a pure single-argument projection (or 0-arity / eta-expanded alias
||| to one, such as Idris 2's prefix record projections `runCore = .runCore`)
||| that unwraps an IO newtype without evaluating or discarding any other
||| runtime argument. Returns `(totalArity, scrutArgIdx)`.
lookupIOUnwrapFnVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                          List Name -> Name -> Core (Maybe (Nat, Nat))
lookupIOUnwrapFnVisited visited rawF = do
  fullF <- toFullNames rawF
  if elem fullF visited
    then pure Nothing
    else do
      st <- get LSt
      case NameMap.lookup fullF st.ioUnwrapFnMap of
        Just cached => pure cached
        Nothing => do
          res <- compute fullF
          st' <- get LSt
          put LSt ({ ioUnwrapFnMap $= NameMap.insert fullF res } st')
          pure res
  where
    checkParamRigs : Nat -> Nat -> Nat -> ClosedTerm -> Core Bool
    checkParamRigs _ Z _ _ = pure True
    checkParamRigs pos (S rem) scrutIdx ty = do
      Bind _ _ (Pi _ rig _ _) cod <- normaliseHead ty | _ => pure False
      let okHere = if pos == scrutIdx then not (isErased rig) else isErased rig
      if not okHere then pure False
        else checkParamRigs (S pos) rem scrutIdx (subst (Erased EmptyFC Placeholder) cod)

    extractAlias : {0 vs : Scope} -> Nat -> Term vs -> Maybe (Name, Nat, List (Maybe Nat))
    extractAlias extra (Bind _ _ (Lam {}) sc) = extractAlias (S extra) sc
    extractAlias extra tm = case unwindApp tm of
      (Ref _ Func target, targetArgs) =>
        Just (target, extra, map (\case Local _ _ i _ => Just i; _ => Nothing) targetArgs)
      _ => Nothing

    compute : Name -> Core (Maybe (Nat, Nat))
    compute fullF = do
      defs <- get Ctxt
      Just gdef <- lookupCtxtExact fullF defs.gamma | Nothing => pure Nothing
      PMDef _ pmArgs body <- pure gdef.definition | _ => pure Nothing
      let ar = length pmArgs
      mIdx <- walkTree body $ \leaf, tree => case tree of
        Case idx _ _ [ConCase cn _ cargs (STerm _ rhs)] => do
          Just spec <- lookupIONewtypeCon cn | Nothing => pure Nothing
          let nArgs = length cargs
          if nArgs >= 1 && nArgs <= S spec.numParams && idx < ar
            then do
              Local _ _ rIdx _ <- leafTerm leaf rhs | _ => pure Nothing
              pure (if rIdx == minus nArgs 1 then Just (Left idx) else Nothing)
            else pure Nothing
        STerm _ rhs => do
          tm <- leafTerm leaf rhs
          pure (map Right (extractAlias 0 tm))
        _ => pure Nothing
      case mIdx of
        Nothing => pure Nothing
        Just (Left idx) => do
          okRigs <- checkParamRigs 0 ar idx gdef.type
          pure (if okRigs then Just (ar, idx) else Nothing)
        Just (Right (target, extra, argIdxs)) => do
          Just (uAr, uIdx) <- lookupIOUnwrapFnVisited (fullF :: visited) target | Nothing => pure Nothing
          let totalAr = ar + extra
              nSupplied = length argIdxs
          if nSupplied > uAr
            then pure Nothing
            else if uIdx < nSupplied
              then case getAt uIdx argIdxs of
                Just (Just rawIdx) =>
                  let pos = if rawIdx < extra then ar + minus extra (S rawIdx) else minus rawIdx extra
                      finalAr = totalAr + minus uAr nSupplied
                  in if pos < totalAr
                       then do
                         okRigs <- checkParamRigs 0 finalAr pos gdef.type
                         pure (if okRigs then Just (finalAr, pos) else Nothing)
                       else pure Nothing
                _ => pure Nothing
              else
                let finalAr = totalAr + minus uAr nSupplied
                    pos = totalAr + minus uIdx nSupplied
                in do
                  okRigs <- checkParamRigs 0 finalAr pos gdef.type
                  pure (if okRigs then Just (finalAr, pos) else Nothing)

public export
lookupIOUnwrapFn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Name -> Core (Maybe (Nat, Nat))
lookupIOUnwrapFn = lookupIOUnwrapFnVisited []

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
    case binderParamMap paramPos tyArgs cTy of
      Nothing =>
        bindL (lowerCtors fc sid paramPos tyArgs (S cid) cns) $ \rest =>
          ok (MkCtorInfo sid fullC cid ar [] [] True :: rest)
      Just bMap => do
        fnOk <- tyFnPatternsMatch fc paramPos tyArgs cTy
        if not fnOk
          then bindL (lowerCtors fc sid paramPos tyArgs (S cid) cns) $ \rest =>
                 ok (MkCtorInfo sid fullC cid ar [] [] True :: rest)
          else bindL (lowerCtorFields fc fullC bMap 0 cTy) $ \(erasedPos, fieldTys) =>
               bindL (lowerCtors fc sid paramPos tyArgs (S cid) cns) $ \rest =>
                 ok (MkCtorInfo sid fullC cid ar erasedPos fieldTys False :: rest)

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
            Nothing => case !(lookupIONewtypeTy fullN) of
              Just spec => case !(instantiateIONewtypeField spec args) of
                Just fieldTy => representation fc fieldTy
                Nothing      => map (Whole . TSum) <$> ensureSum fc fullN args
              Nothing => map (Whole . TSum) <$> ensureSum fc fullN args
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
