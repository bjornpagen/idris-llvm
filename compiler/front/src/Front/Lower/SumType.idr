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
import Core.Primitives.Names
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Term
import Core.TT.Term.Subst
import Core.TT.Var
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
import Libraries.Data.List.SizeOf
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
  pure [foldl (App fc) (substStaticEnv lenv tm) extra]
collectTyFnLeaves fc leaf lenv extra (Case _ _ _ alts) =
  concat <$> traverse (\case
    ConCase _ _ cargs sc => collectTyFnLeaves fc leaf (prependErased cargs lenv) extra sc
    DelayCase _ _ sc     => collectTyFnLeaves fc leaf (LCons VErased (LCons VErased lenv)) extra sc
    ConstCase _ sc       => collectTyFnLeaves fc leaf lenv extra sc
    DefaultCase sc       => collectTyFnLeaves fc leaf lenv extra sc) alts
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
  Just cTy <- constructorType cn | Nothing => checkNonRegularData fc tyN paramPos cns
  maybe (checkNonRegularData fc tyN paramPos cns) (pure . Left) (checkCtor [] 0 (peelRetArgs 0 cTy) cTy)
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

    checkArgs : {vs : Scope} -> Nat -> List (Nat, Maybe Nat) -> Nat -> List (Term vs) -> Maybe FrontErr
    checkArgs _ _ _ [] = Nothing
    checkArgs depth retBinds idx (a :: as) =
      let growsParam = case lookup idx retBinds of
                         Just (Just bPos) => termSize a > 1 && bPos < depth && elem (minus (minus depth 1) bPos) (freeIndicesTerm 0 a)
                         _ => False
      in if growsParam
           then let shown = pack (stripIdx (unpack (show a)))
                    grows = \what => Just (refuse RefPolymorphism fc (what ++ shown)
                                             "keep recursive data type parameters regular instead of growing them") in
                if mentionsSnoc a then grows ("non-regular recursive type " ++ show tyN ++ " has a shape whose rank no analysis fixes: ")
                else if NatSet.elem idx paramPos then grows ("non-regular recursive data type " ++ show tyN ++ " grows parameter to ")
                else checkArgs depth retBinds (S idx) as
           else checkArgs depth retBinds (S idx) as

    findGrowth : {vs : Scope} -> Nat -> List (Nat, Maybe Nat) -> Term vs -> Maybe FrontErr
    findGrowth depth retBinds tm@(App {}) = case unwindApp tm of
      (Ref _ (TyCon _) tn, args) => if tn == tyN then checkArgs depth retBinds 0 args else head' (mapMaybe (findGrowth depth retBinds) args)
      (h, args) => findGrowth depth retBinds h <|> head' (mapMaybe (findGrowth depth retBinds) args)
    findGrowth depth retBinds (Bind _ nm (Pi _ rig _ dom) sc) =
      (if isErased rig then Nothing else findGrowth depth retBinds dom) <|> findGrowth {vs = nm :: vs} (S depth) retBinds sc
    findGrowth _ _ _ = Nothing

    checkCtor : (vs : Scope) -> Nat -> List (Nat, Maybe Nat) -> Term vs -> Maybe FrontErr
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

-- Consuming a receipt consumes its World, not its unrestricted payload.
-- A collapsed family inherits that restriction from any carrying branch.
data Representation = Whole Ty | Carried Ty

total
physical : Representation -> Ty
physical (Whole t) = t
physical (Carried t) = t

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
mergeRep x _ _ _ = Common (Carried (physical x)) (\_, eq => case eq of Refl impossible)

total
agreement : (x : Representation) -> (xs : List Representation) -> Agreement (x :: xs)
agreement x [] = Common x (\_, eq => [sym eq])
agreement x (y :: xs) = case agreement y xs of
  Separate => Separate
  Common rep same => case decEqTy (physical x) (physical rep) of
    No _ => Separate
    Yes eq => mergeRep x rep eq same

-- One call cannot promise sole ownership of an environment introduced
-- later by defunctionalization. Captured values keep their own obligations.
total
sourceCell : Ty -> Bool
sourceCell (TClosure _) = False
sourceCell t = isManagedTy t

total
parameter : RigCount -> Representation -> (Ty, OwnershipMode)
parameter q (Whole t) = (t, if sourceCell t && isLinear q then Unique else Owned)
parameter _ (Carried t) = (t, Owned)

total
0 uniqueSource : (q : RigCount) -> (rep : Representation) ->
                 snd (parameter q rep) = Unique ->
                 (rep = Whole (physical rep), sourceCell (physical rep) && isLinear q = True)
uniqueSource _ (Carried _) Refl impossible
uniqueSource q (Whole t) eq with (sourceCell t && isLinear q) proof check
  _ | True = (Refl, Refl)
  _ | False = case eq of Refl impossible

total
0 callMode : (q : RigCount) -> (k : Nat) -> parameter q (Whole (TClosure k)) = (TClosure k, Owned)
callMode _ _ = Refl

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
      _ => Erased EmptyFC Placeholder
    _ => Erased EmptyFC Placeholder

evalTyFnLeaves : {auto c : Ref Ctxt Defs} -> FC -> (pmArgs : Scope) -> Body pmArgs -> List ClosedTerm -> Core (Maybe (List ClosedTerm))
evalTyFnLeaves fc pmArgs body args =
  if length args < length pmArgs then pure Nothing else do
    let (pArgs, extra) = splitAt (length pmArgs) args
        toVal = \a => case a of Erased _ _ => VErased; _ => VStatic a
    Just env0 <- pure (prependLocalsExact pmArgs (map toVal pArgs) LNil) | Nothing => pure Nothing
    let initEnv : LocalEnv pmArgs = replace {p = LocalEnv} (appendNilRightNeutral pmArgs) env0
    Just <$> walkTree body (\leaf, tree => collectTyFnLeaves fc leaf initEnv extra tree)

lookupPmDef : {auto c : Ref Ctxt Defs} -> Name -> Core (Maybe (GlobalDef, (pmArgs : Scope ** Body pmArgs)))
lookupPmDef fullN = do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
  PMDef _ pmArgs body <- pure gd.definition | _ => pure Nothing
  pure (Just (gd, (pmArgs ** body)))

tyFnPatternsMatch : {auto c : Ref Ctxt Defs} -> FC -> NatSet -> List ClosedTerm -> ClosedTerm -> Core Bool
tyFnPatternsMatch fc paramPos tyArgs = peel
  where
    checkOne : {0 vs : Scope} -> Term vs -> ClosedTerm -> Core Bool
    checkList : {0 vs : Scope} -> List (Term vs) -> List ClosedTerm -> Core Bool

    checkOne rawP rawV = case (stripWrap rawP, stripWrap rawV) of
      (_, Erased _ _) => pure True
      -- A variable matches any index, so one with no normal form is not run.
      (Local {}, _) => pure True
      (pat, val) => do
        val' <- normaliseHead val
        let (ph, pArgs) = unwindApp pat
            (vh, vArgs) = unwindApp val'
        case ph of
          Ref _ Func fn => do
            fullN <- toFullNames fn
            Just (_, (pmArgs ** body)) <- lookupPmDef fullN | Nothing => pure True
            Just leaves <- evalTyFnLeaves fc pmArgs body (map closedPatArg pArgs) | Nothing => pure True
            leavesFull <- traverse (\t => normaliseHead t >>= toFullNames) leaves
            pure (isNil leavesFull || any (mentionsFnName fullN) leavesFull || any (\lf => termCompat lf val') leavesFull)
          Ref _ (TyCon _) pn => case vh of
            Ref _ (TyCon _) vn => if pn == vn && length pArgs == length vArgs then checkList pArgs vArgs else pure False
            _ => pure True
          Ref _ (DataCon ptag _) _ => case vh of
            Ref _ (DataCon vtag _) _ => if ptag == vtag && length pArgs == length vArgs then checkList pArgs vArgs else pure False
            _ => pure True
          _ => pure True

    checkList [] [] = pure True
    checkList (p :: ps) (v :: vs) = if !(checkOne p v) then checkList ps vs else pure False
    checkList _ _ = pure True

    goArgs : {0 vs : Scope} -> Nat -> List (Term vs) -> Core Bool
    goArgs _ [] = pure True
    goArgs idx (rArg :: rest) =
      if NatSet.elem idx paramPos
        then case getAt idx tyArgs of
               Just val => if !(checkOne rArg val) then goArgs (S idx) rest else pure False
               Nothing  => goArgs (S idx) rest
        else goArgs (S idx) rest

    peel : {0 vs : Scope} -> Term vs -> Core Bool
    peel (Bind _ _ (Pi {}) sc) = peel sc
    peel tm                    = goArgs 0 (snd (unwindApp (stripWrap tm)))

normHeadIn : {auto c : Ref Ctxt Defs} -> {vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
normHeadIn env raw = case getFn raw of
  Ref _ Func _ => normaliseIn env raw
  Meta {}      => normaliseIn env raw
  _            => toFullNames raw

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

export
dconRetTyCon : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core (Maybe Name)
dconRetTyCon ty = case !(normaliseHead ty) of
  Bind _ _ (Pi {}) cod => dconRetTyCon (subst (Erased EmptyFC Placeholder) cod)
  t => case fst (unwindApp t) of
    Ref _ (TyCon _) tn => Just <$> toFullNames tn
    _ => pure Nothing

instantiateCtorBinders : {auto c : Ref Ctxt Defs} -> FC -> IntMap ClosedTerm -> ClosedTerm ->
                         Core (List (Nat, Bool, Lazy ClosedTerm))
instantiateCtorBinders fc bMap = go zero []
  where
    go : SizeOf vs -> SubstEnv vs [] -> Term vs -> Core (List (Nat, Bool, Lazy ClosedTerm))
    go sz env ty = do
      Arrow n sub rig dom sc <- piHead sz env ty | NonPi => pure []
      ((size n, isErased rig, delay (substs n sub (Core.Name.Scoped.embed dom))) ::) <$>
        go (suc n) (fromMaybe (Erased fc Placeholder) (lookup (cast (size n)) bMap) :: sub) sc

instantiateDConField : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> Name -> List (Nat, Nat) -> Nat ->
                       List ClosedTerm -> Core (Maybe ClosedTerm)
instantiateDConField dconName paramBinds targetIdx tyArgs = do
  Just cTy <- constructorType dconName | Nothing => pure Nothing
  let bMap = foldl (\m, (bp, tyP) => maybe m (\t => insert (cast bp) t m) (getAt tyP tyArgs)) IntMap.empty paramBinds
  map (\(_, _, dom) => force dom) . find (\(p, _, _) => p == targetIdx) <$> instantiateCtorBinders EmptyFC bMap cTy

singleCtorTCon : {auto c : Ref Ctxt Defs} -> Name -> Nat -> Core (Maybe (Name, Nat, Nat, ClosedTerm))
singleCtorTCon fullN extraFields = do
  defs <- get Ctxt
  Just (TCon arity paramPos _ fl _ (Just [dcon]) _) <- lookupDefExact fullN defs.gamma | _ => pure Nothing
  False <- pure (fl.external || NatSet.size paramPos /= arity) | True => pure Nothing
  fullD <- toFullNames dcon
  Just cdef <- lookupCtxtExact fullD defs.gamma | Nothing => pure Nothing
  DCon _ dArity _ <- pure cdef.definition | _ => pure Nothing
  True <- pure (dArity == arity + extraFields) | False => pure Nothing
  (\cTy => Just (fullD, arity, dArity, cTy)) <$> (unfoldPiSpine Env.empty cdef.type >>= toFullNames)

lookupDConSpec : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 (LowerState -> NameMap (Maybe a)) ->
                 ((NameMap (Maybe a) -> NameMap (Maybe a)) -> LowerState -> LowerState) ->
                 (Name -> Core (Maybe a)) -> (a -> Name) -> (a -> Nat) -> Name -> Core (Maybe a)
lookupDConSpec getMap updMap lookupTy getDCon getAr rawD = do
  fullD <- toFullNames rawD
  False <- pure (isJust (classifyDataCon fullD)) | True => pure Nothing
  cachedNameMap getMap updMap fullD $ do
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
  False <- pure (isJust (classifyTyConName fullN)) | True => pure Nothing
  cachedNameMap (.receiptTyMap) (\f, s => { receiptTyMap $= f } s) fullN $ do
    Just (fullD, arity, dArity, cTy) <- singleCtorTCon fullN 2 | Nothing => pure Nothing
    let walk : {vs : Scope} -> Env Term vs -> Nat -> List Nat -> Maybe (Nat, NatSet) ->
               Maybe (Nat, Core (Maybe (Maybe Nat))) -> Term vs -> Core (Maybe ReceiptSpec)
        walk env pos erased mVal mTok (Bind _ _ b@(Pi _ rig _ dom) cod) =
          if isErased rig then walk (b :: env) (S pos) (pos :: erased) mVal mTok cod
          else if isLinear rig then maybe (walk (b :: env) (S pos) erased mVal (Just (pos, classifyUnitDom pos env dom)) cod) (const (pure Nothing)) mTok
          else maybe (walk (b :: env) (S pos) erased (Just (pos, freeIndicesSet 0 dom)) mTok cod) (const (pure Nothing)) mVal
        walk _ pos erased (Just (valIdx, valFree)) (Just (tokIdx, tokCheck)) ret = do
          True <- pure (pos == dArity && length erased == arity && not (tokIdx < valIdx && NatSet.elem (minus (minus valIdx 1) tokIdx) valFree)) | False => pure Nothing
          Just pBinds <- checkRetParams fullN arity dArity erased ret | Nothing => pure Nothing
          case !tokCheck of
            Just Nothing   => pure (Just (MkReceiptSpec fullN fullD arity dArity valIdx tokIdx pBinds TokAlwaysUnit))
            Just (Just bp) => pure (map (\tyP => MkReceiptSpec fullN fullD arity dArity valIdx tokIdx pBinds (TokParamUnit tyP bp)) (lookup bp pBinds))
            Nothing        => pure Nothing
        walk _ _ _ _ _ _ = pure Nothing
    walk Env.empty 0 [] Nothing Nothing cTy

public export
lookupReceiptCon : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Name -> Core (Maybe ReceiptSpec)
lookupReceiptCon = lookupDConSpec (.receiptConMap) (\f, s => { receiptConMap $= f } s) lookupReceiptTy (.dconName) (.dconArity)

public export
instantiateUnitReceipt : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                         Name -> List ClosedTerm -> Core (Maybe ClosedTerm)
instantiateUnitReceipt fullN args = case classifyTyConName fullN of
  Just STIORes => pure (head' args)
  Just _       => pure Nothing
  Nothing      => do
    Just spec <- lookupReceiptTy fullN | Nothing => pure Nothing
    if length args == spec.numParams && !(condHoldsForTyArgs spec.tokenCond args)
      then instantiateDConField spec.dconName spec.paramBinds spec.valIdx args else pure Nothing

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
          _ => do
            True <- pure (isLinear rig) | False => pure Nothing
            (Ref _ (TyCon _) rTn, rArgs) <- unwindApp <$> normHeadIn (b :: env) pCod0 | _ => pure Nothing
            rFull <- toFullNames rTn
            case pDom of
              Local _ _ dbIdx _ => do
                Just bp <- pure (binderPos depth dbIdx) | Nothing => pure Nothing
                Just tyP <- pure (lookup bp paramBinds) | Nothing => pure Nothing
                Just rSpec <- lookupReceiptTy rFull | Nothing => pure Nothing
                TokParamUnit rTyP _ <- pure rSpec.tokenCond | _ => pure Nothing
                Just (Local _ _ rDb _) <- pure (getAt rTyP rArgs) | _ => pure Nothing
                pure (if binderPos (S depth) rDb == Just bp then Just (TokParamUnit tyP bp) else Nothing)
              _ => do
                True <- isUnitTokenTerm env pDom | False => pure Nothing
                case classifyTyConName rFull of
                  Just STIORes => pure (Just TokAlwaysUnit)
                  Just _       => pure Nothing
                  Nothing => do
                    Just rSpec <- lookupReceiptTy rFull | Nothing => pure Nothing
                    case rSpec.tokenCond of
                      TokAlwaysUnit => pure (Just TokAlwaysUnit)
                      TokParamUnit rTyP _ =>
                        maybe (pure Nothing) (\sArg => (\u => if u then Just TokAlwaysUnit else Nothing) <$> isUnitTokenTerm (b :: env) sArg) (getAt rTyP rArgs)
      _ => do
        (Ref _ (TyCon _) tn, args) <- pure (unwindApp dom) | _ => pure Nothing
        fullT <- toFullNames tn
        if classifyTyConName fullT == Just STIO then pure (Just TokAlwaysUnit) else do
          Just innerSpec <- lookupIONewtypeTyVisited visited fullT | Nothing => pure Nothing
          case innerSpec.tokenCond of
            TokAlwaysUnit => pure (Just TokAlwaysUnit)
            TokParamUnit innerTyP _ => do
              Just sArg <- pure (getAt innerTyP args) | Nothing => pure Nothing
              case !(classifyUnitDom depth env sArg) of
                Just Nothing   => pure (Just TokAlwaysUnit)
                Just (Just bp) => pure (map (\tyP => TokParamUnit tyP bp) (lookup bp paramBinds))
                Nothing        => pure Nothing

  lookupIONewtypeTyVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                             List Name -> Name -> Core (Maybe IONewtypeSpec)
  lookupIONewtypeTyVisited visited rawN = do
    fullN <- toFullNames rawN
    False <- pure (isJust (classifyTyConName fullN) || elem fullN visited) | True => pure Nothing
    cachedNameMap (.ioNewtypeTyMap) (\f, s => { ioNewtypeTyMap $= f } s) fullN $ do
      Just (fullD, arity, dArity, cTy) <- singleCtorTCon fullN 1 | Nothing => pure Nothing
      let walk : {vs : Scope} -> Env Term vs -> Nat -> List Nat ->
                 Maybe (Nat, List (Nat, Nat) -> Core (Maybe UnitTokenCond)) -> Term vs -> Core (Maybe IONewtypeSpec)
          walk env pos erased mField (Bind _ _ b@(Pi _ rig _ dom) cod) =
            if isErased rig then walk (b :: env) (S pos) (pos :: erased) mField cod
            else if isLinear rig then pure Nothing
            else maybe (walk (b :: env) (S pos) erased (Just (pos, \pBinds => analyzeActionDom (fullN :: visited) pos pBinds env dom)) cod)
                       (const (pure Nothing)) mField
          walk _ pos erased (Just (fieldIdx, checkDom)) ret = do
            True <- pure (pos == dArity && length erased == arity) | False => pure Nothing
            Just pBinds <- checkRetParams fullN arity dArity erased ret | Nothing => pure Nothing
            map (MkIONewtypeSpec fullN fullD arity fieldIdx pBinds) <$> checkDom pBinds
          walk _ _ _ _ _ = pure Nothing
      walk Env.empty 0 [] Nothing cTy

||| Classify a non-indexed single-constructor wrapper over a unit-state action
||| (such as `Core.Core.Core`, `Control.Monad.ST.ST`, or `Linear.ST.ST`).
public export
lookupIONewtypeTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    Name -> Core (Maybe IONewtypeSpec)
lookupIONewtypeTy = lookupIONewtypeTyVisited []

public export
instantiateIONewtypeField : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> IONewtypeSpec -> List ClosedTerm -> Core (Maybe ClosedTerm)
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
    _ => do
      Just spec <- lookupIONewtypeCon fullD | Nothing => pure Nothing
      pure (if length dArgs == S spec.numParams then map (, spec.tokenCond) (getAt spec.fieldIdx dArgs) else Nothing)

||| If `rawTy` is a unit-state action (`PrimIO a`, `IO a`, `(1 st : ()) -> UnitReceipt a`,
||| or an instantiated `IONewtypeSpec` whose state parameter normalizes to unit),
||| return its inner result type `a`.
public export
extractUnitActionInnerTy : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                           ClosedTerm -> Core (Maybe ClosedTerm)
extractUnitActionInnerTy rawTy = case !(normaliseHead rawTy) of
  Bind _ _ (Pi _ rig _ dom) cod => do
    d <- normaliseHead dom
    let isWorld = case d of PrimVal _ (PrT WorldType) => True; _ => False
    if isWorld || (isLinear rig && !(isUnitTokenType d))
      then normaliseHead (subst (Erased EmptyFC Placeholder) cod) >>= extractUnitReceiptVal
      else pure Nothing
  ty => do
    (Ref _ (TyCon _) tn, args) <- pure (unwindApp ty) | _ => pure Nothing
    fullT <- toFullNames tn
    case classifyTyConName fullT of
      Just STIO => pure (head' args)
      Just _    => pure Nothing
      Nothing   => do
        Just spec <- lookupIONewtypeTy fullT | Nothing => pure Nothing
        True <- condHoldsForTyArgs spec.tokenCond args | False => pure Nothing
        Just fieldTy <- instantiateIONewtypeField spec args | Nothing => pure Nothing
        extractUnitActionInnerTy fieldTy

public export
isUnitStateAction : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    ClosedTerm -> Core Bool
isUnitStateAction ty = isJust <$> extractUnitActionInnerTy ty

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
  False <- pure (elem fullF visited) | True => pure Nothing
  cachedNameMap (.ioUnwrapFnMap) (\f, s => { ioUnwrapFnMap $= f } s) fullF (compute fullF)
  where
    extractDomUnitParam : {vs : Scope} -> Nat -> Env Term vs -> IONewtypeSpec -> Term vs -> Core (Maybe (Maybe Nat))
    extractDomUnitParam pos env spec rawDom = case spec.tokenCond of
      TokAlwaysUnit => pure (Just Nothing)
      TokParamUnit tyP _ => do
        (Ref _ (TyCon _) tn, dArgs) <- unwindApp <$> normHeadIn env rawDom | _ => pure Nothing
        True <- (== spec.tyConName) <$> toFullNames tn | False => pure Nothing
        maybe (pure Nothing) (classifyUnitDom pos env) (getAt tyP dArgs)

    checkUnwrapType : {vs : Scope} -> Nat -> Nat -> Nat -> Maybe Nat -> Maybe IONewtypeSpec ->
                      Env Term vs -> Term vs -> Maybe (Maybe Nat) -> Maybe (Maybe Nat) -> Core (Maybe (Maybe Nat))
    checkUnwrapType _ Z _ Nothing (Just _) _ _ mActU _  = pure mActU
    checkUnwrapType _ Z _ Nothing Nothing  _ _ _ _      = pure (Just Nothing)
    checkUnwrapType _ Z _ (Just _) (Just _) _ _ (Just aU) (Just sU) = pure (if aU == sU then Just aU else Nothing)
    checkUnwrapType _ Z _ (Just _) (Just _) _ _ _ _     = pure Nothing
    checkUnwrapType _ Z _ (Just _) Nothing _ _ _ mStU   = pure mStU
    checkUnwrapType pos (S rem') actIdx mStIdx mSpec env rawTy mActU mStU = do
      Bind _ _ b@(Pi _ rig _ dom) cod <- (case rawTy of Bind _ _ (Pi {}) _ => pure rawTy; _ => normaliseIn env rawTy) | _ => pure Nothing
      if pos == actIdx
        then do
          False <- pure (isErased rig || isLinear rig) | True => pure Nothing
          Just aU <- maybe (pure (Just Nothing)) (\spec => extractDomUnitParam pos env spec dom) mSpec | Nothing => pure Nothing
          checkUnwrapType (S pos) rem' actIdx mStIdx mSpec (b :: env) cod (Just aU) mStU
        else if mStIdx == Just pos then do
          True <- pure (isLinear rig) | False => pure Nothing
          Just sU <- classifyUnitDom pos env dom | Nothing => pure Nothing
          checkUnwrapType (S pos) rem' actIdx mStIdx mSpec (b :: env) cod mActU (Just sU)
        else if not (isErased rig) then pure Nothing
        else checkUnwrapType (S pos) rem' actIdx mStIdx mSpec (b :: env) cod mActU mStU

    compute : Name -> Core (Maybe IOUnwrapKind)
    compute fullF = do
      Just (gdef, (pmArgs ** body)) <- lookupPmDef fullF | Nothing => pure Nothing
      let ar = length pmArgs
      mHit <- walkTree body $ \leaf, tree => case tree of
        Case idx _ _ [ConCase cn _ cargs (STerm _ rhs)] => do
          Just spec <- lookupIONewtypeCon cn | Nothing => pure Nothing
          let nArgs = length cargs
          True <- pure (nArgs == S spec.numParams && idx < ar) | False => pure Nothing
          case !(leafTerm leaf rhs) of
            Local _ _ rIdx _ => pure (if rIdx == spec.fieldIdx then Just (Left (idx, Nothing, spec)) else Nothing)
            App _ (Local _ _ fIdx _) (Local _ _ stVarIdx _) =>
              let stParam = minus stVarIdx nArgs in
              pure (if fIdx == spec.fieldIdx && stVarIdx >= nArgs && stParam < ar && stParam /= idx
                      then Just (Left (idx, Just stParam, spec)) else Nothing)
            _ => pure Nothing
        STerm _ rhs => map Right . extractAliasArgs 0 <$> leafTerm leaf rhs
        _ => pure Nothing
      case mHit of
        Nothing => pure Nothing
        Just (Left (idx, mStParam, spec)) => do
          gTy <- unfoldPiSpine Env.empty gdef.type >>= toFullNames
          Just mUnitP <- checkUnwrapType 0 ar idx mStParam (Just spec) Env.empty gTy Nothing Nothing | Nothing => pure Nothing
          pure (Just (maybe (IOUnwrap ar idx mUnitP) (\stParam => IOExec ar idx stParam mUnitP) mStParam))
        Just (Right (target, extra, argIdxs)) => do
          Just kind <- lookupIOUnwrapFnVisited (fullF :: visited) target | Nothing => pure Nothing
          let totalAr = ar + extra; nSupplied = length argIdxs
              finishAlias : Nat -> Nat -> Maybe Nat -> Maybe Nat -> (Nat -> Nat -> Maybe Nat -> IOUnwrapKind) -> Core (Maybe IOUnwrapKind)
              finishAlias uAr uAct mUSt uUnitP mk = do
                True <- pure (nSupplied <= uAr) | False => pure Nothing
                Just pos <- pure (mapAliasPos ar extra argIdxs uAct) | Nothing => pure Nothing
                Just mStPos <- pure (maybe (Just Nothing) (map Just . mapAliasPos ar extra argIdxs) mUSt) | Nothing => pure Nothing
                True <- pure (mStPos /= Just pos) | False => pure Nothing
                Just mappedU <- pure (mapAliasUnitPos ar extra argIdxs uUnitP) | Nothing => pure Nothing
                let finalAr = totalAr + minus uAr nSupplied
                gTy <- unfoldPiSpine Env.empty gdef.type >>= toFullNames
                maybe Nothing (\_ => Just (mk finalAr pos mappedU)) <$> checkUnwrapType 0 finalAr pos mStPos Nothing Env.empty gTy Nothing Nothing
          case kind of
            IOUnwrap uAr uIdx uUnitP     => finishAlias uAr uIdx Nothing uUnitP IOUnwrap
            IOExec uAr uAct uSt uUnitP   => finishAlias uAr uAct (Just uSt) uUnitP (\fAr, aP, mU =>
              maybe (IOUnwrap fAr aP mU) (\sP => IOExec fAr aP sP mU) (mapAliasPos ar extra argIdxs uSt))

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
    _ => (\case Just (IOExec ar a s u) => Just (ar, a, s, u); _ => Nothing) <$> lookupIOUnwrapFn fullF

||| An action at `actIdx` and a continuation at `kIdx`, all else erased.
export
checkRigs : {auto c : Ref Ctxt Defs} -> (linearAct : Bool) -> Nat -> Nat -> Nat -> ClosedTerm -> Core Bool
checkRigs linearAct ar actIdx kIdx ty = allPiArgs (\pos, rig, () => pure (if pos /= actIdx && pos /= kIdx then isErased rig
  else not (isErased rig) && (pos == actIdx && linearAct || not (isLinear rig)))) ty (replicate ar ())

||| Recognize a unit-state monadic bind (`PrimIO.io_bind`, `Prelude.IO.(>>=)`,
||| `Linear.ST.stBind`, or a forwarding implementation method to one).
lookupIOBindFnVisited : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                        List Name -> Name -> Core (Maybe IOBindSpec)
lookupIOBindFnVisited visited rawF = do
  fullF <- toFullNames rawF
  False <- pure (elem fullF visited) | True => pure Nothing
  cachedNameMap (.ioBindFnMap) (\f, s => { ioBindFnMap $= f } s) fullF (compute fullF)
  where
    primitiveIOBind : Name -> GlobalDef -> Core Bool
    primitiveIOBind n decl = do
      let NS ns (UN (Basic _)) = n | _ => pure False
      let [_] = unsafeUnfoldNamespace ns | _ => pure False
      Just (FnControl CtrlIOBind) <- pure (classifyKnownFn n) | _ => pure False
      let MkFC (PhysicalIdrSrc source) _ _ = decl.location | _ => pure False
      st <- get LSt
      True <- pure (nsAsModuleIdent ns == source && not (isUserFC st.userMods decl.location) && !(toFullNames decl.fullname) == n) | False => pure False
      checkRigs False 4 2 3 decl.type

    unwrapWrapperCon : {0 vs : Scope} -> Nat -> Term vs -> Core (Maybe (Term vs, Maybe Nat))
    unwrapWrapperCon actIdx tm = do
      (Ref _ (DataCon _ _) dn, dArgs) <- pure (unwindApp tm) | _ => pure Nothing
      Just (fnTm, cond) <- unwrapIOCon dn dArgs | Nothing => pure Nothing
      case cond of
        TokAlwaysUnit => pure (Just (fnTm, Nothing))
        TokParamUnit _ dconP => case getAt dconP dArgs of
          Just (Local _ _ pIdx _) => pure (if pIdx < actIdx then Just (fnTm, Just pIdx) else Nothing)
          Just sArg => (\u => if u then Just (fnTm, Nothing) else Nothing) <$> isUnitTokenTerm Env.empty (closedPatArg sArg)
          Nothing => pure Nothing

    inspectReceiptHelper : Name -> Nat -> Core (Maybe (Nat, Nat))
    inspectReceiptHelper helperFn hAr = do
      Just (hdef, (hPmArgs ** hBody)) <- toFullNames helperFn >>= lookupPmDef | Nothing => pure Nothing
      True <- pure (length hPmArgs == hAr) | False => pure Nothing
      Just (scrutIdx, hKIdx) <- walkTree hBody (\leaf, tree => case tree of
        Case scrutIdx _ _ [ConCase rCn _ cargs (STerm _ hRhs)] => do
          fullR <- toFullNames rCn
          Just (dAr, valIdx, tokIdx) <- (case classifyDataCon fullR of
            Just DCMkIORes => pure (Just (3, 1, 2))
            _ => map (\s => (s.dconArity, s.valIdx, s.tokIdx)) <$> lookupReceiptCon fullR) | Nothing => pure Nothing
          let nArgs = length cargs
          True <- pure (nArgs == dAr && scrutIdx < hAr) | False => pure Nothing
          (Ref _ Func exec2, e2Args) <- unwindApp <$> leafTerm leaf hRhs | _ => pure Nothing
          Just (e2Ar, e2Act, e2St, _) <- lookupExecArity exec2 | Nothing => pure Nothing
          True <- pure (length e2Args == e2Ar) | False => pure Nothing
          (Just (App _ (Local _ _ kInH _) (Local _ _ vIdx _)), Just (Local _ _ tIdx _)) <- pure (getAt e2Act e2Args, getAt e2St e2Args) | _ => pure Nothing
          let hKIdx = minus kInH nArgs
          pure (if vIdx == valIdx && tIdx == tokIdx && kInH >= nArgs && hKIdx < hAr && hKIdx /= scrutIdx
                  then Just (scrutIdx, hKIdx) else Nothing)
        _ => pure Nothing) | Nothing => pure Nothing
      (\okH => if okH then Just (scrutIdx, hKIdx) else Nothing) <$> checkRigs True hAr scrutIdx hKIdx hdef.type

    matchStructuralBind : {0 vs : Scope} -> Nat -> Term vs -> Core (Maybe (Maybe Nat))
    matchStructuralBind ar rhs = do
      True <- pure (ar >= 2) | False => pure Nothing
      let actIdx = minus ar 2; kIdx = minus ar 1
      Just (Bind _ _ (Lam _ stRig _ _) lamBody, mWrapU) <- unwrapWrapperCon actIdx rhs | _ => pure Nothing
      True <- pure (isLinear stRig) | False => pure Nothing
      (Ref _ Func helperFn, hArgs) <- pure (unwindApp lamBody) | _ => pure Nothing
      Just (scrutIdx, hKIdx) <- inspectReceiptHelper helperFn (length hArgs) | Nothing => pure Nothing
      (Just scrutTm, Just (Local _ _ kVar _)) <- pure (getAt scrutIdx hArgs, getAt hKIdx hArgs) | _ => pure Nothing
      True <- pure (kVar == S kIdx) | False => pure Nothing
      (Ref _ Func exec1, e1Args) <- pure (unwindApp scrutTm) | _ => pure Nothing
      Just (e1Ar, e1Act, e1St, mE1U) <- lookupExecArity exec1 | Nothing => pure Nothing
      True <- pure (length e1Args == e1Ar) | False => pure Nothing
      (Just (Local _ _ actVar _), Just (Local _ _ stVar _)) <- pure (getAt e1Act e1Args, getAt e1St e1Args) | _ => pure Nothing
      True <- pure (actVar == S actIdx && stVar == 0) | False => pure Nothing
      case (mWrapU, mE1U) of
        (Nothing, Nothing) => pure (Just Nothing)
        (Just wP, Just eP) => case getAt eP e1Args of
          Just (Local _ _ eVar _) => pure (if eVar == S wP then Just (Just wP) else Nothing)
          _ => pure Nothing
        _ => pure Nothing

    compute : Name -> Core (Maybe IOBindSpec)
    compute fullF = do
      defs <- get Ctxt
      Just gdef <- lookupCtxtExact fullF defs.gamma | Nothing => pure Nothing
      if !(primitiveIOBind fullF gdef) then pure (Just (MkIOBindSpec 4 2 3 Nothing)) else do
        PMDef _ pmArgs body <- pure gdef.definition | _ => pure Nothing
        let ar = length pmArgs
        mRes <- walkTree body $ \leaf, tree => case tree of
          STerm _ rhs => do
            tm <- leafTerm leaf rhs
            maybe (map Right (extractAliasArgs 0 tm)) (Just . Left) <$> matchStructuralBind ar tm
          _ => pure Nothing
        case mRes of
          Nothing => pure Nothing
          Just (Left mUnitP) =>
            let actIdx = minus ar 2; kIdx = minus ar 1 in
            (\okR => if okR then Just (MkIOBindSpec ar actIdx kIdx mUnitP) else Nothing) <$> checkRigs False ar actIdx kIdx gdef.type
          Just (Right (target, extra, argIdxs)) => do
            Just tSpec <- lookupIOBindFnVisited (fullF :: visited) target | Nothing => pure Nothing
            let totalAr = ar + extra; nSupplied = length argIdxs
            True <- pure (nSupplied <= tSpec.bindArity) | False => pure Nothing
            Just actPos <- pure (mapAliasPos ar extra argIdxs tSpec.actArgIdx) | Nothing => pure Nothing
            Just kPos <- pure (mapAliasPos ar extra argIdxs tSpec.contArgIdx) | Nothing => pure Nothing
            Just mappedU <- pure (mapAliasUnitPos ar extra argIdxs tSpec.mUnitParamIdx) | Nothing => pure Nothing
            let finalAr = totalAr + minus tSpec.bindArity nSupplied
            True <- pure (finalAr >= 2 && actPos == minus finalAr 2 && kPos == minus finalAr 1) | False => pure Nothing
            (\okR => if okR then Just (MkIOBindSpec finalAr actPos kPos mappedU) else Nothing) <$> checkRigs False finalAr actPos kPos gdef.type

public export
lookupIOBindFn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 Name -> Core (Maybe IOBindSpec)
lookupIOBindFn = lookupIOBindFnVisited []

||| Recover instantiated runtime field type terms for one constructor of a sum type.
public export
sumCtorFieldTerms : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    FC -> ClosedTerm -> Name -> Core (List ClosedTerm)
sumCtorFieldTerms fc sumTyTm ctorName = do
  normSum <- normaliseHead sumTyTm
  tArgs <- case unwindApp normSum of
    (Ref _ (TyCon _) tn, [a, _]) => do
      Right (Just _) <- toFullNames tn >>= discoverSequenceRep | _ => pure (snd (unwindApp normSum))
      pure [a]
    (_, args) => pure args
  Just cTy <- constructorType ctorName | Nothing => pure []
  let allPos = foldl (flip NatSet.insert) NatSet.empty [0 .. length tArgs]
      bMap = fromMaybe IntMap.empty (binderParamMap allPos tArgs cTy)
  mapMaybe (\(_, isE, dom) => if isE then Nothing else Just (force dom)) <$> instantiateCtorBinders fc bMap cTy

mkVarAt : (vs : Scope) -> Nat -> Maybe (Var vs)
mkVarAt [] _            = Nothing
mkVarAt (_ :: _) Z      = Just Var.first
mkVarAt (_ :: rs) (S k) = Var.later <$> mkVarAt rs k

reconstructKeyTerm : {auto c : Ref Ctxt Defs} -> List KeyNode -> Core (Maybe ClosedTerm)
reconstructKeyTerm nodes = map fst . (\case Just (t, []) => Just (t, ()); _ => Nothing) <$> parse [] nodes
  where
    parse : (vs : Scope) -> List KeyNode -> Core (Maybe (Term vs, List KeyNode))
    parse _ (Form "_" :: rs)    = pure (Just (Erased EmptyFC Placeholder, rs))
    parse _ (Form "type" :: rs) = pure (Just (TType EmptyFC (UN (Basic (known KType))), rs))
    parse _ (Literal lit :: rs) = pure (Just (PrimVal EmptyFC lit, rs))
    parse vs (Bound i :: rs)    = pure (map (\v => (Local EmptyFC Nothing v.varIdx v.varPrf, rs)) (mkVarAt vs i))
    parse _ (GlobalRef n :: rs) = do
      defs <- get Ctxt; fullN <- toFullNames n
      Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
      let nt = case gd.definition of TCon ar _ _ _ _ _ _ => TyCon ar; DCon tag ar _ => DataCon tag ar; _ => Func
      pure (Just (Ref EmptyFC nt fullN, rs))
    parse vs (Form "app" :: rs) = do
      Just (f, rs1) <- parse vs rs | Nothing => pure Nothing
      Just (x, rs2) <- parse vs rs1 | Nothing => pure Nothing
      pure (Just (App EmptyFC f x, rs2))
    parse vs (Form "delayed" :: Form rStr :: rs) = do
      Just lr <- pure (case rStr of "Lazy" => Just LLazy; "Inf" => Just LInf; "Unkown" => Just LUnknown; _ => Nothing) | Nothing => pure Nothing
      Just (t, rs1) <- parse vs rs | Nothing => pure Nothing
      pure (Just (TDelayed EmptyFC lr t, rs1))
    parse vs (Form tag :: Form rStr :: rs) = do
      True <- pure (tag == "pi" || tag == "lam") | False => pure Nothing
      Just rig <- pure (case rStr of "0" => Just erased; "1" => Just linear; "w" => Just top; _ => Nothing) | Nothing => pure Nothing
      Just (dom, rs1) <- parse vs rs | Nothing => pure Nothing
      let x = MN (known Kx) 0
          b = if tag == "pi" then Pi EmptyFC rig Explicit dom else Lam EmptyFC rig Explicit dom
      Just (sc, rs2) <- parse (x :: vs) rs1 | Nothing => pure Nothing
      pure (Just (Bind EmptyFC x b sc, rs2))
    parse _ _ = pure Nothing

sumSourceTerm : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                Nat -> Core (Maybe (Name, List ClosedTerm, ClosedTerm))
sumSourceTerm sid = do
  Just tyN <- pure ((.tyName) <$> lookup (cast sid) (!(get LSt)).sumInfos) | _ => pure Nothing
  Just (Right argKeys, _) <- pure (find (\(_, s) => s == sid) (SortedMap.toList (!(family tyN)).sums)) | _ => pure Nothing
  Just (TCon ar _ _ _ _ _ _) <- lookupDefExact tyN (!(get Ctxt)).gamma | _ => pure Nothing
  Just argTms <- sequence <$> traverse reconstructKeyTerm argKeys | Nothing => pure Nothing
  pure (Just (tyN, argTms, foldl (App EmptyFC) (Ref EmptyFC (TyCon ar) tyN) argTms))

||| Verify that two distinct physical sum layouts belong to the same nominal
||| algebraic data type and differ solely by `Fin` bound refinement (concrete
||| bound vs open `TBig` bound) inside compatible constructors, returning their
||| reconstructed source type terms for structural transport.
public export
finRefinementTerms : FC -> Ty -> Ty -> LowerM (Maybe (ClosedTerm, ClosedTerm))
finRefinementTerms fc (TSum srcSid) (TSum dstSid) =
  if srcSid == dstSid then ok Nothing else ok !(checkSum [] srcSid dstSid)
  where
    checkTerms : List (Nat, Nat) -> ClosedTerm -> Ty -> ClosedTerm -> Ty -> Core Bool
    checkSum   : List (Nat, Nat) -> Nat -> Nat -> Core (Maybe (ClosedTerm, ClosedTerm))

    finArg : ClosedTerm -> Core (Maybe ClosedTerm)
    finArg tm = case unwindApp tm of
      (Ref _ (TyCon _) tn, [nTm]) => pure (if classifyTyConName !(toFullNames tn) == Just STFin then Just nTm else Nothing)
      _ => pure Nothing

    sameNonFinHead : ClosedTerm -> ClosedTerm -> Core Bool
    sameNonFinHead (PrimVal _ (PrT p1)) (PrimVal _ (PrT p2)) = pure (p1 == p2)
    sameNonFinHead (TType _ _)          (TType _ _)          = pure True
    sameNonFinHead (Erased _ _)         (Erased _ _)         = pure True
    sameNonFinHead s d = case (unwindApp s, unwindApp d) of
      ((Ref _ (TyCon _) sn, _), (Ref _ (TyCon _) dn, _)) => (==) <$> toFullNames sn <*> toFullNames dn
      ((Ref _ Func sn, _),      (Ref _ Func dn, _))      => (==) <$> toFullNames sn <*> toFullNames dn
      _                                                  => pure False

    checkWrapped : List (Nat, Nat) -> SpecialTyCon -> ClosedTerm -> Ty -> ClosedTerm -> Ty -> Core Bool
    checkWrapped seen stc sTm sIn dTm dIn = case (unwindApp sTm, unwindApp dTm) of
      ((Ref _ (TyCon _) sTn, [sA]), (Ref _ (TyCon _) dTn, [dA])) =>
        if classifyTyConName !(toFullNames sTn) == Just stc && classifyTyConName !(toFullNames dTn) == Just stc
          then checkTerms seen sA sIn dA dIn else pure False
      _ => pure False

    checkTerms seen rawS sTy rawD dTy = do
      sTm <- normaliseHead rawS; dTm <- normaliseHead rawD
      case (!(finArg sTm), !(finArg dTm)) of
        (Just sN, Just dN) => case (!(closedNatBound sN), !(closedNatBound dN)) of
          (Just a,  Just b)  => pure (a == b && sTy == dTy)
          (Just _,  Nothing) => pure (dTy == TBig)
          (Nothing, Just _)  => pure (sTy == TBig)
          (Nothing, Nothing) => pure (sTy == TBig && dTy == TBig)
        (Nothing, Nothing) => case (sTy, dTy) of
          (TSum sSid, TSum dSid) =>
            if !(sameNonFinHead sTm dTm) then if sSid == dSid then pure True else isJust <$> checkSum seen sSid dSid else pure False
          (TMemo sIn, TMemo dIn) => case (sTm, dTm) of
            (TDelayed _ _ sI, TDelayed _ _ dI) => checkTerms seen sI sIn dI dIn
            _ => pure False
          (TIOArray sIn, TIOArray dIn) => if sIn == dIn then checkWrapped seen STArrayData sTm sIn dTm dIn else pure False
          (TIORef sIn, TIORef dIn)     => if sIn == dIn then checkWrapped seen STMut sTm sIn dTm dIn else pure False
          (TClosure sCid, TClosure dCid) => do
            st <- get LSt
            Just sH <- pure (lookupClosHandle sCid st.closTable) | Nothing => pure False
            Just dH <- pure (lookupClosHandle dCid st.closTable) | Nothing => pure False
            let sub0 : {0 x : Name} -> Term [x] -> ClosedTerm
                sub0 = subst (Erased fc Placeholder)
            case (sTm, dTm, sH.closBinder, dH.closBinder) of
              (Bind _ _ (Pi _ sr _ _) sC, Bind _ _ (Pi _ dr _ _) dC, ErasedBinder, ErasedBinder) =>
                if isErased sr && isErased dr then checkTerms seen (sub0 sC) sH.retTy (sub0 dC) dH.retTy else pure False
              (Bind _ _ (Pi _ sr _ sD) sC, Bind _ _ (Pi _ dr _ dD) dC, RuntimeBinder sA sM, RuntimeBinder dA dM) =>
                if not (isErased sr) && not (isErased dr) && sM == dM && !(checkTerms seen dD dA sD sA)
                  then checkTerms seen (sub0 sC) sH.retTy (sub0 dC) dH.retTy else pure False
              (_, _, RuntimeBinder TUnit Owned, RuntimeBinder TUnit Owned) => checkWrapped seen STIO sTm sH.retTy dTm dH.retTy
              _ => pure False
          _ => if sTy /= dTy || not !(sameNonFinHead sTm dTm) then pure False
               else case (!(extractUnitReceiptVal sTm), !(extractUnitReceiptVal dTm)) of
                 (Just sV, Just dV) => checkTerms seen sV sTy dV dTy
                 (Nothing, Nothing) => pure True
                 _                  => pure False
        _ => pure False

    allFields : List (Nat, Nat) -> List (ClosedTerm, Ty) -> List (ClosedTerm, Ty) -> Core Bool
    allFields _ [] [] = pure True
    allFields seen ((sT, sTy) :: ss) ((dT, dTy) :: ds) =
      if !(checkTerms seen sT sTy dT dTy) then allFields seen ss ds else pure False
    allFields _ _ _ = pure False

    checkCtors : List (Nat, Nat) -> ClosedTerm -> ClosedTerm -> List CtorInfo -> List CtorInfo -> Bool -> Core Bool
    checkCtors _ _ _ [] [] hasOverlap = pure hasOverlap
    checkCtors seen srcTm dstTm (sc :: scs) (dc :: dcs) hasOverlap = do
      True <- pure (sc.ctorId == dc.ctorId && sc.ctorName == dc.ctorName) | False => pure False
      if sc.isImpossible || dc.isImpossible then checkCtors seen srcTm dstTm scs dcs hasOverlap else do
        True <- pure (sc.erasedPos == dc.erasedPos && length sc.fieldTys == length dc.fieldTys) | False => pure False
        sTms <- sumCtorFieldTerms fc srcTm sc.ctorName
        dTms <- sumCtorFieldTerms fc dstTm dc.ctorName
        True <- pure (length sTms == length sc.fieldTys && length dTms == length dc.fieldTys) | False => pure False
        if !(allFields seen (zip sTms sc.fieldTys) (zip dTms dc.fieldTys)) then checkCtors seen srcTm dstTm scs dcs True else pure False
    checkCtors _ _ _ _ _ _ = pure False

    checkSum seen sSid dSid =
      if elem (sSid, dSid) seen then pure (Just (Erased fc Placeholder, Erased fc Placeholder)) else do
        st <- get LSt
        Just sInfo <- pure (lookup (cast sSid) st.sumInfos) | Nothing => pure Nothing
        Just dInfo <- pure (lookup (cast dSid) st.sumInfos) | Nothing => pure Nothing
        True <- pure (not sInfo.isUnion && not dInfo.isUnion && sInfo.tyName == dInfo.tyName) | False => pure Nothing
        Just (sN, sArgs, sTm) <- sumSourceTerm sSid | Nothing => pure Nothing
        Just (dN, dArgs, dTm) <- sumSourceTerm dSid | Nothing => pure Nothing
        True <- pure (sN == dN && length sArgs == length dArgs && all (\(a, b) => termCompat a b) (zip sArgs dArgs)) | False => pure Nothing
        okC <- checkCtors ((sSid, dSid) :: seen) sTm dTm sInfo.ctors dInfo.ctors False
        pure (if okC then Just (sTm, dTm) else Nothing)
finRefinementTerms _ _ _ = ok Nothing

mutual
  lowerTypeFnUnion : FC -> Name -> List ClosedTerm -> ClosedTerm -> LowerM Representation
  lowerTypeFnUnion fc fn args origTy = do
    fullN <- toFullNames fn
    Just (_, (pmArgs ** body)) <- lookupPmDef fullN | Nothing => failUnk
    Just leaves <- evalTyFnLeaves fc pmArgs body args | Nothing => failUnk
    leavesFull <- traverse toFullNames leaves
    False <- pure (isNil leavesFull || any (mentionsFnName fullN) leavesFull) | True => failUnk
    bindL (lowerAll leavesFull) $ \case
      [] => failUnk
      x :: xs => case agreement x xs of
        Common rep _ => ok rep
        Separate => do
          let uniq = dedupTys (map physical (x :: xs))
          fam <- family fullN
          case lookup (Left uniq) fam.sums of
            Just sid => ok (Whole (TSum sid))
            Nothing => do
              let sid = (!(get LSt)).nextSum
                  mkC = \cid, t => if t == TUnit then MkCtorInfo sid fullN cid 0 [] [] False
                                   else MkCtorInfo sid fullN cid 1 [False] [t] False
                  cInfos = zipWith mkC [0 .. length uniq] uniq
              note fullN { sums $= insert (Left uniq) sid }
              update LSt { nextSum := S sid, sumInfos $= insert (cast sid) (MkSumInfo sid fullN cInfos True) }
              ok (Whole (TSum sid))
    where
      failUnk : Core (Either FrontErr Representation)
      failUnk = failE (refuse RefUnsupported fc ("unsupported type expression: " ++ show origTy)
                  "use monomorphic primitive, function, lazy, or algebraic data types")

      lowerAll : List ClosedTerm -> Core (Either FrontErr (List Representation))
      lowerAll []        = ok []
      lowerAll (t :: ts) = bindL (representation fc t) $ \ty => bindL (lowerAll ts) $ \rs => ok (ty :: rs)

  lowerCtorFields : FC -> Name -> IntMap ClosedTerm -> ClosedTerm -> LowerM (List Bool, List Ty)
  lowerCtorFields fc ctorName bindMap rawTy = instantiateCtorBinders fc bindMap rawTy >>= go
    where
      go : List (Nat, Bool, Lazy ClosedTerm) -> Core (Either FrontErr (List Bool, List Ty))
      go [] = ok ([], [])
      go ((_, True, _) :: rest) = map (mapFst (True ::)) <$> go rest
      go ((p, False, dom) :: rest) = case !(normaliseHead dom) of
        TType _ _ => if isJust (lookup (cast p) bindMap)
          then map (\(es, fs) => (False :: es, TUnit :: fs)) <$> go rest
          else failE (refuse RefDependentField fc ("constructor " ++ show ctorName ++ " stores a non-erased Type field")
                      "mark type fields as quantity 0 or hoist them to data type parameters")
        ndom => case !(lowerTypeTerm fc ndom) of
          Left (ErrDiag (MkDiag (MkRefusal RefPolymorphism what _) _)) =>
            failE (refuse RefDependentField fc ("dependent field in constructor " ++ show ctorName ++ ": " ++ what)
                     "make the field type depend only on uniform data type parameters")
          Left e    => failE e
          Right fTy => map (\(es, fs) => (False :: es, fTy :: fs)) <$> go rest

  lowerCtors : FC -> Nat -> NatSet -> List ClosedTerm -> Nat -> List Name -> LowerM (List CtorInfo)
  lowerCtors _ _ _ _ _ [] = ok []
  lowerCtors fc sid paramPos tyArgs cid (cn :: cns) = do
    defs <- get Ctxt; fullC <- toFullNames cn
    Just cTy <- constructorType fullC
      | Nothing => failE (refuse RefUnsupported fc ("missing constructor " ++ show fullC) "ensure all imported data constructors are available")
    Just (DCon _ ar _) <- lookupDefExact fullC defs.gamma
      | _ => failE (refuse RefType fc ("expected a data constructor for " ++ show fullC) "check this data declaration")
    mFields <- case binderParamMap paramPos tyArgs cTy of
      Nothing   => ok Nothing
      Just bMap => if !(tyFnPatternsMatch fc paramPos tyArgs cTy) then map Just <$> lowerCtorFields fc fullC bMap cTy else ok Nothing
    bindL (pure mFields) $ \mf => bindL (lowerCtors fc sid paramPos tyArgs (S cid) cns) $ \rest =>
      ok (maybe (MkCtorInfo sid fullC cid ar [] [] True) (\(es, fs) => MkCtorInfo sid fullC cid ar es fs False) mf :: rest)

  public export
  ensureSum : FC -> Name -> List ClosedTerm -> LowerM Nat
  ensureSum fc fullN rawArgs = do
    defs <- get Ctxt
    Just tdef <- lookupCtxtExact fullN defs.gamma
      | Nothing => failE (refuse RefUnsupported fc ("unknown type constructor " ++ show fullN)
                            "import the module defining this data type")
    TCon _ _ _ fl _ mCons _ <- pure tdef.definition
      | _ => failE (refuse RefUnsupported fc ("expected TCon for " ++ show fullN)
                      "ensure type aliases normalize to concrete data types")
    False <- pure fl.external
      | True => failE (refuse RefRawPointer fc ("external opaque type " ++ show fullN ++ " is not supported")
                         "replace external host pointers with algebraic data types")
    relPos <- extractHoInstClosed fullN rawArgs >>= relevantParamPos fullN
    keyArgs <- maskPosList (\i => NatSet.elem i relPos) (maskIndicesClosed True) 0 rawArgs
    let args = map termKey keyArgs
    fam <- family fullN
    case lookup (Right args) fam.sums of
      Just sid => ok sid
      Nothing => do
        st <- get LSt
        let parents = fromMaybe [] (NameMap.lookup fullN st.openSums)
        Right visit <- pastWritten id fullN (\most => visitLayout most args parents)
          | Left _ => failE (refuse RefPolymorphism fc ("recursive layout grows in " ++ show fullN)
                          "keep recursive data type parameters regular instead of growing them")
        let sid = st.nextSum; dcons = fromMaybe [] mCons
        when st.traceLower $ coreLift (ignore $ fPutStrLn stderr ("[sum#" ++ show sid ++ "] " ++ show fullN))
        Right () <- checkNonRegularData fc fullN (typeArgPositions 0 tdef.type) dcons | Left err => failE err
        note fullN { sums $= insert (Right args) sid }
        update LSt { nextSum := S sid, openSums $= NameMap.insert fullN (visit :: parents)
                   , sumInfos $= insert (cast sid) (MkSumInfo sid fullN [] False) }
        fields <- lowerCtors fc sid relPos keyArgs 0 dcons
        later <- get LSt
        let done = { openSums := st.openSums } later
        Right cInfos <- pure fields | Left err => put LSt done >> failE err
        if isLNatTyCon fullN && isUserFC done.userMods tdef.location && length (filter (not . isNil . (.fieldTys)) cInfos) > 1
          then put LSt done >> failE (refuse RefHook fc
                 ("in-place hook type " ++ show fullN ++ " has more than one constructor with fields")
                 "an in-place type may have at most one constructor holding fields")
          else put LSt ({ sumInfos $= insert (cast sid) (MkSumInfo sid fullN cInfos False) } done) >> ok sid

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
    let key = termKey masked
    st <- get LSt
    case lookup key st.polySums of
      Just sid => ok sid
      Nothing => do
        let sid = st.nextSum
        pn <- intern ("PolyFn_" ++ show sid)
        let nm = UN (Basic pn)
        put LSt ({ nextSum := S sid
                 , polySums $= insert key sid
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
      -- Unit would lose the value: conversions cannot tell it from Fin 1.
      Erased _ _         => failE (refuse RefPolymorphism fc "a value here has no known runtime type"
        "match the value that fixes this type first, or use a closed sum")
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
            Just STIORes     => map Carried <$> headArg id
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
            Nothing =>
              let fallback : Core (Either FrontErr Representation)
                  fallback = map (Whole . TSum) <$> ensureSum fc fullN args
                  lowerListArg : Name -> ClosedTerm -> Core (Either FrontErr Representation)
                  lowerListArg listTy a = do
                    Right a' <- canonicalizeSeqType normaliseHead a | Left rej => failE (refuseSequenceRep fc rej)
                    map (Whole . TSum) <$> ensureSum fc listTy [a']
              in case !(instantiateUnitReceipt fullN args) of
                Just valTy => map Carried <$> lowerTypeTerm fc valTy
                Nothing => case !(lookupIONewtypeTy fullN) of
                  Just spec =>
                    if !(condHoldsForTyArgs spec.tokenCond args)
                      then maybe fallback (\f => representation fc f) !(instantiateIONewtypeField spec args)
                      else fallback
                  Nothing => case !(discoverSequenceRep fullN) of
                    Left rej => failE (refuseSequenceRep fc rej)
                    Right (Just rep) => case args of
                      [a, _] => lowerListArg (carrierTyCon rep) a
                      _ => failE (refuseSequenceRep fc (RejPartialFamily fullN (length args)))
                    Right Nothing => case (isPreludeList fullN, args) of
                      (True, [a]) => lowerListArg fullN a
                      _           => fallback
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
