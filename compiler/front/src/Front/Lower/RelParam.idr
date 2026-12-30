-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Relevant-parameter fixpoint analysis and higher-order type-parameter extraction.
module Front.Lower.RelParam

import Algebra
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Name
import Core.Name.Scoped
import Core.Normalise.Run
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Subst
import Core.TT.Term
import Core.TT.Term.Subst
import Core.Value
import Data.List
import Libraries.Data.List.SizeOf
import Data.SortedMap
import Data.Maybe
import Data.String
import Data.Zippable
import Front.Lower.Env
import Front.Lower.State
import Front.Prims.Types
import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet

%default covering

public export
returnsType : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core Bool
returnsType = result []
  where
    result : SubstEnv vs [] -> Term vs -> Core Bool
    result env (Bind _ _ (Pi {}) sc) = result (Erased EmptyFC Placeholder :: env) sc
    result _ (TType {}) = pure True
    result env t = case getFn t of
      Ref _ Func _ => case !(normaliseHead (instantiateAll env t)) of
        TType {} => pure True
        fn@(Bind _ _ (Pi {}) _) => returnsType fn
        _ => pure False
      _ => pure False

-- A call of such a function is a value, so never a type, even stuck.
givesData : Term vs -> Bool
givesData (Bind _ _ (Pi {}) sc) = givesData sc
givesData ty = case getFn ty of Ref _ (TyCon _) _ => True; PrimVal _ (PrT _) => True; _ => False

-- Keep the pending erasures at the scope in which we found each Pi.
-- Substitution cannot change a Pi, a universe or a type constructor at the
-- head. A reducible head still sees exactly the values of the binders before.
public export
data PiHead : Type where
  NonPi : PiHead
  Arrow : {0 vs : Scope} -> {x : Name} ->
          SubstEnv vs [] -> RigCount -> Term vs -> Term (x :: vs) -> PiHead

opened : {auto c : Ref Ctxt Defs} -> SubstEnv vs [] -> Term vs -> Core PiHead
opened env t = (\case Bind _ _ (Pi _ rig _ dom) sc => Arrow [] rig dom sc; _ => NonPi) <$> normaliseHead (instantiateAll env t)

export
piHead : {auto c : Ref Ctxt Defs} -> SubstEnv vs [] -> Term vs -> Core PiHead
piHead env (Bind _ _ (Pi _ rig _ dom) sc) = pure (Arrow env rig dom sc)
piHead _ (TType {}) = pure NonPi
piHead env t = case getFn t of Ref _ (TyCon _) _ => pure NonPi; _ => opened env t

-- What a type mentions, and what it does past each of its binders.
usesOf : Term vs -> Maybe (NatSet, List NatSet)
usesOf ty = toMaybe (not (computes ty)) (go ty)
  where
    go : {0 ws : Scope} -> Term ws -> (NatSet, List NatSet)
    go (Bind _ _ (Pi _ _ _ dom) sc) = let (next, later) = go sc in (NatSet.union (freeIndicesSet 0 dom) (NatSet.popZ next), next :: later)
    go rest = (freeIndicesSet 0 rest, [])

export
begin : ClosedTerm -> Past
begin ty = MkPast [] ty (maybe [] snd (usesOf ty))

export
restOf : Past -> ClosedTerm
restOf (MkPast env rest _) = instantiateAll env rest

||| Whether the type after the next binder mentions it, or may.
export
needsNext : Past -> Bool
needsNext (MkPast _ _ (used :: _)) = NatSet.elem 0 used
needsNext _ = True

letGo : Nat -> NatSet -> SubstEnv vs [] -> SubstEnv vs []
letGo _ _ [] = []
letGo i used (v :: env) = (if NatSet.elem i used then v else Erased EmptyFC Placeholder) :: letGo (S i) used env

advance : {auto c : Ref Ctxt Defs} -> (uses : List NatSet) -> SubstEnv vs [] -> Term (x :: vs) -> ClosedTerm -> Core Past
advance uses env sc v = do
  let Just (used, later) = case uses of next :: later => Just (next, later); [] => usesOf sc
    | Nothing => pure (MkPast (v :: env) sc [])
  v <- if NatSet.elem 0 used then readTypeBy ReturnsReducing v else pure (Erased EmptyFC Placeholder)
  pure (MkPast (v :: letGo 1 used env) sc later)

||| The next binder, with its domain and codomain closed, and the way past it.
export
openPi : {auto c : Ref Ctxt Defs} -> Past -> Core (Maybe NextPi)
openPi (MkPast env ty uses) = do
  Arrow {x} sub rig dom sc <- (if isNil uses then opened env ty else piHead env ty) | NonPi => pure Nothing
  pure (Just (x ** (rig, Delay (instantiateAll sub dom),
                    Delay (scopeTerm (FillScope WeakenTerm (the (SizeOf [x]) (suc zero)) sub) sc),
                    advance uses sub sc)))

-- `put` gives what stands for an argument, by position and quantity, or stops.
passArgs : {auto c : Ref Ctxt Defs} -> (Nat -> RigCount -> a -> Core (Maybe ClosedTerm)) -> Nat -> Past -> List a -> Core (Maybe Past)
passArgs _ _ past [] = pure (Just past)
passArgs put pos past (a :: as) = do
  Just (_ ** (rig, _, _, pass)) <- openPi past | _ => pure Nothing
  Just v <- put pos rig a | Nothing => pure Nothing
  pass v >>= \past => passArgs put (S pos) past as

export
allPiArgs : {auto c : Ref Ctxt Defs} -> (Nat -> RigCount -> a -> Core Bool) -> ClosedTerm -> List a -> Core Bool
allPiArgs check ty as = isJust <$> passArgs (\pos, rig, a => (\ok => toMaybe ok (Erased EmptyFC Placeholder)) <$> check pos rig a) 0 (begin ty) as

export
typePast : {auto c : Ref Ctxt Defs} -> Bool -> ClosedTerm -> List (Term vars) -> LocalEnv vars -> Core (Maybe Past)
typePast allSub ty as lenv = passArgs (\_, rig, a => pure (Just (if allSub || isErased rig then substStaticEnv lenv a else Erased EmptyFC Placeholder))) 0 (begin ty) as

export
scrutTypeAt : {auto c : Ref Ctxt Defs} -> Bool -> ClosedTerm -> List (Term vars) -> LocalEnv vars -> Core (Maybe ClosedTerm)
scrutTypeAt allSub ty as lenv = do
  Just (_ ** (_, dom, _)) <- typePast allSub ty as lenv >>= maybe (pure Nothing) openPi | _ => pure Nothing
  pure (Just (force dom))

export
cachedNameMap : {0 world : CheckedWorld} -> {auto ls : Ref LSt (LowerState world)} ->
                (LowerState world -> NameMap a) -> ((NameMap a -> NameMap a) -> LowerState world -> LowerState world) ->
                Name -> Core a -> Core a
cachedNameMap getM updM key compute = case NameMap.lookup key (getM !(get LSt)) of
  Just cached => pure cached
  Nothing => do res <- compute; update LSt (updM (NameMap.insert key res)); pure res

||| Positions in a TyCon's Pi telescope whose domain is itself a function.
hoParamPositions : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Name -> Family -> Core NatSet
hoParamPositions fullN fam = noted fam.functions (\ps => { functions := Just ps }) fullN $ do
  Just tdef <- lookupCtxtExact fullN (!(get Ctxt)).gamma | Nothing => pure NatSet.empty
  scan 0 [] tdef.type
  where
    scan : Nat -> SubstEnv vs [] -> Term vs -> Core NatSet
    scan i env rawTy = do
      Arrow sub _ dom sc <- piHead env rawTy | NonPi => pure NatSet.empty
      domain <- piHead sub dom
      rest <- scan (S i) (Erased EmptyFC Placeholder :: sub) sc
      pure $ case domain of
        Arrow {} => NatSet.insert i rest
        NonPi => rest

-- A lambda keeps its own binder only. At a case leaf, a variable
-- belongs to the caller only outside the intervening pattern binders.
data RoleScope : Scope -> Scope -> Type where
  BinderOnly : RoleScope (x :: vs) [x]
  CaseArgs : List (Term ws) -> Nat -> RoleScope vs ws

roleArg : RoleScope vs ws -> Term vs -> Maybe (Term ws)
roleArg BinderOnly (Local fc nt Z _) = Just (Local fc nt 0 First)
roleArg (CaseArgs args depth) (Local _ _ k _) = if k >= depth then getAt (minus k depth) args else Nothing
roleArg _ (Ref fc nt n) = Just (Ref fc nt n)
roleArg s (App fc f a) = [| App (pure fc) (roleArg s f) (roleArg s a) |]
roleArg s (TDelayed fc r t) = TDelayed fc r <$> roleArg s t
roleArg _ (PrimVal fc c) = Just (PrimVal fc c)
roleArg _ (TType fc u) = Just (TType fc u)
roleArg s (As _ _ _ p) = roleArg s p
roleArg s (Erased _ (Dotted t)) = roleArg s t
roleArg _ (Erased fc Placeholder) = Just (Erased fc Placeholder)
roleArg _ (Erased fc Impossible) = Just (Erased fc Impossible)
roleArg s@(CaseArgs args depth) (Bind fc x (Lam lfc rig p dom) body) = do
  guard (not (NatSet.elem 0 (freeIndicesSet 0 body)))
  p' <- traverse (roleArg s) p
  d' <- roleArg s dom
  b' <- roleArg (CaseArgs args (S depth)) body
  pure (Bind fc x (Lam lfc rig p' d') (weaken b'))
roleArg _ _ = Nothing

extractAt : {auto c : Ref Ctxt Defs} -> NatSet -> List (Nat, ClosedTerm) -> List (Term vars) ->
            Core (List (Nat, ClosedTerm))
extractAt positions hoBinds args =
  if NatSet.isEmpty positions then pure [] else go 0 positions args
  where
    normRef : FC -> NameType -> Name -> Core ClosedTerm
    normRef fc nt n = toFullNames n >>= normaliseHead . Ref fc nt

    go : Nat -> NatSet -> List (Term vars) -> Core (List (Nat, ClosedTerm))
    go _ _ [] = pure []
    go i hoPos (a :: as) = do
      rest <- go (S i) hoPos as
      if not (NatSet.elem i hoPos) then pure rest
        else case a of
        Local _ _ k _ => pure (maybe rest (\v => (i, v) :: rest) (lookup k hoBinds))
        Ref fc nt n   => (\v => (i, v) :: rest) <$> normRef fc nt n
        Bind lfc lx (Lam bfc rig _ _) body =>
          let mkLam = \b => Bind lfc lx (Lam bfc rig Explicit (Erased EmptyFC Placeholder)) b in
          case body of
            Local vfc nt 0 _ => pure ((i, mkLam (Local vfc nt 0 First)) :: rest)
            _ => if not (NatSet.elem 0 (freeIndicesSet 0 body)) then pure ((i, mkLam (Erased EmptyFC Placeholder)) :: rest)
                 else case body of
                   App _ (Ref fc nt n) (Local _ _ 0 _) => (\v => (i, v) :: rest) <$> normRef fc nt n
                   _ => pure (maybe rest (\cBody => (i, mkLam cBody) :: rest) (roleArg BinderOnly body))
        _ => pure rest

public export
extractHoInst : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                Name -> List (Nat, ClosedTerm) -> List (Term vars) -> Core (List (Nat, ClosedTerm))
extractHoInst fullN hoBinds args = extractAt !(hoParamPositions fullN !(family fullN)) hoBinds args

export
mkComposeLam : {0 vs : Scope} -> FC -> Term vs -> Term vs -> Term vs
mkComposeLam fc f g =
  Bind fc (MN (known Kx) 0) (Lam fc top Explicit (Erased EmptyFC Placeholder))
    (App fc (weaken f) (App fc (weaken g) (Local fc Nothing 0 First)))

public export
extractHoInstClosed : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                      Name -> List ClosedTerm -> Core (List (Nat, ClosedTerm))
extractHoInstClosed fullN args = do
  hoPos <- hoParamPositions fullN !(family fullN)
  if NatSet.isEmpty hoPos then pure [] else go 0 hoPos args
  where
    normHo : ClosedTerm -> Core ClosedTerm
    normHo a = do
      v <- normaliseHead a
      case getFnArgs v of
        (Ref _ Func fn, [_, _, _, f, g]) => do
          fnFull <- toFullNames fn
          pure (if isBasicsCompose fnFull then mkComposeLam EmptyFC f g else v)
        _ => pure v

    go : Nat -> NatSet -> List ClosedTerm -> Core (List (Nat, ClosedTerm))
    go _ _ [] = pure []
    go i hoPos (a :: as) = do
      rest <- go (S i) hoPos as
      if NatSet.elem i hoPos then (\v => (i, v) :: rest) <$> normHo a else pure rest

data RelBatch : Type where

data ExVisited : Type where

unknown : ClosedTerm
unknown = Ref EmptyFC Bound (MN (known Kx) 0)

-- While `unsure`, some argument is unknown and a type that stays stuck counts as a witness,
-- but for one stuck on an erased argument: it was stuck before anything grew.
-- `grew` records a witness that only such a walk found, so once it holds no such walk starts.
-- Relevance cannot depend on one: it starts with `grew` set.
record Walk where
  constructor MkWalk
  unsure : Bool
  grew : Bool
  visited : SortedMap (Bool, Name, TypeArguments) ()

-- With the flag, every written return index counts as relevant. The
-- answer then asks no walk, so the walk itself may use it.
relevantFor : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
              Bool -> Name -> List (Nat, ClosedTerm) -> Core NatSet

-- A cache may repeat an observation of a missing slot. A conversion
-- needs the same index itself, with its constructor identity intact.
public export
data IndexComparison = Reopening | Transporting

export total
sameIndex : IndexComparison -> Term vs -> Term vs -> Bool
sameIndex use = go
  where
    go : Term xs -> Term ys -> Bool

    mode : PiInfo (Term xs) -> PiInfo (Term ys) -> Bool
    mode (DefImplicit a) (DefImplicit b) = go a b
    mode a b = eqPiInfoBy (\_, _ => False) a b

    go (Ref _ s x) (Ref _ t y) = x == y && refRole s == refRole t
    go (Local _ _ i _) (Local _ _ j _) = i == j
    go (TType _ i) (TType _ j) = i == j
    go (Bind _ _ (Pi _ c p s) t) (Bind _ _ (Pi _ d q u) v) = c == d && mode p q && go s u && go t v
    go (Bind _ _ (Lam _ c p s) t) (Bind _ _ (Lam _ d q u) v) = c == d && mode p q && go s u && go t v
    go (App _ f x) (App _ g y) = go f g && go x y
    go (TDelayed _ x t) (TDelayed _ y u) = x == y && go t u
    go (PrimVal _ (Db _)) _ = False
    go (PrimVal _ c) (PrimVal _ d) = c == d
    go (Erased _ Placeholder) (Erased _ Placeholder) = case use of Reopening => True; Transporting => False
    go _ _ = False

export
declaredFamily : {0 vs : Scope} -> Term vs -> Maybe Name
declaredFamily (Bind _ _ (Pi {}) sc) = declaredFamily sc
declaredFamily tm = case getFn (stripWrap tm) of Ref _ (TyCon _) n => Just n; _ => Nothing

-- Specialisation may leave off a prefix only if every omitted field erases.
export total
sourceMask : Nat -> List Bool -> Maybe (List Bool)
sourceMask ar mask = case compare (length mask) ar of
  EQ => Just mask
  LT => Nothing
  GT => let (gone, kept) = splitAt (minus (length mask) ar) mask in toMaybe (all id gone) kept

-- Relevance depends on the current arguments and fixed point. Neither
-- those answers nor the resulting physical fields belong in this cache.
export
constructorDecl : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                  Name -> Core (Maybe ConstructorDecl)
constructorDecl cn = do
  name <- toFullNames cn
  cachedNameMap (.constructors) (\f, s => { constructors $= f } s) name $ do
    st <- get LSt
    Just (def ** decl) <- resolveDeclaration st.checkedWorld name | Nothing => pure Nothing
    DCon tag ar _ <- pure def.definition | _ => pure Nothing
    let ty = declarationSpine st.checkedWorld decl
    pure (Just (DeclaredCtor name tag ar def.eraseArgs ty (declaredFamily ty)))

export
constructorType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Name -> Core (Maybe ClosedTerm)
constructorType name = map (.telescope) <$> constructorDecl name

export total
binderMask : {0 vs : Scope} -> Nat -> Term vs -> Maybe (List Bool)
binderMask Z _ = Just []
binderMask (S k) (Bind _ _ (Pi _ rig _ _) sc) = (isErased rig ::) <$> binderMask k sc
binderMask _ _ = Nothing

-- An unknown telescope cannot establish which binders have a runtime value.
export
constructorMask : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Name -> Int -> Core (Maybe (List Bool))
constructorMask name tag = do
  Just decl <- constructorDecl name | Nothing => pure Nothing
  pure (if tag == decl.ctorTag then binderMask decl.ctorArity decl.telescope else Nothing)

||| An index run to its head, or the body of a function it only names.
export
openIndex : {auto c : Ref Ctxt Defs} -> ClosedTerm -> Core ClosedTerm
openIndex index = do
  let Ref _ Func _ = getFn index | _ => pure index
  tm <- normaliseHead index
  let Ref _ Func fn = tm | _ => pure tm
  Just gd <- indexDefinition fn | Nothing => pure tm
  case gd.definition of
    PMDef _ [p] body => walkTree body (\leaf, tree => case tree of
      STerm _ rhs => Bind EmptyFC p (Lam EmptyFC top Explicit (Erased EmptyFC Placeholder)) <$> (leafTerm leaf rhs >>= toFullNames)
      _ => pure tm)
    _ => pure tm

-- Collect in reverse source order without copying the leaf list at every case.
collectTyFnLeaves : {0 t : Scoped} -> {0 vs : Scope} -> FC -> Leaves t -> LocalEnv vs ->
                    List ClosedTerm -> CaseTree' t vs -> List ClosedTerm -> Core (List ClosedTerm)
collectTyFnLeaves fc leaf env extra (STerm _ rhs) acc = do
  raw <- leafTerm leaf rhs
  let tm = replace {p = Term} (appendNilRightNeutral vs) raw
  pure (foldl (App fc) (substStaticEnv env tm) extra :: acc)
collectTyFnLeaves fc leaf env extra (Case _ _ _ alts) acc =
  foldlC (\out, alt => case alt of
    ConCase _ _ ps sc => collectTyFnLeaves fc leaf (prependErased ps env) extra sc out
    DelayCase _ _ sc  => collectTyFnLeaves fc leaf (LCons VErased (LCons VErased env)) extra sc out
    ConstCase _ sc    => collectTyFnLeaves fc leaf env extra sc out
    DefaultCase sc    => collectTyFnLeaves fc leaf env extra sc out) acc alts
collectTyFnLeaves _ _ _ _ _ acc = pure acc

evalTyFnLeaves : {auto c : Ref Ctxt Defs} -> FC -> (ps : Scope) -> Body ps -> List ClosedTerm -> Core (Maybe (List ClosedTerm))
evalTyFnLeaves fc ps body args = do
  let (pArgs, extra) = splitAt (length ps) args
      toVal = \a => case a of Erased _ _ => VErased; _ => VStatic a
  Just env <- pure (prependLocalsExact ps (map toVal pArgs) LNil) | Nothing => pure Nothing
  let initEnv : LocalEnv ps = replace {p = LocalEnv} (appendNilRightNeutral ps) env
  Just . reverse <$> walkTree body (\leaf, tree => collectTyFnLeaves fc leaf initEnv extra tree [])

export
layoutLeaves : {auto c : Ref Ctxt Defs} -> CheckedWorld -> FC -> Name -> List ClosedTerm -> Core (Maybe (List ClosedTerm))
layoutLeaves w fc fullN args = do
  Just (_ ** decl) <- resolveDeclaration w fullN | Nothing => pure Nothing
  Just (ps ** body) <- layoutEquation w decl | Nothing => pure Nothing
  evalTyFnLeaves fc ps body args

public export
data IndexDemand = WrittenIndex | ScrutineeIndex | LayoutIndex FC NatSet

||| Bind and exclude constructors in one walk. Only relevant positions can
||| ask a type function for the alternatives that determine physical fields.
export
bindersAt : {auto c : Ref Ctxt Defs} -> IndexDemand -> ClosedTerm -> List ClosedTerm -> Core (Maybe (IntMap ClosedTerm))
bindersAt demand ctorTy tyArgs = peel 0 ctorTy
  where
    Found : Type
    Found = Maybe (IntMap ClosedTerm)

    unlessConflict : Bool -> IntMap ClosedTerm -> Core Found
    unlessConflict clash acc = pure (if clash then Nothing else Just acc)

    eta : {0 vs : Scope} -> Term vs -> Term vs
    eta tm@(Bind _ _ (Lam {}) body) = maybe tm eta (etaDrop body)
    eta t = t

    admitsHead : {0 vs : Scope} -> Name -> Term vs -> Core Bool
    admitsHead n body = case appliedFamily body of
      Just m => pure (!(toFullNames n) == !(toFullNames m))
      Nothing => pure True

    meet : {0 vs : Scope} -> IndexDemand -> Nat -> Term vs -> ClosedTerm -> IntMap ClosedTerm -> Core Found

    meets : {0 vs : Scope} -> IndexDemand -> Nat -> List (Term vs) -> List ClosedTerm -> IntMap ClosedTerm -> Core Found
    meets how d (p :: ps) (v :: vs) acc = meet how d p v acc >>= maybe (pure Nothing) (meets how d ps vs)
    meets _ _ [] [] acc = pure (Just acc)
    meets _ _ _ _ _ = pure Nothing

    numeral : {0 ws : Scope} -> (Term ws -> Integer -> Core Found) -> Name -> List (Term ws) -> Integer -> IntMap ClosedTerm -> Core Found
    numeral step cn args n acc = case natConVsInt !(toFullNames cn) args n of
      Just (Left same)      => unlessConflict (not same) acc
      Just (Right (sub, m)) => step sub m
      Nothing               => pure Nothing

    -- The first occurrence binds without running its index. A second must
    -- agree. A stuck equation cannot select either side as its solution.
    bindIndex : Int -> ClosedTerm -> IntMap ClosedTerm -> Core Found
    bindIndex key term acc = do
      Just old <- pure (IntMap.lookup key acc) | Nothing => pure (Just (insert key term acc))
      False <- pure (sameIndex Reopening old term) | True => pure (Just acc)
      a <- normaliseHead old
      b <- normaliseHead term
      let common = if sameIndex Reopening a b then a else Erased EmptyFC Placeholder
      unlessConflict (not (termCompat a b)) (insert key common acc)

    meet how d pat0 val0 acc = case (stripWrap pat0, stripWrap val0) of
      (_, Erased _ _) => pure (Just acc)
      (Local _ _ i _, val) => maybe (pure (Just acc)) (\bp => bindIndex (cast bp) val acc) (binderPos d i)
      (TDelayed _ r a, TDelayed _ s b) => if r == s then meet how d a b acc else unlessConflict (not (compatible r s)) acc
      _ => do
        pat <- case (how, eta (stripWrap pat0)) of
          (ScrutineeIndex, Ref fc Func fn) => Core.Name.Scoped.embed <$> openIndex (Ref fc Func fn)
          (_, tm) => pure tm
        let arg = eta (stripWrap val0)
        val <- case how of WrittenIndex => pure arg; ScrutineeIndex => openIndex arg; LayoutIndex {} => normaliseHead arg
        let (ph, pArgs) = getFnArgs (bare (stripWrap (eta pat)))
            (vh, vArgs) = getFnArgs (bare (stripWrap (eta val)))
            within = \same => if same then meets how d pArgs vArgs acc else pure Nothing
        case (ph, vh) of
          (Ref _ Func fn, _) => do
            LayoutIndex fc _ <- pure how | _ => pure (Just acc)
            Just gd <- indexDefinition !(toFullNames fn) | Nothing => pure (Just acc)
            PMDef _ ps body <- pure gd.definition | _ => pure (Just acc)
            Just (x :: xs) <- evalTyFnLeaves fc ps body (map closedPatArg pArgs) | _ => pure (Just acc)
            anyM (\leaf => (\t => termCompat t val) <$> normaliseHead leaf) (x :: xs) >>= \fits => unlessConflict (not fits) acc
          (Ref _ (TyCon _) pn, Ref _ (TyCon _) vn) => within (!(toFullNames pn) == !(toFullNames vn))
          (Ref _ (DataCon pt _) pn, Ref _ (DataCon vt _) vn) => within (pt == vt && !(toFullNames pn) == !(toFullNames vn))
          (Ref _ (DataCon _ _) pn, PrimVal _ (BI n)) => numeral (\sub, m => meet how d sub (PrimVal EmptyFC (BI m)) acc) pn pArgs n acc
          (PrimVal _ (BI n), Ref _ (DataCon _ _) vn) => numeral (\sub, m => meet {vs = []} how d (PrimVal EmptyFC (BI m)) sub acc) vn vArgs n acc
          (Bind _ _ (Lam {}) pSc, Bind _ _ (Lam {}) vSc) => meet how (S d) pSc (subst (Erased EmptyFC Placeholder) vSc) acc
          (Bind _ _ (Lam {}) sc, Ref _ (TyCon _) n) => unlessConflict (not !(admitsHead n sc)) acc
          (Ref _ (TyCon _) n, Bind _ _ (Lam {}) sc) => unlessConflict (not !(admitsHead n sc)) acc
          _ => unlessConflict (not (termCompat ph vh)) acc

    positions : {0 vs : Scope} -> Nat -> Nat -> List (Term vs) -> List ClosedTerm -> IntMap ClosedTerm -> Core Found
    positions d i (p :: ps) (v :: vs) acc =
      let how = case demand of
                  LayoutIndex _ used => if NatSet.elem i used then demand else WrittenIndex
                  _ => demand
      in meet how d p v acc >>= maybe (pure Nothing) (positions d (S i) ps vs)
    positions _ _ _ _ acc = pure (Just acc)

    peel : {0 vs : Scope} -> Nat -> Term vs -> Core Found
    peel d (Bind _ _ (Pi {}) sc) = peel (S d) sc
    peel d tm = positions d 0 (getArgs (stripWrap tm)) tyArgs empty

-- The first visit follows source order and publishes an empty lower
-- bound before descending. Only a reader of an improved bound needs to
-- scan again. A pending key denotes one scan regardless of fan-in.
RelWork : Type
RelWork = (List (Nat, ClosedTerm), List Name)

record Dependencies where
  constructor Watching
  declared : Bool
  reader : Maybe (RelevanceKey, RelWork)
  readers : NameMap (SortedMap (RelevanceMode, List (Nat, List KeyNode)) (SortedMap RelevanceKey RelWork))
  pending : SortedMap RelevanceKey RelWork

freshBatch : Dependencies
freshBatch = Watching False Nothing NameMap.empty empty

observe : {auto rb : Ref RelBatch Dependencies} -> RelevanceKey -> Core ()
observe key = do
  batch <- get RelBatch
  let Just (caller, work) = batch.reader | Nothing => pure ()
  put RelBatch ({ readers $= putSpec key (insert caller work (fromMaybe empty (lookupSpec key batch.readers))) } batch)

-- The alternatives must agree in the caller's scope. Keys for a table
-- omit binder details and cannot prove this, even on a cache hit.
data LeafSig : Scoped where
  MkLeafSig : Name -> Nat -> List (Nat, Term vs) -> LeafSig vs

agree : LeafSig vs -> LeafSig vs -> Bool
agree (MkLeafSig n a xs) (MkLeafSig m b ys) = n == m && a == b && go xs ys
  where
    go : List (Nat, Term vs) -> List (Nat, Term vs) -> Bool
    go [] [] = True
    go ((i,x) :: ps) ((j,y) :: qs) = i == j && sameIndex Transporting x y && go ps qs
    go _ _ = False

-- Controls when `Data.Fin.Fin`'s bound parameter is treated as layout-relevant.
-- Bare `Fin n` arguments/results can be widened or narrowed at call boundaries,
-- whereas `Fin n` nested inside a container (`Maybe`, `Either`, `Pair`, `List`,
-- `IO`), `Lazy`, or closure type fixes the enclosing aggregate/ABI layout.
data FinMode = FinNever | FinSpine | FinField | FinAlways

-- Only a closed call can reveal a fixed constructor without making
-- any assumption about a binder of the enclosing declaration.
data ReturnHead = DirectCtor | ClosedCall ClosedTerm | OpaqueHead

-- A binder buried in a result index can change on each recursive step.
-- Its Fin bound must stay open through nested records. Cache this query
-- separately from the ordinary field layout at a fixed parameter.
layoutMode : {auto rb : Ref RelBatch Dependencies} -> FinMode -> Core RelevanceMode
layoutMode mode = pure (Right ((!(get RelBatch)).declared, case mode of FinNever => False; _ => True))

upgradeForTyCon : FinMode -> FinMode
upgradeForTyCon FinNever = FinNever
upgradeForTyCon _        = FinAlways

relPosForSpecial : FinMode -> SpecialTyCon -> NatSet
relPosForSpecial FinAlways STFin = NatSet.insert 0 NatSet.empty
relPosForSpecial _         stc   = specialTyConRelPos stc

-- Roles depend only on how many slots a common head captures. Never
-- store the caller's local names in the family cache.
partialHead : Term vs -> Maybe ClosedTerm
partialHead tm = do
  let (Ref fc (TyCon ar) n, xs) = getFnArgs tm | _ => Nothing
  guard (length xs < ar)
  pure (foldl (\h, _ => App EmptyFC h (Erased EmptyFC Placeholder)) (Ref fc (TyCon ar) n) xs)

transportHead : List (Nat, ClosedTerm) -> Term vs -> Maybe ClosedTerm
transportHead _ (Ref fc (TyCon (S k)) n) = Just (Ref fc (TyCon (S k)) n)
transportHead hb (Local _ _ k _) = lookup k hb
transportHead _ tm@(App {}) = do
  guard (NatSet.isEmpty (freeIndicesSet 0 tm))
  partialHead tm
transportHead _ _ = Nothing

-- Only a complete, saturated family owns all its fields. Resolve it
-- once, before asking the fixed point for the roles this use needs.
transportFamily : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                  Name -> Nat -> Core (Maybe Name)
transportFamily tn ar = do
  n <- toFullNames tn
  Just (TCon k _ _ flags _ (Just cs@(_ :: _)) _) <- lookupDefExact n (!(get Ctxt)).gamma | _ => pure Nothing
  True <- pure (ar == k && not flags.external && isNothing (!(family n)).kind) | False => pure Nothing
  valid <- allM (\cn => (\d => (d >>= (.resultFamily)) == Just n) <$> constructorDecl cn) cs
  pure (toMaybe valid n)

mutual
  discoverRelPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   {auto rb : Ref RelBatch Dependencies} ->
                   RelevanceMode -> Name -> Family -> List (Nat, ClosedTerm) -> Core NatSet
  discoverRelPos mode fullN fam instArgs = do
    let key = (fullN, mode, map (\(i, t) => (i, termKey t)) instArgs)
    value <- maybe (startRelPos key fullN instArgs) pure (lookup (snd key) fam.relevant)
    observe key
    pure value

  -- A stored type may itself carry a phantom index. A bound or a type
  -- function observes its argument whole, even across that phantom layer.
  carries : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> {auto rb : Ref RelBatch Dependencies} ->
            Bool -> List (Nat, ClosedTerm) -> Nat -> Term vs -> Core Bool
  carries observing _ i (Local _ _ j _) = pure (not observing && i == j)
  carries observing hb i tm =
    if not (NatSet.elem i (freeIndicesSet 0 tm)) then pure False else carriesGo observing hb i tm

  carriesGo : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> {auto rb : Ref RelBatch Dependencies} ->
              Bool -> List (Nat, ClosedTerm) -> Nat -> Term vs -> Core Bool
  carriesGo observing _ i (Local _ _ j _) = pure (not observing && i == j)
  carriesGo observing hb i tm = do
    let (h, args) = getFnArgs tm
    -- Applying t observes t itself. Whether it also observes its argument
    -- depends on the very same t throughout the recursive dependency graph.
    False <- pure (case h of Local _ _ j _ => i == j; _ => False) | True => pure True
    Just head <- pure (transportHead hb h) | _ => pure True
    let (Ref _ (TyCon _) n, captured) = getFnArgs head | _ => pure True
    let start = length captured
        arity = start + length args
    Just full <- transportFamily n arity | Nothing => pure True
    let slots = zip [start .. arity] args
        heads = mapMaybe (\(k, a) => map (k,) (transportHead hb a)) slots
    stored <- discoverRelPos (Left False) full !(family full) heads
    observed <- discoverRelPos (Left True) full !(family full) heads
    anyM (\(k, a) => if NatSet.elem k observed then pure (NatSet.elem i (freeIndicesSet 0 a))
                     else if NatSet.elem k stored then carries observing hb i a else pure False) slots

  -- Both an initial miss and a recursive discovery have already computed
  -- the specialization key. Publish the lower bound before visiting a cycle.
  startRelPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                {auto rb : Ref RelBatch Dependencies} ->
                RelevanceKey -> Name -> List (Nat, ClosedTerm) -> Core NatSet
  startRelPos key fullN instArgs = do
    Just (TCon _ paramPos _ fl _ mCons _) <- lookupDefExact fullN (!(get Ctxt)).gamma | _ => pure NatSet.empty
    note fullN { relevant $= insert (snd key) (if fl.external then paramPos else NatSet.empty) }
    if fl.external then pure paramPos else scanEntry key (instArgs, fromMaybe [] mCons) NatSet.empty

  scanEntry : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
              {auto rb : Ref RelBatch Dependencies} ->
              RelevanceKey -> RelWork -> NatSet -> Core NatSet
  scanEntry key@(fullN, mode, _) work@(instArgs, dcons) prev = do
    before <- get RelBatch
    put RelBatch ({ reader := Just (key, work) } before)
    next <- scanCtorsRel (fullN, mode) instArgs dcons prev
    after <- get RelBatch
    let done = { reader := before.reader } after
    -- Every scan only adds positions. Equal size means exact equality.
    if NatSet.size prev == NatSet.size next
      then put RelBatch done
      else do
        note fullN { relevant $= insert (snd key) next }
        -- A notified scan will register the edges it still reads.
        let ready = fromMaybe empty (lookupSpec key after.readers)
        put RelBatch ({ readers $= putSpec key empty, pending $= (\q => mergeLeft q ready) } done)
    pure next

  addFreeBinders : {0 ws : Scope} -> Nat -> Term ws -> NatSet -> NatSet
  addFreeBinders k tm acc =
    foldl (\s, db => maybe s (\bp => NatSet.insert bp s) (binderPos k db)) acc (freeIndicesTerm 0 tm)

  boundPositions : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} -> Nat -> Term vs -> Core (NatSet, NatSet)
  boundPositions d (Bind _ _ (Pi {}) sc) = boundPositions (S d) sc
  boundPositions d ret = (addFreeBinders d ret NatSet.empty,) <$> collect d ret NatSet.empty
    where
      collect : {0 ws : Scope} -> Nat -> Term ws -> NatSet -> Core NatSet
      collectAll : {0 ws : Scope} -> Nat -> List (Term ws) -> NatSet -> Core NatSet

      collectAll _ [] acc = pure acc
      collectAll k (a :: as) acc = collect k a acc >>= collectAll k as

      collect k raw acc = case stripWrap raw of
        tm@(App {}) => case getFnArgs tm of
          (Ref _ Func fn, args) => do
            fullN <- toFullNames fn
            defs <- get Ctxt
            isTyFn <- maybe (pure False) (returnsType . (.type)) !(lookupCtxtExact fullN defs.gamma)
            if isTyFn then pure (foldl (\s, a => addFreeBinders k a s) acc args) else collectAll k args acc
          (_, args) => collectAll k args acc
        _ => pure acc

  scanTermWritten : {0 vs : Scope} -> (Nat, List Name) -> Term vs -> (Nat, List Name)
  scanTermWritten acc (Ref _ Bound _) = acc
  scanTermWritten (most, refs) (Ref _ _ g) = (most, g :: refs)
  scanTermWritten (most, refs) (PrimVal _ c) = (max most (literalSize c), refs)
  scanTermWritten acc (Meta _ _ _ xs) = foldl scanTermWritten acc xs
  scanTermWritten acc (App _ f x) = scanTermWritten (scanTermWritten acc f) x
  scanTermWritten acc (As _ _ a t) = scanTermWritten (scanTermWritten acc a) t
  scanTermWritten acc (TDelayed _ _ t) = scanTermWritten acc t
  scanTermWritten acc (TDelay _ _ ty x) = scanTermWritten (scanTermWritten acc ty) x
  scanTermWritten acc (TForce _ _ t) = scanTermWritten acc t
  scanTermWritten acc (Erased _ (Dotted t)) = scanTermWritten acc t
  scanTermWritten acc (Bind _ _ b sc) = scanTermWritten (scanBinderWritten acc b) sc
    where
      scanPi : {0 ws : Scope} -> (Nat, List Name) -> PiInfo (Term ws) -> (Nat, List Name)
      scanPi a (DefImplicit t) = scanTermWritten a t
      scanPi a _ = a

      scanBinderWritten : {0 ws : Scope} -> (Nat, List Name) -> Binder (Term ws) -> (Nat, List Name)
      scanBinderWritten a (Pi _ _ p t)   = scanTermWritten (scanPi a p) t
      scanBinderWritten a (Lam _ _ p t)  = scanTermWritten (scanPi a p) t
      scanBinderWritten a (Let _ _ x t)  = scanTermWritten (scanTermWritten a x) t
      scanBinderWritten a (PLet _ _ x t) = scanTermWritten (scanTermWritten a x) t
      scanBinderWritten a (PVar _ _ p t) = scanTermWritten (scanPi a p) t
      scanBinderWritten a (PVTy _ _ t)   = scanTermWritten a t
  scanTermWritten acc _ = acc

  scanTreeWritten : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> (Nat, List Name) -> CaseTree' t vs -> Core (Nat, List Name)
  scanTreeWritten leaf acc (STerm _ rhs) = scanTermWritten acc <$> leafTerm leaf rhs
  scanTreeWritten leaf acc (Case _ _ _ alts) = foldlC step acc alts
    where
      step : (Nat, List Name) -> CaseAlt' t vs -> Core (Nat, List Name)
      step (most, refs) alt =
        let acc0 = case alt of ConstCase c _ => (max most (literalSize c), refs); _ => (most, refs)
        in withAltTree 0 alt (\_, sc => scanTreeWritten leaf acc0 sc)
  scanTreeWritten _ acc _ = pure acc

  -- The largest literal in all constructors and functions that a name reaches.
  writtenIn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Nat -> List Name -> NameMap () -> Core Nat
  writtenIn most [] _ = pure most
  writtenIn most (n :: ns) done = if isJust (NameMap.lookup n done) then writtenIn most ns done else do
    (most', ns') <- lookupDefExact n (!(get Ctxt)).gamma >>= \case
      Just (TCon _ _ _ _ _ (Just dcons) _) => foldlC (\acc, cn => maybe acc (scanTermWritten acc) <$> constructorType cn) (most, ns) dcons
      Just (PMDef _ _ body) => walkTree body (\leaf, tree => scanTreeWritten leaf (most, ns) tree)
      _ => pure (most, ns)
    writtenIn most' ns' (NameMap.insert n () done)

  -- Fewer literals grow as `written` rises, so where both ends show the same verdict every bound
  -- gives it. Only elsewhere is the program read for the literals that it could still match.
  export
  pastWritten : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Eq v => (Either e a -> v) -> Name -> (Maybe Nat -> Either e a) -> Core (Either e a)
  pastWritten shown fullN step = let done = step Nothing in if shown done == shown (step (Just 0)) then pure done else
    step . Just <$> noted (!(family fullN)).written (\most => { written := Just most }) fullN (writtenIn 0 [fullN] NameMap.empty)

  -- Adds the steps of one constructor, latest first. Nothing: one of them found a witness.
  walkExistential : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                    {auto rb : Ref RelBatch Dependencies} -> {auto ev : Ref ExVisited Walk} ->
                    NameMap (List LayoutVisit) -> IntMap ClosedTerm -> ClosedTerm -> List ScanStep -> Core (Maybe (List ScanStep))
  walkExistential seen bMap cTy steps = do
    (retBound, tyFnBound) <- boundPositions 0 cTy
    walk retBound tyFnBound [] 0 cTy steps
    where
      -- Keep the original telescope. Only a free erased binder asks about
      -- its entire scope. A stored field asks about its own domain.
      walk : NatSet -> NatSet -> SubstEnv vs [] -> Nat -> Term vs -> List ScanStep -> Core (Maybe (List ScanStep))
      walk retBound tyFnBound env pos raw acc = do
        Arrow sub rig dom sc <- piHead env raw | NonPi => pure (Just acc)
        let False = not (isErased rig) && NatSet.elem pos tyFnBound | True => pure Nothing
        step <- if isErased rig then
                  if NatSet.elem pos retBound then pure Nothing else do
                    Bind _ _ (Pi {}) body <- normaliseHead (instantiateAll env raw)
                      | _ => throw (InternalError "lost constructor binder during relevance analysis")
                    pure (Just (Asks body))
                else fieldStep (instantiateAll sub dom)
        False <- maybe (pure False) (runStep seen) step | True => pure Nothing
        walk retBound tyFnBound (fromMaybe (Erased EmptyFC Placeholder) (IntMap.lookup (cast pos) bMap) :: sub) (S pos) sc (maybe acc (:: acc) step)

  scanType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
             {auto rb : Ref RelBatch Dependencies} -> {auto ev : Ref ExVisited Walk} ->
             NameMap (List LayoutVisit) -> List ClosedTerm -> List Name -> List ScanStep -> Core (Maybe (List ScanStep))
  scanType _ _ [] steps = pure (Just steps)
  scanType seen args (cn :: cns) steps = do
    Just cTy <- constructorType cn | Nothing => scanType seen args cns steps
    Just bMap <- bindersAt WrittenIndex cTy args | Nothing => scanType seen args cns steps
    Just steps' <- walkExistential seen bMap cTy steps | Nothing => pure Nothing
    scanType seen args cns steps'

  -- The key leaves out what cannot change the layout, so an index that only counts is one type.
  fieldStep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> ClosedTerm -> Core (Maybe ScanStep)
  fieldStep rawTy = case !(normaliseHead rawTy) of
    TDelayed _ _ inner => fieldStep inner
    Erased _ (Dotted inner) => fieldStep inner
    ty => do
      let (Ref _ (TyCon _) tn, args) = getFnArgs ty
        | (Ref _ Func f, _) => (\def => toMaybe (maybe True (not . givesData . type) def) Unsettled) <$> lookupCtxtExact f (!(get Ctxt)).gamma
        | stuck => pure (toMaybe (case stuck of (Ref _ Bound _, []) => False; (Ref _ (DataCon _ _) _, _) => False; (Ref {}, _) => True; (Meta {}, _) => True; _ => False) Unsettled)
      fullN <- toFullNames tn
      if isJust (!(family fullN)).kind then pure Nothing else do
        normArgs <- traverse normaliseHead args
        Just (TCon _ _ _ fl _ (Just dcons) _) <- lookupDefExact fullN (!(get Ctxt)).gamma | _ => pure Nothing
        if fl.external then pure Nothing else do
          relPos <- extractHoInstClosed fullN normArgs >>= relevantFor True fullN
          let key = zipWith (\i, a => termKey (if NatSet.elem i relPos then a else Erased EmptyFC Placeholder)) [0 .. length normArgs] normArgs
          pure (Just (Visits (fullN, key) normArgs dcons))

  -- True when the step finds a witness. The visited set and the path are
  -- tested on every visit, before a recorded scan is run again.
  runStep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
            {auto rb : Ref RelBatch Dependencies} -> {auto ev : Ref ExVisited Walk} ->
            NameMap (List LayoutVisit) -> ScanStep -> Core Bool
  runStep _ Unsettled = (.unsure) <$> get ExVisited
  runStep _ (Asks body) = isRelevantInTypeWith FinSpine [] [] 0 body
  runStep seen (Visits key@(fullN, keys) args dcons) = do
    walk <- get ExVisited
    let Nothing = lookup (walk.unsure, key) walk.visited | Just _ => pure False
    put ExVisited ({ visited $= insert (walk.unsure, key) () } walk)
    let parents = fromMaybe [] (NameMap.lookup fullN seen)
    Right visit <- pastWritten id fullN (\most => visitLayout most keys parents)
      | Left old => if walk.grew && not walk.unsure then pure False else do
          -- Every later type of this path differs only in what grew. Ask once with
          -- those arguments unknown, and look at each of them by itself.
          let changed = zipWith (/=) old keys
              asked = zipWith (\new, a => if new then unknown else a) changed args
              path = NameMap.insert fullN (Extended keys :: parents) seen
          update ExVisited { unsure := True }
          found <- anyM (\tm => fieldStep tm >>= maybe (pure False) (runStep path))
                        (foldl (App EmptyFC) (Ref EmptyFC (TyCon (length asked)) fullN) asked :: map snd (filter fst (zip changed args)))
          update ExVisited { unsure := walk.unsure, grew $= (\g => g || found && not walk.unsure) }
          pure (found && walk.unsure)
    let path = NameMap.insert fullN (visit :: parents) seen; full = map termKey args
    -- A type function may need an idle index to compute, so a scan serves only its very arguments.
    let Nothing = lookup full (!(family fullN)).scans >>= \(old, steps) => toMaybe (all id (zipWith (sameIndex Reopening) old args)) steps
      | Just steps => anyM (runStep path) steps
    Just steps <- scanType path args dcons [] | Nothing => pure True
    note fullN { scans $= insert full (args, reverse steps) }
    pure False

  scanCtorsRel : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                 {auto rb : Ref RelBatch Dependencies} ->
                 (Name, RelevanceMode) -> List (Nat, ClosedTerm) -> List Name -> NatSet -> Core NatSet
  scanCtorsRel _ _ [] acc = pure acc
  scanCtorsRel query@(tyName, policy) instArgs (cn :: cns) acc = do
    Just cTy <- constructorType cn | Nothing => scanCtorsRel query instArgs cns acc
    let (declared, exact) = case policy of Right p => p; Left _ => (True, False)
    let (retArgs, recursive, fields) = peelCtorRet 0 cTy
    let barePairs = mapMaybe (\(i, b, _, _) => map (i,) b) retArgs
    let boundSet = foldl (\s, (_, b) => NatSet.insert b s) NatSet.empty barePairs
    let allPairs = barePairs ++ concatMap (\(i, _, bs, _) => map (i,) (filter (not . flip NatSet.elem boundSet) bs)) retArgs
    let fieldMode = \p => if exact && (elem p barePairs || not (elem p recursive)) then FinField else FinNever
    acc' <- walkCtorBinders barePairs (map (\p => (p, fieldMode p)) allPairs) 0 cTy acc
    -- A forwarded index can include erased offsets or payloads already
    -- checked at a bare parameter. Every use in a live field type still
    -- flows through allPairs, including bounds on stored Fin values.
    let forwarded = \i, bs =>
          let child = \p => elem (i, p) recursive
              payload = \p => maybe False (maybe True (flip NatSet.elem boundSet)) (lookup p fields)
              ps = filter (not . flip NatSet.elem boundSet) bs
           in any child ps && all (\p => child p || payload p) ps
    withWritten <- case policy of
      Right _ => pure (foldl (\s, (i, b, _, h) => case h of
        DirectCtor => NatSet.insert i s
        _ => if declared && isNothing b then NatSet.insert i s else s) acc' retArgs)
      Left _ => foldlC (\s, (i, b, bs, h) =>
        if isJust b || NatSet.elem i s then pure s else
        case h of
          DirectCtor => pure s
          OpaqueHead => pure (if forwarded i bs then s else NatSet.insert i s)
          -- Read only the head. A held natural quotes as a literal call.
          ClosedCall t => evaluateIn ReturnsEvery Env.empty t >>= \case
            NDCon _ _ _ _ args => pure (if isNothing (literalIn args) then s else NatSet.insert i s)
            _ => pure (NatSet.insert i s)) acc' retArgs
    acc'' <- if declared || NatSet.size withWritten == NatSet.size acc' then pure withWritten
               else do
                 let phKeys = replicate (length retArgs) [Form "_"]
                 ev <- newRef ExVisited (MkWalk False True empty)
                 Nothing <- walkExistential (NameMap.insert tyName [Initial phKeys] NameMap.empty) IntMap.empty cTy [] | Just _ => pure acc'
                 pure withWritten
    scanCtorsRel query instArgs cns acc''
    where
      returnHead : {vs : Scope} -> Term vs -> ReturnHead
      returnHead tm = case (policy, getFn (stripWrap tm)) of
        (_, Ref _ (DataCon _ _) _) => DirectCtor
        (Left _, Ref _ Func _) => maybe OpaqueHead ClosedCall (shrink tm Thin.none)
        _ => OpaqueHead

      peelCtorRet : {vs : Scope} -> Nat -> Term vs -> (List (Nat, Maybe Nat, List Nat, ReturnHead), List (Nat, Nat), List (Nat, Maybe Nat))
      peelCtorRet d (Bind _ _ (Pi _ rig _ dom) sc) =
        let rest = peelCtorRet (S d) sc
            (args, rec, fields) = rest in
        if isErased rig then (args, rec, (d, Nothing) :: fields) else
        case getFnArgs dom of
          (Local _ _ k _, []) => case binderPos d k of
            Just p => (args, rec, (d, Just p) :: fields)
            Nothing => rest
          (Ref _ (TyCon _) n, xs) =>
            if n == tyName
              then (args, mapMaybe (\(i, x) => case x of Local _ _ k _ => map (i,) (binderPos d k); _ => Nothing)
                                   (zip [0 .. length xs] xs) ++ rec, fields)
              else rest
          _ => rest
      peelCtorRet d tm =
        let args = getArgs tm in
        (zipWith (\i, a => (i, case a of Local _ _ k _ => binderPos d k; _ => Nothing,
                            mapMaybe (binderPos d) (freeIndicesTerm 0 a), returnHead a)) [0 .. length args] args, [], [])

      checkPairsInDom : Nat -> Term vs -> List (Nat, Nat) -> List ((Nat, Nat), FinMode) -> NatSet -> Core NatSet
      checkPairsInDom pos dom bareP pairs acc =
        let domFree = freeIndicesSet 0 dom in
        if NatSet.isEmpty domFree then pure acc else go domFree pairs acc
        where
          hb : List (Nat, ClosedTerm)
          hb = if isNil instArgs then [] else
               mapMaybe (\(i, b) => if b < pos then map (minus (minus pos 1) b,) (lookup i instArgs)
                                               else Nothing) bareP

          go : NatSet -> List ((Nat, Nat), FinMode) -> NatSet -> Core NatSet
          go _ [] a = pure a
          go domFree (((argIdx, bPos), mode) :: ps) a =
            if NatSet.elem argIdx a || bPos >= pos
              then go domFree ps a
              else let i = minus (minus pos 1) bPos in
                if not (NatSet.elem i domFree)
                  then go domFree ps a
                  else do
                    rel <- case policy of
                      Left observing => carriesGo observing hb i dom
                      Right _ => isRelevantInTypeWith mode [] hb i dom
                    go domFree ps (if rel then NatSet.insert argIdx a else a)

      walkCtorBinders : List (Nat, Nat) -> List ((Nat, Nat), FinMode) -> Nat -> Term vs -> NatSet -> Core NatSet
      walkCtorBinders bareP allP pos (Bind _ _ (Pi _ rig _ dom) sc) acc =
        if isErased rig then walkCtorBinders bareP allP (S pos) sc acc
        else checkPairsInDom pos dom bareP allP acc >>= walkCtorBinders bareP allP (S pos) sc
      walkCtorBinders _ _ _ _ acc = pure acc

  isRelevantInTypeWith : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                         {auto rb : Ref RelBatch Dependencies} ->
                         FinMode -> List Name -> List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool
  isRelevantInTypeWith _ _ _ idx (Local _ _ k _) = pure (k == idx)
  isRelevantInTypeWith mode seen hb idx (Bind _ _ b sc) =
    let hb' = map (\(k, v) => (S k, v)) hb
        domMode = case mode of
                    FinNever  => FinNever
                    FinSpine  => FinField
                    FinField  => FinAlways
                    FinAlways => FinAlways
        scMode  = case mode of
                    FinField  => FinAlways
                    other     => other
        scK = isRelevantInTypeWith scMode seen hb' (S idx) sc
    in case b of
         Pi _ rig _ dom => if isErased rig then scK else checkPair domMode seen hb idx dom scK
         Lam _ _ _ dom  => checkPair domMode seen hb idx dom scK
         Let _ _ v t    => checkPair domMode seen hb idx v (checkPair domMode seen hb idx t scK)
         PLet _ _ v t   => checkPair domMode seen hb idx v (checkPair domMode seen hb idx t scK)
         _              => pure False
  isRelevantInTypeWith mode seen hb idx (TDelayed _ _ inner)  = isRelevantInTypeWith (upgradeForTyCon mode) seen hb idx inner
  isRelevantInTypeWith mode seen hb idx (TDelay _ _ ty a)     = checkPair (upgradeForTyCon mode) seen hb idx ty (isRelevantInTypeWith (upgradeForTyCon mode) seen hb idx a)
  isRelevantInTypeWith mode seen hb idx (TForce _ _ inner)    = isRelevantInTypeWith mode seen hb idx inner
  isRelevantInTypeWith mode seen hb idx (As _ _ _ p)          = isRelevantInTypeWith mode seen hb idx p
  isRelevantInTypeWith mode seen hb idx (Erased _ (Dotted t)) = isRelevantInTypeWith mode seen hb idx t
  isRelevantInTypeWith mode seen hb idx tm@(App {})           = relevantHead mode seen hb idx tm
  isRelevantInTypeWith mode seen hb idx tm@(Meta {})          = relevantHead mode seen hb idx tm
  isRelevantInTypeWith _ _ _ _ _ = pure False

  relevantHead : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                 {auto rb : Ref RelBatch Dependencies} ->
                 FinMode -> List Name -> List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool
  relevantHead mode seen hb idx tm =
    let (h, args) = getFnArgs tm
        nestedMode = upgradeForTyCon mode
    in case h of
      -- A solved return type can still be quoted as a metavariable under
      -- binders. Its environment precedes the explicit application spine.
      Meta _ _ i env => checkMeta i (env ++ args)
      Ref _ (TyCon _) tn => toFullNames tn >>= \fullN => checkTyConArgs fullN args
      Local _ _ k _ =>
        if k == idx then pure True
        else case lookup k hb of
          Just instTm => case getFnArgs instTm of
            (Ref _ (TyCon _) tn, preArgs) => do
              fullT <- toFullNames tn
              checkTyConArgs fullT (replicate (length preArgs) (Erased EmptyFC Placeholder) ++ args)
            (Ref _ Func fn, preArgs) => do
              fullN <- toFullNames fn
              checkFuncRel fullN (replicate (length preArgs) (Erased EmptyFC Placeholder) ++ args)
            (Bind _ _ (Lam {}) body, []) => case args of
              (a0 :: rest) => do r0 <- isRelevantInTypeWith nestedMode seen [] 0 body
                                 checkAny nestedMode (if r0 then a0 :: rest else rest)
              [] => pure False
            _ => checkAny nestedMode args
          Nothing => checkAny nestedMode args
      Ref _ Func fn => do
        fullN <- toFullNames fn
        if isBuiltinEq fullN
          then pure False
          else checkFuncRel fullN args
      _ => checkPair mode seen hb idx h (checkAny mode args)
    where
      checkAny : FinMode -> List (Term vars) -> Core Bool
      checkAny m = anyM (isRelevantInTypeWith m seen hb idx)

      checkAt : FinMode -> (Nat -> Bool) -> List (Term vars) -> Core Bool
      checkAt m at = walk 0
        where
          walk : Nat -> List (Term vars) -> Core Bool
          walk _ [] = pure False
          walk i (a :: rest) = do
            False <- (if at i then isRelevantInTypeWith m seen hb idx a else pure False) | True => pure True
            walk (S i) rest

      -- Only the applied solution determines relevance, not its captures.
      checkMeta : Int -> List (Term vars) -> Core Bool
      checkMeta i spine = do
        Just gd <- indexDefinition (Resolved i) | Nothing => checkAny mode spine
        False <- pure (elem gd.fullname seen) | True => checkAny mode spine
        PMDef _ [] body <- pure gd.definition | _ => checkAny mode spine
        walkTree body (\leaf, tree => case tree of
          STerm _ rhs => do
            tm <- leafTerm leaf rhs
            isRelevantInTypeWith mode (gd.fullname :: seen) hb idx (applyCaptured EmptyFC [] tm spine)
          _ => checkAny mode spine)

      checkTyConArgs : Name -> List (Term vars) -> Core Bool
      checkTyConArgs fullN as =
        family fullN >>= \fam => case fam.kind of
          Just STFin => checkAt FinAlways (flip NatSet.elem (relPosForSpecial mode STFin)) as
          Just stc   => checkAt (upgradeForTyCon mode) (flip NatSet.elem (specialTyConRelPos stc)) as
          Nothing => do
            hoPos <- hoParamPositions fullN fam
            relPos <- discoverRelPos !(layoutMode mode) fullN fam !(extractAt hoPos hb as)
            checkAt (upgradeForTyCon mode) (flip NatSet.elem relPos) as

      checkLeafTyCon : List (Term vars) -> Nat -> Nat -> Term vs -> Core (Maybe (LeafSig vars, Bool))
      checkLeafTyCon callArgs pmLen depth rhsTm =
        case getFnArgs rhsTm of
          (Ref _ (TyCon _) tn, rhsArgs) => do
            fullT <- toFullNames tn
            let extra = drop pmLen callArgs
            family fullT >>= \fam => case fam.kind of
              Just stc => checkRelPosArgs fullT (relPosForSpecial mode stc) NatSet.empty rhsArgs extra
              Nothing => do
                hoPos <- hoParamPositions fullT fam
                -- Only these positions are read. One that a case binds has no form here, so there is no answer.
                let readArg = \i, a => if NatSet.elem i hoPos then roleArg (CaseArgs callArgs depth) a else Just (Erased EmptyFC Placeholder)
                    Just subArgs = sequence (zipWith readArg [0 .. length rhsArgs] rhsArgs) | Nothing => pure Nothing
                relPos <- discoverRelPos !(layoutMode mode) fullT fam !(extractAt hoPos hb subArgs)
                checkRelPosArgs fullT relPos hoPos rhsArgs extra
          _ => pure Nothing
        where
          checkPosList : Nat -> NatSet -> NatSet -> List (Term vs) -> Core (Maybe (List (Nat, Term vars), Bool))
          checkPosList _ _ _ [] = pure (Just ([], False))
          checkPosList p relPos keyPos (a :: as) =
            if not (NatSet.elem p keyPos)
              then checkPosList (S p) relPos keyPos as
              else case roleArg (CaseArgs callArgs depth) a of
                     -- Depends on a case-bound variable: branches cannot be proved identical.
                     Nothing => pure Nothing
                     Just subTm => do
                       fullSub <- toFullNames subTm
                       r <- if NatSet.elem p relPos then isRelevantInTypeWith (upgradeForTyCon mode) seen hb idx subTm else pure False
                       Just (restKeys, restR) <- checkPosList (S p) relPos keyPos as | Nothing => pure Nothing
                       pure (Just ((p, fullSub) :: restKeys, r || restR))

          checkRelPosArgs : Name -> NatSet -> NatSet -> List (Term vs) -> List (Term vars) -> Core (Maybe (LeafSig vars, Bool))
          checkRelPosArgs fullT relPos hoPos rhsArgs extra = do
            let keyPos = NatSet.union relPos hoPos
            Just (relKeys, r1) <- checkPosList 0 relPos keyPos rhsArgs | Nothing => pure Nothing
            r2 <- if r1 then pure True else checkAny (upgradeForTyCon mode) extra
            pure (Just (MkLeafSig fullT (length rhsArgs) relKeys, r2))

      walkCaseLeaves : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> List (Term vars) -> Nat -> Nat ->
                       CaseTree' t vs -> Core (Maybe (Maybe (LeafSig vars), Bool))
      walkCaseLeaves leaf callArgs pmLen d (STerm _ rhs) = do
        rhsTm <- leafTerm leaf rhs
        Just (sig, r) <- checkLeafTyCon callArgs pmLen d rhsTm | Nothing => pure Nothing
        pure (Just (Just sig, r))
      walkCaseLeaves _ _ _ _ Unmatched  = pure (Just (Nothing, False))
      walkCaseLeaves _ _ _ _ Impossible = pure (Just (Nothing, False))
      walkCaseLeaves leaf callArgs pmLen d (Case _ _ _ alts) = goAlts alts Nothing False
        where
          goAlts : List (CaseAlt' t vs) -> Maybe (LeafSig vars) -> Bool -> Core (Maybe (Maybe (LeafSig vars), Bool))
          goAlts [] mSig anyR = pure (Just (mSig, anyR))
          goAlts (alt :: rs) mSig anyR =
            withAltTree d alt (\d', sc => walkCaseLeaves leaf callArgs pmLen d' sc) >>= \case
              Nothing => pure Nothing
              Just (Nothing, r) => goAlts rs mSig (anyR || r)
              Just (Just sig, r) => case mSig of
                Nothing => goAlts rs (Just sig) (anyR || r)
                Just s0 => if agree s0 sig then goAlts rs mSig (anyR || r) else pure Nothing

      checkFuncRel : Name -> List (Term vars) -> Core Bool
      checkFuncRel fullN callArgs = do
        Just gd <- indexDefinition fullN | Nothing => checkAny mode callArgs
        let PMDef _ pmArgs body = gd.definition | _ => checkAny mode callArgs
        let arity = length pmArgs
        if length callArgs < arity then checkAny mode callArgs
          else walkTree body (\leaf, tree => case tree of
                STerm _ rhs => do
                  rhsTm <- leafTerm leaf rhs
                  let Just (sub, extra) = if elem fullN seen then Nothing else substEnvFor pmArgs callArgs
                    | Nothing => do let used = freeIndicesSet 0 rhsTm
                                    checkAt mode (\p => p >= arity || NatSet.elem p used) callArgs
                  let rhsScoped : Term pmArgs = replace {p = Term} (appendNilRightNeutral pmArgs) rhsTm
                  isRelevantInTypeWith mode (fullN :: seen) hb idx
                    (applyCaptured EmptyFC sub rhsScoped extra)
                _ => if elem fullN seen then checkAny mode callArgs else do
                  Just (Just _, r) <- walkCaseLeaves leaf callArgs arity 0 tree
                    | _ => do
                      isTy <- returnsType gd.type
                      relPos <- scanFnTreeRel (fullN :: seen) isTy arity leaf 0 tree NatSet.empty
                      checkAt mode (\p => p >= arity || NatSet.elem p relPos) callArgs
                  pure r)

  scanFnTreeRel : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                  {auto rb : Ref RelBatch Dependencies} ->
                  {0 t : Scoped} -> {0 vs : Scope} ->
                  List Name -> Bool -> Nat -> Leaves t -> Nat -> CaseTree' t vs -> NatSet -> Core NatSet
  scanFnTreeRel seen isTy pmLen leaf d (STerm _ rhs) acc = do
    rhsTm <- leafTerm leaf rhs
    let free = freeIndicesSet 0 rhsTm
    checkParams 0 free rhsTm acc
    where
      checkParams : Nat -> NatSet -> Term (vs ++ []) -> NatSet -> Core NatSet
      checkParams p free tm a =
        if p >= pmLen then pure a
        else if NatSet.elem p a || not (NatSet.elem (d + p) free)
          then checkParams (S p) free tm a
          else do
            rel <- if isTy then isRelevantInTypeWith FinAlways seen [] (d + p) tm else pure True
            checkParams (S p) free tm (if rel then NatSet.insert p a else a)
  scanFnTreeRel seen isTy pmLen leaf d (Case idx _ _ alts) acc =
    let acc0 = if idx >= d && minus idx d < pmLen then NatSet.insert (minus idx d) acc else acc in
    goAlts alts acc0
    where
      goAlts : List (CaseAlt' t vs) -> NatSet -> Core NatSet
      goAlts [] a = pure a
      goAlts (alt :: rs) a = withAltTree d alt (\d', sc => scanFnTreeRel seen isTy pmLen leaf d' sc a) >>= goAlts rs
  scanFnTreeRel _ _ _ _ _ _ acc = pure acc

  checkPair : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
              {auto rb : Ref RelBatch Dependencies} ->
              FinMode -> List Name -> List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool -> Core Bool
  checkPair mode seen hb idx t k = if !(isRelevantInTypeWith mode seen hb idx t) then pure True else k

  export
  withAltTree : {0 t : Scoped} -> {0 vs : Scope} -> Nat -> CaseAlt' t vs ->
                ({0 ws : Scope} -> Nat -> CaseTree' t ws -> r) -> r
  withAltTree d (ConCase _ _ cargs sc) k = k (d + length cargs) sc
  withAltTree d (DelayCase _ _ sc)     k = k (S (S d)) sc
  withAltTree d (ConstCase _ sc)       k = k d sc
  withAltTree d (DefaultCase sc)       k = k d sc

runRelBatchFixpoint : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                      {auto rb : Ref RelBatch Dependencies} -> Core ()
runRelBatchFixpoint = do
  batch <- get RelBatch
  let Just ((key, work), rest) = SortedMap.pop batch.pending | Nothing => pure ()
  put RelBatch ({ pending := rest } batch)
  ignore $ scanEntry key work (fromMaybe NatSet.empty (lookup (snd key) (!(family (fst key))).relevant))
  runRelBatchFixpoint

settle : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
         {auto rb : Ref RelBatch Dependencies} -> Core a -> Core a
settle query = do
  result <- query
  let Just _ = SortedMap.pop (!(get RelBatch)).pending | Nothing => pure result
  runRelBatchFixpoint >> settle query

relevantFor declared fullN [] = do
  fam <- family fullN
  case (if declared then fam.declaredNoHo else fam.relevantNoHo) of
    Just cached => pure cached
    Nothing => do
      rb <- newRef RelBatch ({ declared := declared } freshBatch)
      res <- settle (family fullN >>= \f => discoverRelPos (Right (declared, True)) fullN f [])
      note fullN (if declared then { declaredNoHo := Just res } else { relevantNoHo := Just res })
      pure res
relevantFor declared fullN instArgs = do
  rb <- newRef RelBatch ({ declared := declared } freshBatch)
  settle (family fullN >>= \fam => discoverRelPos (Right (declared, True)) fullN fam instArgs)

public export
relevantParamPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   Name -> List (Nat, ClosedTerm) -> Core NatSet
relevantParamPos = relevantFor False

||| Scope-preserving evidence carried from a `Passage` call into transport
||| invariance and unchanged-slot checks.
public export
data TransportEvidence : Type where
  NoEvidence   : TransportEvidence
  CommonPred   : ClosedTerm -> TransportEvidence
  PassageTerms : {0 bs, vs : Scope} -> Term bs -> Term bs -> Term vs -> Term vs -> TransportEvidence

openPredAt : {auto c : Ref Ctxt Defs} -> Name -> {x : Name} -> Term [x] -> Core (Term [x])
openPredAt target body0 =
  let norm = normaliseIn (PVar EmptyFC top Explicit (Erased EmptyFC Placeholder) :: Env.empty) body0
  in case getFn body0 of
    Ref _ (TyCon _) h => do
      fh <- toFullNames h
      if fh == target then toFullNames body0 else norm
    _ => norm

predBody : {auto c : Ref Ctxt Defs} -> Name -> ClosedTerm -> Core (x : Name ** Term [x])
predBody target (Bind _ x (Lam {}) sc) = (\body => (x ** body)) <$> openPredAt target sc
predBody target pred =
  let x = MN (known Kx) 0
      eta : Term [x]
      eta = App EmptyFC (weaken pred) (Local EmptyFC Nothing 0 First)
  in (\body => (x ** body)) <$> openPredAt target eta

termsAgreeForTransport : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                         {auto rb : Ref RelBatch Dependencies} -> {0 ws : Scope} ->
                         List (Nat, ClosedTerm) -> Term ws -> Term ws -> Core Bool
termsAgreeForTransport hb a b =
  if sameIndex Transporting a b then pure True
  else case (getFnArgs a, getFnArgs b) of
    ((Ref _ (TyCon _) na, as), (Ref _ (TyCon _) nb, bs)) => do
      fa <- toFullNames na
      fb <- toFullNames nb
      True <- pure (fa == fb && length as == length bs) | False => pure False
      Just full <- transportFamily fa (length as) | Nothing => pure False
      heads <- collectHeads 0 as bs
      fam <- family full
      stored <- discoverRelPos (Left False) full fam heads
      observed <- discoverRelPos (Left True) full fam heads
      checkSlots 0 stored observed as bs
    _ => pure False
  where
    collectHeads : Nat -> List (Term ws) -> List (Term ws) -> Core (List (Nat, ClosedTerm))
    collectHeads _ [] _ = pure []
    collectHeads _ _ [] = pure []
    collectHeads i (x :: xs) (y :: ys) = do
      rest <- collectHeads (S i) xs ys
      if sameIndex Transporting x y
        then case transportHead hb x of
          Just hd => (\fh => (i, fh) :: rest) <$> toFullNames hd
          Nothing => pure rest
        else pure rest

    checkSlots : Nat -> NatSet -> NatSet -> List (Term ws) -> List (Term ws) -> Core Bool
    checkSlots _ _ _ [] [] = pure True
    checkSlots i stored observed (x :: xs) (y :: ys) = do
      ok <- if sameIndex Transporting x y then pure True
              else if NatSet.elem i observed then pure False
              else if NatSet.elem i stored then termsAgreeForTransport hb x y
              else pure True
      if ok then checkSlots (S i) stored observed xs ys else pure False
    checkSlots _ _ _ _ _ = pure False

export
analyzeTransport : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   (checkInv : Bool) -> TransportEvidence -> ClosedTerm -> ClosedTerm ->
                   Core (Bool, NatSet)
analyzeTransport checkInv ev src dst = do
  let (Ref _ (TyCon _) n, xs) = getFnArgs src | _ => pure (False, NatSet.empty)
  let (Ref _ (TyCon _) m, ys) = getFnArgs dst | _ => pure (False, NatSet.empty)
  let ar = length xs
  fn <- toFullNames n
  fm <- toFullNames m
  True <- pure (fn == fm && ar == length ys) | False => pure (False, NatSet.empty)
  let base = sameSlots 0 xs ys NatSet.empty
  case ev of
    NoEvidence =>
      if checkInv
        then (\ok => (ok, base)) <$> (newRef RelBatch freshBatch >>= \rb => settle (termsAgreeForTransport [] src dst))
        else pure (False, base)
    CommonPred pred => do
      (_ ** body) <- predBody fn pred
      samePred <- case getFnArgs body of
        (Ref _ (TyCon _) h, args) => do
          fh <- toFullNames h
          pure (toMaybe (fh == fn && length args == ar) args)
        _ => pure Nothing
      let unchanged = maybe base (\args => NatSet.union base (constPredSlots 0 args NatSet.empty)) samePred
      if not checkInv then pure (False, unchanged) else do
        rb <- newRef RelBatch freshBatch
        inv <- case samePred of
          Just _ => do
            False <- settle (carries False [] 0 body) | True => settle (termsAgreeForTransport [] src dst)
            pure True
          Nothing => settle (termsAgreeForTransport [] src dst)
        pure (inv, unchanged)
    PassageTerms srcPat dstPat from to => do
      unchanged <- (\p1, p2 => NatSet.union base (NatSet.union p1 p2))
                     <$> pairSlots fn ar srcPat dstPat <*> pairSlots fn ar from to
      if not checkInv then pure (False, unchanged) else do
        rb <- newRef RelBatch freshBatch
        False <- settle (termsAgreeForTransport [] srcPat dstPat) | True => pure (True, unchanged)
        False <- settle (termsAgreeForTransport [] from to) | True => pure (True, unchanged)
        inv <- settle (termsAgreeForTransport [] src dst)
        pure (inv, unchanged)
  where
    sameSlots : {0 ws : Scope} -> Nat -> List (Term ws) -> List (Term ws) -> NatSet -> NatSet
    sameSlots i (x :: restX) (y :: restY) acc =
      sameSlots (S i) restX restY (if sameIndex Transporting x y then NatSet.insert i acc else acc)
    sameSlots _ _ _ acc = acc

    constPredSlots : {0 ws : Scope} -> Nat -> List (Term ws) -> NatSet -> NatSet
    constPredSlots i (arg :: rest) acc =
      constPredSlots (S i) rest (if NatSet.elem 0 (freeIndicesSet 0 arg) then acc else NatSet.insert i acc)
    constPredSlots _ [] acc = acc

    pairSlots : {0 ws : Scope} -> Name -> Nat -> Term ws -> Term ws -> Core NatSet
    pairSlots target ar a b = case (getFnArgs a, getFnArgs b) of
      ((Ref _ (TyCon _) na, as), (Ref _ (TyCon _) nb, bs)) => do
        fa <- toFullNames na
        fb <- toFullNames nb
        pure (if fa == target && fb == target && length as == ar && length bs == ar
                then sameSlots 0 as bs NatSet.empty
                else NatSet.empty)
      _ => pure NatSet.empty

public export
isRelevantInType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                   Nat -> Term vars -> Core Bool
isRelevantInType idx tm =
  if not (NatSet.elem idx (freeIndicesSet 0 tm)) then pure False else do
    rb <- newRef RelBatch freshBatch
    settle (isRelevantInTypeWith FinSpine [] [] idx tm)

public export
fnRelevantParamPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                     Name -> Core (Maybe (Nat, NatSet))
fnRelevantParamPos fullN = cachedNameMap (.fnRelParamMap) (\f, s => { fnRelParamMap $= f } s) fullN $ do
  Just gd <- indexDefinition fullN | Nothing => pure Nothing
  PMDef _ pmArgs body <- pure gd.definition | _ => pure Nothing
  if not !(returnsType gd.type) || isNil pmArgs then pure Nothing else do
    rb <- newRef RelBatch freshBatch
    relPos <- settle $ walkTree body (\leaf, tree => scanFnTreeRel [fullN] True (length pmArgs) leaf 0 tree NatSet.empty)
    pure (Just (length pmArgs, relPos))

-- How each argument of a function's own type reaches its callee.
argSlots : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Name -> Core (List ArgSlot)
argSlots fn = cachedNameMap (.argSlotMap) (\f, s => { argSlotMap $= f } s) fn $
  maybe (pure []) (walk . (.type)) !(lookupCtxtExact fn (!(get Ctxt)).gamma)
  where
    walk : ClosedTerm -> Core (List ArgSlot)
    walk (Bind fc _ (Pi _ rig _ _) sc) = do
      slot <- if not (isErased rig) then pure Runs else (\rel => if rel then InType else Omitted) <$> isRelevantInType 0 sc
      (slot ::) <$> walk (subst (Erased fc Placeholder) sc)
    walk _ = pure []

mutual
  -- Whether lowering this term lays out a type that depends on variable `i`.
  readsType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Nat -> Term vars -> Core Bool
  readsType i tm = if not (NatSet.elem i (freeIndicesSet 0 tm)) then pure False else readsTypeGo i tm

  readsTypeGo : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Nat -> Term vars -> Core Bool
  readsTypeGo i tm = case tm of
    Bind _ _ (Pi {}) _ => pure False
    Bind _ _ b sc => if isErased (multiplicity b) then readsTypeGo (S i) sc else
      anyM id [isRelevantInType i (binderType b), maybe (pure False) (readsTypeGo i) (letValue b), readsTypeGo (S i) sc]
    TDelay _ _ ty a => anyM id [isRelevantInType i ty, readsTypeGo i a]
    TForce _ _ a => readsTypeGo i a
    As _ _ _ a => readsTypeGo i a
    App {} => case getFnArgs tm of
      (Ref _ (TyCon _) _, _) => isRelevantInType i tm
      (Ref _ _ fn, args) => do
        name <- toFullNames fn
        arguments name 0 !(argSlots name) args
      (h, args) => anyM (readsTypeGo i) (h :: args)
    _ => pure False
    where
      letValue : Binder (Term vars) -> Maybe (Term vars)
      letValue (Let _ _ val _)  = Just val
      letValue (PLet _ _ val _) = Just val
      letValue _                = Nothing

      arguments : Name -> Nat -> List ArgSlot -> List (Term vars) -> Core Bool
      arguments _ _ _ [] = pure False
      arguments _ _ [] rest = anyM (readsTypeGo i) rest
      arguments name j (slot :: ss) (a :: as) = do
        used <- case slot of
          Runs => readsTypeGo i a
          InType => isRelevantInType i a
          Omitted => if !(isRelevantInType i a) then readsInBody name j else pure False
        if used then pure True else arguments name (S j) ss as

  -- An argument met again while its own answer is sought adds no reader.
  readsInBody : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> Name -> Nat -> Core Bool
  readsInBody fn j = do
    Nothing <- pure (lookup (fn, j) (!(get LSt)).bodyReadMap) | Just known => pure known
    update LSt { bodyReadMap $= insert (fn, j) False }
    Just (PMDef _ ps body) <- lookupDefExact fn (!(get Ctxt)).gamma | _ => pure False
    if j >= length ps then pure False else walkTree body (\leaf, tree => inTree leaf 0 tree)
    where
      inTree : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> Nat -> CaseTree' t vs -> Core Bool
      inTree leaf d (STerm _ rhs)     = leafTerm leaf rhs >>= readsType (d + j)
      inTree leaf d (Case _ _ _ alts) = anyM (\alt => withAltTree d alt (\d', sc => inTree leaf d' sc)) alts
      inTree _ _ _                    = pure False

||| Does lowering the body of `fn` depend on the argument with `left` from it
||| to the last, a type its own signature does not mention? A search that finds
||| no reader settles every argument it passed through.
export
bodyReads : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} -> GlobalDef -> (left : Nat) -> Core Bool
bodyReads gd left = do
  let PMDef _ ps _ = gd.definition | _ => pure False
      at = (gd.fullname, minus (length ps) left)
  before <- (.bodyReadMap) <$> get LSt
  found <- uncurry readsInBody at
  when found $ update LSt { bodyReadMap := insert at True before }
  pure found

settleExistential : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                    (unsure : Bool) -> Name -> List ClosedTerm -> Core (Maybe Bool)
settleExistential unsure fullN args = do
  rb <- newRef RelBatch freshBatch
  settle $ do
    ev <- newRef ExVisited (MkWalk unsure False empty)
    found <- maybe (pure False) (runStep NameMap.empty) !(fieldStep (foldl (App EmptyFC) (Ref EmptyFC (TyCon (length args)) fullN) args))
    pure (toMaybe (found || not (!(get ExVisited)).grew) found)

mutual
  ||| True when `fullN args` has an inhabited constructor that carries an erased
  ||| existential binder relevant in a stored runtime field (directly or transitively).
  ||| Such types cannot have a single monomorphic runtime layout and are specialized statically.
  ||| `Nothing` when the type grew without end and only an unknown argument could show one.
  public export
  hasExistentialField : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
                        Name -> List ClosedTerm -> Core (Maybe Bool)
  hasExistentialField fullN args = do
    fam <- family fullN
    let Nothing = fam.kind | Just _ => pure (Just False)
    Just def <- lookupCtxtExact fullN (!(get Ctxt)).gamma | Nothing => pure (Just False)
    -- Asked once for a family, of unknown arguments: its answer holds for any but
    -- a field that is an argument.
    own <- noted fam.mayHide (\b => { mayHide := Just b }) fullN $
             (/= Just False) <$> settleExistential True fullN (replicate (length args) unknown)
    mayArg <- if own || isNil args then pure own else do
      plain <- noted (!(family fullN)).plainPrefix (\k => { plainPrefix := Just k }) fullN (plainParamsCount 0 def.type)
      if length args <= plain then pure False else givesType def.type args
    let True = mayArg | False => pure (Just False)
    normArgs <- traverse normaliseHead args
    let key = map termKey normArgs
    let Nothing = lookup key (!(family fullN)).hides | Just answer => pure answer
    res <- settleExistential False fullN normArgs
    note fullN { hides $= insert key res }
    pure res
    where
      plainParamsCount : Nat -> ClosedTerm -> Core Nat
      plainParamsCount k ty = case !(normaliseHead ty) of
        Bind _ _ (Pi _ _ _ dom) sc => case getFn !(normaliseHead dom) of
          Ref _ (TyCon _) _ => if NatSet.elem 0 (freeIndicesSet 0 sc) then pure (S k)
                               else plainParamsCount (S k) (subst (Erased EmptyFC Placeholder) sc)
          PrimVal _ _ => if NatSet.elem 0 (freeIndicesSet 0 sc) then pure (S k)
                         else plainParamsCount (S k) (subst (Erased EmptyFC Placeholder) sc)
          _ => pure k
        _ => pure k

  -- Whether an argument may be a type that hides one, read off the arguments
  -- as they stand: a value of a data type is none, however large.
  givesType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt (LowerState world)} ->
              ClosedTerm -> List ClosedTerm -> Core Bool
  givesType _ [] = pure False
  givesType ty (arg :: args) = do
    Bind _ _ (Pi _ _ _ dom) sc <- normaliseHead ty | _ => pure True
    may <- case getFn !(normaliseHead dom) of
      Ref _ (TyCon _) _ => pure False
      PrimVal _ _ => pure False
      TType {} => case getFnArgs arg of
        (Ref _ (TyCon _) n, xs) => (/= Just False) <$> hasExistentialField !(toFullNames n) xs
        (PrimVal _ _, _) => pure False
        _ => pure True
      _ => pure True
    if may then pure True else givesType (subst arg sc) args
