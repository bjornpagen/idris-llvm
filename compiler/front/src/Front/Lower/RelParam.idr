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
import Core.TT
import Core.TT.Binder
import Core.TT.Subst
import Core.TT.Term
import Core.TT.Term.Subst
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
returnsType (TType _ _)                = pure True
returnsType (Bind _ _ (Pi {}) sc)      = returnsType (subst (Erased EmptyFC Placeholder) sc)
returnsType rawTm = case fst (unwindApp rawTm) of
  Ref _ Func _ => case !(normaliseTypeTerm rawTm) of
    TType _ _ => pure True; Bind _ _ (Pi {}) sc => returnsType (subst (Erased EmptyFC Placeholder) sc); _ => pure False
  _ => pure False

-- A call of such a function is a value, so never a type, even stuck.
givesData : Term vs -> Bool
givesData (Bind _ _ (Pi {}) sc) = givesData sc
givesData ty = case fst (unwindApp ty) of Ref _ (TyCon _) _ => True; PrimVal _ (PrT _) => True; _ => False

-- Keep the pending erasures at the scope in which we found each Pi.
-- Substitution cannot change a Pi, a universe or a type constructor at the
-- head. A reducible head still sees exactly the values of the binders before.
public export
data PiHead : Type where
  NonPi : PiHead
  Arrow : {0 vs : Scope} -> {x : Name} ->
          SizeOf vs -> SubstEnv vs [] -> RigCount -> Term vs -> Term (x :: vs) -> PiHead

opened : {auto c : Ref Ctxt Defs} -> SizeOf vs -> SubstEnv vs [] -> Term vs -> Core PiHead
opened sz env t = (\case Bind _ _ (Pi _ rig _ dom) sc => Arrow zero [] rig dom sc; _ => NonPi) <$> normaliseHead (substs sz env (Core.Name.Scoped.embed t))

export
piHead : {auto c : Ref Ctxt Defs} -> SizeOf vs -> SubstEnv vs [] -> Term vs -> Core PiHead
piHead sz env (Bind _ _ (Pi _ rig _ dom) sc) = pure (Arrow sz env rig dom sc)
piHead _ _ (TType {}) = pure NonPi
piHead sz env t = case getFn t of Ref _ (TyCon _) _ => pure NonPi; _ => opened sz env t

-- What a type mentions, and what it does past each of its binders.
usesOf : Term vs -> Maybe (NatSet, List NatSet)
usesOf ty = toMaybe (not (computes ty)) (go ty)
  where
    go : {0 ws : Scope} -> Term ws -> (NatSet, List NatSet)
    go (Bind _ _ (Pi _ _ _ dom) sc) = let (next, later) = go sc in (NatSet.union (freeIndicesSet 0 dom) (NatSet.popZ next), next :: later)
    go rest = (freeIndicesSet 0 rest, [])

export
begin : ClosedTerm -> Past
begin ty = MkPast zero [] ty (maybe [] snd (usesOf ty))

export
restOf : Past -> ClosedTerm
restOf (MkPast sz env rest _) = substs sz env (Core.Name.Scoped.embed rest)

||| Whether the type after the next binder mentions it, or may.
export
needsNext : Past -> Bool
needsNext (MkPast _ _ _ (used :: _)) = NatSet.elem 0 used
needsNext _ = True

letGo : Nat -> NatSet -> SubstEnv vs [] -> SubstEnv vs []
letGo _ _ [] = []
letGo i used (v :: env) = (if NatSet.elem i used then v else Erased EmptyFC Placeholder) :: letGo (S i) used env

advance : {auto c : Ref Ctxt Defs} -> (uses : List NatSet) -> SizeOf vs -> SubstEnv vs [] -> Term (x :: vs) -> ClosedTerm -> Core Past
advance uses sz env sc v = do
  let Just (used, later) = case uses of next :: later => Just (next, later); [] => usesOf sc
    | Nothing => pure (MkPast (suc sz) (v :: env) sc [])
  v <- if NatSet.elem 0 used then readTypeBy clearDefs v else pure (Erased EmptyFC Placeholder)
  pure (MkPast (suc sz) (v :: letGo 1 used env) sc later)

||| The next binder, with its domain and codomain closed, and the way past it.
export
openPi : {auto c : Ref Ctxt Defs} -> Past -> Core (Maybe NextPi)
openPi (MkPast sz env ty uses) = do
  Arrow {x} sz env rig dom sc <- (if isNil uses then opened sz env ty else piHead sz env ty) | NonPi => pure Nothing
  pure (Just (x ** (rig, Delay (substs sz env (Core.Name.Scoped.embed dom)), Delay (substTerm (the (SizeOf [x]) (suc zero)) sz env (Core.Name.Scoped.embed sc)), advance uses sz env sc)))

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
cachedNameMap : {auto ls : Ref LSt LowerState} ->
                (LowerState -> NameMap a) -> ((NameMap a -> NameMap a) -> LowerState -> LowerState) ->
                Name -> Core a -> Core a
cachedNameMap getM updM key compute = case NameMap.lookup key (getM !(get LSt)) of
  Just cached => pure cached
  Nothing => do res <- compute; update LSt (updM (NameMap.insert key res)); pure res

||| Positions in a TyCon's Pi telescope whose domain is itself a function.
hoParamPositions : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> Name -> Family -> Core NatSet
hoParamPositions fullN fam = noted fam.functions (\ps => { functions := Just ps }) fullN $ do
  Just tdef <- lookupCtxtExact fullN (!(get Ctxt)).gamma | Nothing => pure NatSet.empty
  scan 0 zero [] tdef.type
  where
    scan : Nat -> SizeOf vs -> SubstEnv vs [] -> Term vs -> Core NatSet
    scan i sz env rawTy = do
      Arrow n sub _ dom sc <- piHead sz env rawTy | NonPi => pure NatSet.empty
      domain <- piHead n sub dom
      rest <- scan (S i) (suc n) (Erased EmptyFC Placeholder :: sub) sc
      pure $ case domain of
        Arrow {} => NatSet.insert i rest
        NonPi => rest

extractAt : {auto c : Ref Ctxt Defs} -> NatSet -> List (Nat, ClosedTerm) -> List (Term vars) ->
            Core (List (Nat, ClosedTerm))
extractAt positions hoBinds args =
  if NatSet.isEmpty positions then pure [] else go 0 positions args
  where
    normRef : FC -> NameType -> Name -> Core ClosedTerm
    normRef fc nt n = toFullNames n >>= normaliseHead . Ref fc nt

    closeLamBody : {0 lx : Name} -> {0 vs : Scope} -> Term (lx :: vs) -> Maybe (Term [lx])
    closeLamBody (Local lfc nt Z _)       = Just (Local lfc nt 0 First)
    closeLamBody (Ref rfc nt n)           = Just (Ref rfc nt n)
    closeLamBody (App afc f x)            = [| App (pure afc) (closeLamBody f) (closeLamBody x) |]
    closeLamBody (TDelayed dfc r t)       = TDelayed dfc r <$> closeLamBody t
    closeLamBody (PrimVal pfc c)          = Just (PrimVal pfc c); closeLamBody (TType tfc u) = Just (TType tfc u)
    closeLamBody (As _ _ _ p)             = closeLamBody p;       closeLamBody (Erased _ (Dotted t)) = closeLamBody t
    closeLamBody (Erased efc Placeholder) = Just (Erased efc Placeholder); closeLamBody (Erased efc Impossible) = Just (Erased efc Impossible)
    closeLamBody _                        = Nothing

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
                   _ => pure (maybe rest (\cBody => (i, mkLam cBody) :: rest) (closeLamBody body))
        _ => pure rest

public export
extractHoInst : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                Name -> List (Nat, ClosedTerm) -> List (Term vars) -> Core (List (Nat, ClosedTerm))
extractHoInst fullN hoBinds args = extractAt !(hoParamPositions fullN !(family fullN)) hoBinds args

public export
extractHoInstClosed : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      Name -> List ClosedTerm -> Core (List (Nat, ClosedTerm))
extractHoInstClosed fullN args = do
  hoPos <- hoParamPositions fullN !(family fullN)
  if NatSet.isEmpty hoPos then pure [] else go 0 hoPos args
  where
    normHo : ClosedTerm -> Core ClosedTerm
    normHo a = do
      v <- normaliseHead a
      case unwindApp v of
        (Ref _ Func fn, [_, _, _, f, g]) => do
          fnFull <- toFullNames fn
          if isBasicsCompose fnFull
            then pure (Bind EmptyFC (MN (known Kx) 0) (Lam EmptyFC top Explicit (Erased EmptyFC Placeholder))
                         (App EmptyFC (weaken f) (App EmptyFC (weaken g) (Local EmptyFC Nothing 0 First))))
            else pure v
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
relevantFor : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
              Bool -> Name -> List (Nat, ClosedTerm) -> Core NatSet

-- `==` ignores the tag `bindersAt` reads. Other forms never agree.
export
same : Term vs -> Term ws -> Bool
same (Ref _ s x) (Ref _ t y) = x == y && case (s, t) of (DataCon i a, DataCon j b) => i == j && a == b; (TyCon a, TyCon b) => a == b; (Func, Func) => True; (Bound, Bound) => True; _ => False
same (Local _ _ i _) (Local _ _ j _) = i == j
same (TType {}) (TType {}) = True
same (Bind _ _ (Pi _ c Explicit s) t) (Bind _ _ (Pi _ d Explicit u) v) = c == d && same s u && same t v
same (Bind _ _ (Lam _ c Explicit s) t) (Bind _ _ (Lam _ d Explicit u) v) = c == d && same s u && same t v
same (App _ f x) (App _ g y) = same f g && same x y
same (PrimVal _ c) (PrimVal _ d) = c == d
same (Erased _ Placeholder) (Erased _ Placeholder) = True
same _ _ = False

-- The declaration is closed and fixed throughout lowering. Relevance
-- depends on the current arguments and fixed point, so only share the type.
export
constructorType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                  Name -> Core (Maybe ClosedTerm)
constructorType cn = do
  name <- toFullNames cn
  cachedNameMap (.constructorTypes) (\f, s => { constructorTypes $= f } s) name $ do
    Just def <- lookupCtxtExact name (!(get Ctxt)).gamma | Nothing => pure Nothing
    Just <$> (unfoldPiSpine Env.empty def.type >>= toFullNames)

||| What the binders of a constructor stand for in a value at these arguments of its
||| family, or Nothing where it builds none. An index that is open or stuck excludes nothing.
export
bindersAt : {auto c : Ref Ctxt Defs} -> ClosedTerm -> List ClosedTerm -> Core (Maybe (IntMap ClosedTerm))
bindersAt ctorTy tyArgs = peel 0 ctorTy
  where
    Found : Type
    Found = Maybe (IntMap ClosedTerm)

    unlessConflict : Bool -> IntMap ClosedTerm -> Core Found
    unlessConflict clash acc = pure (if clash then Nothing else Just acc)

    eta : {0 vs : Scope} -> Term vs -> Term vs
    eta tm@(Bind _ _ (Lam {}) (App _ f (Local _ _ 0 _))) =
      if not (elem 0 (freeIndicesTerm 0 f)) then eta (subst (Erased EmptyFC Placeholder) f) else tm
    eta t = t

    run : ClosedTerm -> Core ClosedTerm
    run t = case getFn t of Ref _ Func _ => normaliseFullTerm t; _ => pure t

    -- A function named in an index is compared by its body.
    unfold : {0 vs : Scope} -> Term vs -> Core (Term vs)
    unfold tm@(Ref _ Func fn) = do
      Just gd <- lookupCtxtExact !(toFullNames fn) (!(get Ctxt)).gamma | Nothing => pure tm
      case gd.definition of
        PMDef _ [] body => walkTree body (\leaf, tree => case tree of
          STerm _ rhs => Core.Name.Scoped.embed <$> (leafTerm leaf rhs >>= toFullNames >>= run); _ => pure tm)
        PMDef _ [p0] body => walkTree body (\leaf, tree => case tree of
          STerm _ rhs => Core.Name.Scoped.embed . Bind EmptyFC p0 (Lam EmptyFC top Explicit (Erased EmptyFC Placeholder)) <$> (leafTerm leaf rhs >>= toFullNames)
          _ => pure tm)
        _ => pure tm
    unfold tm = pure tm

    meet : {0 vs : Scope} -> Nat -> Term vs -> ClosedTerm -> IntMap ClosedTerm -> Core Found

    meets : {0 vs : Scope} -> Nat -> List (Term vs) -> List ClosedTerm -> IntMap ClosedTerm -> Core Found
    meets d (p :: ps) (v :: vs) acc = meet d p v acc >>= maybe (pure Nothing) (meets d ps vs)
    meets _ _ _ acc = pure (Just acc)

    numeral : {0 ws : Scope} -> (Term ws -> Integer -> Core Found) -> Name -> List (Term ws) -> Integer -> IntMap ClosedTerm -> Core Found
    numeral step cn args n acc = case natConVsInt !(toFullNames cn) args n of
      Just (Left same)      => unlessConflict (not same) acc
      Just (Right (sub, m)) => step sub m
      Nothing               => pure Nothing

    -- A bare binder takes any index without running it: one with no normal form
    -- names a type all the same.
    meet d pat0 val0 acc = case (stripWrap pat0, stripWrap val0) of
      (_, Erased _ _) => pure (Just acc)
      (Local _ _ i _, val) => pure (Just (maybe acc (\bp => insert (cast bp) val acc) (binderPos d i)))
      (TDelayed _ r a, TDelayed _ s b) => if r == s then meet d a b acc else unlessConflict (not (compatible r s)) acc
      _ => do
        pat <- unfold (eta (stripWrap pat0))
        val <- run (eta (stripWrap val0)) >>= unfold
        let (ph, pArgs) = unwindApp (stripWrap (eta pat))
            (vh, vArgs) = unwindApp (stripWrap (eta val))
            within = \same => if same && length pArgs == length vArgs then meets d pArgs vArgs acc else pure Nothing
        case (ph, vh) of
          (Ref _ (TyCon _) pn, Ref _ (TyCon _) vn) => within (!(toFullNames pn) == !(toFullNames vn))
          (Ref _ (DataCon pt _) pn, Ref _ (DataCon vt _) vn) => within (pt == vt && !(toFullNames pn) == !(toFullNames vn))
          (Ref _ (DataCon _ _) pn, PrimVal _ (BI n)) => numeral (\sub, m => meet d sub (PrimVal EmptyFC (BI m)) acc) pn pArgs n acc
          (PrimVal _ (BI n), Ref _ (DataCon _ _) vn) => numeral (\sub, m => meet {vs = []} d (PrimVal EmptyFC (BI m)) sub acc) vn vArgs n acc
          (Bind _ _ (Lam {}) pSc, Bind _ _ (Lam {}) vSc) => meet (S d) pSc (subst (Erased EmptyFC Placeholder) vSc) acc
          (Ref _ (TyCon _) _, Bind _ _ (Lam {}) _) => pure Nothing
          (Bind _ _ (Lam {}) _, Ref _ (TyCon _) _) => pure Nothing
          (PrimVal _ x, PrimVal _ y) => unlessConflict (x /= y) acc
          _ => unlessConflict (headConflict ph vh) acc

    peel : {0 vs : Scope} -> Nat -> Term vs -> Core Found
    peel d (Bind _ _ (Pi {}) sc) = peel (S d) sc
    peel d tm = meets d (snd (unwindApp (stripWrap tm))) tyArgs empty

-- The first visit follows source order and publishes an empty lower
-- bound before descending. Only a reader of an improved bound needs to
-- scan again. A pending key denotes one scan regardless of fan-in.
RelWork : Type
RelWork = (List (Nat, ClosedTerm), List Name)

record Dependencies where
  constructor Watching
  declared : Bool
  reader : Maybe (RelevanceKey, RelWork)
  readers : NameMap (SortedMap ((Bool, Bool), List (Nat, List KeyNode)) (SortedMap RelevanceKey RelWork))
  pending : SortedMap RelevanceKey RelWork

freshBatch : Dependencies
freshBatch = Watching False Nothing NameMap.empty empty

observe : {auto rb : Ref RelBatch Dependencies} -> RelevanceKey -> Core ()
observe key = do
  batch <- get RelBatch
  let Just (caller, work) = batch.reader | Nothing => pure ()
  put RelBatch ({ readers $= putSpec key (insert caller work (fromMaybe empty (lookupSpec key batch.readers))) } batch)

-- Branch agreement signature for type-level case trees: two branches return an
-- equivalent representation only when their `TyCon` head, arity, and every
-- relevant/higher-order argument match identically.
record LeafSig where
  constructor MkLeafSig
  leafTyCon  : Name
  leafArity  : Nat
  leafRelKey : List (Nat, List KeyNode)

Eq LeafSig where
  a == b = a.leafTyCon == b.leafTyCon && a.leafArity == b.leafArity && a.leafRelKey == b.leafRelKey

-- Controls when `Data.Fin.Fin`'s bound parameter is treated as layout-relevant.
-- Bare `Fin n` arguments/results can be widened or narrowed at call boundaries,
-- whereas `Fin n` nested inside a container (`Maybe`, `Either`, `Pair`, `List`,
-- `IO`), `Lazy`, or closure type fixes the enclosing aggregate/ABI layout.
data FinMode = FinNever | FinSpine | FinField | FinAlways

-- A binder buried in a result index can change on each recursive step.
-- Its Fin bound must stay open through nested records. Cache this query
-- separately from the ordinary field layout at a fixed parameter.
relCacheKey : Bool -> FinMode -> Name -> List (Nat, ClosedTerm) -> RelevanceKey
relCacheKey declared mode n args = (n, (declared, case mode of FinNever => False; _ => True), map (\(i, t) => (i, termKey t)) args)

upgradeForTyCon : FinMode -> FinMode
upgradeForTyCon FinNever = FinNever
upgradeForTyCon _        = FinAlways

relPosForSpecial : FinMode -> SpecialTyCon -> NatSet
relPosForSpecial FinAlways STFin = NatSet.insert 0 NatSet.empty
relPosForSpecial _         stc   = specialTyConRelPos stc

mutual
  discoverRelPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   {auto rb : Ref RelBatch Dependencies} ->
                   FinMode -> Name -> Family -> List (Nat, ClosedTerm) -> Core NatSet
  discoverRelPos mode fullN fam instArgs = do
    let key = relCacheKey (!(get RelBatch)).declared mode fullN instArgs
    value <- maybe (startRelPos key fullN instArgs) pure (lookup (snd key) fam.relevant)
    observe key
    pure value

  -- Both an initial miss and a recursive discovery have already computed
  -- the specialization key. Publish the lower bound before visiting a cycle.
  startRelPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                {auto rb : Ref RelBatch Dependencies} ->
                RelevanceKey -> Name -> List (Nat, ClosedTerm) -> Core NatSet
  startRelPos key fullN instArgs = do
    Just (TCon _ paramPos _ fl _ mCons _) <- lookupDefExact fullN (!(get Ctxt)).gamma | _ => pure NatSet.empty
    note fullN { relevant $= insert (snd key) (if fl.external then paramPos else NatSet.empty) }
    if fl.external then pure paramPos else scanEntry key (instArgs, fromMaybe [] mCons) NatSet.empty

  scanEntry : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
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

  retBoundPositions : {0 vs : Scope} -> Nat -> Term vs -> NatSet
  retBoundPositions d (Bind _ _ (Pi {}) sc) = retBoundPositions (S d) sc
  retBoundPositions d ret = addFreeBinders d ret NatSet.empty

  tyFnBoundPositions : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} -> Nat -> Term vs -> Core NatSet
  tyFnBoundPositions d (Bind _ _ (Pi {}) sc) = tyFnBoundPositions (S d) sc
  tyFnBoundPositions d ret = collect d ret NatSet.empty
    where
      collect : {0 ws : Scope} -> Nat -> Term ws -> NatSet -> Core NatSet
      collectAll : {0 ws : Scope} -> Nat -> List (Term ws) -> NatSet -> Core NatSet

      collectAll _ [] acc = pure acc
      collectAll k (a :: as) acc = collect k a acc >>= collectAll k as

      collect k raw acc = case stripWrap raw of
        tm@(App {}) => case unwindApp tm of
          (Ref _ Func fn, args) => do
            fullN <- toFullNames fn
            defs <- get Ctxt
            isTyFn <- maybe (pure False) (returnsType . (.type)) !(lookupCtxtExact fullN defs.gamma)
            if isTyFn then pure (foldl (\s, a => addFreeBinders k a s) acc args) else collectAll k args acc
          (_, args) => collectAll k args acc
        _ => pure acc

  treeKeys : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> CaseTree' t vs -> Core (List KeyNode)
  treeKeys leaf (STerm _ rhs) = termKey <$> leafTerm leaf rhs
  treeKeys leaf (Case _ _ _ alts) = concat <$> traverse (\alt => ((case alt of ConstCase c _ => [Literal c]; _ => []) ++) <$>
                                                               withAltTree 0 alt (\_, sc => treeKeys leaf sc)) alts
  treeKeys _ _ = pure []

  -- The largest literal in all constructors and functions that a name reaches.
  writtenIn : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> Nat -> List Name -> NameMap () -> Core Nat
  writtenIn most [] _ = pure most
  writtenIn most (n :: ns) done = if isJust (NameMap.lookup n done) then writtenIn most ns done else do
    keys <- lookupDefExact n (!(get Ctxt)).gamma >>= \case
      Just (TCon _ _ _ _ _ (Just dcons) _) => concatMap (maybe [] termKey) <$> traverse constructorType dcons
      Just (PMDef _ _ body) => walkTree body (\leaf, tree => treeKeys leaf tree)
      _ => pure []
    writtenIn (largest most keys) (mapMaybe (\case GlobalRef g => Just g; _ => Nothing) keys ++ ns) (NameMap.insert n () done)

  -- Fewer literals grow as `written` rises, so where both ends show the same verdict every bound
  -- gives it. Only elsewhere is the program read for the literals that it could still match.
  export
  pastWritten : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> Eq v => (Either e a -> v) -> Name -> (Maybe Nat -> Either e a) -> Core (Either e a)
  pastWritten shown fullN step = let done = step Nothing in if shown done == shown (step (Just 0)) then pure done else
    step . Just <$> noted (!(family fullN)).written (\most => { written := Just most }) fullN (writtenIn 0 [fullN] NameMap.empty)

  -- Adds the steps of one constructor, latest first. Nothing: one of them found a witness.
  walkExistential : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                    {auto rb : Ref RelBatch Dependencies} -> {auto ev : Ref ExVisited Walk} ->
                    NameMap (List LayoutVisit) -> IntMap ClosedTerm -> ClosedTerm -> List ScanStep -> Core (Maybe (List ScanStep))
  walkExistential seen bMap cTy steps = do
    tyFnBound <- tyFnBoundPositions 0 cTy
    walk (retBoundPositions 0 cTy) tyFnBound zero [] 0 cTy steps
    where
      -- Keep the original telescope. Only a free erased binder asks about
      -- its entire scope. A stored field asks about its own domain.
      walk : NatSet -> NatSet -> SizeOf vs -> SubstEnv vs [] -> Nat -> Term vs -> List ScanStep -> Core (Maybe (List ScanStep))
      walk retBound tyFnBound sz env pos raw acc = do
        Arrow n sub rig dom sc <- piHead sz env raw | NonPi => pure (Just acc)
        let False = not (isErased rig) && NatSet.elem pos tyFnBound | True => pure Nothing
        step <- if isErased rig then
                  if NatSet.elem pos retBound then pure Nothing else do
                    Bind _ _ (Pi {}) body <- normaliseTypeTerm (substs sz env (Core.Name.Scoped.embed raw))
                      | _ => throw (InternalError "lost constructor binder during relevance analysis")
                    pure (Just (Asks body))
                else fieldStep (substs n sub (Core.Name.Scoped.embed dom))
        False <- maybe (pure False) (runStep seen) step | True => pure Nothing
        walk retBound tyFnBound (suc n) (fromMaybe (Erased EmptyFC Placeholder) (IntMap.lookup (cast pos) bMap) :: sub) (S pos) sc (maybe acc (:: acc) step)

  scanType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
             {auto rb : Ref RelBatch Dependencies} -> {auto ev : Ref ExVisited Walk} ->
             NameMap (List LayoutVisit) -> List ClosedTerm -> List Name -> List ScanStep -> Core (Maybe (List ScanStep))
  scanType _ _ [] steps = pure (Just steps)
  scanType seen args (cn :: cns) steps = do
    Just cTy <- constructorType cn | Nothing => scanType seen args cns steps
    Just bMap <- bindersAt cTy args | Nothing => scanType seen args cns steps
    Just steps' <- walkExistential seen bMap cTy steps | Nothing => pure Nothing
    scanType seen args cns steps'

  -- The key leaves out what cannot change the layout, so an index that only counts is one type.
  fieldStep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> ClosedTerm -> Core (Maybe ScanStep)
  fieldStep rawTy = case !(normaliseHead rawTy) of
    TDelayed _ _ inner => fieldStep inner
    Erased _ (Dotted inner) => fieldStep inner
    ty => do
      let (Ref _ (TyCon _) tn, args) = unwindApp ty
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
  runStep : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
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
    let Nothing = lookup full (!(family fullN)).scans >>= \(old, steps) => toMaybe (all id (zipWith same old args)) steps
      | Just steps => anyM (runStep path) steps
    Just steps <- scanType path args dcons [] | Nothing => pure True
    note fullN { scans $= insert full (args, reverse steps) }
    pure False

  scanCtorsRel : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 {auto rb : Ref RelBatch Dependencies} ->
                 (Name, Bool, Bool) -> List (Nat, ClosedTerm) -> List Name -> NatSet -> Core NatSet
  scanCtorsRel _ _ [] acc = pure acc
  scanCtorsRel query@(tyName, declared, exact) instArgs (cn :: cns) acc = do
    Just cTy <- constructorType cn | Nothing => scanCtorsRel query instArgs cns acc
    let (retArgs, recursive) = peelCtorRet 0 cTy
    let barePairs = mapMaybe (\(i, b, _, _) => map (i,) b) retArgs
    let bound = map snd barePairs
    let allPairs = barePairs ++ concatMap (\(i, _, bs, _) => map (i,) (filter (not . flip elem bound) bs)) retArgs
    let fieldMode = \p => if exact && (elem p barePairs || not (elem p recursive)) then FinField else FinNever
    acc' <- walkCtorBinders barePairs (map (\p => (p, fieldMode p)) allPairs) 0 cTy acc
    let written = mapMaybe (\(i, b, _, dc) => if dc || declared && isNothing b then Just i else Nothing) retArgs
    let withWritten = foldl (flip NatSet.insert) acc' written
    acc'' <- if declared || NatSet.size withWritten == NatSet.size acc' then pure withWritten
               else do
                 let phKeys = replicate (length retArgs) [Form "_"]
                 ev <- newRef ExVisited (MkWalk False True empty)
                 Nothing <- walkExistential (NameMap.insert tyName [Initial phKeys] NameMap.empty) IntMap.empty cTy [] | Just _ => pure acc'
                 pure withWritten
    scanCtorsRel query instArgs cns acc''
    where
      isDataConArg : Term vs -> Bool
      isDataConArg tm = case fst (unwindApp (stripWrap tm)) of Ref _ (DataCon _ _) _ => True; _ => False

      peelCtorRet : {0 vs : Scope} -> Nat -> Term vs -> (List (Nat, Maybe Nat, List Nat, Bool), List (Nat, Nat))
      peelCtorRet d (Bind _ _ (Pi _ rig _ dom) sc) =
        let (args, rec) = peelCtorRet (S d) sc in
        case unwindApp dom of
          (Ref _ (TyCon _) n, xs) =>
            if n == tyName && not (isErased rig)
              then (args, mapMaybe (\(i, x) => case x of Local _ _ k _ => map (i,) (binderPos d k); _ => Nothing)
                                   (zip [0 .. length xs] xs) ++ rec)
              else (args, rec)
          _ => (args, rec)
      peelCtorRet d tm =
        let args = snd (unwindApp tm) in
        (zipWith (\i, a => (i, case a of Local _ _ k _ => binderPos d k; _ => Nothing,
                            mapMaybe (binderPos d) (freeIndicesTerm 0 a), isDataConArg a)) [0 .. length args] args, [])

      checkPairsInDom : Nat -> Term vs -> List (Nat, Nat) -> List ((Nat, Nat), FinMode) -> NatSet -> Core NatSet
      checkPairsInDom pos dom bareP pairs acc = go pairs acc
        where
          hb : List (Nat, ClosedTerm)
          hb = mapMaybe (\(i, b) => if b < pos then map (minus (minus pos 1) b,) (lookup i instArgs)
                                               else Nothing) bareP

          go : List ((Nat, Nat), FinMode) -> NatSet -> Core NatSet
          go [] a = pure a
          go (((argIdx, bPos), mode) :: ps) a =
            if NatSet.elem argIdx a || bPos >= pos
              then go ps a
              else do
                rel <- isRelevantInTypeWith mode [] hb (minus (minus pos 1) bPos) dom
                go ps (if rel then NatSet.insert argIdx a else a)

      walkCtorBinders : List (Nat, Nat) -> List ((Nat, Nat), FinMode) -> Nat -> Term vs -> NatSet -> Core NatSet
      walkCtorBinders bareP allP pos (Bind _ _ (Pi _ rig _ dom) sc) acc =
        if isErased rig then walkCtorBinders bareP allP (S pos) sc acc
        else checkPairsInDom pos dom bareP allP acc >>= walkCtorBinders bareP allP (S pos) sc
      walkCtorBinders _ _ _ _ acc = pure acc

  isRelevantInTypeWith : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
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

  relevantHead : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                 {auto rb : Ref RelBatch Dependencies} ->
                 FinMode -> List Name -> List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool
  relevantHead mode seen hb idx tm =
    let (h, args) = unwindApp tm
        nestedMode = upgradeForTyCon mode
    in case h of
      -- A solved return type can still be quoted as a metavariable under
      -- binders. Its environment precedes the explicit application spine.
      Meta _ _ i env => checkMeta i (env ++ args)
      Ref _ (TyCon _) tn => toFullNames tn >>= \fullN => checkTyConArgs fullN args
      Local _ _ k _ =>
        if k == idx then pure True
        else case lookup k hb of
          Just instTm => case unwindApp instTm of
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
      subArg : {0 vs : Scope} -> List (Term vars) -> Nat -> Term vs -> Maybe (Term vars)
      subArg as sh (Local _ _ k _)          = if k >= sh then getAt (minus k sh) as else Nothing
      subArg _  _  (Ref rfc nt n)           = Just (Ref rfc nt n)
      subArg as sh (App afc f x)            = [| App (pure afc) (subArg as sh f) (subArg as sh x) |]
      subArg as sh (TDelayed dfc lr t)      = TDelayed dfc lr <$> subArg as sh t
      subArg _  _  (PrimVal pfc c)          = Just (PrimVal pfc c); subArg _ _ (TType tfc u) = Just (TType tfc u)
      subArg as sh (As _ _ _ p)             = subArg as sh p;       subArg as sh (Erased _ (Dotted t)) = subArg as sh t
      subArg _  _  (Erased efc Placeholder) = Just (Erased efc Placeholder); subArg _ _ (Erased efc Impossible) = Just (Erased efc Impossible)
      subArg as sh (Bind bfc x (Lam lfc rig _ dom) body) =
        if not (NatSet.elem 0 (freeIndicesSet 0 body))
          then do d' <- subArg as sh dom; b' <- subArg as (S sh) body
                  pure (Bind bfc x (Lam lfc rig Explicit d') (weaken b'))
          else Nothing
      subArg _  _  _                        = Nothing

      substEnvFor : (ps : Scope) -> List (Term vars) -> Maybe (SizeOf ps, SubstEnv ps vars, List (Term vars))
      substEnvFor [] rest = Just (zero, [], rest)
      substEnvFor (_ :: ps) (a :: as) = do
        (sz, sub, extra) <- substEnvFor ps as
        Just (suc sz, a :: sub, extra)
      substEnvFor (_ :: _) [] = Nothing

      checkAny : FinMode -> List (Term vars) -> Core Bool
      checkAny m = anyM (isRelevantInTypeWith m seen hb idx)

      checkAt : FinMode -> (Nat -> Bool) -> List (Term vars) -> Core Bool
      checkAt m at as = checkAny m (map snd (filter (at . fst) (zip [0 .. length as] as)))

      -- A solved meta is a closed lambda over its lexical environment.
      -- Instantiate that telescope once, then inspect the actual result.
      -- The captured arguments alone do not imply type dependence.
      checkSolution : SizeOf vs -> SubstEnv vs vars -> Term vs -> List (Term vars) -> Core Bool
      checkSolution sz sub (Bind _ _ (Lam {}) body) (a :: rest) =
        checkSolution (suc sz) (a :: sub) body rest
      checkSolution sz sub rhs extra =
        isRelevantInTypeWith mode seen hb idx
          (foldl (App EmptyFC) (substs sz sub (Core.Name.Scoped.embed rhs)) extra)

      checkMeta : Int -> List (Term vars) -> Core Bool
      checkMeta i spine = do
        defs <- get Ctxt
        Just gd <- lookupCtxtExact (Resolved i) defs.gamma | Nothing => checkAny mode spine
        PMDef _ [] body <- pure gd.definition | _ => checkAny mode spine
        walkTree body (\leaf, tree => case tree of
          STerm _ rhs => do
            tm <- leafTerm leaf rhs
            checkSolution zero [] tm spine
          _ => checkAny mode spine)

      checkTyConArgs : Name -> List (Term vars) -> Core Bool
      checkTyConArgs fullN as =
        family fullN >>= \fam => case fam.kind of
          Just STFin => checkAt FinAlways (flip NatSet.elem (relPosForSpecial mode STFin)) as
          Just stc   => checkAt (upgradeForTyCon mode) (flip NatSet.elem (specialTyConRelPos stc)) as
          Nothing => do
            hoPos <- hoParamPositions fullN fam
            relPos <- discoverRelPos mode fullN fam !(extractAt hoPos hb as)
            checkAt (upgradeForTyCon mode) (flip NatSet.elem relPos) as

      checkLeafTyCon : List (Term vars) -> Nat -> Nat -> Term vs -> Core (Maybe (LeafSig, Bool))
      checkLeafTyCon callArgs pmLen depth rhsTm =
        case unwindApp rhsTm of
          (Ref _ (TyCon _) tn, rhsArgs) => do
            fullT <- toFullNames tn
            let extra = drop pmLen callArgs
            family fullT >>= \fam => case fam.kind of
              Just stc => checkRelPosArgs fullT (relPosForSpecial mode stc) NatSet.empty rhsArgs extra
              Nothing => do
                hoPos <- hoParamPositions fullT fam
                -- Only these positions are read. One that a case binds has no form here, so there is no answer.
                let readArg = \i, a => if NatSet.elem i hoPos then subArg callArgs depth a else Just (Erased EmptyFC Placeholder)
                    Just subArgs = sequence (zipWith readArg [0 .. length rhsArgs] rhsArgs) | Nothing => pure Nothing
                relPos <- discoverRelPos mode fullT fam !(extractAt hoPos hb subArgs)
                checkRelPosArgs fullT relPos hoPos rhsArgs extra
          _ => pure Nothing
        where
          checkPosList : Nat -> NatSet -> NatSet -> List (Term vs) -> Core (Maybe (List (Nat, List KeyNode), Bool))
          checkPosList _ _ _ [] = pure (Just ([], False))
          checkPosList p relPos keyPos (a :: as) =
            if not (NatSet.elem p keyPos)
              then checkPosList (S p) relPos keyPos as
              else case subArg callArgs depth a of
                     -- Depends on a case-bound variable: branches cannot be proved identical.
                     Nothing => pure Nothing
                     Just subTm => do
                       fullSub <- toFullNames subTm
                       r <- if NatSet.elem p relPos then isRelevantInTypeWith (upgradeForTyCon mode) seen hb idx subTm else pure False
                       Just (restKeys, restR) <- checkPosList (S p) relPos keyPos as | Nothing => pure Nothing
                       pure (Just ((p, termKey fullSub) :: restKeys, r || restR))

          checkRelPosArgs : Name -> NatSet -> NatSet -> List (Term vs) -> List (Term vars) -> Core (Maybe (LeafSig, Bool))
          checkRelPosArgs fullT relPos hoPos rhsArgs extra = do
            let keyPos = NatSet.union relPos hoPos
            Just (relKeys, r1) <- checkPosList 0 relPos keyPos rhsArgs | Nothing => pure Nothing
            r2 <- if r1 then pure True else checkAny (upgradeForTyCon mode) extra
            pure (Just (MkLeafSig fullT (length rhsArgs) relKeys, r2))

      walkCaseLeaves : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> List (Term vars) -> Nat -> Nat ->
                       CaseTree' t vs -> Core (Maybe (Maybe LeafSig, Bool))
      walkCaseLeaves leaf callArgs pmLen d (STerm _ rhs) = do
        rhsTm <- leafTerm leaf rhs
        Just (sig, r) <- checkLeafTyCon callArgs pmLen d rhsTm | Nothing => pure Nothing
        pure (Just (Just sig, r))
      walkCaseLeaves _ _ _ _ Unmatched  = pure (Just (Nothing, False))
      walkCaseLeaves _ _ _ _ Impossible = pure (Just (Nothing, False))
      walkCaseLeaves leaf callArgs pmLen d (Case _ _ _ alts) = goAlts alts Nothing False
        where
          goAlts : List (CaseAlt' t vs) -> Maybe LeafSig -> Bool -> Core (Maybe (Maybe LeafSig, Bool))
          goAlts [] mSig anyR = pure (Just (mSig, anyR))
          goAlts (alt :: rs) mSig anyR =
            withAltTree d alt (\d', sc => walkCaseLeaves leaf callArgs pmLen d' sc) >>= \case
              Nothing => pure Nothing
              Just (Nothing, r) => goAlts rs mSig (anyR || r)
              Just (Just sig, r) => case mSig of
                Nothing => goAlts rs (Just sig) (anyR || r)
                Just s0 => if s0 == sig then goAlts rs mSig (anyR || r) else pure Nothing

      checkFuncRel : Name -> List (Term vars) -> Core Bool
      checkFuncRel fullN callArgs = do
        defs <- get Ctxt
        case !(lookupCtxtExact fullN defs.gamma) of
          Just gd => case gd.definition of
            PMDef _ pmArgs body =>
              if length callArgs < length pmArgs then checkAny mode callArgs
              else walkTree body (\leaf, tree => case tree of
                STerm _ rhs => do
                  rhsTm <- leafTerm leaf rhs
                  let fallbackUsed = checkAny mode (mapMaybe (\i => getAt i callArgs) (freeIndicesTerm 0 rhsTm) ++ drop (length pmArgs) callArgs)
                  if elem fullN seen
                    then fallbackUsed
                    else case substEnvFor pmArgs callArgs of
                      Just (sz, sub, extra) =>
                        let rhsScoped : Term pmArgs = replace {p = Term} (appendNilRightNeutral pmArgs) rhsTm
                        in isRelevantInTypeWith mode (fullN :: seen) hb idx
                             (foldl (App EmptyFC) (substs sz sub (Core.Name.Scoped.embed rhsScoped)) extra)
                      Nothing => fallbackUsed
                _ =>
                  if elem fullN seen
                    then checkAny mode callArgs
                    else do
                      res <- walkCaseLeaves leaf callArgs (length pmArgs) 0 tree
                      case res of
                        Just (Just _, r) => pure r
                        _ => do
                          isTy <- returnsType gd.type
                          relPos <- scanFnTreeRel (fullN :: seen) isTy (length pmArgs) leaf 0 tree NatSet.empty
                          checkAt mode (\p => p >= length pmArgs || NatSet.elem p relPos) callArgs)
            _ => checkAny mode callArgs
          Nothing => checkAny mode callArgs

  scanFnTreeRel : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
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

  checkPair : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
              {auto rb : Ref RelBatch Dependencies} ->
              FinMode -> List Name -> List (Nat, ClosedTerm) -> Nat -> Term vars -> Core Bool -> Core Bool
  checkPair mode seen hb idx t k = if !(isRelevantInTypeWith mode seen hb idx t) then pure True else k

  withAltTree : {0 t : Scoped} -> {0 vs : Scope} -> Nat -> CaseAlt' t vs ->
                ({0 ws : Scope} -> Nat -> CaseTree' t ws -> r) -> r
  withAltTree d (ConCase _ _ cargs sc) k = k (d + length cargs) sc
  withAltTree d (DelayCase _ _ sc)     k = k (S (S d)) sc
  withAltTree d (ConstCase _ sc)       k = k d sc
  withAltTree d (DefaultCase sc)       k = k d sc

runRelBatchFixpoint : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                      {auto rb : Ref RelBatch Dependencies} -> Core ()
runRelBatchFixpoint = do
  batch <- get RelBatch
  let Just ((key, work), rest) = SortedMap.pop batch.pending | Nothing => pure ()
  put RelBatch ({ pending := rest } batch)
  ignore $ scanEntry key work (fromMaybe NatSet.empty (lookup (snd key) (!(family (fst key))).relevant))
  runRelBatchFixpoint

settle : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
         {auto rb : Ref RelBatch Dependencies} -> Core a -> Core a
settle query = do
  result <- query
  let Just _ = SortedMap.pop (!(get RelBatch)).pending | Nothing => pure result
  runRelBatchFixpoint >> settle query

relevantFor declared fullN instArgs = do
  rb <- newRef RelBatch ({ declared := declared } freshBatch)
  settle (family fullN >>= \fam => discoverRelPos FinField fullN fam instArgs)

public export
relevantParamPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Name -> List (Nat, ClosedTerm) -> Core NatSet
relevantParamPos = relevantFor False

public export
isRelevantInType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                   Nat -> Term vars -> Core Bool
isRelevantInType idx tm = do
  rb <- newRef RelBatch freshBatch
  settle (isRelevantInTypeWith FinSpine [] [] idx tm)

public export
fnRelevantParamPos : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                     Name -> Core (Maybe (Nat, NatSet))
fnRelevantParamPos fullN = cachedNameMap (.fnRelParamMap) (\f, s => { fnRelParamMap $= f } s) fullN $ do
  defs <- get Ctxt
  Just gd <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
  PMDef _ pmArgs body <- pure gd.definition | _ => pure Nothing
  if not !(returnsType gd.type) || isNil pmArgs then pure Nothing else do
    rb <- newRef RelBatch freshBatch
    relPos <- settle $ walkTree body (\leaf, tree => scanFnTreeRel [fullN] True (length pmArgs) leaf 0 tree NatSet.empty)
    pure (Just (length pmArgs, relPos))

-- How each argument of a function's own type reaches its callee.
argSlots : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> Name -> Core (List ArgSlot)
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
  readsType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> Nat -> Term vars -> Core Bool
  readsType i tm = if not (NatSet.elem i (freeIndicesSet 0 tm)) then pure False else case tm of
    Bind _ _ (Pi {}) _ => pure False
    Bind _ _ b sc => if isErased (multiplicity b) then readsType (S i) sc else
      anyM id [isRelevantInType i (binderType b), maybe (pure False) (readsType i) (letValue b), readsType (S i) sc]
    TDelay _ _ ty a => anyM id [isRelevantInType i ty, readsType i a]
    TForce _ _ a => readsType i a
    As _ _ _ a => readsType i a
    App {} => case unwindApp tm of
      (Ref _ (TyCon _) _, _) => isRelevantInType i tm
      (Ref _ _ fn, args) => do
        name <- toFullNames fn
        slots <- argSlots name
        anyM (argument name) (zip [0 .. length args] (zip (slots ++ replicate (length args) Runs) args))
      (h, args) => anyM (readsType i) (h :: args)
    _ => pure False
    where
      letValue : Binder (Term vars) -> Maybe (Term vars)
      letValue (Let _ _ val _)  = Just val
      letValue (PLet _ _ val _) = Just val
      letValue _                = Nothing

      argument : Name -> (Nat, ArgSlot, Term vars) -> Core Bool
      argument _    (_, Runs, a)    = readsType i a
      argument _    (_, InType, a)  = isRelevantInType i a
      argument name (j, Omitted, a) = if !(isRelevantInType i a) then readsInBody name j else pure False

  -- An argument met again while its own answer is sought adds no reader.
  readsInBody : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> Name -> Nat -> Core Bool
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
bodyReads : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} -> GlobalDef -> (left : Nat) -> Core Bool
bodyReads gd left = do
  let PMDef _ ps _ = gd.definition | _ => pure False
      at = (gd.fullname, minus (length ps) left)
  before <- (.bodyReadMap) <$> get LSt
  found <- uncurry readsInBody at
  when found $ update LSt { bodyReadMap := insert at True before }
  pure found

settleExistential : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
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
  hasExistentialField : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
                        Name -> List ClosedTerm -> Core (Maybe Bool)
  hasExistentialField fullN args = do
    fam <- family fullN
    let Nothing = fam.kind | Just _ => pure (Just False)
    Just def <- lookupCtxtExact fullN (!(get Ctxt)).gamma | Nothing => pure (Just False)
    -- Asked once for a family, of unknown arguments: its answer holds for any but
    -- a field that is an argument.
    own <- noted fam.mayHide (\b => { mayHide := Just b }) fullN $
             (/= Just False) <$> settleExistential True fullN (replicate (length args) unknown)
    let True = own || !(givesType def.type args) | False => pure (Just False)
    normArgs <- traverse normaliseHead args
    let key = map termKey normArgs
    let Nothing = lookup key (!(family fullN)).hides | Just answer => pure answer
    res <- settleExistential False fullN normArgs
    note fullN { hides $= insert key res }
    pure res

  -- Whether an argument may be a type that hides one, read off the arguments
  -- as they stand: a value of a data type is none, however large.
  givesType : {auto c : Ref Ctxt Defs} -> {auto ls : Ref LSt LowerState} ->
              ClosedTerm -> List ClosedTerm -> Core Bool
  givesType _ [] = pure False
  givesType ty (arg :: args) = do
    Bind _ _ (Pi _ _ _ dom) sc <- normaliseHead ty | _ => pure True
    may <- case fst (unwindApp !(normaliseHead dom)) of
      Ref _ (TyCon _) _ => pure False
      PrimVal _ _ => pure False
      TType {} => case unwindApp arg of
        (Ref _ (TyCon _) n, xs) => (/= Just False) <$> hasExistentialField !(toFullNames n) xs
        (PrimVal _ _, _) => pure False
        _ => pure True
      _ => pure True
    if may then pure True else givesType (subst arg sc) args
