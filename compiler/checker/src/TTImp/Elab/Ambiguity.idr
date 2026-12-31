-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Ambiguity

import Core.Env
import Core.Normalise
import Core.Reflect
import Core.Unify
import Core.Value

import Idris.Syntax
import Idris.Syntax.Builtin

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.TTImp

import Libraries.Data.UserNameMap

%default covering

export
expandAmbigName : {vars : _} ->
                  {auto c : Ref Ctxt Defs} ->
                  {auto e : Ref EST EState} ->
                  {auto s : Ref Syn SyntaxInfo} ->
                  ElabMode -> NestedNames vars -> Env Term vars -> RawImp ->
                  List (FC, Maybe (Maybe Name), RawImp) ->
                  RawImp -> Maybe (Glued vars) -> Core RawImp
expandAmbigName (InLHS _) _ _ orig _ (IBindVar fc n) _ = do
  est <- get EST
  pure (if n `elem` est.lhsPatVars then IMustUnify fc NonLinearVar orig else orig)
expandAmbigName {vars} mode nest _ orig args (IVar fc x) _ =
  case lookup x (names nest) of
    Just _ => pure orig
    Nothing =>
      if x `elem` vars
        then pure (if isNil args || not (onLHS mode) then orig else IMustUnify fc VarApplied orig)
        else do
          defs <- get Ctxt
          est <- get EST
          -- Only a left-hand side treats a primitive's name apart.
          primApp <- if onLHS mode
                       then isPrimName (primNamesToList !getPrimNames) <$> getFullName x
                       else pure False
          let Nothing = lookupUN (userNameRoot x) est.unambiguousNames
                | Just xr => pure (mkAlt primApp est xr)
          ns <- lookupCtxtName x (gamma defs)
          case filter (\(_, _, def) => isNothing (checkVisibility defs fc def)) ns of
            [] => pure orig
            [nalt] => pure (mkAlt primApp est nalt)
            nalts => pure (IAlternative fc (uniqType args !getPrimNames) (map (mkAlt primApp est) nalts))
  where
    lookupUN : Maybe UserName -> UserNameMap a -> Maybe a
    lookupUN Nothing _ = Nothing
    lookupUN (Just n) sm = lookup n sm

    -- If there's multiple alternatives and all else fails, resort to using
    -- the primitive directly
    -- The order of the arguments have a big effect on case-tree size
    uniqType : List (FC, Maybe (Maybe Name), RawImp) -> PrimNames -> AltType
    uniqType [(_, _, IPrimVal lfc (BI v))] (MkPrimNs (Just _) _ _ _ _ _ _) = UniqueDefault (IPrimVal lfc (BI v))
    uniqType [(_, _, IPrimVal lfc (Str v))] (MkPrimNs _ (Just _) _ _ _ _ _) = UniqueDefault (IPrimVal lfc (Str v))
    uniqType [(_, _, IPrimVal lfc (Ch v))] (MkPrimNs _ _ (Just _) _ _ _ _) = UniqueDefault (IPrimVal lfc (Ch v))
    uniqType [(_, _, IPrimVal lfc (Db v))] (MkPrimNs _ _ _ (Just _) _ _ _) = UniqueDefault (IPrimVal lfc (Db v))
    uniqType [(_, _, IQuote lfc tm)] (MkPrimNs _ _ _ _ (Just _) _ _) = UniqueDefault (IQuote lfc tm)
    uniqType _ _ = Unique

    buildAlt : RawImp -> List (FC, Maybe (Maybe Name), RawImp) -> RawImp
    buildAlt f [] = f
    buildAlt f ((fc', Nothing, a) :: as) = buildAlt (IApp fc' f a) as
    buildAlt f ((fc', Just Nothing, a) :: as) = buildAlt (IAutoApp fc' f a) as
    buildAlt f ((fc', Just (Just i), a) :: as) = buildAlt (INamedApp fc' f i a) as

    -- If it's not a constructor application, dot it
    wrapDot : Bool -> EState -> Name -> List (FC, Maybe (Maybe Name), RawImp) -> Def -> RawImp -> RawImp
    wrapDot _ _ _ _ (DCon {}) tm = tm
    wrapDot _ _ _ _ (TCon {}) tm = tm
    wrapDot prim est n' callArgs _ tm =
      case mode of
        InLHS _ =>
          let oneArg = case callArgs of { [_] => True; _ => False } in
          if n' == Resolved est.defining || (prim && oneArg)
            then tm
            else IMustUnify fc NotConstructor tm
        _ => tm

    -- A macro can return a function. Try consuming all the arguments
    -- first, then apply each remaining suffix to the checked result.
    -- Share every prefix, including named and auto applications.
    macroApp : RawImp -> List (FC, Maybe (Maybe Name), RawImp) -> List RawImp -> RawImp
    macroApp f [] [] = IRunElab fc (ICoerced fc f)
    macroApp f [] rest = IAlternative fc FirstSuccess (IRunElab fc (ICoerced fc f) :: rest)
    macroApp f full@(arg :: more) rest =
      macroApp (buildAlt f [arg]) more (buildAlt (IRunElab fc (ICoerced fc f)) full :: rest)

    mkAlt : Bool -> EState -> (Name, Int, GlobalDef) -> RawImp
    mkAlt prim est (_, i, gdef) =
      let n = Resolved i in
      if (Context.Macro `elem` gdef.flags) && not (onLHS mode)
        then macroApp (IVar fc n) args []
        else wrapDot prim est n args (definition gdef) (buildAlt (IVar fc n) args)

expandAmbigName mode nest env orig args (IApp fc f a) exp =
  expandAmbigName mode nest env orig ((fc, Nothing, a) :: args) f exp
expandAmbigName mode nest env orig args (INamedApp fc f n a) exp =
  expandAmbigName mode nest env orig ((fc, Just (Just n), a) :: args) f exp
expandAmbigName mode nest env orig args (IAutoApp fc f a) exp =
  expandAmbigName mode nest env orig ((fc, Just Nothing, a) :: args) f exp
expandAmbigName _ _ _ orig _ _ _ = pure orig

stripDelay : NF vars -> NF vars
stripDelay (NDelayed _ _ t) = stripDelay t
stripDelay tm = tm

data TypeMatch = Concrete | Poly | NoMatch

mutual
  mightMatchD : {auto c : Ref Ctxt Defs} ->
                {vars : _} ->
                Defs -> NF vars -> ClosedNF -> Core TypeMatch
  mightMatchD defs l r =
    mightMatch defs (stripDelay l) (stripDelay r)

  mightMatchArg : {auto c : Ref Ctxt Defs} ->
                  {vars : _} ->
                  Defs -> Closure vars -> ClosedClosure -> Core Bool
  -- Two held counts match exactly where the counts are the same
  -- (`FieldView`); any other two fields are taken apart.
  mightMatchArg defs l r = case (fieldView l, fieldView r) of
    (HeldField i, HeldField j) => pure (i == j)
    _ => pure $ case !(mightMatchD defs !(evalClosure defs l) !(evalClosure defs r)) of
           NoMatch => False
           _ => True

  mightMatchArgs : {auto c : Ref Ctxt Defs} ->
                   {vars : _} ->
                   Defs -> Scopeable (Closure vars) -> Scopeable ClosedClosure -> Core Bool
  mightMatchArgs _ [] [] = pure True
  mightMatchArgs defs (x :: xs) (y :: ys) = do
    ok <- mightMatchArg defs x y
    if ok then mightMatchArgs defs xs ys else pure False
  mightMatchArgs _ _ _ = pure False

  mightMatch : {auto c : Ref Ctxt Defs} ->
               {vars : _} ->
               Defs -> NF vars -> ClosedNF -> Core TypeMatch
  mightMatch defs target (NBind fc _ (Pi {}) sc) =
    mightMatchD defs target !(applyScope defs sc (toClosure defaultOpts Env.empty (Erased fc Placeholder)))
  mightMatch _ (NBind {}) (NBind {}) = pure Poly
  mightMatch defs (NTCon _ n _ args) (NTCon _ n' _ args') =
    if n == n'
      then (\ok => if ok then Concrete else NoMatch) <$> mightMatchArgs defs (map snd args) (map snd args')
      else pure NoMatch
  mightMatch defs (NDCon _ _ t _ args) (NDCon _ _ t' _ args') =
    if t == t'
      then (\ok => if ok then Concrete else NoMatch) <$> mightMatchArgs defs (map snd args) (map snd args')
      else pure NoMatch
  mightMatch _ (NPrimVal _ x) (NPrimVal _ y) = pure (if x == y then Concrete else NoMatch)
  mightMatch _ (NType {}) (NType {}) = pure Concrete
  mightMatch _ (NApp {}) _ = pure Poly
  mightMatch _ (NErased {}) _ = pure Poly
  mightMatch _ _ (NApp {}) = pure Poly
  mightMatch _ _ (NErased {}) = pure Poly
  mightMatch _ _ _ = pure NoMatch

couldBeFn : {auto c : Ref Ctxt Defs} ->
            {vars : _} ->
            Defs -> NF vars -> RawImp -> Core TypeMatch
couldBeFn defs target (IVar _ n) =
  case !(lookupTyExact n (gamma defs)) of
    Nothing => pure Poly
    Just ty => mightMatchD defs target !(nf defs Env.empty ty)
couldBeFn _ _ (IAlternative {}) = pure Concrete
couldBeFn _ _ _ = pure Poly

couldBe : {auto c : Ref Ctxt Defs} ->
          {vars : _} ->
          Defs -> NF vars -> RawImp -> Core TypeMatch
couldBe defs ty@(NTCon {}) app = couldBeFn defs ty (getFn app)
couldBe defs ty@(NPrimVal {}) app = couldBeFn defs ty (getFn app)
couldBe defs ty@(NType {}) app = couldBeFn defs ty (getFn app)
couldBe _ _ _ = pure Poly

-- The meanings the target type leaves, narrowed at each attempt from all of
-- them: one whose type matches rules out one whose type only might, but may
-- no longer match itself once more of the target is known.
pruneByType : {vars : _} -> {auto c : Ref Ctxt Defs} ->
              NF vars -> List RawImp -> Core (List RawImp)
pruneByType target alts = do
  defs <- get Ctxt
  let result = stripDelay target
  matches <- traverse (\alt => (, alt) <$> couldBe defs result alt) alts
  let sure = any (\case { (Concrete, _) => True; _ => False }) matches
  res <- map snd <$> filterM (keeps defs sure) matches
  pure (if isNil res then alts else res)
  where
    keeps : Defs -> Bool -> (TypeMatch, RawImp) -> Core Bool
    keeps _ _ (Concrete, _) = pure True
    keeps _ _ (NoMatch, _) = pure False
    keeps _ False (Poly, _) = pure True
    keeps defs True (Poly, alt) = case getFn alt of
      IVar _ n => isNothing <$> lookupCtxtExact n (gamma defs)
      _ => pure True

-- An outer result can rule out a different rigid family, never prefer one
-- survivor to another. Keep all competing readings for the ordinary solver,
-- including defaults, ordered choices and results depending on arguments.
initialReadings : {vars : _} -> {auto c : Ref Ctxt Defs} ->
                  ElabInfo -> AltType -> List RawImp -> Glued vars -> Core (List RawImp)
initialReadings elabinfo choice alts expected = do
  target <- getNF expected
  let (Unique, ActiveResult head, NApp _ (NMeta {}) _) = (choice, elabinfo.contHint, target)
        | _ => pruneByType target alts
  defs <- get Ctxt
  [one] <- filterM (possible defs !(getFullName head)) alts | _ => pure alts
  pure [one]
  where
    rigid : {0 vs : Scope} -> Term vs -> Maybe Name
    rigid (Bind _ _ (Pi {}) sc) = rigid sc
    rigid tm = case getFn tm of
      Ref _ (TyCon _) n => Just n
      _ => Nothing

    possible : Defs -> Name -> RawImp -> Core Bool
    possible defs head tm = do
      let IVar _ n@(Resolved _) = getFn tm | _ => pure True
      Just ty <- lookupTyExact n (gamma defs) | Nothing => pure True
      let Just result = rigid ty | Nothing => pure True
      pure (head == !(getFullName result))

getName : RawImp -> Maybe Name
getName (IVar _ n) = Just n
getName (IApp _ f _) = getName f
getName (INamedApp _ f _ _) = getName f
getName (IAutoApp _ f _) = getName f
getName _ = Nothing

-- What upstream's alternative with a default means: the one reading that
-- elaborates; where several do, the site waits (`exactlyOne` reports the
-- ambiguity, which its caller delays). When it is tried again, the one
-- that elaborates then, or else, of several, the one that leaves no
-- constraint open, or else, where that is still not one, or none
-- elaborates, the default.
withDefault : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto e : Ref EST EState} ->
              FC -> Env Term vars -> (delayed : Bool) ->
              (readings : List (Maybe Name, Core (Term vars, Glued vars))) ->
              (def : Core (Term vars, Glued vars)) ->
              Core (Term vars, Glued vars)
withDefault fc env False readings _ = exactlyOne True fc env readings
withDefault fc env True readings def =
  recover [dl, e] (exactlyOne False fc env readings) $ \err => do
    whenJust (refusal err) throw
    def

-- The elaborators of an ambiguous application, with a default and without,
-- given the cell of delayed elaborators and the expected type, which a
-- retry evaluates again (see delayOnFailure). Each is a function of its
-- own rather than the body of a lambda in checkAlternative: a local
-- definition is applied to everything its parent binds, so one used in
-- the lambda would capture checkAlternative's cell.
checkDefaultDelayed : {vars : _} ->
                      {auto c : Ref Ctxt Defs} ->
                      {auto u : Ref UST UState} ->
                      {auto dl : Ref DLY DelayedElabs} ->
                      {auto e : Ref EST EState} ->
                      {auto s : Ref Syn SyntaxInfo} ->
                      RigCount -> ElabInfo ->
                      NestedNames vars -> Env Term vars ->
                      FC -> (def : RawImp) -> List RawImp -> UnifyInfo ->
                      (delayed : Bool) -> (expected : Glued vars) ->
                      Core (Term vars, Glued vars)
checkDefaultDelayed rig elabinfo nest env fc def alts solvemode delayed expected = do
  solveConstraints solvemode Normal
  alts' <- pruneByType !(getNF expected) alts
  withDefault fc env delayed
    (map (\t => (getName t, checkImp rig elabinfo nest env t (Just expected))) alts')
    (checkImp rig elabinfo nest env def (Just expected))

checkAlternativeDelayed : {vars : _} ->
                          {auto c : Ref Ctxt Defs} ->
                          {auto u : Ref UST UState} ->
                          {auto dl : Ref DLY DelayedElabs} ->
                          {auto e : Ref EST EState} ->
                          {auto s : Ref Syn SyntaxInfo} ->
                          RigCount -> ElabInfo ->
                          NestedNames vars -> Env Term vars ->
                          FC -> AltType -> List RawImp -> UnifyInfo ->
                          (delayed : Bool) -> (expected : Glued vars) ->
                          Core (Term vars, Glued vars)
checkAlternativeDelayed rig elabinfo nest env fc uniq alts solvemode delayed expected = do
  alts' <- pruneByType !(getNF expected) alts
  let tryall = case uniq of
                 FirstSuccess => anyOne fc
                 _ => exactlyOne (not delayed) fc env
  tryall $ map (\t =>
    (getName t, do
      res <- checkImp rig elabinfo nest env t (Just expected)
      -- Run a second pass for interface resolution only if the first
      -- pass solved a hole/guess or made a hole invertible;
      -- otherwise a second pass repeats identical work.
      before <- solvedCount <$> get UST
      solveConstraints solvemode Normal
      after <- solvedCount <$> get UST
      when (after /= before) $ solveConstraints solvemode Normal
      pure res)) alts'

-- The expected type, or an unknown for it where there is none.
expectedOr : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
             FC -> Env Term vars -> Maybe (Glued vars) -> Core (Glued vars)
expectedOr _ _ (Just expected) = pure expected
expectedOr fc env Nothing = do
  nm <- genName (known KaltTy)
  u <- uniVar
  gnf env <$> metaVar fc erased env nm (TType fc u)

solveMode : ElabInfo -> UnifyInfo
solveMode elabinfo = if onLHS (elabMode elabinfo) then inLHS else inTerm

export
checkAlternative : {vars : _} ->
                   {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   {auto dl : Ref DLY DelayedElabs} ->
                   {auto e : Ref EST EState} ->
                   {auto s : Ref Syn SyntaxInfo} ->
                   RigCount -> ElabInfo ->
                   NestedNames vars -> Env Term vars ->
                   FC -> AltType -> List RawImp -> Maybe (Glued vars) ->
                   Core (Term vars, Glued vars)
checkAlternative rig elabinfo nest env fc (UniqueDefault def) alts mexpected = do
  expected <- expectedOr fc env mexpected
  delayOnFailure fc rig env expected ambiguous Ambiguity $ \dl, delayed, exp =>
    checkDefaultDelayed {dl} rig elabinfo nest env fc def alts (solveMode elabinfo) delayed exp
checkAlternative rig elabinfo nest env fc uniq alts mexpected = do
  Just [alt] <- traverseOpt (initialReadings elabinfo uniq alts) mexpected
    | _ => do
        expected <- expectedOr fc env mexpected
        delayOnFailure fc rig env expected ambiguous Ambiguity $ \dl, delayed, exp =>
          checkAlternativeDelayed {dl} rig elabinfo nest env fc uniq alts (solveMode elabinfo) delayed exp
  checkImp rig elabinfo nest env alt mexpected

||| What an expected type says the syntax for a type and its value alike
||| writes: a type, where the expected type is a universe; a value, where it
||| is any other type already known; and neither yet, where it is an unknown
||| applied, a definition stuck on one, or nothing at all, any of which a
||| later solution may make either.
data Sort = Universe | Known | Unknown

headSort : NF vars -> Sort
headSort (NType {}) = Universe
headSort (NApp _ (NMeta {}) _) = Unknown
headSort (NApp _ (NRef (StuckOn _) _) _) = Unknown
headSort (NForce {}) = Unknown
headSort (NErased {}) = Unknown
headSort _ = Known

sortOf : {auto c : Ref Ctxt Defs} -> {vars : _} -> Glued vars -> Core Sort
sortOf expected = pure (headSort (stripDelay !(getNF expected)))

||| A pair's parts, elaborated once against unknowns of their own: what
||| both of its readings are made of, so that settling which one it is
||| elaborates nothing again that it keeps; and the parts as written, by
||| which the type reading is found to fit (`pairTypeOf`).
record PairParts (vars : Scope) where
  constructor MkPairParts
  leftType     : Term vars
  rightType    : Term vars
  left         : Term vars
  right        : Term vars
  writtenLeft  : RawImp
  writtenRight : RawImp

-- The parts are arguments, at the multiplicity a constructor's argument
-- has, and the right one is checked first, as an application whose
-- argument types are unknown checks them, so that the left one has more to
-- resolve its names with. A part's type is the implicit argument the value
-- reading's constructor takes for it (`MkPair`'s `{0 a, b : Type}`), made as
-- an application makes one: in a type that binds its unsolved implicits,
-- one nothing solves, as the type of a part that is itself bound
-- implicitly (`(a, b) = (c, d)`), is bound as an argument of the type.
pairParts : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {auto e : Ref EST EState} ->
            {auto s : Ref Syn SyntaxInfo} ->
            RigCount -> ElabInfo -> NestedNames vars -> Env Term vars ->
            FC -> (l, r : RawImp) -> Core (PairParts vars)
pairParts rig elabinfo nest env fc l r = do
  lty <- partType KpairFst
  rty <- partType KpairSnd
  let partInfo = clearContHint elabinfo
  (r', _) <- check (rig |*| top) partInfo nest env r (Just (gnf env rty))
  (l', _) <- check (rig |*| top) partInfo nest env l (Just (gnf env lty))
  pure (MkPairParts lty rty l' r' l r)
  where
    partType : Known -> Core (Term vars)
    partType root = do
      nm <- genName (known root)
      u <- uniVar
      let ty = TType fc u
      (mid, meta) <- metaVarWithId fc erased env nm ty
      when (allowsBindIfUnsolved elabinfo) $
        addBindIfUnsolved mid nm fc erased Implicit env meta ty
      pure meta

-- An elaboration run for whether it succeeds alone: everything it did is
-- put back as it was, as an alternative that is not taken is, and its
-- error, where it failed, is thrown.
elaboratesAlone : {auto c : Ref Ctxt Defs} ->
                  {auto u : Ref UST UState} ->
                  {auto dl : Ref DLY DelayedElabs} ->
                  {auto e : Ref EST EState} ->
                  Core a -> Core ()
elaboratesAlone elab = ignore (given !(speculate [dl, e] elab))

-- A part as the type reading's trial elaborates it (`pairTypeOf`): as
-- written, except syntax that itself writes a type and a value alike, which
-- is an unknown there. Such a part settled its own reading, or found both
-- fitting, when it was elaborated against its unknown: settled as a value,
-- its type is no universe, and the parts' types refuse the reading;
-- otherwise it fits as a type. Elaborating it again would only repeat
-- that, and a tuple nested n deep would elaborate n levels at each level.
trialPart : RawImp -> RawImp
trialPart (ITypeOrValue fc _) = Implicit fc False
trialPart part = part

-- The type reading of elaborated parts: each part a type, and the whole
-- the pair type over them. It fits where upstream's does, where the pair
-- as written elaborates as the pair type, its parts as types: a part
-- elaborated against an unknown of its own has a type a universe unifies
-- with even where the part, elaborated as a type, has no reading (a name
-- whose candidates wait for the part's type to be known, none of which is
-- a type once it is). So that elaboration is run too, once the parts'
-- types are universes, and kept only as whether it succeeds: what the
-- reading keeps is still made of the parts elaborated once.
pairTypeOf : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             RigCount -> ElabInfo -> NestedNames vars -> Env Term vars -> FC ->
             PairParts vars -> Glued vars -> Core (Term vars, Glued vars)
pairTypeOf rig elabinfo nest env fc parts expected = do
  defs <- get Ctxt
  ul <- uniVar
  ur <- uniVar
  (l, _) <- checkExp (rig |*| top) elabinfo env fc parts.left (gnf env parts.leftType) (Just (gType fc ul))
  (r, _) <- checkExp (rig |*| top) elabinfo env fc parts.right (gnf env parts.rightType) (Just (gType fc ur))
  elaboratesAlone $
    checkImp rig elabinfo nest env
             (typeReading fc (PairOf (trialPart parts.writtenLeft) (trialPart parts.writtenRight)))
             (Just expected)
  pairTy <- getCon fc defs pairname
  u <- uniVar
  checkExp rig elabinfo env fc (apply fc pairTy [l, r]) (gType fc u) (Just expected)

-- The value reading of elaborated parts: the pair of them, whose type is
-- the pair type over the unknowns they were elaborated against.
pairOf : {vars : _} ->
         {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         RigCount -> ElabInfo -> Env Term vars -> FC -> PairParts vars ->
         Glued vars -> Core (Term vars, Glued vars)
pairOf rig elabinfo env fc parts expected = do
  defs <- get Ctxt
  pairTy <- getCon fc defs pairname
  mkPair <- getCon fc defs mkpairname
  checkExp rig elabinfo env fc
           (apply fc mkPair [parts.leftType, parts.rightType, parts.left, parts.right])
           (gnf env (apply fc pairTy [parts.leftType, parts.rightType]))
           (Just expected)

-- Upstream settles the alternative it builds for this syntax, between its
-- two readings with the value as its default, by the rule of such an
-- alternative (`withDefault`). So is this site settled, by its expected
-- type's sort when that is known, and by that rule between the two
-- readings when it is not. The readings are given as elaborators of the
-- two terms; what they keep was elaborated before. Constraints are
-- solved before each try, as upstream's are: before the first by
-- `checkTypeOrValue`, which reads the sort then too, and here before each
-- retry.
settle : {vars : _} ->
         {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         {auto dl : Ref DLY DelayedElabs} ->
         {auto e : Ref EST EState} ->
         FC -> Env Term vars -> UnifyInfo -> (delayed : Bool) -> Glued vars ->
         (asType, asValue : (Maybe Name, Core (Term vars, Glued vars))) ->
         Core (Term vars, Glued vars)
settle fc env solvemode delayed expected asType asValue = do
  when delayed $ solveConstraints solvemode Normal
  case !(sortOf expected) of
    Universe => snd asType
    Known => snd asValue
    Unknown => withDefault fc env delayed [asType, asValue] (snd asValue)

settlePair : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             RigCount -> ElabInfo -> NestedNames vars -> Env Term vars -> FC ->
             PairParts vars -> UnifyInfo -> (delayed : Bool) -> Glued vars ->
             Core (Term vars, Glued vars)
settlePair rig elabinfo nest env fc parts solvemode delayed expected =
  settle fc env solvemode delayed expected
    (Just pairname, pairTypeOf rig elabinfo nest env fc parts expected)
    (Just mkpairname, pairOf rig elabinfo env fc parts expected)

settleWritten : {vars : _} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                {auto dl : Ref DLY DelayedElabs} ->
                {auto e : Ref EST EState} ->
                {auto s : Ref Syn SyntaxInfo} ->
                RigCount -> ElabInfo -> NestedNames vars -> Env Term vars ->
                FC -> Overlaid -> UnifyInfo -> (delayed : Bool) -> Glued vars ->
                Core (Term vars, Glued vars)
settleWritten rig elabinfo nest env fc ovl solvemode delayed expected =
  let asType = typeReading fc ovl
      asValue = valueReading fc ovl
  in settle fc env solvemode delayed expected
       (getName asType, checkImp rig elabinfo nest env asType (Just expected))
       (getName asValue, checkImp rig elabinfo nest env asValue (Just expected))

checkWritten : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto e : Ref EST EState} ->
               {auto s : Ref Syn SyntaxInfo} ->
               RigCount -> ElabInfo -> NestedNames vars -> Env Term vars ->
               FC -> Overlaid -> UnifyInfo -> Glued vars ->
               Core (Term vars, Glued vars)
checkWritten rig elabinfo nest env fc ovl solvemode expected =
  delayOnFailure fc rig env expected ambiguous Ambiguity $ \dl, delayed, exp =>
    settleWritten {dl} rig elabinfo nest env fc ovl solvemode delayed exp

export
checkTypeOrValue : {vars : _} ->
                   {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   {auto dl : Ref DLY DelayedElabs} ->
                   {auto e : Ref EST EState} ->
                   {auto s : Ref Syn SyntaxInfo} ->
                   RigCount -> ElabInfo ->
                   NestedNames vars -> Env Term vars ->
                   FC -> Overlaid -> Maybe (Glued vars) ->
                   Core (Term vars, Glued vars)
checkTypeOrValue rig elabinfo nest env fc ovl mexpected = do
  expected <- expectedOr fc env mexpected
  let solvemode = solveMode elabinfo
  solveConstraints solvemode Normal
  case (ovl, elabMode elabinfo, !(sortOf expected)) of
    (PairOf _ _, InLHS _, _) => checkWritten rig elabinfo nest env fc ovl solvemode expected
    (PairOf l r, _, Unknown) => do
      parts <- pairParts rig elabinfo nest env fc l r
      delayOnFailure fc rig env expected ambiguous Ambiguity $ \dl, delayed, exp =>
        settlePair {dl} rig elabinfo nest env fc parts solvemode delayed exp
    _ => checkWritten rig elabinfo nest env fc ovl solvemode expected
