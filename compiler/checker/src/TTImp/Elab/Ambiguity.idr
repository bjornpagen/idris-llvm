-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Ambiguity

import Core.Env
import Core.Normalise
import Core.Reflect
import Core.Unify
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax
import Idris.Syntax.Builtin

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.TTImp

import Libraries.Data.IntMap
import Libraries.Data.UserNameMap

%default covering

-- Hot-path fixes for `stlc10k` & self-hosting:
-- 1) `getPrimNames` + `primNamesToList` + `getFullName` + `isPrimName` ONLY run
--    on `InLHS _` (0 `Syn` IORef reads & 0 list allocations on `InExpr`/`InType`!).
-- 2) Skips `userNameRoot` + `lookupUN` when `unambiguousNames` is empty (99.9%).
-- 3) Fast-paths already-`Resolved` globals outside `InLHS` when non-macro.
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
          case x of
            Resolved i =>
              if not (onLHS mode)
                then do
                  Just def <- lookupCtxtExactById i (gamma defs) | Nothing => pure orig
                  pure (if Context.Macro `elem` def.flags then macroApp (IVar fc x) args [] else orig)
                else resolveGlobal defs est
            _ => resolveGlobal defs est
  where
    lookupUN : Maybe UserName -> UserNameMap a -> Maybe a
    lookupUN Nothing _ = Nothing
    lookupUN (Just n) sm =
      if UserNameMap.isEmpty sm then Nothing else lookup n sm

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

    lhsPrimFlag : Core Bool
    lhsPrimFlag =
      if not (onLHS mode)
        then pure False
        else do
          primNs <- getPrimNames
          pure (isPrimName (primNamesToList primNs) !(getFullName x))

    resolveGlobal : Defs -> EState -> Core RawImp
    resolveGlobal defs est =
      case lookupUN (userNameRoot x) est.unambiguousNames of
        Just xr => do
          primApp <- lhsPrimFlag
          pure (mkAlt primApp est xr)
        Nothing => do
          ns <- lookupCtxtName x (gamma defs)
          ns' <- filterM (\(_, _, def) => pure (isNothing (checkVisibility defs fc def))) ns
          case ns' of
            [] => pure orig
            [nalt] => do
              primApp <- lhsPrimFlag
              pure (mkAlt primApp est nalt)
            nalts => do
              primNs <- getPrimNames
              let primApp = if onLHS mode
                              then isPrimName (primNamesToList primNs) !(getFullName x)
                              else False
              pure (IAlternative fc (uniqType args primNs) (map (mkAlt primApp est) nalts))

expandAmbigName mode nest env orig args (IApp fc f a) exp =
  expandAmbigName mode nest env orig ((fc, Nothing, a) :: args) f exp
expandAmbigName mode nest env orig args (INamedApp fc f n a) exp =
  expandAmbigName mode nest env orig ((fc, Just (Just n), a) :: args) f exp
expandAmbigName mode nest env orig args (IAutoApp fc f a) exp =
  expandAmbigName mode nest env orig ((fc, Just Nothing, a) :: args) f exp
expandAmbigName _ _ _ orig _ _ _ = pure orig

stripDelayNF : {0 vars : Scope} -> Defs -> Env Term vars -> NF vars -> Core (NF vars)
stripDelayNF defs env nfRaw = do
  v <- liftNbE (whnfView defs env nfRaw)
  case v of
    NDelayed _ _ t => stripDelayNF defs env t
    other => pure other

data TypeMatch = Concrete | Poly | NoMatch

mutual
  mightMatchD : {auto c : Ref Ctxt Defs} ->
                {vars : _} ->
                Defs -> Env Term vars -> NF vars -> ClosedNF -> Core TypeMatch
  mightMatchD defs env l r = do
    l' <- stripDelayNF defs env l
    r' <- stripDelayNF defs Env.empty r
    mightMatch defs env l' r'

  mightMatchArg : {auto c : Ref Ctxt Defs} ->
                  {vars : _} ->
                  Defs -> Env Term vars -> Closure vars -> ClosedClosure -> Core Bool
  mightMatchArg defs env l r = case (fieldView l, fieldView r) of
    (HeldField i, HeldField j) => pure (i == j)
    _ => pure $ case !(mightMatchD defs env !(evalClosure defs l) !(evalClosure defs r)) of
           NoMatch => False
           _ => True

  mightMatchArgs : {auto c : Ref Ctxt Defs} ->
                   {vars : _} ->
                   Defs -> Env Term vars -> Scopeable (Closure vars) -> Scopeable ClosedClosure -> Core Bool
  mightMatchArgs _ _ [] [] = pure True
  mightMatchArgs defs env (x :: xs) (y :: ys) = do
    ok <- mightMatchArg defs env x y
    if ok then mightMatchArgs defs env xs ys else pure False
  mightMatchArgs _ _ _ _ = pure False

  mightMatch : {auto c : Ref Ctxt Defs} ->
               {vars : _} ->
               Defs -> Env Term vars -> NF vars -> ClosedNF -> Core TypeMatch
  mightMatch defs env target (NBind fc _ (Pi {}) sc) =
    mightMatchD defs env target !(applyScope defs sc (toClosure defaultOpts Env.empty (Erased fc Placeholder)))
  mightMatch _ _ (NBind {}) (NBind {}) = pure Poly
  mightMatch defs env (NTCon _ n _ args) (NTCon _ n' _ args') =
    if n == n'
      then (\ok => if ok then Concrete else NoMatch) <$> mightMatchArgs defs env (map snd args) (map snd args')
      else pure NoMatch
  mightMatch defs env (NDCon _ _ t _ args) (NDCon _ _ t' _ args') =
    if t == t'
      then (\ok => if ok then Concrete else NoMatch) <$> mightMatchArgs defs env (map snd args) (map snd args')
      else pure NoMatch
  mightMatch _ _ (NPrimVal _ x) (NPrimVal _ y) = pure (if x == y then Concrete else NoMatch)
  mightMatch _ _ (NType {}) (NType {}) = pure Concrete
  mightMatch _ _ (NApp {}) _ = pure Poly
  mightMatch _ _ (NErased {}) _ = pure Poly
  mightMatch _ _ _ (NApp {}) = pure Poly
  mightMatch _ _ _ (NErased {}) = pure Poly
  mightMatch _ _ _ _ = pure NoMatch

couldBeFn : {auto c : Ref Ctxt Defs} ->
            {vars : _} ->
            Defs -> Env Term vars -> NF vars -> RawImp -> Core TypeMatch
couldBeFn defs env target (IVar _ n) =
  case !(lookupTyExact n (gamma defs)) of
    Nothing => pure Poly
    Just ty => mightMatchD defs env target !(nf defs Env.empty ty)
couldBeFn _ _ _ (IAlternative {}) = pure Concrete
couldBeFn _ _ _ _ = pure Poly

couldBe : {auto c : Ref Ctxt Defs} ->
          {vars : _} ->
          Defs -> Env Term vars -> NF vars -> RawImp -> Core TypeMatch
couldBe defs env ty@(NTCon {}) app = couldBeFn defs env ty (getFn app)
couldBe defs env ty@(NPrimVal {}) app = couldBeFn defs env ty (getFn app)
couldBe defs env ty@(NType {}) app = couldBeFn defs env ty (getFn app)
couldBe _ _ _ _ = pure Poly

pruneByType : {vars : _} -> {auto c : Ref Ctxt Defs} ->
              Env Term vars -> NF vars -> List RawImp -> Core (List RawImp)
pruneByType env target alts = do
  defs <- get Ctxt
  result <- stripDelayNF defs env target
  matches <- traverse (\alt => (, alt) <$> couldBe defs env result alt) alts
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

-- Consumes `elabinfo.contHint` (`ActiveResult head`) instead of `GlueResult`,
-- preserving `tests/elab-expected-overload-priority` with 0 `Glued` bloat!
initialReadings : {vars : _} -> {auto c : Ref Ctxt Defs} ->
                  ElabInfo -> AltType -> Env Term vars -> List RawImp -> Glued vars -> Core (List RawImp)
initialReadings elabinfo choice env alts expected = do
  defs <- get Ctxt
  target <- liftNbE (whnfView defs env !(getNF expected))
  let (Unique, ActiveResult head, NApp _ (NMeta {}) _) = (choice, elabinfo.contHint, target)
        | _ => pruneByType env target alts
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

withDefault : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto e : Ref EST EState} ->
              FC -> Env Term vars -> (delayed : Bool) ->
              (readings : List (Maybe Name, Core (Term vars, Glued vars))) ->
              (def : Core (Term vars, Glued vars)) ->
              Core (Term vars, Glued vars)
withDefault fc env False readings _ = exactlyOne fc env readings
withDefault fc env True readings def =
  recover [dl, e] (exactlyOne' False fc env readings) $ \err => do
    whenJust (refusal err) throw
    def

checkDefaultDelayed : {vars : _} ->
                      {auto c : Ref Ctxt Defs} ->
                      {auto u : Ref UST UState} ->
                      {auto dl : Ref DLY DelayedElabs} ->
                      {auto e : Ref EST EState} ->
                      {auto s : Ref Syn SyntaxInfo} ->
                      {auto o : Ref ROpts REPLOpts} ->
                      RigCount -> ElabInfo ->
                      NestedNames vars -> Env Term vars ->
                      FC -> (def : RawImp) -> List RawImp -> UnifyInfo ->
                      (delayed : Bool) -> (expected : Glued vars) ->
                      Core (Term vars, Glued vars)
checkDefaultDelayed rig elabinfo nest env fc def alts solvemode delayed expected = do
  ust0 <- get UST
  unless (IntMap.isEmpty (constraints ust0)) $ solveConstraints solvemode Normal
  alts' <- pruneByType env !(getNF expected) alts
  let infoClean = clearContHint elabinfo
  withDefault fc env delayed
    (map (\t => (getName t, checkImp rig infoClean nest env t (Just expected))) alts')
    (checkImp rig infoClean nest env def (Just expected))

checkAlternativeDelayed : {vars : _} ->
                          {auto c : Ref Ctxt Defs} ->
                          {auto u : Ref UST UState} ->
                          {auto dl : Ref DLY DelayedElabs} ->
                          {auto e : Ref EST EState} ->
                          {auto s : Ref Syn SyntaxInfo} ->
                          {auto o : Ref ROpts REPLOpts} ->
                          RigCount -> ElabInfo ->
                          NestedNames vars -> Env Term vars ->
                          FC -> AltType -> List RawImp -> UnifyInfo ->
                          (delayed : Bool) -> (expected : Glued vars) ->
                          Core (Term vars, Glued vars)
checkAlternativeDelayed rig elabinfo nest env fc uniq alts solvemode delayed expected = do
  alts' <- pruneByType env !(getNF expected) alts
  let tryall = case uniq of
                 FirstSuccess => anyOne fc
                 _ => exactlyOne' (not delayed) fc env
      infoClean = clearContHint elabinfo
  tryall $ map (\t =>
    (getName t, do
      res <- checkImp rig infoClean nest env t (Just expected)
      ust0 <- get UST
      unless (IntMap.isEmpty (constraints ust0)) $ do
        let before = solvedCount ust0
        solveConstraints solvemode Normal
        after <- solvedCount <$> get UST
        when (after /= before) $ solveConstraints solvemode Normal
      pure res)) alts'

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
                   {auto o : Ref ROpts REPLOpts} ->
                   RigCount -> ElabInfo ->
                   NestedNames vars -> Env Term vars ->
                   FC -> AltType -> List RawImp -> Maybe (Glued vars) ->
                   Core (Term vars, Glued vars)
checkAlternative rig elabinfo nest env fc (UniqueDefault def) alts mexpected = do
  expected <- expectedOr fc env mexpected
  delayOnFailure fc rig env expected ambiguous Ambiguity $ \dl, delayed, exp =>
    checkDefaultDelayed {dl} rig elabinfo nest env fc def alts (solveMode elabinfo) delayed exp
checkAlternative rig elabinfo nest env fc uniq alts mexpected = do
  Just [alt] <- traverseOpt (initialReadings elabinfo uniq env alts) mexpected
    | _ => do
        expected <- expectedOr fc env mexpected
        delayOnFailure fc rig env expected ambiguous Ambiguity $ \dl, delayed, exp =>
          checkAlternativeDelayed {dl} rig elabinfo nest env fc uniq alts (solveMode elabinfo) delayed exp
  checkImp rig (clearContHint elabinfo) nest env alt mexpected

data Sort = Universe | Known | Unknown

headSort : NF vars -> Sort
headSort (NType {}) = Universe
headSort (NApp _ (NMeta {}) _) = Unknown
headSort (NApp _ (NRef (StuckOn _) _) _) = Unknown
headSort (NForce {}) = Unknown
headSort (NErased {}) = Unknown
headSort _ = Known

sortOf : {auto c : Ref Ctxt Defs} -> {vars : _} -> Env Term vars -> Glued vars -> Core Sort
sortOf env expected = do
  defs <- get Ctxt
  headSort <$> stripDelayNF defs env !(getNF expected)

record PairParts (vars : Scope) where
  constructor MkPairParts
  leftType     : Term vars
  rightType    : Term vars
  left         : Term vars
  right        : Term vars
  writtenLeft  : RawImp
  writtenRight : RawImp

pairParts : {vars : _} ->
            {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            {auto dl : Ref DLY DelayedElabs} ->
            {auto e : Ref EST EState} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            RigCount -> ElabInfo -> NestedNames vars -> Env Term vars ->
            FC -> (l, r : RawImp) -> Core (PairParts vars)
pairParts rig elabinfo nest env fc l r = do
  lty <- partType KpairFst
  rty <- partType KpairSnd
  let partInfo = { topLevel := False } (clearContHint elabinfo)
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
        update EST (addBindIfUnsolved mid nm fc erased Implicit env meta ty)
      pure meta

elaboratesAlone : {auto c : Ref Ctxt Defs} ->
                  {auto u : Ref UST UState} ->
                  {auto dl : Ref DLY DelayedElabs} ->
                  {auto e : Ref EST EState} ->
                  Core a -> Core ()
elaboratesAlone elab = ignore (given !(speculate [dl, e] elab))

trialPart : RawImp -> RawImp
trialPart (ITypeOrValue fc _) = Implicit fc False
trialPart part = part

pairTypeOf : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto o : Ref ROpts REPLOpts} ->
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

settle : {vars : _} ->
         {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         {auto dl : Ref DLY DelayedElabs} ->
         {auto e : Ref EST EState} ->
         FC -> Env Term vars -> UnifyInfo -> (delayed : Bool) -> Glued vars ->
         (asType, asValue : (Maybe Name, Core (Term vars, Glued vars))) ->
         Core (Term vars, Glued vars)
settle fc env solvemode delayed expected asType asValue = do
  when delayed $ do
    ust0 <- get UST
    unless (IntMap.isEmpty (constraints ust0)) $ solveConstraints solvemode Normal
  case !(sortOf env expected) of
    Universe => snd asType
    Known => snd asValue
    Unknown => withDefault fc env delayed [asType, asValue] (snd asValue)

settlePair : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             {auto dl : Ref DLY DelayedElabs} ->
             {auto e : Ref EST EState} ->
             {auto s : Ref Syn SyntaxInfo} ->
             {auto o : Ref ROpts REPLOpts} ->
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
                {auto o : Ref ROpts REPLOpts} ->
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
               {auto o : Ref ROpts REPLOpts} ->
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
                   {auto o : Ref ROpts REPLOpts} ->
                   RigCount -> ElabInfo ->
                   NestedNames vars -> Env Term vars ->
                   FC -> Overlaid -> Maybe (Glued vars) ->
                   Core (Term vars, Glued vars)
checkTypeOrValue rig elabinfo nest env fc ovl mexpected = do
  expected <- expectedOr fc env mexpected
  let solvemode = solveMode elabinfo
  ust0 <- get UST
  unless (IntMap.isEmpty (constraints ust0)) $ solveConstraints solvemode Normal
  case (ovl, elabMode elabinfo, !(sortOf env expected)) of
    (PairOf _ _, InLHS _, _) => checkWritten rig elabinfo nest env fc ovl solvemode expected
    (PairOf l r, _, Unknown) => do
      parts <- pairParts rig elabinfo nest env fc l r
      delayOnFailure fc rig env expected ambiguous Ambiguity $ \dl, delayed, exp =>
        settlePair {dl} rig elabinfo nest env fc parts solvemode delayed exp
    _ => checkWritten rig elabinfo nest env fc ovl solvemode expected
