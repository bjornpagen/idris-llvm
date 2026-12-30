-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020, 2026 Edwin Brady, Bjorn Pagen
module Core.Normalise

import public Core.Normalise.Convert
import public Core.Normalise.Eval
import public Core.Normalise.Quote

import Core.Case.CaseTree
import Core.CompileExpr
import Core.Env
import Core.Name.Naturals
import Core.NbE
import Core.Normalise.Run
import Core.Value

import Data.List
import Libraries.Data.List.SizeOf

%default covering

------------------------------------------------------------------------------
-- First-order glued values (unified with W3.3a `SizeOf`/`Ix` & W3.4b `NbE`)
------------------------------------------------------------------------------

public export
data Glued : Scoped where
  ||| A term in its defining tail scope (`pref = []`, `shift = zero` for `gnf`;
  ||| `shift > 0` for `gnfTail` / `weakenGlued`), evaluated via `Whole` or
  ||| `Outer.Tail` and copied (`weakenNs`) only if `getTerm` is forced.
  GlueTerm    : {0 pref, tail : Scope} -> (0 same : pref ++ tail = vars) ->
                (shift : SizeOf pref) -> Env Term vars -> Term tail -> Glued vars
  ||| A closed type with leading `Pi`s instantiated to arguments.
  GlueClosed  : Env Term vars -> List (Term vars) -> ClosedTerm -> Glued vars
  GlueType    : FC -> Name -> Glued vars
  GlueErased  : FC -> Glued vars
  GlueNF      : Env Term vars -> NF vars -> Glued vars
  GlueClosure : Env Term vars -> Closure vars -> Glued vars

export
useVarsClosed : {0 vs : Scope} -> List (Term vs) -> ClosedTerm -> Term vs
useVarsClosed = go zero []
  where
    isConverted : Int -> List Bool -> Bool
    isConverted _ [] = False
    isConverted i (b :: bs) = if i <= 0 then b else isConverted (i - 1) bs

    markLets : {0 ws : Scope} -> List Bool -> Term ws -> Term ws
    markLets marks tm =
      if not (any id marks)
         then tm
         else fromMaybe tm (mapTermOpt step tm)
      where
        step : {0 ext : Scope} -> SizeOf ext -> Term (ext ++ ws) -> Maybe (Term (ext ++ ws))
        step ext (Local fc (Just False) ix) =
          let depth = ext.sizeInt
          in if ix.unIx >= depth && isConverted (ix.unIx - depth) marks
                then Just (Local fc (Just True) ix)
                else Nothing
        step _ _ = Nothing

    go : {0 bound : Scope} -> SizeOf bound -> List Bool -> List (Term vs) -> Term bound -> Term (bound ++ vs)
    go sz marks (a :: as) (Bind fc x (Pi loc q _ ty) sc) =
      Bind fc x (Let loc q (weakenNs sz a) (markLets marks (embed ty)))
                (go (suc sz) (True :: marks) as sc)
    go sz marks args@(_ :: _) (Bind fc x b@(Let {}) sc) =
      Bind fc x (map (markLets marks) (scopeBinder RenEmbed b))
                (go (suc sz) (False :: marks) args sc)
    go _ marks _ tm = markLets marks (embed tm)

export
isFromTerm : Glued vars -> Bool
isFromTerm (GlueTerm {}) = True
isFromTerm (GlueType {}) = True
isFromTerm (GlueErased {}) = True
isFromTerm _ = False

export
getTermNbE : {0 vars : Scope} -> Defs -> Glued vars -> NbE (Term vars)
getTermNbE _ (GlueTerm {pref = []} Refl _ _ tm) = pure tm
getTermNbE _ (GlueTerm same shift _ tm) = pure (rewrite sym same in weakenNs shift tm)
getTermNbE _ (GlueClosed _ args tm) = pure (useVarsClosed args tm)
getTermNbE _ (GlueType loc u) = pure (TType loc u)
getTermNbE _ (GlueErased loc) = pure (Erased loc Placeholder)
getTermNbE defs (GlueNF env v) = quoteAtNbE ReturnsReducing defs env (sharingItsLets v)
getTermNbE defs (GlueClosure env clos) = quoteAtNbE ReturnsReducing defs env (sharingItsLets clos)

export
getNFNbE : {0 vars : Scope} -> Defs -> Glued vars -> NbE (NF vars)
getNFNbE defs (GlueTerm {pref = []} Refl _ env tm) =
  nfGlued defs env tm >>= forceWHNF defs defaultOpts ReturnsEvery env
getNFNbE defs (GlueTerm same shift env tm) = nfTailNbE defs same shift env tm
getNFNbE defs (GlueClosed env args tm) = nfClosedWithNbE defs env args tm
getNFNbE _ (GlueType loc u) = pure (NType loc u)
getNFNbE _ (GlueErased loc) = pure (NErased loc Placeholder)
getNFNbE defs (GlueNF env v) = forceWHNF defs defaultOpts ReturnsEvery env v
getNFNbE defs (GlueClosure env clos) =
  evalClosureGlued ReturnsEvery defs clos >>= forceWHNF defs defaultOpts ReturnsEvery env

export %inline
getTermIn : {0 vars : Scope} -> Defs -> Glued vars -> Core (Term vars)
getTermIn defs g = liftNbE (getTermNbE defs g)

export %inline
getNFIn : {0 vars : Scope} -> Defs -> Glued vars -> Core (NF vars)
getNFIn defs g = liftNbE (getNFNbE defs g)

export
getTerm : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Glued vars -> Core (Term vars)
getTerm (GlueTerm {pref = []} Refl _ _ tm) = pure tm
getTerm (GlueTerm same shift _ tm) = pure (rewrite sym same in weakenNs shift tm)
getTerm (GlueClosed _ args tm) = pure (useVarsClosed args tm)
getTerm (GlueType loc u) = pure (TType loc u)
getTerm (GlueErased loc) = pure (Erased loc Placeholder)
getTerm g = do defs <- get Ctxt; liftNbE (getTermNbE defs g)

export
getNF : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} -> Glued vars -> Core (NF vars)
getNF (GlueType loc u) = pure (NType loc u)
getNF (GlueErased loc) = pure (NErased loc Placeholder)
getNF (GlueNF _ v@(NBind {})) = pure v
getNF (GlueNF _ v@(NTCon {})) = pure v
getNF (GlueNF _ v@(NDCon {})) = pure v
getNF (GlueNF _ v@(NType {})) = pure v
getNF (GlueNF _ v@(NPrimVal {})) = pure v
getNF g = do defs <- get Ctxt; liftNbE (getNFNbE defs g)

export %inline
gnf : {0 vars : Scope} -> Env Term vars -> Term vars -> Glued vars
gnf env tm = GlueTerm {pref = []} Refl zero env tm

export %inline
gnfTail : {0 pref, tail, vars : Scope} ->
          (0 same : pref ++ tail = vars) -> SizeOf pref ->
          Env Term vars -> Term tail -> Glued vars
gnfTail = GlueTerm

export
gnfLocal : {0 vars : Scope} -> Var vars -> Env Term vars -> Glued vars
gnfLocal v env = case getBinderTail v env of
  Just (MkBinderTail same shift b _) => GlueTerm same shift env (binderType b)
  Nothing => GlueErased EmptyFC

export
weakenGlued : {auto c : Ref Ctxt Defs} ->
              {0 ext, vars : Scope} ->
              SizeOf ext -> Env Term (ext ++ vars) -> Glued vars ->
              Core (Glued (ext ++ vars))
weakenGlued {ext} sz env' (GlueTerm {pref} {tail} same shift _ tm) =
  pure (GlueTerm {pref = ext ++ pref} {tail}
                 (trans (sym (appendAssociative ext pref tail)) (cong (ext ++) same))
                 (sz + shift) env' tm)
weakenGlued sz env' (GlueClosed _ args tm) =
  pure (GlueClosed env' (map (weakenNs sz) args) tm)
weakenGlued _ _ (GlueType loc u) = pure (GlueType loc u)
weakenGlued _ _ (GlueErased loc) = pure (GlueErased loc)
weakenGlued {ext} sz env' g =
  GlueTerm {pref = ext} Refl sz env' <$> getTerm g

export
gType : FC -> Name -> Glued vars
gType = GlueType

export
gErased : FC -> Glued vars
gErased = GlueErased

export
glueBack : {0 vars : Scope} -> Env Term vars -> NF vars -> Glued vars
glueBack = GlueNF

export %inline
normaliseNbE : {0 free : Scope} -> Defs -> Env Term free -> Term free -> NbE (Term free)
normaliseNbE defs env tm = quoteAtNbE ReturnsEvery defs env !(nfGlued defs env tm)

export %inline
normaliseOptsNbE : {0 free : Scope} -> Evaluation -> Defs -> Env Term free -> Term free -> NbE (Term free)
normaliseOptsNbE opts defs env tm = quoteAtNbE ReturnsEvery defs env !(nfGluedAt opts ReturnsEvery defs env tm)

export %inline
normalise : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
            Defs -> Env Term free -> Term free -> Core (Term free)
normalise defs env tm = liftNbE (normaliseNbE defs env tm)

export %inline
normaliseOpts : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
                Evaluation -> Defs -> Env Term free -> Term free -> Core (Term free)
normaliseOpts opts defs env tm = liftNbE (normaliseOptsNbE opts defs env tm)

export
normaliseHoles : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
                 Defs -> Env Term free -> Term free -> Core (Term free)
normaliseHoles = normaliseOpts withHoles

export
fillHoles : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
            Defs -> Env Term free -> Term free -> Core (Term free)
fillHoles defs env tm =
  if foldMetas (\_, _, _ => True) False tm then normaliseHoles defs env tm else pure tm

export
normaliseArgHoles : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
                    Defs -> Env Term free -> Term free -> Core (Term free)
normaliseArgHoles = normaliseOpts withArgHoles

export
normaliseScope : {auto c : Ref Ctxt Defs} -> {0 free : Scope} ->
                 Defs -> Env Term free -> Term free -> Core (Term free)
normaliseScope defs env (Bind fc n b sc) =
  pure $ Bind fc n b !(normaliseScope defs (b :: env) sc)
normaliseScope defs env tm = normalise defs env tm

public export
record Parameter (vars : Scope) where
  constructor MkParameter
  loc : FC
  name : Name
  binder : Binder (Closure vars)

export
telescopeNbE : {0 vars : Scope} ->
               (stands : FC -> Name -> Term vars) -> Defs -> Env Term vars -> NF vars ->
               NbE (List (Parameter vars), NF vars)
telescopeNbE stands defs env ty0 = do
  ty <- forceWHNF defs defaultOpts ReturnsEvery env ty0
  case ty of
    NBind fc x b@(Pi {}) sc => do
      next <- applyScopeGlued ReturnsEvery defs sc (toClosure defaultOpts env (stands fc x))
      (params, ret) <- telescopeNbE stands defs env next
      pure (MkParameter fc x b :: params, ret)
    ret => pure ([], ret)

export %inline
telescope : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
            (stands : FC -> Name -> Term vars) -> Defs -> Env Term vars -> NF vars ->
            Core (List (Parameter vars), NF vars)
telescope stands defs env ty = liftNbE (telescopeNbE stands defs env ty)

export
signature : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
            Defs -> Env Term vars -> NF vars -> Core (List (Parameter vars), NF vars)
signature = telescope (\fc, _ => Erased fc Placeholder)

export
getArity : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
           Defs -> Env Term vars -> Term vars -> Core Nat
getArity defs env tm = length . fst <$> signature defs env !(nf defs env tm)

replace' : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
           LookupScope -> Maybe (Var vars) -> Int -> Defs -> Env Term vars ->
           (lhs : NF vars) -> (parg : Term vars) -> (exp : NF vars) ->
           Core (Term vars)
replace' scope witness tmpi defs env lhs parg tm0 = do
  tm <- liftNbE (forceWHNF defs defaultOpts scope env tm0)
  same <- case scope of
            ReturnsEvery => convert defs env lhs tm
            ReturnsReducing => convertCleared defs env lhs tm
  if same then pure parg else repSub tm
  where
    repArg : Closure vars -> Core (Term vars)
    repArg c = case (fieldView c, lhs) of
      (HeldField _, NApp {}) => readBack
      (HeldField _, NTCon {}) => readBack
      (HeldField _, NPrimVal {}) => readBack
      (HeldField _, NType {}) => readBack
      _ => replace' scope witness tmpi defs env lhs parg !(evalClosureWith scope defs c)
      where
        readBack : Core (Term vars)
        readBack = quoteCleared defs env c

    repApply : Term vars -> (FC, Closure vars) -> Core (Term vars)
    repApply f (fc, arg) = do
      a <- repArg arg
      let unchanged = App fc f a
      let Just w = witness | _ => pure unchanged
      let Local _ _ i = parg | _ => pure unchanged
      let App _ (App _ (Ref _ (DataCon _ _) n) _) (Local _ _ j) = a
        | _ => pure unchanged
      True <- pure (i == j && !(getFullName n) == NS builtinNS (knownUN KRefl))
        | _ => pure unchanged
      let (Ref _ _ fn, args) = getFnArgs f | _ => pure unchanged
      Just ty <- lookupTyExact fn (gamma defs) | _ => pure unchanged
      NBind _ _ (Pi _ _ _ domain) _ <- nfWith scope defs env (useVarsClosed args ty)
        | _ => pure unchanged
      want <- evalClosureWith scope defs domain
      given <- nfWith scope defs env !(getTermIn defs (gnfLocal w env))
      fits <- case scope of
                ReturnsEvery => convert defs env want given
                ReturnsReducing => convertCleared defs env want given
      pure (if fits then App fc f (Local fc (Just False) w.varIx) else unchanged)

    repSub : NF vars -> Core (Term vars)
    repSub (NBind fc x b scfn) = do
      b' <- traverse (\c => repSub !(evalClosureWith scope defs c)) b
      let x' = MN (known Ktmp) tmpi
      sc' <- replace' scope witness (tmpi + 1) defs env lhs parg
                      !(applyScopeWith scope defs scfn (toClosure defaultOpts env (Ref fc Bound x')))
      pure (Bind fc x b' (refsToLocals (Add x x' None) sc'))
    repSub (NApp fc hd []) = quoteCleared defs env (NApp fc hd [])
    repSub (NApp fc hd args) =
      foldlC repApply !(replace' scope witness tmpi defs env lhs parg (NApp fc hd [])) args
    repSub vg@(VGlue {}) =
      repSub !(liftNbE (forceWHNF defs defaultOpts scope env vg))
    repSub (NDCon fc n t a args) = foldlC repApply (Ref fc (DataCon t a) n) args
    repSub (NTCon fc n a args) = foldlC repApply (Ref fc (TyCon a) n) args
    repSub (NAs fc s a p) = As fc s <$> repSub a <*> repSub p
    repSub (NDelayed fc r tm) = TDelayed fc r <$> repSub tm
    repSub (NDelay fc r ty tm) =
      TDelay fc r <$> replace' scope witness tmpi defs env lhs parg !(evalClosureWith scope defs ty)
                  <*> replace' scope witness tmpi defs env lhs parg !(evalClosureWith scope defs tm)
    repSub (NForce fc r tm args) = do
      args' <- traverse (traversePair repArg) args
      tm' <- repSub tm
      pure $ applyStackWithFC (TForce fc r tm') args'
    repSub (NErased fc (Dotted t)) = Erased fc . Dotted <$> repSub t
    repSub tm = quoteCleared defs env tm

export
replaceWith : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
              LookupScope -> Maybe (Var vars) -> Defs -> Env Term vars ->
              (orig : NF vars) -> (new : Term vars) -> (tm : NF vars) ->
              Core (Term vars)
replaceWith scope witness = replace' scope witness 0

export
replace : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
          Defs -> Env Term vars ->
          (orig : NF vars) -> (new : Term vars) -> (tm : NF vars) ->
          Core (Term vars)
replace = replaceWith ReturnsEvery Nothing

data FnUse = ToInteger Name | AnyOther

functionsOf : Term ws -> List FnUse
functionsOf (App _ (Ref _ Func n) (PrimVal _ (BI _))) = [ToInteger n]
functionsOf (Ref _ Func _) = [AnyOther]
functionsOf (Meta _ _ _ args) = concatMap functionsOf args
functionsOf (Bind _ _ b sc) = concatMap functionsOf b ++ functionsOf sc
functionsOf (App _ f a) = functionsOf f ++ functionsOf a
functionsOf (As _ _ a p) = functionsOf a ++ functionsOf p
functionsOf (TDelayed _ _ t) = functionsOf t
functionsOf (TDelay _ _ ty t) = functionsOf ty ++ functionsOf t
functionsOf (TForce _ _ t) = functionsOf t
functionsOf (Erased _ (Dotted t)) = functionsOf t
functionsOf _ = []

makerOfNbE : Defs -> FnUse -> NbE (Maybe NaturalMaker)
makerOfNbE defs (ToInteger n) =
  pure (literalMaker n (naturalOf (maybe [] flags !(lookupCtxtNbE (lookupReturns defs.gamma) n defs.gamma))))
makerOfNbE _ AnyOther = pure Nothing

export
literalMakers : Defs -> Term vs -> Core (List NaturalMaker)
literalMakers defs tm = liftNbE (catMaybes <$> traverse (makerOfNbE defs) (functionsOf tm))

literalMakerIn : Defs -> Term vs -> Core (Maybe NaturalMaker)
literalMakerIn defs (App _ (Ref _ Func n) (PrimVal _ (BI _))) = liftNbE (makerOfNbE defs (ToInteger n))
literalMakerIn _ _ = pure Nothing

export
presentedTerm : Defs -> Term vs -> Core (Term vs)
presentedTerm defs t = case !(literalMakerIn defs t) of
  Just m => pure (presentNatural [m] t)
  Nothing => pure t

export
literalCountIn : Defs -> Term vs -> Core (Maybe (NaturalMaker, Integer))
literalCountIn defs t = case !(literalMakerIn defs t) of
  Just m => pure ((\i => (m, i)) <$> literalCount [m] t)
  Nothing => pure Nothing

export
naturalTypeIn : Defs -> GlobalDef -> NbE Bool
naturalTypeIn defs gdef = do
  let TCon _ _ _ _ _ (Just [one, other]) _ = definition gdef
    | _ => pure False
  c1 <- lookupCtxtNbE (lookupReturns defs.gamma) one defs.gamma
  c2 <- lookupCtxtNbE (lookupReturns defs.gamma) other defs.gamma
  pure (flagged c1 && flagged c2)
  where
    natural : DefFlag -> Bool
    natural (ConType ZERO) = True
    natural (ConType SUCC) = True
    natural _ = False

    flagged : Maybe GlobalDef -> Bool
    flagged (Just con) = any natural con.flags
    flagged Nothing = False

export
naturalType : {auto c : Ref Ctxt Defs} -> GlobalDef -> Core Bool
naturalType gdef = do defs <- get Ctxt; liftNbE (naturalTypeIn defs gdef)

public export
data LiteralForm = AsWritten | AsCount | Built

export
literalFormOf : {auto c : Ref Ctxt Defs} -> NF vs -> Core LiteralForm
literalFormOf (NPrimVal _ (PrT _)) = pure AsWritten
literalFormOf (NTCon _ tn _ _) = do
  defs <- get Ctxt
  liftNbE $ do
    Just gdef <- lookupCtxtNbE (lookupReturns defs.gamma) tn defs.gamma
      | Nothing => pure Built
    pure (if !(naturalTypeIn defs gdef) then AsCount else Built)
literalFormOf _ = pure Built

normalisePrimsIn : {0 vs : Scope} ->
                   Defs -> List Name ->
                   (arg -> Maybe Constant) ->
                   Name -> List arg -> Term vs -> Env Term vs ->
                   NbE (Maybe (Term vs))
normalisePrimsIn defs prims viewConstant n args tm env = do
  let Just _ = last' args >>= viewConstant
    | _ => pure Nothing
  True <- isPrimName prims <$> fullNameNbE defs.gamma n
    | False => pure Nothing
  let (_, ty :: _ :: _) = getFnArgs tm
    | _ => pure Nothing
  tyNF <- forceWHNF defs defaultOpts ReturnsEvery env !(nfGlued defs env ty)
  form <- case tyNF of
    NPrimVal _ (PrT _) => pure AsWritten
    NTCon _ tn _ _ => do
      Just gdef <- lookupCtxtNbE (lookupReturns defs.gamma) tn defs.gamma
        | Nothing => pure Built
      pure (if !(naturalTypeIn defs gdef) then AsCount else Built)
    _ => pure Built
  case form of
    Built => pure Nothing
    AsWritten => readLiteral (const True)
    AsCount => readLiteral (isJust . countedOf)
  where
    allNbE : (a -> NbE Bool) -> List a -> NbE Bool
    allNbE _ [] = pure True
    allNbE p (x :: xs) = if !(p x) then allNbE p xs else pure False

    readLiteral : (NF vs -> Bool) -> NbE (Maybe (Term vs))
    readLiteral compact = do
      v <- nfOptsNbE ({ running := RunsSharedPrimitives } defaultOpts) defs env tm
      let True = compact v | False => pure Nothing
      tm' <- quoteAtNbE ReturnsEvery defs env v
      ok <- allNbE (\u => isJust <$> makerOfNbE defs u) (functionsOf tm')
      pure (toMaybe ok tm')

export
normalisePrims : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} ->
                 (arg -> Maybe Constant) ->
                 Name -> List arg -> Term vs -> Env Term vs ->
                 Core (Maybe (Term vs))
normalisePrims viewConstant n args tm env = do
  defs <- get Ctxt
  prims <- primNamesToList <$> getPrimitiveNames
  liftNbE (normalisePrimsIn defs prims viewConstant n args tm env)

export
settleLiterals : {auto c : Ref Ctxt Defs} -> {0 vs : Scope} -> Env Term vs -> Term vs -> Core (Term vs)
settleLiterals env root = do
  defs <- get Ctxt
  prims <- primNamesToList <$> getPrimitiveNames
  liftNbE (go defs prims env root)
  where
    go : {0 ws : Scope} -> Defs -> List Name -> Env Term ws -> Term ws -> NbE (Term ws)
    go defs prims e (Bind fc x b sc) = do
      b' <- traverse (go defs prims e) b
      Bind fc x b' <$> go defs prims (b' :: e) sc
    go defs prims e tm@(App _ _ _) = do
      let (f, args) = spine [] tm
      settled <- case (f, args) of
        (Ref _ Func n, _ :: _ :: _) =>
          normalisePrimsIn defs prims (constantOf . snd) n args tm e
        _ => pure Nothing
      case settled of
        Just v => pure v
        Nothing => applyStackWithFC <$> go defs prims e f
                                    <*> traverse (\(fc, a) => (fc,) <$> go defs prims e a) args
      where
        spine : List (FC, Term ws) -> Term ws -> (Term ws, List (FC, Term ws))
        spine acc (App fc g a) = spine ((fc, a) :: acc) g
        spine acc t = (t, acc)

        constantOf : Term ws -> Maybe Constant
        constantOf (PrimVal _ c) = Just c
        constantOf _ = Nothing
    go defs prims e (As fc s a p) = As fc s <$> go defs prims e a <*> go defs prims e p
    go defs prims e (TDelayed fc r t) = TDelayed fc r <$> go defs prims e t
    go defs prims e (TDelay fc r ty t) = TDelay fc r <$> go defs prims e ty <*> go defs prims e t
    go defs prims e (TForce fc r t) = TForce fc r <$> go defs prims e t
    go _ _ _ tm = pure tm

------------------------------------------------------------------------------
-- Primitive types, Pi-spine stepping, and solved-meta expansion
------------------------------------------------------------------------------

export total
primValType : FC -> Constant -> Term vars
primValType fc x = maybe (TType fc (MN (known Ktop) 0)) (PrimVal fc . PrT) (primType x)

export
applyPiArgs : {auto c : Ref Ctxt Defs} -> {vars : Scope} ->
              FC -> Defs -> Env Term vars -> NF vars -> List (Term vars) ->
              Core (NF vars)
applyPiArgs _ _ _ ty [] = pure ty
applyPiArgs fc defs env ty0 (a :: as) = do
  ty <- liftNbE (forceWHNF defs defaultOpts ReturnsEvery env ty0)
  case ty of
    NBind _ _ (Pi {}) sc => do
      chargeWork defs.gamma.sessionTrace { spineTraversals $= S }
      applyPiArgs fc defs env !(applyScope defs sc (toClosure defaultOpts env a)) as
    _ => throw (NotFunctionType fc env !(quoteCleared defs env ty))

export
metaSolution : {auto c : Ref Ctxt Defs} -> Def -> Core (Maybe ClosedTerm)
metaSolution (PMDef _ [] body) = do
  STerm _ fn <- treeOf body | _ => pure Nothing
  pure (Just fn)
metaSolution _ = pure Nothing

data MetaSpine : Scope -> Scoped where
  Solved : MetaSpine [] vars
  Supplied : Term vars -> MetaSpine ds vars -> MetaSpine (n :: ds) vars
  SolutionLet : Term ds -> MetaSpine ds vars -> MetaSpine (n :: ds) vars

bindings : MetaSpine ds vars -> SubstEnv ds vars
bindings Solved = Subst.empty
bindings (Supplied arg rest) = arg :: bindings rest
bindings (SolutionLet val rest) =
  let env = bindings rest in instantiateAll env val :: env

export
expandMeta : FC -> ClosedTerm -> List (Term vars) -> Term vars
expandMeta fc fn args = enter Solved fn args
  where
    peelAt : {0 ds : Scope} -> MetaSpine ds vars -> FC -> Maybe Bool -> Int -> List (Term vars) -> Term vars
    peelAt (Supplied a _) _ _ 0 as = apply fc a as
    peelAt (SolutionLet val sp) _ _ 0 as = enter sp val as
    peelAt (Supplied _ sp) l r k as = peelAt sp l r (k - 1) as
    peelAt (SolutionLet _ sp) l r k as = peelAt sp l r (k - 1) as
    peelAt Solved l r k as = apply fc (Local l r (MkIx k)) as

    enter : {0 ds : Scope} -> MetaSpine ds vars -> Term ds -> List (Term vars) -> Term vars
    enter sp (Bind _ _ (Lam {}) sc) (a :: as) = enter (Supplied a sp) sc as
    enter sp (Bind _ _ (Let _ _ val _) sc) as = enter (SolutionLet val sp) sc as
    enter sp (Local l r ix) as = if ix.unIx >= 0 then peelAt sp l r ix.unIx as else apply fc (Local l r ix) as
    enter sp rhs as = apply fc (instantiateAll (bindings sp) rhs) as

export
unlisted : {auto c : Ref Ctxt Defs} -> NameType -> Name -> Core (Maybe ClosedTerm)
unlisted Func n@(NS _ (MN _ _)) = do
  Just gdef <- lookupCtxtExact n (gamma !(get Ctxt)) | _ => pure Nothing
  let Erased {} = gdef.type | _ => pure Nothing
  metaSolution (definition gdef)
unlisted _ _ = pure Nothing
