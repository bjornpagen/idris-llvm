-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Idris.Resugar

import Core.Env

import Idris.Syntax

import TTImp.TTImp
import TTImp.Unelab
import TTImp.Utils

import Data.String

%default covering

-- Convert checked terms back to source syntax. Note that this is entirely
-- for readability therefore there is NO GUARANTEE that the result will
-- type check (in fact it probably won't due to tidying up names for
-- readability).

unbracketApp : PTerm' nm -> PTerm' nm
unbracketApp (PBracketed _ tm@(PApp {})) = tm
unbracketApp tm = tm

||| A name spelled as source is read: a machine or displayed name by the text
||| it shows, a block by its owner. Namespaces are kept.
shownName : {auto c : Ref Ctxt Defs} -> Name -> Core Name
shownName nm = case nm of
  PV n _     => pure n
  -- Some of these may be "_" so we use `userNameOf`
  MN n _     => pure (UN $ userNameOf n)
  DN n _     => pure (UN $ userNameOf n)
  NS ns n    => NS ns <$> shownName n
  Nested _ n => shownName n
  UN n       => pure (UN n)
  _          => UN <$> (prettyName nm >>= internUserName)

-- Every reference of a resugared term is made here, so that no name in it
-- is left to be cleaned up afterwards.
shownRef : {auto c : Ref Ctxt Defs} -> FC -> KindedName -> Core IPTerm
shownRef fc (MkKindedName nt fn nm) = PRef fc . MkKindedName nt fn <$> shownName nm

boundRef : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core IPTerm
boundRef fc n = shownRef fc (MkKindedName (Just Bound) n n)

||| The name a function type shows for its argument: none for a constraint's.
shownBinder : {auto c : Ref Ctxt Defs} -> PiInfo IPTerm -> Maybe Name -> Core (Maybe Name)
shownBinder _ Nothing = pure Nothing
shownBinder AutoImplicit (Just (UN (Basic i)))
    = pure $ if i == known K__con then Nothing else Just (UN (Basic i))
shownBinder _ (Just nm) = Just <$> shownName nm

isInfix : {auto c : Ref Ctxt Defs} ->
          {auto s : Ref Syn SyntaxInfo} ->
          KindedName -> Core Bool
isInfix kn = any ((/= Prefix) . fix . snd) <$> getFixityInfo (rawName kn)

mkOp : {auto c : Ref Ctxt Defs} ->
       {auto s : Ref Syn SyntaxInfo} ->
       IPTerm -> Core IPTerm
mkOp tm@(PApp fc (PApp _ (PRef opFC kn) x) y)
  = do let op = if isOpName (rawName kn) then OpSymbols kn else Backticked kn
       pure $ if !(isInfix kn)
         then POp fc (MkFCVal opFC $ NoBinder (unbracketApp x)) (MkFCVal opFC op) (unbracketApp y)
         else tm
mkOp tm@(PApp fc (PRef opFC kn) x)
  = pure $ if !(isInfix kn)
      then PSectionR fc (unbracketApp x) (MkFCVal opFC $ OpSymbols kn)
      else tm
mkOp tm = pure tm

addBracket : FC -> PTerm' nm -> PTerm' nm
addBracket fc tm = if needed tm then PBracketed fc tm else tm
  where
    needed : PTerm' nm -> Bool
    needed (PBracketed {}) = False
    needed (PRef {}) = False
    needed (PPair {}) = False
    needed (PDPair {}) = False
    needed (PUnit {}) = False
    needed (PComprehension {}) = False
    needed (PList {}) = False
    needed (PSnocList {}) = False
    needed (PRange {}) = False
    needed (PRangeStream {}) = False
    needed (PPrimVal {}) = False
    needed (PIdiom {}) = False
    needed (PBang {}) = False
    needed tm = True

bracket : {auto c : Ref Ctxt Defs} ->
          {auto s : Ref Syn SyntaxInfo} ->
          (outer : Nat) -> (inner : Nat) ->
          IPTerm -> Core IPTerm
bracket outer inner tm
    = do tm <- mkOp tm
         if outer > inner
            then pure (addBracket emptyFC tm)
            else pure tm

startPrec : Nat
startPrec = 0

tyPrec : Nat
tyPrec = 1

appPrec : Nat
appPrec = 999

argPrec : Nat
argPrec = 1000

unbracket : PTerm' nm -> PTerm' nm
unbracket (PBracketed _ tm) = tm
unbracket tm = tm

||| Attempt to extract a constant natural number
extractNat : Nat -> IPTerm -> Maybe Nat
extractNat acc tm = case tm of
  PRef _ (MkKindedName _ (NS ns (UN (Basic n))) rn) =>
    do guard (n == known KZ)
       guard (ns == typesNS || ns == preludeNS)
       pure acc
  PApp _ (PRef _ (MkKindedName _ (NS ns (UN (Basic n))) rn)) k => case knownOf n of
    Just KS => do guard (ns == typesNS || ns == preludeNS)
                  extractNat (1 + acc) k
    Just KfromInteger => extractNat acc k
    _ => Nothing
  PPrimVal _ (BI n) => do guard (0 <= n)
                          pure (acc + integerToNat n)
  PBracketed _ k    => extractNat acc k
  _                 => Nothing

||| Attempt to extract a constant integer
extractInteger : IPTerm -> Maybe Integer
extractInteger tm = case tm of
  PApp _ (PRef _ (MkKindedName _ (NS ns (UN (Basic n))) rn)) k => case knownOf n of
    Just KfromInteger => extractInteger k
    Just Knegate      => negate <$> extractInteger k
    _ => Nothing
  PPrimVal _ (BI i) => pure i
  PBracketed _ t    => extractInteger t
  _                 => Nothing

||| Attempt to extract a constant double
extractDouble : IPTerm -> Maybe Double
extractDouble tm = case tm of
  PApp _ (PRef _ (MkKindedName _ (NS ns (UN (Basic n))) rn)) k => case knownOf n of
    Just KfromDouble => extractDouble k
    Just Knegate     => negate <$> extractDouble k
    _ => Nothing
  PPrimVal _ (Db d) => pure d
  PBracketed _ t    => extractDouble t
  _                 => Nothing

||| Put the special names of primitive operations (+, *, ++, etc.) back as syntax.
||| Returns `Nothing` in case there was nothing to resugar.
sugarPrimAppM : {auto c : Ref Ctxt Defs} ->
                IPTerm -> Core (Maybe IPTerm)
sugarPrimAppM (PApp fc (PApp fc' (PRef opFC (MkKindedName nt (UN $ Basic n) rn)) l) r) = do
  defs <- get Ctxt
  case definition <$> !(lookupCtxtExact rn defs.gamma) of
      Just (Builtin {arity=2} f) =>
         do nm' <- UN . Basic <$> intern (show @{Sugared} f)
            let l'  = (MkFCVal fc' $ NoBinder l)
                op' = (MkFCVal opFC (OpSymbols $ (MkKindedName nt nm' nm')))
            log "resugar.var" 80
                  "Resugaring primitive op \{show n} to \{show nm'}"
            pure . Just $ POp fc l' op' r
      _ => pure Nothing
sugarPrimAppM _ = pure Nothing

sugarPrimApp : {auto c : Ref Ctxt Defs} ->
               IPTerm -> Core IPTerm
sugarPrimApp tm = pure $ fromMaybe tm !(sugarPrimAppM tm)

mutual
  ||| Put the special names (Nil, ::, Pair, Z, S, etc) back as syntax
  ||| Returns `Nothing` in case there was nothing to resugar.
  sugarAppM : IPTerm -> Maybe IPTerm
  sugarAppM (PApp fc (PApp _ (PApp _ (PRef opFC (MkKindedName nt (NS ns nm) rn)) l) m) r) =
    case knownRoot nm of
      Just KrangeFromThenTo => pure $ PRange fc (unbracket l) (Just $ unbracket m) (unbracket r)
      _ => Nothing
  sugarAppM (PApp fc (PApp _ (PRef opFC (MkKindedName nt (NS ns nm) rn)) l) r) =
    if builtinNS == ns then
      case knownRoot nm of
        Just KPair      => pure $ PPair fc (unbracket l) (unbracket r)
        Just KMkPair    => pure $ PPair fc (unbracket l) (unbracket r)
        Just KEqual     => pure $ PEq fc (unbracket l) (unbracket r)
        Just KHomoEq    => pure $ PEq fc (unbracket l) (unbracket r)
        Just KHeteroEq  => pure $ PEq fc (unbracket l) (unbracket r)
        _               => Nothing
    else if dpairNS == ns then
      case knownRoot nm of
        Just KDPair  => case unbracket r of
          PLam _ _ _ n _ r' => pure $ PDPair fc opFC n (unbracket l) (unbracket r')
          _                 => Nothing
        Just KMkDPair => pure $ PDPair fc opFC (unbracket l) (PImplicit opFC) (unbracket r)
        _                 => Nothing
    else
      case knownRoot nm of
        Just KCons => case sugarApp (unbracket r) of
          PList fc nilFC xs => pure $ PList fc nilFC ((opFC, unbracketApp l) :: xs)
          _ => Nothing
        Just KSnoc => case sugarApp (unbracket l) of
          PSnocList fc nilFC xs => pure $ PSnocList fc nilFC
                                            (xs :< (opFC, unbracketApp r))
          _ => Nothing
        Just KrangeFromTo => pure $ PRange fc (unbracket l) Nothing (unbracket r)
        Just KrangeFromThen => pure $ PRangeStream fc (unbracket l) (Just $ unbracket r)
        _    => Nothing
  sugarAppM tm =
  -- refolding natural numbers if the expression is a constant
    let Nothing = extractNat 0 tm
          | Just k => pure $ PPrimVal (getPTermLoc tm) (BI (cast k))
        Nothing = extractInteger tm
          | Just k => pure $ PPrimVal (getPTermLoc tm) (BI k)
        Nothing = extractDouble tm
          | Just d => pure $ PPrimVal (getPTermLoc tm) (Db d)
    in case tm of
        PRef fc (MkKindedName nt (NS ns nm) rn) =>
          if builtinNS == ns
             then case knownRoot nm of
               Just KUnit   => pure $ PUnit fc
               Just KMkUnit => pure $ PUnit fc
               _           => Nothing
             else case knownRoot nm of
               Just KNil => pure $ PList fc fc []
               Just KLin => pure $ PSnocList fc fc [<]
               _     => Nothing
        PApp fc (PRef _ (MkKindedName nt (NS ns nm) rn)) arg =>
          case knownRoot nm of
            Just KrangeFrom => pure $ PRangeStream fc (unbracket arg) Nothing
            _           => Nothing
        _ => Nothing

  ||| Put the special names (Nil, ::, Pair, Z, S, etc.) back as syntax
  sugarApp : IPTerm -> IPTerm
  sugarApp tm = fromMaybe tm (sugarAppM tm)

export
sugarName : Name -> String
sugarName (MN n _) = "(implicit) " ++ n.text
sugarName (PV n _) = sugarName n
sugarName (DN n _) = n.text
sugarName x = show x

-- A name as it is shown outside its namespace.
bareName : Name -> Name
bareName nm = case dropNS nm of
  PV n _     => n
  Nested _ n => bareName n
  n          => n

mutual
  toPTerm : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            (prec : Nat) -> RawImp -> Core IPTerm
  toPTerm p (IVar fc n) = do
    -- A name the context does not hold is a bound variable's.
    def <- lookupCtxtExact n (gamma !(get Ctxt))
    nm <- MkKindedName (Just (maybe Bound getDefNameType def)) n <$> aliasName n
    t <- if fullNamespace !(getPPrint)
      then shownRef fc nm
      else sugarApp <$> shownRef fc ({ rawName $= bareName } nm)
    log "resugar.var" 70 $
      unwords [ "Resugaring", show @{Raw} nm.rawName, "to", show t]
    pure t
  toPTerm p (IPi fc rig Implicit n arg ret)
      = if needsBind n
           then do arg' <- toPTerm tyPrec arg
                   ret' <- toPTerm tyPrec ret
                   n' <- shownBinder Implicit n
                   bracket p tyPrec (PPi fc rig Implicit n' arg' ret')
           else toPTerm p ret
    where
      -- A binder that has a name is used, or was written with it.
      needsBind : Maybe Name -> Bool
      needsBind (Just nm@(UN (Basic _)))
          = not (nm `elem` map Builtin.fst (findBindableNames False [] ret))
      needsBind _ = False
  toPTerm p (IPi fc rig pt n arg ret)
      = do arg' <- toPTerm appPrec arg
           ret' <- toPTerm tyPrec ret
           pt' <- traverse (toPTerm argPrec) pt
           n' <- shownBinder pt' n
           bracket p tyPrec (PPi fc rig pt' n' arg' ret')
  toPTerm p (ILam fc rig pt mn arg sc)
      = do sc' <- toPTerm startPrec sc
           pt' <- traverse (toPTerm argPrec) pt
           var <- boundRef fc (fromMaybe (UN Underscore) mn)
           bracket p startPrec (PLam fc rig pt' var (PImplicit fc) sc')
  toPTerm p (ILet fc lhsFC rig n ty val sc)
      = do val' <- toPTerm startPrec val
           sc' <- toPTerm startPrec sc
           var <- boundRef lhsFC n
           bracket p startPrec (PLet fc rig var (PImplicit fc) val' sc' [])
  toPTerm p (ICase fc _ sc scty [PatClause _ lhs rhs])
      = do sc' <- toPTerm startPrec sc
           lhs' <- toPTerm startPrec lhs
           rhs' <- toPTerm startPrec rhs
           bracket p startPrec
                   (PLet fc top lhs' (PImplicit fc) sc' rhs' [])
  toPTerm p (ICase fc _ sc scty alts)
      = do sc' <- toPTerm startPrec sc
           alts' <- traverse toPClause alts
           bracket p startPrec (mkIf (PCase fc [] sc' alts'))
    where
      mkIf : IPTerm -> IPTerm
      mkIf tm@(PCase loc opts sc
                 [ MkPatClause _ (PRef _ tval) t []
                 , MkPatClause _ (PRef _ fval) f []])
         = if dropNS (rawName tval) == knownUN KTrue
           && dropNS (rawName fval) == knownUN KFalse
              then PIfThenElse loc sc t f
              else tm
      mkIf tm = tm
  -- A term's declarations are shown as "definitions", never one by one.
  toPTerm p (ILocal fc _ sc)
      = bracket p startPrec (PLocal fc [] !(toPTerm startPrec sc))
  toPTerm p (ICaseLocal fc _ _ _ sc) = toPTerm p sc
  toPTerm p (IUpdate fc ds f)
      = do ds' <- traverse toPFieldUpdate ds
           f' <- toPTerm argPrec f
           bracket p startPrec (PApp fc (PUpdate fc ds') f')
  toPTerm p tm@(IApp {}) = bracket p appPrec !(toPTermApp tm)
  toPTerm p (IAutoApp fc fn arg)
      = bracket p appPrec (PAutoApp fc !(toPTermApp fn) !(toPTerm argPrec arg))
  toPTerm p (IWithApp fc fn arg)
      = do arg' <- toPTerm startPrec arg
           fn' <- toPTerm startPrec fn
           bracket p appPrec (PWithApp fc fn' arg')
  toPTerm p tm@(INamedApp {}) = mkOp !(toPTermApp tm)
  toPTerm p (ISearch fc) = pure (PSearch fc)
  toPTerm p (IAlternative fc _ _) = pure (PImplicit fc)
  toPTerm p (ITypeOrValue fc (PairOf l r))
      = pure (PPair fc !(toPTerm startPrec l) !(toPTerm startPrec r))
  toPTerm p (ITypeOrValue fc UnitOf) = pure (PUnit fc)
  toPTerm p (ITypeOrValue fc (DPairOf opFC nameFC n r))
      = pure (PDPair fc opFC !(boundRef nameFC n)
                     (PImplicit opFC) !(toPTerm startPrec r))
  toPTerm p (IRewrite fc rule tm)
      = pure (PRewrite fc !(toPTerm startPrec rule)
                               !(toPTerm startPrec tm))
  toPTerm p (ICoerced fc tm) = toPTerm p tm
  toPTerm p (IPrimVal fc c) = pure (PPrimVal fc c)
  toPTerm p (IHole fc str) = pure (PHole fc str)
  toPTerm p (IType fc) = pure (PType fc)
  toPTerm p (IBindVar fc nm) = boundRef fc nm
  toPTerm p (IBindHere fc _ tm) = toPTerm p tm
  toPTerm p (IAs fc nameFC _ n pat) = pure (PAs fc nameFC n !(toPTerm argPrec pat))
  toPTerm p (IMustUnify fc r pat) = pure (PDotted fc !(toPTerm argPrec pat))

  toPTerm p (IDelayed fc r ty) = pure (PDelayed fc r !(toPTerm argPrec ty))
  toPTerm p (IDelay fc tm) = pure (PDelay fc !(toPTerm argPrec tm))
  toPTerm p (IForce fc tm) = pure (PForce fc !(toPTerm argPrec tm))
  toPTerm p (IQuote fc tm) = pure (PQuote fc !(toPTerm argPrec tm))
  toPTerm p (IQuoteName fc n) = pure (PQuoteName fc n)
  toPTerm p (IQuoteDecl fc _) = pure (PQuoteDecl fc [])
  toPTerm p (IUnquote fc tm) = pure (PUnquote fc !(toPTerm argPrec tm))
  toPTerm p (IRunElab _ tm) = toPTerm p tm

  toPTerm p (IUnifyLog fc _ tm) = toPTerm p tm
  toPTerm p (Implicit fc True) = pure (PImplicit fc)
  toPTerm p (Implicit fc False) = pure (PInfer fc)

  toPTerm p (IWithUnambigNames fc ns rhs) =
    PWithUnambigNames fc ns <$> toPTerm startPrec rhs

  ||| An application without the implicit arguments it was given.
  toPTermApp : {auto c : Ref Ctxt Defs} ->
               {auto s : Ref Syn SyntaxInfo} ->
               RawImp -> Core IPTerm
  toPTermApp (IApp fc f a)
      = do f' <- toPTermApp f
           a' <- toPTerm argPrec a
           sugarPrimApp $ sugarApp (PApp fc f' a')
  toPTermApp (INamedApp _ f _ _) = toPTermApp f
  toPTermApp fn = toPTerm appPrec fn

  toPFieldUpdate : {auto c : Ref Ctxt Defs} ->
                   {auto s : Ref Syn SyntaxInfo} ->
                   IFieldUpdate -> Core (PFieldUpdate' KindedName)
  toPFieldUpdate (ISetField p v)
      = do v' <- toPTerm startPrec v
           pure (PSetField p v')
  toPFieldUpdate (ISetFieldApp p v)
      = do v' <- toPTerm startPrec v
           pure (PSetFieldApp p v')

  toPClause : {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              ImpClause -> Core (PClause' KindedName)
  toPClause (PatClause fc lhs rhs)
      = pure (MkPatClause fc !(toPTerm startPrec lhs)
                             !(toPTerm startPrec rhs)
                             [])
  toPClause (WithClause fc lhs rig wval prf flags cs)
      = pure $ MkWithClause fc
                 !(toPTerm startPrec lhs)
                 (MkPWithProblem rig !(toPTerm startPrec wval) prf ::: [])
                 flags
                 !(traverse toPClause cs)
  toPClause (ImpossibleClause fc lhs)
      = pure (MkImpossible fc !(toPTerm startPrec lhs))

export
resugar : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          {auto s : Ref Syn SyntaxInfo} ->
          Env Term vars -> Term vars -> Core IPTerm
resugar env tm
    = toPTerm startPrec !(unelab env tm)

export
pterm : {auto c : Ref Ctxt Defs} ->
        {auto s : Ref Syn SyntaxInfo} ->
        RawImp -> Core IPTerm
pterm = toPTerm startPrec
