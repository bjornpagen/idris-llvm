-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Utils

import Core.Env
import Core.Value
import Core.UnifyState
import TTImp.TTImp

import Data.String

import Idris.Syntax

import Libraries.Data.NameMap

%default total

-- Every list, option and wrapper the syntax holds terms in is walked by a
-- function of its own rather than by `map`, `concatMap` or a list's bind,
-- in the order those first visited each part, so that each recursive
-- call is on a part of the term it was given and each walk is total by its
-- structure.

-- What a variable contributes in a position: in argument position, a lower
-- case name not bound locally, bound as itself.
bindableVar : (arg : Bool) -> (env : List Name) -> Name -> List (Name, Name)
bindableVar True env nm@(UN (Basic n))
      -- If the identifier is not bound locally and begins with a lowercase letter..
    = if not (nm `elem` env) && identClass n == Lower
         then [(nm, nm)]
         else []
bindableVar _ _ _ = []

-- Identify lower case names in argument position, which we can bind later.
-- Don't go under case, let, or local bindings, or IAlternative.
--
-- arg: Is the current expression in argument position? (We don't want to implicitly
--      bind funtions.)
--
-- env: Local names in scope. We only want to bind free variables, so we need this.
--
-- Each name is bound as itself; binding it away from names the term already
-- binds makes new spellings, which findUniqueBindableNames does.
export
findBindableNames : (arg : Bool) -> (env : List Name) ->
                    RawImp -> List (Name, Name)

-- Helper to traverse the inside of a quoted expression, looking for unquotes
findBindableNamesQuot : List Name -> RawImp ->
                        List (Name, Name)

bindableIn : (arg : Bool) -> (env : List Name) -> List RawImp -> List (Name, Name)
bindableIn arg env [] = []
bindableIn arg env (t :: ts) = findBindableNames arg env t ++ bindableIn arg env ts

bindableUpdated : (env : List Name) -> List IFieldUpdate -> List (Name, Name)
bindableUpdated env [] = []
bindableUpdated env (ISetField _ t :: upds)
    = findBindableNames True env t ++ bindableUpdated env upds
bindableUpdated env (ISetFieldApp _ t :: upds)
    = findBindableNames True env t ++ bindableUpdated env upds

-- The terms of quoted declarations and clauses, searched for unquotes in
-- the order the declarations list them. What an enclosing form's own terms
-- gave stands once, `before` and `after` the first item it holds, if any.
quotedClause : List Name -> ImpClause -> List (Name, Name)
quotedClauses : List Name -> (before : List (Name, Name)) ->
                List ImpClause -> List (Name, Name)
quotedDecl : List Name -> ImpDecl -> List (Name, Name)
quotedDecls : List Name -> (before, after : List (Name, Name)) ->
              List ImpDecl -> List (Name, Name)

quotedClauses env before [] = []
quotedClauses env before (cl :: cls)
    = before ++ quotedClause env cl ++ quotedClauses env [] cls

quotedClause env (PatClause _ lhs rhs)
    = findBindableNamesQuot env lhs ++ findBindableNamesQuot env rhs
quotedClause env (WithClause _ lhs _ wval _ _ cls)
    = quotedClauses env (findBindableNamesQuot env wval ++ findBindableNamesQuot env lhs) cls
quotedClause env (ImpossibleClause _ lhs) = findBindableNamesQuot env lhs

quotedDecls env before after [] = []
quotedDecls env before after (d :: ds)
    = before ++ quotedDecl env d ++ after ++ quotedDecls env [] [] ds

quotedMaybe : List Name -> Maybe RawImp -> List (Name, Name)
quotedMaybe env Nothing = []
quotedMaybe env (Just t) = findBindableNamesQuot env t

quotedTys : List Name -> List ImpTy -> List (Name, Name)
quotedTys env [] = []
quotedTys env (MkWithFCTyName _ _ t :: tys) = findBindableNamesQuot env t ++ quotedTys env tys

-- A parameter block searches its parameters' types alone.
quotedParamTy : List Name -> ImpParameter -> List (Name, Name)
quotedParamTy env (MkWithRigName _ _ (MkPiBindData _ ty)) = findBindableNamesQuot env ty

quotedParamTys : List Name -> List ImpParameter -> List (Name, Name)
quotedParamTys env [] = []
quotedParamTys env (p :: ps) = quotedParamTy env p ++ quotedParamTys env ps

-- A record searches a binder's default value, then its type.
quotedBind : List Name -> PiBindData RawImp -> List (Name, Name)
quotedBind env (MkPiBindData (DefImplicit t) ty)
    = findBindableNamesQuot env t ++ findBindableNamesQuot env ty
quotedBind env (MkPiBindData _ ty) = findBindableNamesQuot env ty

quotedFields : List Name -> List IField -> List (Name, Name)
quotedFields env [] = []
quotedFields env (MkWithFCRigName _ _ _ bind :: fields)
    = quotedBind env bind ++ quotedFields env fields

quotedParams : List Name -> List ImpParameter -> List (Name, Name)
quotedParams env [] = []
quotedParams env (MkWithRigName _ _ bind :: params)
    = quotedBind env bind ++ quotedParams env params

quotedDecl env (IClaim (MkFCVal _ (MkIClaimData _ _ _ (MkWithFCTyName _ _ ty))))
    = findBindableNamesQuot env ty
quotedDecl env (IData _ _ _ (MkImpData _ _ tycon _ datacons))
    = quotedMaybe env tycon ++ quotedTys env datacons
quotedDecl env (IData _ _ _ (MkImpLater _ _ tycon)) = findBindableNamesQuot env tycon
quotedDecl env (IDef _ _ cls) = quotedClauses env [] cls
quotedDecl env (IParameters _ (p ::: ps) ds)
    = quotedDecls env [] (quotedParamTy env p ++ quotedParamTys env ps) ds
quotedDecl env (IRecord _ _ _ _ (MkFCVal _ (MkImpRecord (MkWithName _ (MkWithRigName _ _ bind :: params))
                                                        (MkWithNameOpts _ _ fields@(_ :: _)))))
    = quotedBind env bind ++ quotedFields env fields ++ quotedParams env params
quotedDecl env (IRecord {}) = []
quotedDecl env (IFail _ _ ds) = quotedDecls env [] [] ds
quotedDecl env (INamespace _ _ ds) = quotedDecls env [] [] ds
quotedDecl env (ITransform _ _ lhs rhs)
    = findBindableNamesQuot env lhs ++ findBindableNamesQuot env rhs
quotedDecl env (IPragma _ _ _) = []
quotedDecl env (ILog _) = []
quotedDecl env (IBuiltin {}) = []

quotedUpdates : List Name -> List IFieldUpdate -> List (Name, Name)
quotedUpdates env [] = []
quotedUpdates env (ISetField _ t :: upds) = findBindableNamesQuot env t ++ quotedUpdates env upds
quotedUpdates env (ISetFieldApp _ t :: upds) = findBindableNamesQuot env t ++ quotedUpdates env upds

findBindableNames arg env (IVar fc nm) = bindableVar arg env nm
findBindableNames arg env (IPi fc rig p mn aty retty)
    = findBindableNames True env aty ++
      findBindableNames True (maybe env (\n => n :: env) mn) retty
findBindableNames arg env (ILam fc rig p mn aty sc)
    = findBindableNames True env aty ++
      findBindableNames True (maybe env (\n => n :: env) mn) sc
findBindableNames arg env (IApp fc fn av)
    = findBindableNames False env fn ++ findBindableNames True env av
findBindableNames arg env (INamedApp fc fn n av)
    = findBindableNames False env fn ++ findBindableNames True env av
findBindableNames arg env (IAutoApp fc fn av)
    = findBindableNames False env fn ++ findBindableNames True env av
findBindableNames arg env (IWithApp fc fn av)
    = findBindableNames False env fn ++ findBindableNames True env av
findBindableNames arg env (IAs fc _ _ nm@(UN (Basic _)) pat)
    = (nm, nm) :: findBindableNames arg env pat
findBindableNames arg env (IAs fc _ _ n pat)
    = findBindableNames arg env pat
findBindableNames arg env (IMustUnify fc r pat)
    = findBindableNames arg env pat
findBindableNames arg env (IDelayed fc r t)
    = findBindableNames arg env t
findBindableNames arg env (IDelay fc t)
    = findBindableNames arg env t
findBindableNames arg env (IForce fc t)
    = findBindableNames arg env t
findBindableNames arg env (IQuote fc t)
    = findBindableNamesQuot env t
findBindableNames arg env (IQuoteDecl fc ds)
    = quotedDecls env [] [] ds
findBindableNames arg env (IAlternative fc u alts)
    = bindableIn arg env alts
-- A name either reading would bind, each written part searched once, so
-- that a tuple nested to any depth costs one search of each part. What
-- each reading holds is read off the terms typeReading and valueReading
-- build: a pair's type former and constructor are variables in function
-- position, neither unit's name is lower case, holes hold no name,
-- and the parts stand in argument position in both readings, which hold
-- the same names of them. The dependent pair's value reading refers to its
-- name, and its type reading binds it over the second part: the names that
-- part gives with the name bound are those it gives without, but for the
-- name itself, which the value reading's reference gives. The names are
-- found in the order the readings give them first.
findBindableNames arg env (ITypeOrValue fc (PairOf l r))
    = findBindableNames True env l ++ findBindableNames True env r
findBindableNames arg env (ITypeOrValue fc (DPairOf opFC nameFC n r))
    = findBindableNames True (n :: env) r ++ bindableVar True env n
findBindableNames arg env (IUpdate fc updates tm)
    = findBindableNames True env tm ++ bindableUpdated env updates
-- We've skipped case, let and local - rather than guess where the
-- name should be bound, leave it to the programmer
findBindableNames arg env tm = []

findBindableNamesQuot env (IPi fc x y z argTy retTy)
    = findBindableNamesQuot env argTy ++ findBindableNamesQuot env retTy
findBindableNamesQuot env (ILam fc x y z argTy lamTy)
    = findBindableNamesQuot env argTy ++ findBindableNamesQuot env lamTy
findBindableNamesQuot env (ILet fc lhsfc x y nTy nVal scope)
    = findBindableNamesQuot env nTy ++ findBindableNamesQuot env nVal
      ++ findBindableNamesQuot env scope
findBindableNamesQuot env (ICase fc _ x ty cls)
    = quotedClauses env (findBindableNamesQuot env x ++ findBindableNamesQuot env ty) cls
findBindableNamesQuot env (ILocal fc ds x)
    = quotedDecls env (findBindableNamesQuot env x) [] ds
findBindableNamesQuot env (ICaseLocal fc uname internalName args x)
    = findBindableNamesQuot env x
findBindableNamesQuot env (IApp fc x y)
    = findBindableNamesQuot env x ++ findBindableNamesQuot env y
findBindableNamesQuot env (INamedApp fc x y z)
    = findBindableNamesQuot env x ++ findBindableNamesQuot env z
findBindableNamesQuot env (IAutoApp fc x y)
    = findBindableNamesQuot env x ++ findBindableNamesQuot env y
findBindableNamesQuot env (IWithApp fc x y)
    = findBindableNamesQuot env x ++ findBindableNamesQuot env y
findBindableNamesQuot env (IRewrite fc x y)
    = findBindableNamesQuot env x ++ findBindableNamesQuot env y
findBindableNamesQuot env (ICoerced fc x)
    = findBindableNamesQuot env x
findBindableNamesQuot env (IBindHere fc x y)
    = findBindableNamesQuot env y
findBindableNamesQuot env (IUpdate fc upds x)
    = findBindableNamesQuot env x ++ quotedUpdates env upds
findBindableNamesQuot env (IAs fc nfc x y z)
    = findBindableNamesQuot env z
findBindableNamesQuot env (IDelayed fc x y)
    = findBindableNamesQuot env y
findBindableNamesQuot env (IDelay fc x)
    = findBindableNamesQuot env x
findBindableNamesQuot env (IForce fc x)
    = findBindableNamesQuot env x
findBindableNamesQuot env (IUnquote fc x)
    = findBindableNames True env x
findBindableNamesQuot env (IWithUnambigNames fc xs x)
    = findBindableNamesQuot env x
findBindableNamesQuot env (IVar fc x) = []
findBindableNamesQuot env (ISearch fc) = []
findBindableNamesQuot env (IAlternative fc x xs) = []
findBindableNamesQuot env (ITypeOrValue fc x) = []
findBindableNamesQuot env (IBindVar fc x) = []
findBindableNamesQuot env (IPrimVal fc c) = []
findBindableNamesQuot env (IType fc) = []
findBindableNamesQuot env (IHole fc x) = []
findBindableNamesQuot env (Implicit fc bindIfUnsolved) = []
findBindableNamesQuot env (IMustUnify fc x y)
    = findBindableNamesQuot env y
findBindableNamesQuot env (IUnifyLog fc k x)
    = findBindableNamesQuot env x
findBindableNamesQuot env (IQuote fc x) = []
findBindableNamesQuot env (IQuoteName fc x) = []
findBindableNamesQuot env (IQuoteDecl fc xs) = []
findBindableNamesQuot env (IRunElab _ _) = []

-- Find the names in a type that affect the 'using' declarations (i.e.
-- the ones that mean the declaration will be added).
export
findIBindVars : RawImp -> List Name

iBindVarsIn : List RawImp -> List Name
iBindVarsIn [] = []
iBindVarsIn (t :: ts) = findIBindVars t ++ iBindVarsIn ts

iBindVarsUpdated : List IFieldUpdate -> List Name
iBindVarsUpdated [] = []
iBindVarsUpdated (ISetField _ t :: upds) = findIBindVars t ++ iBindVarsUpdated upds
iBindVarsUpdated (ISetFieldApp _ t :: upds) = findIBindVars t ++ iBindVarsUpdated upds

findIBindVars (IPi fc rig p mn aty retty)
    = findIBindVars aty ++ findIBindVars retty
findIBindVars (ILam fc rig p mn aty sc)
    = findIBindVars aty ++ findIBindVars sc
findIBindVars (IApp fc fn av)
    = findIBindVars fn ++ findIBindVars av
findIBindVars (INamedApp fc fn n av)
    = findIBindVars fn ++ findIBindVars av
findIBindVars (IAutoApp fc fn av)
    = findIBindVars fn ++ findIBindVars av
findIBindVars (IWithApp fc fn av)
    = findIBindVars fn ++ findIBindVars av
findIBindVars (IBindVar fc v)
    = [v]
findIBindVars (IAs fc _ _ n pat)
    = n :: findIBindVars pat
findIBindVars (IDelayed fc r t)
    = findIBindVars t
findIBindVars (IDelay fc t)
    = findIBindVars t
findIBindVars (IForce fc t)
    = findIBindVars t
findIBindVars (IAlternative fc u alts)
    = iBindVarsIn alts
findIBindVars (ITypeOrValue fc (PairOf l r))
    = findIBindVars l ++ findIBindVars r
findIBindVars (ITypeOrValue fc UnitOf) = []
findIBindVars (ITypeOrValue fc (DPairOf _ _ _ r))
    = findIBindVars r
findIBindVars (IUpdate fc updates tm)
    = findIBindVars tm ++ iBindVarsUpdated updates
-- We've skipped case, let and local - rather than guess where the
-- name should be bound, leave it to the programmer
findIBindVars tm = []

-- The names in scope in a clause: those its left-hand side binds, whether
-- its variables are marked as bound yet or not, and those around it.
clauseScope : (bound : List Name) -> (lhs : RawImp) -> List Name
clauseScope bound lhs
    = map snd (findBindableNames True bound lhs) ++ findIBindVars lhs ++ bound

-- A variable, substituted unless it is bound.
substVar : (bound : List Name) -> List (Name, RawImp) -> FC -> Name -> RawImp
substVar bound ps fc n
    = if n `elem` bound then IVar fc n else maybe (IVar fc n) id (lookup n ps)

data RawRewrite = RwNames (List Name) (List (Name, RawImp)) | RwLoc FC

rwFC : RawRewrite -> FC -> FC
rwFC (RwNames _ _) fc = fc
rwFC (RwLoc fc')   _  = fc'

rwBind : RawRewrite -> Name -> RawRewrite
rwBind (RwNames bound ps) n = RwNames (n :: bound) ps
rwBind rw                 _ = rw

rwBindMaybe : RawRewrite -> Maybe Name -> RawRewrite
rwBindMaybe rw Nothing  = rw
rwBindMaybe rw (Just n) = rwBind rw n

rwBindMany : RawRewrite -> List Name -> RawRewrite
rwBindMany (RwNames bound ps) ns = RwNames (ns ++ bound) ps
rwBindMany rw                 _  = rw

mutual
  rwTerm : RawRewrite -> RawImp -> RawImp
  rwTerm rw@(RwNames bound ps) (IVar fc n) = substVar bound ps fc n
  rwTerm rw@(RwLoc fc') (IVar _ n) = IVar fc' n
  rwTerm rw (IPi fc r p mn argTy retTy)
      = IPi (rwFC rw fc) r (rwInfo rw p) mn (rwTerm rw argTy)
            (rwTerm (rwBindMaybe rw mn) retTy)
  rwTerm rw (ILam fc r p mn argTy scope)
      = ILam (rwFC rw fc) r (rwInfo rw p) mn (rwTerm rw argTy)
             (rwTerm (rwBindMaybe rw mn) scope)
  rwTerm rw (ILet fc lhsFC r n nTy nVal scope)
      = ILet (rwFC rw fc) (rwFC rw lhsFC) r n (rwTerm rw nTy) (rwTerm rw nVal)
             (rwTerm (rwBind rw n) scope)
  rwTerm rw (ICase fc opts y ty xs)
      = ICase (rwFC rw fc) opts (rwTerm rw y) (rwTerm rw ty) (rwClauses rw xs)
  rwTerm rw (ILocal fc xs y)
      = let rw' = case rw of
                    RwNames bound ps => RwNames (definedInBlock emptyNS xs ++ bound) ps
                    RwLoc _          => rw
        in ILocal (rwFC rw fc) (rwDecls rw' xs) (rwTerm rw' y)
  rwTerm rw (IApp fc fn arg) = IApp (rwFC rw fc) (rwTerm rw fn) (rwTerm rw arg)
  rwTerm rw (INamedApp fc fn y arg) = INamedApp (rwFC rw fc) (rwTerm rw fn) y (rwTerm rw arg)
  rwTerm rw (IAutoApp fc fn arg) = IAutoApp (rwFC rw fc) (rwTerm rw fn) (rwTerm rw arg)
  rwTerm rw (IWithApp fc fn arg) = IWithApp (rwFC rw fc) (rwTerm rw fn) (rwTerm rw arg)
  rwTerm rw@(RwNames _ _) (IAlternative fc (UniqueDefault t) xs)
      = IAlternative fc (UniqueDefault (rwTerm rw t)) (rwAll rw xs)
  rwTerm rw (IAlternative fc y xs) = IAlternative (rwFC rw fc) y (rwAll rw xs)
  rwTerm rw@(RwNames bound ps) (ITypeOrValue fc (DPairOf opFC nameFC n r))
      = let under = rwTerm (RwNames (n :: bound) ps) r
            same = ITypeOrValue fc (DPairOf opFC nameFC n under) in
            case lookup n ps of
                 Just _ =>
                   if n `elem` bound
                      then same
                      else let var = substVar bound ps
                               value = dpairValueReading var opFC nameFC (getFC r) n (rwTerm rw r) in
                               IAlternative fc (UniqueDefault value)
                                 [dpairTypeReading var opFC nameFC n under, value]
                 Nothing => same
  rwTerm (RwLoc fc') (ITypeOrValue _ (DPairOf _ _ n r))
      = ITypeOrValue fc' (DPairOf fc' fc' n (rwTerm (RwLoc fc') r))
  rwTerm rw (ITypeOrValue fc (PairOf l r))
      = ITypeOrValue (rwFC rw fc) (PairOf (rwTerm rw l) (rwTerm rw r))
  rwTerm rw (ITypeOrValue fc UnitOf) = ITypeOrValue (rwFC rw fc) UnitOf
  rwTerm rw@(RwNames _ _) (IRewrite fc rule t) = IRewrite fc (rwTerm rw rule) (rwTerm rw t)
  rwTerm rw@(RwNames _ _) (IUnifyLog fc lvl t) = IUnifyLog fc lvl (rwTerm rw t)
  rwTerm rw@(RwNames _ _) (IWithUnambigNames fc ns t) = IWithUnambigNames fc ns (rwTerm rw t)
  rwTerm rw (ICoerced fc y) = ICoerced (rwFC rw fc) (rwTerm rw y)
  rwTerm rw (IAs fc nameFC s y pat) = IAs (rwFC rw fc) (rwFC rw nameFC) s y (rwTerm rw pat)
  rwTerm rw (IMustUnify fc r pat) = IMustUnify (rwFC rw fc) r (rwTerm rw pat)
  rwTerm rw (IDelayed fc r t) = IDelayed (rwFC rw fc) r (rwTerm rw t)
  rwTerm rw (IDelay fc t) = IDelay (rwFC rw fc) (rwTerm rw t)
  rwTerm rw (IForce fc t) = IForce (rwFC rw fc) (rwTerm rw t)
  rwTerm rw (IUpdate fc updates tm) = IUpdate (rwFC rw fc) (rwUpdates rw updates) (rwTerm rw tm)
  rwTerm _ tm = tm

  rwInfo : RawRewrite -> PiInfo RawImp -> PiInfo RawImp
  rwInfo rw@(RwNames _ _) (DefImplicit t) = DefImplicit (rwTerm rw t)
  rwInfo _ p = p

  rwAll : RawRewrite -> List RawImp -> List RawImp
  rwAll _ [] = []
  rwAll rw (t :: ts) = rwTerm rw t :: rwAll rw ts

  rwMaybe : RawRewrite -> Maybe RawImp -> Maybe RawImp
  rwMaybe _ Nothing = Nothing
  rwMaybe rw (Just t) = Just (rwTerm rw t)

  rwUpdates : RawRewrite -> List IFieldUpdate -> List IFieldUpdate
  rwUpdates _ [] = []
  rwUpdates rw (ISetField path t :: upds) = ISetField path (rwTerm rw t) :: rwUpdates rw upds
  rwUpdates rw (ISetFieldApp path t :: upds) = ISetFieldApp path (rwTerm rw t) :: rwUpdates rw upds

  rwClause : RawRewrite -> ImpClause -> ImpClause
  rwClause rw@(RwNames bound _) (PatClause fc lhs rhs)
      = PatClause fc lhs (rwTerm (rwBindMany rw (clauseScope [] lhs)) rhs)
  rwClause rw@(RwLoc fc') (PatClause _ lhs rhs)
      = PatClause fc' (rwTerm rw lhs) (rwTerm rw rhs)
  rwClause rw@(RwNames _ _) (WithClause fc lhs rig wval prf flags cs)
      = let rw' = rwBindMany rw (clauseScope [] lhs)
            below = maybe rw' (\p => rwBind rw' (snd p)) prf in
            WithClause fc lhs rig (rwTerm rw' wval) prf flags (rwClauses below cs)
  rwClause rw@(RwLoc fc') (WithClause _ lhs rig wval prf flags cs)
      = WithClause fc' (rwTerm rw lhs) rig (rwTerm rw wval) prf flags (rwClauses rw cs)
  rwClause (RwNames _ _) cl@(ImpossibleClause {}) = cl
  rwClause rw@(RwLoc fc') (ImpossibleClause _ lhs) = ImpossibleClause fc' (rwTerm rw lhs)

  rwClauses : RawRewrite -> List ImpClause -> List ImpClause
  rwClauses _ [] = []
  rwClauses rw (cl :: cls) = rwClause rw cl :: rwClauses rw cls

  rwTys : RawRewrite -> List ImpTy -> List ImpTy
  rwTys _ [] = []
  rwTys rw (MkWithFCTyName fc n t :: tys) = MkWithFCTyName (rwFC rw fc) n (rwTerm rw t) :: rwTys rw tys

  rwData : RawRewrite -> ImpData -> ImpData
  rwData rw (MkImpData fc n con opts dcons)
      = MkImpData (rwFC rw fc) n (rwMaybe rw con) opts (rwTys rw dcons)
  rwData rw (MkImpLater fc n con) = MkImpLater (rwFC rw fc) n (rwTerm rw con)

  rwDecl : RawRewrite -> ImpDecl -> ImpDecl
  rwDecl rw (IClaim (MkFCVal fc (MkIClaimData rig vis opts (MkWithFCTyName tfc tn ty))))
      = IClaim (MkFCVal (rwFC rw fc) (MkIClaimData rig vis opts (MkWithFCTyName (rwFC rw tfc) tn (rwTerm rw ty))))
  rwDecl rw (IDef fc n cs) = IDef (rwFC rw fc) n (rwClauses rw cs)
  rwDecl rw (IData fc vis mbtot d) = IData (rwFC rw fc) vis mbtot (rwData rw d)
  rwDecl rw (IFail fc msg ds) = IFail (rwFC rw fc) msg (rwDecls rw ds)
  rwDecl rw (INamespace fc ns ds) = INamespace (rwFC rw fc) ns (rwDecls rw ds)
  rwDecl _ d = d

  rwDecls : RawRewrite -> List ImpDecl -> List ImpDecl
  rwDecls _ [] = []
  rwDecls rw (d :: ds) = rwDecl rw d :: rwDecls rw ds

-- Substitute for an explicit variable name
export
substNames : List Name -> List (Name, RawImp) -> RawImp -> RawImp
substNames bound ps = rwTerm (RwNames bound ps)

export
substNamesClause : List Name -> List (Name, RawImp) -> ImpClause -> ImpClause
substNamesClause bound ps = rwClause (RwNames bound ps)

export
substLoc : FC -> RawImp -> RawImp
substLoc fc' = rwTerm (RwLoc fc')

export
substLocClause : FC -> ImpClause -> ImpClause
substLocClause fc' = rwClause (RwLoc fc')

||| The implicit arguments a type as written begins with.
export
writtenImplicits : RawImp -> List Name
writtenImplicits (IPi _ _ Explicit _        _ ty) = []
writtenImplicits (IPi _ _ _        (Just n) _ ty) = n :: writtenImplicits ty
writtenImplicits _                                = []

export
etaExpandImplicits : {auto c : Ref Ctxt Defs} ->
                     {auto u : Ref UST UState} ->
                     FC -> (imps : List Name) -> (lhs, rhs : RawImp) ->
                     Core (RawImp, RawImp)
etaExpandImplicits fc imps lhs rhs
    = do namedImps <- for imps $ \nm => (nm,) <$> genVarName (known Karg)
         let lhsArgs = namedImps <&> makeArg True
         let rhsArgs = namedImps <&> makeArg False
         pure (apply lhs lhsArgs, apply rhs rhsArgs)
  where
    ivar : (bind : Bool) -> Name -> RawImp
    ivar True  = IBindVar fc
    ivar False = IVar fc

    makeArg : (bind : Bool) -> (Name, Name) -> Arg
    makeArg bind (n, bindName) = Named fc n $ ivar bind bindName

-- What follows makes fresh names, spelling candidates until one is free,
-- and names arguments from what the evaluator makes of their types. A
-- search ends, given a candidate to spell, because each candidate is a new
-- spelling and the names in use are finitely many, a fact of spellings no
-- part of its arguments shows; the evaluator need not end at all, since
-- Idris's theory is not strongly normalizing. So these are covering, and
-- every walk above is total.
%default covering

-- Appends the ' character to "x" until it is unique with respect to "xs".
-- Each primed spelling is new text, so the session's table makes it an
-- identifier; one already in "xs" is the identifier met before.
export
genUniqueIdent : {auto c : Ref Ctxt Defs} ->
                 (xs : List Ident) -> (x : Ident) -> Core Ident
genUniqueIdent xs x
    = if x `elem` xs then genUniqueIdent xs !(intern (x.text ++ "'")) else pure x

-- As findBindableNames, with each name bound away from the identifiers in
-- 'used'.
export
findUniqueBindableNames :
  {auto c : Ref Ctxt Defs} ->
  FC -> (arg : Bool) -> (env : List Name) -> (used : List Ident) ->
  RawImp -> Core (List (Name, Name))
findUniqueBindableNames fc arg env used t
  = do assoc <- traverse bindApart (nub (findBindableNames arg env t))
       when (showShadowingWarning !getSession) $
         do defs <- get Ctxt
            let ctxt = gamma defs
            ns <- map catMaybes $ for assoc $ \ (n, _) => do
                    ns <- lookupCtxtName n ctxt
                    let ns = flip List.mapMaybe ns $ \(n, _, d) =>
                               case definition d of
                                -- do not warn about holes: `?a` is not actually
                                -- getting shadowed as it will not become a
                                -- toplevel declaration
                                 Hole {} => Nothing
                                 _ => pure n
                    pure $ MkPair n <$> fromList ns
            whenJust (fromList ns) $ recordWarning . ShadowingGlobalDefs fc
       pure assoc
  where
    -- Only a basic user name can meet an identifier in 'used'; any other
    -- is bound as itself.
    bindApart : (Name, Name) -> Core (Name, Name)
    bindApart (nm, UN (Basic n)) = pure (nm, UN (Basic !(genUniqueIdent used n)))
    bindApart bound = pure bound
