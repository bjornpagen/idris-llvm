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
-- case name not bound locally, appended to the accumulator.
addBindableVar : (arg : Bool) -> (env : List Name) -> Name -> SnocList Name -> SnocList Name
addBindableVar True env nm@(UN (Basic n)) acc
    = if not (nm `elem` env) && identClass n == Lower then acc :< nm else acc
addBindableVar _ _ _ acc = acc

data ScanMode = ScanBind Bool (List Name) | ScanIBind

argMode : Bool -> ScanMode -> ScanMode
argMode a (ScanBind _ env) = ScanBind a env
argMode _ ScanIBind        = ScanIBind

bindMode : Maybe Name -> ScanMode -> ScanMode
bindMode mn (ScanBind _ env) = ScanBind True (maybe env (:: env) mn)
bindMode _  ScanIBind        = ScanIBind

-- Helper to traverse the inside of a quoted expression, looking for unquotes
findBindableNamesQuot : List Name -> RawImp -> SnocList Name -> SnocList Name

collectScan : ScanMode -> RawImp -> SnocList Name -> SnocList Name
collectIn : ScanMode -> List RawImp -> SnocList Name -> SnocList Name
collectUpdated : ScanMode -> List IFieldUpdate -> SnocList Name -> SnocList Name

collectIn _ [] acc = acc
collectIn m (t :: ts) acc = collectIn m ts (collectScan m t acc)

collectUpdated _ [] acc = acc
collectUpdated m (ISetField _ t :: us) acc
    = collectUpdated m us (collectScan (argMode True m) t acc)
collectUpdated m (ISetFieldApp _ t :: us) acc
    = collectUpdated m us (collectScan (argMode True m) t acc)

-- Identify lower case names in argument position, which we can bind later.
-- Don't go under case, let, or local bindings, or IAlternative.
-- Each name is bound as itself; binding it away from names the term already
-- binds makes new spellings, which findUniqueBindableNames does.
export
findBindableNames : (arg : Bool) -> (env : List Name) ->
                    RawImp -> List (Name, Name)
findBindableNames arg env tm = map (\n => (n, n)) (collectScan (ScanBind arg env) tm [<] <>> [])

-- Find the names in a type that affect the 'using' declarations (i.e.
-- the ones that mean the declaration will be added).
export
findIBindVars : RawImp -> List Name
findIBindVars tm = collectScan ScanIBind tm [<] <>> []

-- The terms of quoted declarations and clauses, searched for unquotes in
-- the order the declarations list them. What an enclosing form's own terms
-- gave stands once, `before` and `after` the first item it holds, if any.
quotedClause : List Name -> ImpClause -> SnocList Name -> SnocList Name
quotedClauses : List Name -> (before : SnocList Name -> SnocList Name) ->
                List ImpClause -> SnocList Name -> SnocList Name
quotedClausesRest : List Name -> List ImpClause -> SnocList Name -> SnocList Name
quotedDecl : List Name -> ImpDecl -> SnocList Name -> SnocList Name
quotedDecls : List Name -> (before, after : SnocList Name -> SnocList Name) ->
              List ImpDecl -> SnocList Name -> SnocList Name
quotedDeclsRest : List Name -> List ImpDecl -> SnocList Name -> SnocList Name

quotedClausesRest _ [] acc = acc
quotedClausesRest env (cl :: cls) acc = quotedClausesRest env cls (quotedClause env cl acc)

quotedClauses _ _ [] acc = acc
quotedClauses env before (cl :: cls) acc
    = quotedClausesRest env cls (quotedClause env cl (before acc))

quotedClause env (PatClause _ lhs rhs) acc
    = findBindableNamesQuot env rhs (findBindableNamesQuot env lhs acc)
quotedClause env (WithClause _ lhs _ wval _ _ cls) acc
    = quotedClauses env (\a => findBindableNamesQuot env lhs (findBindableNamesQuot env wval a)) cls acc
quotedClause env (ImpossibleClause _ lhs) acc = findBindableNamesQuot env lhs acc

quotedDeclsRest _ [] acc = acc
quotedDeclsRest env (d :: ds) acc = quotedDeclsRest env ds (quotedDecl env d acc)

quotedDecls _ _ _ [] acc = acc
quotedDecls env before after (d :: ds) acc
    = quotedDeclsRest env ds (after (quotedDecl env d (before acc)))

quotedMaybe : List Name -> Maybe RawImp -> SnocList Name -> SnocList Name
quotedMaybe _ Nothing acc = acc
quotedMaybe env (Just t) acc = findBindableNamesQuot env t acc

quotedTys : List Name -> List ImpTy -> SnocList Name -> SnocList Name
quotedTys _ [] acc = acc
quotedTys env (MkWithFCTyName _ _ t :: tys) acc
    = quotedTys env tys (findBindableNamesQuot env t acc)

-- A parameter block searches its parameters' types alone.
quotedParamTy : List Name -> ImpParameter -> SnocList Name -> SnocList Name
quotedParamTy env (MkWithRigName _ _ (MkPiBindData _ ty)) acc
    = findBindableNamesQuot env ty acc

quotedParamTys : List Name -> List ImpParameter -> SnocList Name -> SnocList Name
quotedParamTys _ [] acc = acc
quotedParamTys env (p :: ps) acc = quotedParamTys env ps (quotedParamTy env p acc)

-- A record searches a binder's default value, then its type.
quotedBind : List Name -> PiBindData RawImp -> SnocList Name -> SnocList Name
quotedBind env (MkPiBindData (DefImplicit t) ty) acc
    = findBindableNamesQuot env ty (findBindableNamesQuot env t acc)
quotedBind env (MkPiBindData _ ty) acc = findBindableNamesQuot env ty acc

quotedFields : List Name -> List IField -> SnocList Name -> SnocList Name
quotedFields _ [] acc = acc
quotedFields env (MkWithFCRigName _ _ _ bind :: fields) acc
    = quotedFields env fields (quotedBind env bind acc)

quotedParams : List Name -> List ImpParameter -> SnocList Name -> SnocList Name
quotedParams _ [] acc = acc
quotedParams env (MkWithRigName _ _ bind :: params) acc
    = quotedParams env params (quotedBind env bind acc)

quotedDecl env (IClaim (MkFCVal _ (MkIClaimData _ _ _ (MkWithFCTyName _ _ ty)))) acc
    = findBindableNamesQuot env ty acc
quotedDecl env (IData _ _ _ (MkImpData _ _ tycon _ datacons)) acc
    = quotedTys env datacons (quotedMaybe env tycon acc)
quotedDecl env (IData _ _ _ (MkImpLater _ _ tycon)) acc = findBindableNamesQuot env tycon acc
quotedDecl env (IDef _ _ cls) acc = quotedClausesRest env cls acc
quotedDecl env (IParameters _ (p ::: ps) ds) acc
    = quotedDecls env id (\a => quotedParamTys env ps (quotedParamTy env p a)) ds acc
quotedDecl env (IRecord _ _ _ _ (MkFCVal _ (MkImpRecord (MkWithName _ (MkWithRigName _ _ bind :: params))
                                                        (MkWithNameOpts _ _ fields@(_ :: _))))) acc
    = quotedParams env params (quotedFields env fields (quotedBind env bind acc))
quotedDecl _ (IRecord {}) acc = acc
quotedDecl env (IFail _ _ ds) acc = quotedDeclsRest env ds acc
quotedDecl env (INamespace _ _ ds) acc = quotedDeclsRest env ds acc
quotedDecl env (ITransform _ _ lhs rhs) acc
    = findBindableNamesQuot env rhs (findBindableNamesQuot env lhs acc)
quotedDecl _ (IPragma _ _ _) acc = acc
quotedDecl _ (ILog _) acc = acc
quotedDecl _ (IBuiltin {}) acc = acc

quotedUpdates : List Name -> List IFieldUpdate -> SnocList Name -> SnocList Name
quotedUpdates _ [] acc = acc
quotedUpdates env (ISetField _ t :: upds) acc
    = quotedUpdates env upds (findBindableNamesQuot env t acc)
quotedUpdates env (ISetFieldApp _ t :: upds) acc
    = quotedUpdates env upds (findBindableNamesQuot env t acc)

collectScan m (IVar _ nm) acc = case m of
    ScanBind arg env => addBindableVar arg env nm acc
    ScanIBind        => acc
collectScan m (IBindVar _ v) acc = case m of
    ScanBind _ _ => acc
    ScanIBind    => acc :< v
collectScan m (IPi _ _ _ mn aty retty) acc
    = collectScan (bindMode mn m) retty (collectScan (argMode True m) aty acc)
collectScan m (ILam _ _ _ mn aty sc) acc
    = collectScan (bindMode mn m) sc (collectScan (argMode True m) aty acc)
collectScan m (IApp _ fn av) acc
    = collectScan (argMode True m) av (collectScan (argMode False m) fn acc)
collectScan m (INamedApp _ fn _ av) acc
    = collectScan (argMode True m) av (collectScan (argMode False m) fn acc)
collectScan m (IAutoApp _ fn av) acc
    = collectScan (argMode True m) av (collectScan (argMode False m) fn acc)
collectScan m (IWithApp _ fn av) acc
    = collectScan (argMode True m) av (collectScan (argMode False m) fn acc)
collectScan m (IAs _ _ _ nm pat) acc =
    let acc' = case m of
                    ScanBind _ _ => case nm of { UN (Basic _) => acc :< nm; _ => acc }
                    ScanIBind    => acc :< nm
    in collectScan m pat acc'
collectScan m (IMustUnify _ _ pat) acc = case m of
    ScanBind _ _ => collectScan m pat acc
    ScanIBind    => acc
collectScan m (IDelayed _ _ t) acc = collectScan m t acc
collectScan m (IDelay _ t) acc = collectScan m t acc
collectScan m (IForce _ t) acc = collectScan m t acc
collectScan m (IQuote _ t) acc = case m of
    ScanBind _ env => findBindableNamesQuot env t acc
    ScanIBind      => acc
collectScan m (IQuoteDecl _ ds) acc = case m of
    ScanBind _ env => quotedDeclsRest env ds acc
    ScanIBind      => acc
collectScan m (IAlternative _ _ alts) acc = collectIn m alts acc
-- A name either reading would bind, each written part searched once (see PairOf/DPairOf).
collectScan m (ITypeOrValue _ (PairOf l r)) acc
    = collectScan (argMode True m) r (collectScan (argMode True m) l acc)
collectScan m (ITypeOrValue _ (DPairOf _ _ n r)) acc = case m of
    ScanBind _ env => addBindableVar True env n (collectScan (ScanBind True (n :: env)) r acc)
    ScanIBind      => collectScan ScanIBind r acc
collectScan m (IUpdate _ updates tm) acc
    = collectUpdated m updates (collectScan (argMode True m) tm acc)
-- We've skipped case, let and local - rather than guess where the
-- name should be bound, leave it to the programmer
collectScan _ _ acc = acc

findBindableNamesQuot env (IPi _ _ _ _ argTy retTy) acc
    = findBindableNamesQuot env retTy (findBindableNamesQuot env argTy acc)
findBindableNamesQuot env (ILam _ _ _ _ argTy lamTy) acc
    = findBindableNamesQuot env lamTy (findBindableNamesQuot env argTy acc)
findBindableNamesQuot env (ILet _ _ _ _ nTy nVal scope) acc
    = findBindableNamesQuot env scope (findBindableNamesQuot env nVal (findBindableNamesQuot env nTy acc))
findBindableNamesQuot env (ICase _ _ x ty cls) acc
    = quotedClauses env (\a => findBindableNamesQuot env ty (findBindableNamesQuot env x a)) cls acc
findBindableNamesQuot env (ILocal _ ds x) acc
    = quotedDecls env (findBindableNamesQuot env x) id ds acc
findBindableNamesQuot env (ICaseLocal _ _ _ _ x) acc = findBindableNamesQuot env x acc
findBindableNamesQuot env (IApp _ x y) acc
    = findBindableNamesQuot env y (findBindableNamesQuot env x acc)
findBindableNamesQuot env (INamedApp _ x _ z) acc
    = findBindableNamesQuot env z (findBindableNamesQuot env x acc)
findBindableNamesQuot env (IAutoApp _ x y) acc
    = findBindableNamesQuot env y (findBindableNamesQuot env x acc)
findBindableNamesQuot env (IWithApp _ x y) acc
    = findBindableNamesQuot env y (findBindableNamesQuot env x acc)
findBindableNamesQuot env (IRewrite _ x y) acc
    = findBindableNamesQuot env y (findBindableNamesQuot env x acc)
findBindableNamesQuot env (ICoerced _ x) acc = findBindableNamesQuot env x acc
findBindableNamesQuot env (IBindHere _ _ y) acc = findBindableNamesQuot env y acc
findBindableNamesQuot env (IUpdate _ upds x) acc
    = quotedUpdates env upds (findBindableNamesQuot env x acc)
findBindableNamesQuot env (IAs _ _ _ _ z) acc = findBindableNamesQuot env z acc
findBindableNamesQuot env (IDelayed _ _ y) acc = findBindableNamesQuot env y acc
findBindableNamesQuot env (IDelay _ x) acc = findBindableNamesQuot env x acc
findBindableNamesQuot env (IForce _ x) acc = findBindableNamesQuot env x acc
findBindableNamesQuot env (IUnquote _ x) acc = collectScan (ScanBind True env) x acc
findBindableNamesQuot env (IWithUnambigNames _ _ x) acc = findBindableNamesQuot env x acc
findBindableNamesQuot env (IMustUnify _ _ y) acc = findBindableNamesQuot env y acc
findBindableNamesQuot env (IUnifyLog _ _ x) acc = findBindableNamesQuot env x acc
findBindableNamesQuot _ _ acc = acc

-- The names in scope in a clause: those its left-hand side binds, whether
-- its variables are marked as bound yet or not, and those around it.
clauseScope : (bound : List Name) -> (lhs : RawImp) -> List Name
clauseScope bound lhs
    = map snd (findBindableNames True bound lhs) ++ findIBindVars lhs ++ bound

-- A variable, substituted unless it is bound.
substVar : (bound : List Name) -> List (Name, RawImp) -> FC -> Name -> RawImp
substVar bound ps fc n
    = if n `elem` bound then IVar fc n else maybe (IVar fc n) id (lookup n ps)

data RawRewrite
    = RwNames (List Name) (List (Name, RawImp))
    | RwBind (List (Name, Name))
    | RwLoc FC

rwFC : RawRewrite -> FC -> FC
rwFC (RwLoc fc') _  = fc'
rwFC _           fc = fc

rwBind : RawRewrite -> Name -> RawRewrite
rwBind (RwNames bound ps) n = RwNames (n :: bound) ps
rwBind (RwBind ns)        n = RwBind (filter (\x => fst x /= n) ns)
rwBind rw                 _ = rw

rwBindMaybe : RawRewrite -> Maybe Name -> RawRewrite
rwBindMaybe rw Nothing  = rw
rwBindMaybe rw (Just n) = rwBind rw n

rwArg : RawRewrite -> Maybe Name -> RawRewrite
rwArg rw@(RwBind _) mn = rwBindMaybe rw mn
rwArg rw            _  = rw

rwBindMany : RawRewrite -> List Name -> RawRewrite
rwBindMany (RwNames bound ps) ns = RwNames (ns ++ bound) ps
rwBindMany rw                 _  = rw

rwVar : RawRewrite -> FC -> Name -> RawImp
rwVar (RwNames bound ps) fc n = substVar bound ps fc n
rwVar (RwBind ns)        fc n = maybe (IVar fc n) (IBindVar fc) (lookup n ns)
rwVar (RwLoc fc')        _  n = IVar fc' n

rwRewrites : RawRewrite -> Name -> Bool
rwRewrites (RwNames bound ps) n = not (n `elem` bound) && isJust (lookup n ps)
rwRewrites (RwBind ns)        n = isJust (lookup n ns)
rwRewrites (RwLoc _)          _ = False

mutual
  rwTerm : RawRewrite -> RawImp -> RawImp
  rwTerm (RwBind []) tm = tm
  rwTerm rw (IVar fc n) = rwVar rw fc n
  rwTerm rw (IPi fc r p mn argTy retTy)
      = IPi (rwFC rw fc) r (rwInfo rw p) mn (rwTerm (rwArg rw mn) argTy)
            (rwTerm (rwBindMaybe rw mn) retTy)
  rwTerm rw (ILam fc r p mn argTy scope)
      = ILam (rwFC rw fc) r (rwInfo rw p) mn (rwTerm (rwArg rw mn) argTy)
             (rwTerm (rwBindMaybe rw mn) scope)
  rwTerm (RwBind _) tm@(ILet {}) = tm
  rwTerm rw (ILet fc lhsFC r n nTy nVal scope)
      = ILet (rwFC rw fc) (rwFC rw lhsFC) r n (rwTerm rw nTy) (rwTerm rw nVal)
             (rwTerm (rwBind rw n) scope)
  rwTerm (RwBind _) tm@(ICase {}) = tm
  rwTerm rw (ICase fc opts y ty xs)
      = ICase (rwFC rw fc) opts (rwTerm rw y) (rwTerm rw ty) (rwClauses rw xs)
  rwTerm (RwBind _) tm@(ILocal {}) = tm
  rwTerm rw (ILocal fc xs y)
      = let rw' = case rw of
                    RwNames bound ps => RwNames (definedInBlock emptyNS xs ++ bound) ps
                    _                => rw
        in ILocal (rwFC rw fc) (rwDecls rw' xs) (rwTerm rw' y)
  rwTerm rw (IApp fc fn arg) = IApp (rwFC rw fc) (rwTerm rw fn) (rwTerm rw arg)
  rwTerm rw (INamedApp fc fn y arg) = INamedApp (rwFC rw fc) (rwTerm rw fn) y (rwTerm rw arg)
  rwTerm rw (IAutoApp fc fn arg) = IAutoApp (rwFC rw fc) (rwTerm rw fn) (rwTerm rw arg)
  rwTerm rw (IWithApp fc fn arg) = IWithApp (rwFC rw fc) (rwTerm rw fn) (rwTerm rw arg)
  rwTerm rw (IAlternative fc y xs) = IAlternative (rwFC rw fc) (rwAlt rw y) (rwAll rw xs)
  rwTerm (RwLoc fc') (ITypeOrValue _ (DPairOf _ _ n r))
      = ITypeOrValue fc' (DPairOf fc' fc' n (rwTerm (RwLoc fc') r))
  rwTerm rw (ITypeOrValue fc (DPairOf opFC nameFC n r))
      = if rwRewrites rw n
           then let var = rwVar rw
                    value = dpairValueReading var opFC nameFC (getFC r) n (rwTerm rw r) in
                    IAlternative fc (UniqueDefault value)
                      [dpairTypeReading var opFC nameFC n (rwTerm (rwBind rw n) r), value]
           else ITypeOrValue fc (DPairOf opFC nameFC n (rwTerm rw r))
  rwTerm rw (ITypeOrValue fc (PairOf l r))
      = ITypeOrValue (rwFC rw fc) (PairOf (rwTerm rw l) (rwTerm rw r))
  rwTerm rw (ITypeOrValue fc UnitOf) = ITypeOrValue (rwFC rw fc) UnitOf
  rwTerm rw@(RwNames _ _) (IRewrite fc rule t) = IRewrite fc (rwTerm rw rule) (rwTerm rw t)
  rwTerm rw@(RwNames _ _) (IUnifyLog fc lvl t) = IUnifyLog fc lvl (rwTerm rw t)
  rwTerm rw@(RwNames _ _) (IWithUnambigNames fc ns t) = IWithUnambigNames fc ns (rwTerm rw t)
  rwTerm (RwBind _) tm@(ICoerced {}) = tm
  rwTerm rw (ICoerced fc y) = ICoerced (rwFC rw fc) (rwTerm rw y)
  rwTerm rw (IAs fc nameFC s y pat) = IAs (rwFC rw fc) (rwFC rw nameFC) s y (rwTerm rw pat)
  rwTerm rw (IMustUnify fc r pat) = IMustUnify (rwFC rw fc) r (rwTerm rw pat)
  rwTerm rw (IDelayed fc r t) = IDelayed (rwFC rw fc) r (rwTerm rw t)
  rwTerm rw (IDelay fc t) = IDelay (rwFC rw fc) (rwTerm rw t)
  rwTerm rw (IForce fc t) = IForce (rwFC rw fc) (rwTerm rw t)
  rwTerm rw@(RwBind _) (IQuote fc t) = IQuote fc (rwTerm rw t)
  rwTerm rw@(RwBind _) (IUnquote fc t) = IUnquote fc (rwTerm rw t)
  rwTerm rw (IUpdate fc updates tm) = IUpdate (rwFC rw fc) (rwUpdates rw updates) (rwTerm rw tm)
  rwTerm _ tm = tm

  rwInfo : RawRewrite -> PiInfo RawImp -> PiInfo RawImp
  rwInfo rw@(RwNames _ _) (DefImplicit t) = DefImplicit (rwTerm rw t)
  rwInfo _ p = p

  rwAlt : RawRewrite -> AltType -> AltType
  rwAlt (RwLoc _) u = u
  rwAlt rw (UniqueDefault t) = UniqueDefault (rwTerm rw t)
  rwAlt _ u = u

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
  rwClause (RwBind _) cl = cl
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

export
bindImplicits : List (Name, Name) -> RawImp -> RawImp
bindImplicits ns = rwTerm (RwBind ns)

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

public export
data RawWalkMode = WalkAll | WalkRHS

-- Structurally total Core traversal over RawImp syntax, shared by
-- `TTImp.Elab.Quote` (`WalkAll`) and `TTImp.WithClause` (`WalkRHS`).
-- `hit` runs top-down on each node; `Just tm'` replaces it without recursing.
parameters (mode : RawWalkMode) (hit : RawImp -> Core (Maybe RawImp))
  mutual
    walkTerms : List RawImp -> Core (List RawImp)
    walkTerms [] = pure []
    walkTerms (t :: ts) = pure (!(walkTerm t) :: !(walkTerms ts))

    walkMaybe : Maybe RawImp -> Core (Maybe RawImp)
    walkMaybe Nothing = pure Nothing
    walkMaybe (Just t) = Just <$> walkTerm t

    walkInfo : PiInfo RawImp -> Core (PiInfo RawImp)
    walkInfo (DefImplicit t) = DefImplicit <$> walkTerm t
    walkInfo p = pure p

    walkBind : PiBindData RawImp -> Core (PiBindData RawImp)
    walkBind (MkPiBindData info ty) = MkPiBindData <$> walkInfo info <*> walkTerm ty

    walkAlt : AltType -> Core AltType
    walkAlt (UniqueDefault t) = UniqueDefault <$> walkTerm t
    walkAlt alt = pure alt

    walkClause : RawWalkMode -> ImpClause -> Core ImpClause
    walkClause WalkAll (PatClause fc l r) = pure $ PatClause fc !(walkTerm l) !(walkTerm r)
    walkClause WalkRHS (PatClause fc l r) = PatClause fc l <$> walkTerm r
    walkClause WalkAll (WithClause fc l rig w prf flags cs)
        = pure $ WithClause fc !(walkTerm l) rig !(walkTerm w) prf flags !(walkClauses cs)
    walkClause WalkAll (ImpossibleClause fc l) = ImpossibleClause fc <$> walkTerm l
    walkClause _ cl = pure cl

    walkClauses : List ImpClause -> Core (List ImpClause)
    walkClauses [] = pure []
    walkClauses (cl :: cls) = pure (!(walkClause mode cl) :: !(walkClauses cls))

    walkUpdates : List IFieldUpdate -> Core (List IFieldUpdate)
    walkUpdates [] = pure []
    walkUpdates (ISetField p t :: upds) = pure (ISetField p !(walkTerm t) :: !(walkUpdates upds))
    walkUpdates (ISetFieldApp p t :: upds) = pure (ISetFieldApp p !(walkTerm t) :: !(walkUpdates upds))

    walkTys : List ImpTy -> Core (List ImpTy)
    walkTys [] = pure []
    walkTys (MkWithFCTyName fc n t :: tys) = pure (MkWithFCTyName fc n !(walkTerm t) :: !(walkTys tys))

    walkParam : ImpParameter -> Core ImpParameter
    walkParam (MkWithRigName rig n bind) = MkWithRigName rig n <$> walkBind bind

    walkParams : List ImpParameter -> Core (List ImpParameter)
    walkParams [] = pure []
    walkParams (p :: ps) = pure (!(walkParam p) :: !(walkParams ps))

    walkFields : List IField -> Core (List IField)
    walkFields [] = pure []
    walkFields (MkWithFCRigName fc rig n bind :: fs)
        = pure (MkWithFCRigName fc rig n !(walkBind bind) :: !(walkFields fs))

    walkRecord : ImpRecordData Name -> Core (ImpRecordData Name)
    walkRecord (MkImpRecord (MkWithName tyn params) (MkWithNameOpts con opts fields))
        = pure $ MkImpRecord (MkWithName tyn !(walkParams params))
                             (MkWithNameOpts con opts !(walkFields fields))

    walkData : ImpData -> Core ImpData
    walkData (MkImpData fc n tc opts cs) = pure $ MkImpData fc n !(walkMaybe tc) opts !(walkTys cs)
    walkData (MkImpLater fc n tc) = MkImpLater fc n <$> walkTerm tc

    walkDecl : RawWalkMode -> ImpDecl -> Core ImpDecl
    walkDecl _ (IDef fc n cs) = IDef fc n <$> walkClauses cs
    walkDecl WalkRHS d = pure d
    walkDecl WalkAll (IClaim (MkFCVal fc (MkIClaimData rig v opts (MkWithFCTyName tfc tn ty))))
        = pure $ IClaim (MkFCVal fc (MkIClaimData rig v opts (MkWithFCTyName tfc tn !(walkTerm ty))))
    walkDecl WalkAll (IData fc v mbt d) = IData fc v mbt <$> walkData d
    walkDecl WalkAll (IParameters fc (p ::: ps) ds)
        = pure $ IParameters fc (!(walkParam p) ::: !(walkParams ps)) !(walkDecls ds)
    walkDecl WalkAll (IRecord fc ns v mbt (MkFCVal rfc d))
        = pure $ IRecord fc ns v mbt (MkFCVal rfc !(walkRecord d))
    walkDecl WalkAll (INamespace fc ns ds) = INamespace fc ns <$> walkDecls ds
    walkDecl WalkAll (ITransform fc n l r) = pure $ ITransform fc n !(walkTerm l) !(walkTerm r)
    walkDecl _ d = pure d

    export
    walkDecls : List ImpDecl -> Core (List ImpDecl)
    walkDecls [] = pure []
    walkDecls (d :: ds) = pure (!(walkDecl mode d) :: !(walkDecls ds))

    walkStep : RawWalkMode -> RawImp -> Core RawImp
    walkStep WalkAll (IPi fc rig p n arg ret) = pure $ IPi fc rig !(walkInfo p) n !(walkTerm arg) !(walkTerm ret)
    walkStep WalkRHS (IPi fc rig p n arg ret) = pure $ IPi fc rig p n !(walkTerm arg) !(walkTerm ret)
    walkStep WalkAll (ILam fc rig p n arg sc) = pure $ ILam fc rig !(walkInfo p) n !(walkTerm arg) !(walkTerm sc)
    walkStep WalkRHS (ILam fc rig p n arg sc) = pure $ ILam fc rig p n !(walkTerm arg) !(walkTerm sc)
    walkStep _ (ILet fc lhsFC rig n ty val sc) = pure $ ILet fc lhsFC rig n !(walkTerm ty) !(walkTerm val) !(walkTerm sc)
    walkStep _ (ICase fc opts sc ty cs) = pure $ ICase fc opts !(walkTerm sc) !(walkTerm ty) !(walkClauses cs)
    walkStep _ (ILocal fc ds sc) = pure $ ILocal fc !(walkDecls ds) !(walkTerm sc)
    walkStep _ (IUpdate fc ds sc) = pure $ IUpdate fc !(walkUpdates ds) !(walkTerm sc)
    walkStep _ (IApp fc f a) = pure $ IApp fc !(walkTerm f) !(walkTerm a)
    walkStep _ (IAutoApp fc f a) = pure $ IAutoApp fc !(walkTerm f) !(walkTerm a)
    walkStep _ (INamedApp fc f n a) = pure $ INamedApp fc !(walkTerm f) n !(walkTerm a)
    walkStep _ (IRewrite fc f a) = pure $ IRewrite fc !(walkTerm f) !(walkTerm a)
    walkStep _ (IDelayed fc r t) = IDelayed fc r <$> walkTerm t
    walkStep _ (IDelay fc t) = IDelay fc <$> walkTerm t
    walkStep _ (IForce fc t) = IForce fc <$> walkTerm t
    walkStep WalkRHS tm = pure tm
    walkStep WalkAll (IWithApp fc f a) = pure $ IWithApp fc !(walkTerm f) !(walkTerm a)
    walkStep WalkAll (IAlternative fc at as) = pure $ IAlternative fc !(walkAlt at) !(walkTerms as)
    walkStep WalkAll (ITypeOrValue fc (PairOf l r)) = pure $ ITypeOrValue fc (PairOf !(walkTerm l) !(walkTerm r))
    walkStep WalkAll (ITypeOrValue fc (DPairOf opFC nameFC n r)) = pure $ ITypeOrValue fc (DPairOf opFC nameFC n !(walkTerm r))
    walkStep WalkAll (ICoerced fc t) = ICoerced fc <$> walkTerm t
    walkStep WalkAll (IBindHere fc m t) = IBindHere fc m <$> walkTerm t
    walkStep WalkAll (IAs fc nameFC side nm t) = IAs fc nameFC side nm <$> walkTerm t
    walkStep WalkAll (IMustUnify fc r t) = IMustUnify fc r <$> walkTerm t
    walkStep WalkAll (IQuote fc t) = IQuote fc <$> walkTerm t
    walkStep WalkAll (IQuoteDecl fc ds) = IQuoteDecl fc <$> walkDecls ds
    walkStep WalkAll (IUnifyLog fc lvl t) = IUnifyLog fc lvl <$> walkTerm t
    walkStep WalkAll (IWithUnambigNames fc ns t) = IWithUnambigNames fc ns <$> walkTerm t
    walkStep _ tm = pure tm

    export
    walkTerm : RawImp -> Core RawImp
    walkTerm tm = case !(hit tm) of
      Just tm' => pure tm'
      Nothing => walkStep mode tm
