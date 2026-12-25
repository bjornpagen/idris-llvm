-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
||| Checking a %builtin pragma is correct.
-- If we get more builtins it might be wise to move each builtin to its own file.
module TTImp.ProcessBuiltin

import Core.Context.Log
import Core.Normalise

%default covering

showDefType : Def -> String
showDefType None = "undefined"
showDefType (PMDef {}) = "function"
showDefType (ExternDef {}) = "external function"
showDefType (ForeignDef {}) = "foreign function"
showDefType (Builtin {}) = "builtin function"
showDefType (DCon {}) = "data constructor"
showDefType (TCon {}) = "type constructor"
showDefType (Hole {}) = "hole"
showDefType (BySearch {}) = "search"
showDefType (Guess {}) = "guess"
showDefType ImpBind = "bound name"
showDefType (UniverseLevel {}) = "universe level"
showDefType Delayed = "delayed"

||| The return type: what follows a type's telescope of arguments (its
||| leading `Pi`s, a `let` substituted). Every term has one, the term
||| itself when it binds no argument.
getReturnType : {vars : _} -> Term vars -> (vars ** Term vars)
getReturnType tm@(Bind _ x b scope) = case b of
    Let _ _ val _ => getReturnType $ subst {x} val scope
    Pi {} => getReturnType scope
    _ => (vars ** tm)
getReturnType tm = (vars ** tm)

||| Get the top level type constructor if there is one.
getTypeCons : Term vars -> Maybe Name
getTypeCons (Ref _ _ name) = Just name
getTypeCons (Bind _ x b scope) = case b of
    Let _ _ val _ => getTypeCons $ subst {x} val scope
    _ => Nothing
getTypeCons (App _ fn _) = getTypeCons fn
getTypeCons _ = Nothing

||| Get all non-erased aruments.
getNEArgs : {vars : _} -> Term vars -> List (vars ** Term vars)
getNEArgs (Bind _ x b tm) = case b of
    Let _ _ val _ => getNEArgs $ subst {x} val tm
    Pi _ mul _ arg => if isErased mul
        then getNEArgs tm
        else (_ ** arg) :: getNEArgs tm
    _ => []
getNEArgs _ = []

isInteger : (vars ** Term vars) -> Bool
isInteger (_ ** PrimVal _ (PrT IntegerType)) = True
isInteger _ = False

isNatural : Ref Ctxt Defs => FC ->Name -> Core Bool
isNatural fc n = do
    defs <- get Ctxt
    Just gdef <- lookupCtxtExact n defs.gamma
        | Nothing => throw (UndefinedName fc n)
    naturalType gdef

||| Check a `%builtin Natural` pragma is correct: that its type is one the
||| compiler holds as a natural, which its declaration decided by its shape
||| (`naturalType`). A type of that shape only through a definition its
||| declaration could not reduce, one given later or one another namespace
||| hides, is not held so, and is refused.
processBuiltinNatural :
    Ref Ctxt Defs =>
    FC -> Name -> Core ()
processBuiltinNatural fc name = do
    ds <- get Ctxt
    log "builtin.Natural" 5 $ "Processing %builtin Natural " ++ show name ++ "."
    [(n, _, gdef)] <- lookupCtxtName name ds.gamma
        | ns => ambiguousName fc name $ (\(n, _, _) => n) <$> ns
    let TCon {} = gdef.definition
        | def => throw $ GenericMsg fc
            $ "Expected a type constructor, found " ++ showDefType def ++ "."
    unless !(naturalType gdef) $ throw $ GenericMsg fc
        $ show n ++ " is not a 'Nat'-like type: of its two constructors, one must take no unerased argument, and the other exactly one, a strict " ++ show n ++ "."

||| Check a `%builtin NaturalToInteger` pragma is correct.
processNatToInteger :
    Ref Ctxt Defs =>
    FC -> Name -> Core ()
processNatToInteger fc fn = do
    let show_fn = show fn
    ds <- get Ctxt
    log "builtin.NaturalToInteger" 5 $ "Processing %builtin NaturalToInteger " ++ show_fn ++ "."
    [(_ , _, gdef)] <- lookupCtxtName fn ds.gamma
        | ns => ambiguousName fc fn $ (\(n, _, _) => n) <$> ns
    let PMDef _ _ _ = gdef.definition
        | def => throw $ GenericMsg fc
            $ "Expected function definition, found " ++ showDefType def ++ "."
    type <- toFullNames gdef.type
    logTerm "builtin.NaturalToInteger" 25 ("Type of " ++ show_fn) type
    let [(_ ** arg)] = getNEArgs type
        | [] => throw $ GenericMsg fc $ "No arguments found for " ++ show_fn ++ "."
        | _ => throw $ GenericMsg fc $ "More than 1 non-erased arguments found for " ++ show_fn ++ "."
    let Just tyCon = getTypeCons arg
        | Nothing => throw $ GenericMsg fc
            $ "No type constructor found for non-erased arguement of " ++ show_fn ++ "."
    True <- isNatural fc tyCon
        | False => throw $ GenericMsg fc $ "Non-erased argument is not a 'Nat'-like type."
    pure ()

||| Check a `%builtin IntegerToNatural` pragma is correct.
processIntegerToNat :
    Ref Ctxt Defs =>
    FC -> Name -> Core ()
processIntegerToNat fc fn = do
    let show_fn = show fn
    ds <- get Ctxt
    log "builtin.IntegerToNatural" 5 $ "Processing %builtin IntegerToNatural " ++ show_fn ++ "."
    [(_, _, gdef)] <- lookupCtxtName fn ds.gamma
        | ns => ambiguousName fc fn $ (\(n, _, _) => n) <$> ns
    type <- toFullNames gdef.type
    let PMDef _ _ _ = gdef.definition
        | def => throw $ GenericMsg fc
            $ "Expected function definition, found " ++ showDefType def ++ "."
    logTerm "builtin.IntegerToNatural" 25 ("Type of " ++ show_fn) type
    let [_] = filter isInteger (getNEArgs type)
        | [] => throw $ GenericMsg fc $ "No unrestricted arguments of type `Integer` found for " ++ show_fn ++ "."
        | _ => throw $ GenericMsg fc $ "More than one unrestricted arguments of type `Integer` found for " ++ show_fn ++ "."
    let (_ ** retTy) = getReturnType type
    let Just retCon = getTypeCons retTy
        | Nothing => throw $ GenericMsg fc
            $ "No type constructor found for return type of " ++ show_fn ++ "."
    True <- isNatural fc retCon
        | False => throw $ GenericMsg fc $ "Return type is not a 'Nat'-like type"
    pure ()

||| Check a `%builtin` pragma is correct.
export
processBuiltin :
    Ref Ctxt Defs =>
    FC -> BuiltinType -> Name -> Core ()
processBuiltin fc BuiltinNatural = processBuiltinNatural fc
processBuiltin fc NaturalToInteger = processNatToInteger fc
processBuiltin fc IntegerToNatural = processIntegerToNat fc
