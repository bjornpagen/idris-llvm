-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
||| Checking a %builtin pragma is correct.
-- If we get more builtins it might be wise to move each builtin to its own file.
module TTImp.ProcessBuiltin

import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Value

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

isNatural : Ref Ctxt Defs => FC -> Name -> Core Bool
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
    logTerm "builtin.NaturalToInteger" 25 ("Type of " ++ show_fn) gdef.type
    (params, _) <- signature ds Env.empty !(nf ds Env.empty gdef.type)
    let [arg] = filter (\p => not (isErased (multiplicity p.binder))) params
        | [] => throw $ GenericMsg fc $ "No arguments found for " ++ show_fn ++ "."
        | _ => throw $ GenericMsg fc $ "More than 1 non-erased arguments found for " ++ show_fn ++ "."
    NTCon _ tyCon _ _ <- evalClosure ds (binderType arg.binder)
        | _ => throw $ GenericMsg fc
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
    let PMDef _ _ _ = gdef.definition
        | def => throw $ GenericMsg fc
            $ "Expected function definition, found " ++ showDefType def ++ "."
    logTerm "builtin.IntegerToNatural" 25 ("Type of " ++ show_fn) gdef.type
    (params, retTy) <- signature ds Env.empty !(nf ds Env.empty gdef.type)
    let neArgs = filter (\p => not (isErased (multiplicity p.binder))) params
    argNFs <- traverse (\p => evalClosure ds (binderType p.binder)) neArgs
    let isIntNF : ClosedNF -> Bool
        isIntNF (NPrimVal _ (PrT IntegerType)) = True
        isIntNF _ = False
    let [_] = filter isIntNF argNFs
        | [] => throw $ GenericMsg fc $ "No unrestricted arguments of type `Integer` found for " ++ show_fn ++ "."
        | _ => throw $ GenericMsg fc $ "More than one unrestricted arguments of type `Integer` found for " ++ show_fn ++ "."
    let NTCon _ retCon _ _ = retTy
        | _ => throw $ GenericMsg fc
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
