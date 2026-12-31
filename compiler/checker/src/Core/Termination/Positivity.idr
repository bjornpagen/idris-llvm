-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Termination.Positivity

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Meta.Store
import Core.Normalise
import Core.Value

import Core.Termination.References
import Core.Termination.SizeChange

import Data.List.Quantifiers
import Data.String

import Libraries.Data.IntMap
import Libraries.Data.NameMap
import Libraries.Data.NatSet

%default covering

||| What a positivity check asks of each value it meets: whether the value
||| names a checked thing, which is a type constructor that leads to the type
||| checked, or a parameter's variable where a type's use of it is asked. The
||| answer is read off the value's normal form, and a value names one there
||| only where its term reaches one through the definitions it unfolds to: a
||| value that reaches none is never evaluated. A listing of 2^40 naturals
||| reaches the list's constructors and the naturals', none of the checked
||| types, and no cell of it is formed.
record Question where
  constructor MkQuestion
  reaches : List Name -> Core Bool
  -- The parameters of types found used positively, or being read: one met
  -- again while it is read adds no use its reading does not see.
  usedWell : IORef (List (Name, Nat))

-- The names a definition refers to, once unfolded: those its checked body
-- recorded (`refersTo`); for a function not yet recorded (one of the block
-- being checked), its body's, read here; a type's, its constructors'. None
-- are known of a function or a type still to be given, which may come to
-- refer to any; a goal the source leaves open refers to nothing, and is
-- reported as itself.
referred : {auto c : Ref Ctxt Defs} -> GlobalDef -> Core (Maybe (List Name))
referred def = case (definition def, refersToM def) of
  (None, _) => pure Nothing
  (_, Just refs) => pure (Just (map fst refs))
  (TCon _ _ _ _ _ cons _, _) => traverseOpt (\cs => concat <$> traverse named cs) cons
  (PMDef _ _ body, _) => Just . keys <$> treeRefs (UN Underscore) !(treeOf body)
  _ => pure (Just [])
  where
    named : Name -> Core (List Name)
    named con = do
      Just d <- lookupReached con | Nothing => pure []
      keys <$> termRefs (UN Underscore) d.type

-- A function's published edges are fixed, but their destinations may have
-- acquired bodies. Share only the edges of an entirely read file row. Each
-- walk resolves the targets afresh, including any constructor telescopes.
immediate : {auto c : Ref Ctxt Defs} -> Name -> Core (Maybe (List Name))
immediate n = do
  Just (origin, start) <- codedRow n (gamma !(get Ctxt))
    | Nothing => maybe (pure (Just [])) referred !(lookupReached n)
  Nothing <- IntMap.lookup start <$> coreLift (readIORef origin.codedRefs)
    | Just edges => pure (Just edges)
  Just def <- lookupReached n | Nothing => pure (Just [])
  case (def.definition, def.refersToM) of
    (PMDef {}, Just refs) => do
      edges <- traverse (getFullName . fst) refs
      unless (any unresolved edges) $
        coreLift (modifyIORef origin.codedRefs (IntMap.insert start edges))
      pure (Just edges)
    _ => referred def
  where
    unresolved : Name -> Bool
    unresolved (Resolved _) = True
    unresolved _ = False

-- Whether the checked module, and no file it reads, was first to name `n`.
ownName : Context -> Name -> Bool
ownName gam n = maybe False (>= gam.firstEntry) (getNameID n gam)

-- Whether one of `checked`, or a definition still to be given, is reachable
-- from `start` through what each definition met refers to. A search that
-- finds none has met every name any of them reaches, so each reaches none,
-- and is kept, so each is searched once; one that finds one stops there. Kept
-- for the types to come (`closed`), but for one that is among them, unless a
-- name was no definition: an unknown still open. The other modules' names
-- reach none where every one of theirs is defined (`leftOpen`).
reachesAny : {auto c : Ref Ctxt Defs} ->
             (checked : List Name) -> IORef (NameMap ()) -> List Name -> Core Bool
reachesAny checked reachingNone start = go True empty start
  where
    go : (settled : Bool) -> NameMap () -> List Name -> Core Bool
    go settled met [] = do
      when settled $ update Ctxt { gamma->closed $= (`mergeLeft` met) }
      coreLift (modifyIORef reachingNone (`mergeLeft` met))
      pure False
    go settled met (n_in :: ns) = do
      n <- getFullName n_in
      if n `elem` checked then pure True else do
        none <- coreLift (readIORef reachingNone)
        gam <- gamma <$> get Ctxt
        if isJust (lookup n met <|> lookup n none) || not (gam.leftOpen || ownName gam n) then go settled met ns else do
          Just refs <- immediate n
            | Nothing => pure True
          defined <- if isNil refs then isJust <$> lookupReached n else pure True
          go (settled && defined) (insert n () met) (refs ++ ns)

-- Whether a closed closure's value can name a checked type constructor: a
-- natural held as its count names none; a term the evaluator has not run
-- can only where its term or a local it reads reaches one; a closure a run
-- read, as what was applied; a `let`'s shared variable, as its value; a
-- value already run may name any.
mayName : {auto c : Ref Ctxt Defs} -> Question -> ClosedClosure -> Core Bool
mayName a (MkNatClosure _ _) = pure False
mayName a (MkReadClosure applied _ _ _) = mayName a applied
mayName a (MkMarkedClosure _ val) = mayName a val
mayName a (MkSharedClosure _ val) = mayName a val
mayName a (MkNFClosure _ _ _) = pure True
mayName a (MkClosure _ _ locs _ tm) = do
  False <- a.reaches (keys !(termRefs (UN Underscore) tm)) | True => pure True
  case locs of
    EmptyL => pure False
    _ => locals locs 0 (NatSet.toList (foldDependencies (\_, _ => id) NatSet.insertInt 0 NatSet.empty tm))
  where
    -- A suspended argument shares its whole environment. Follow only free
    -- slots, once each, without running it or expanding unused predecessors.
    locals : LocalEnv [] vs -> Nat -> List Nat -> Core Bool
    locals _ _ [] = pure False
    locals EmptyL _ (_ :: _) = pure True
    locals (ConsL cl cls) i wanted@(k :: ks) =
      if i /= k then locals cls (S i) wanted else do
        False <- mayName a cl | True => pure True
        locals cls (S i) ks

-- The types of a constructor's fields, the last first, and the type it
-- builds, with each field's value a variable of its own, named beside it.
fieldsOf : {auto c : Ref Ctxt Defs} ->
           Defs -> Int -> List (Name, ClosedClosure) -> ClosedNF -> Core (List (Name, ClosedClosure), ClosedNF)
fieldsOf defs k tys (NBind fc _ (Pi _ _ _ ty) sc)
    = do i <- intern "FIELD"
         let arg = toClosure defaultOpts Env.empty (Ref fc Bound (MN i k))
         fieldsOf defs (k + 1) ((MN i k, ty) :: tys) !(applyScope defs sc arg)
fieldsOf _ _ tys nf = pure (tys, nf)

-- A constructor's type evaluated with every assertion in it kept, for the
-- check to trust (`nameIn`).
keptType : {auto c : Ref Ctxt Defs} -> Defs -> ClosedTerm -> Core ClosedNF
keptType defs ty = nfOpts (MkEvaluation KeepsAssertions RunsAllPrimitives RemovesAs) defs Env.empty ty

-- The variable a value is, where it is one.
variable : {auto c : Ref Ctxt Defs} -> Defs -> ClosedClosure -> Core (Maybe Name)
variable defs x
    = do NApp _ (NRef BoundName v) [] <- evalClosure defs x
           | _ => pure Nothing
         pure (Just v)

-- What a constructor holds that the type it builds does not give
-- as a parameter, its fields' types the last first, and what that type is of.
ownFields : {auto c : Ref Ctxt Defs} ->
            Defs -> Name -> Core (Maybe (List (Name, ClosedClosure), List (FC, ClosedClosure)))
ownFields defs con
    = do Just def <- lookupReached con
           | Nothing => pure Nothing
         (tys, NTCon _ tc _ args) <- fieldsOf defs 0 [] !(keptType defs def.type)
           | _ => pure Nothing
         Just (TCon _ params _ _ _ _ _) <- map definition <$> lookupReached tc
           | _ => pure Nothing
         given <- traverse (\(j, a) => if NatSet.elem j params then variable defs (snd a) else pure Nothing)
                           (zip [0 .. length args] args)
         pure (Just (filter (\(n, _) => not (Just n `elem` given)) tys, args))

||| Whether every one of a list passes a check, or the first verdict that says
||| it does not.
every : (a -> Core Terminating) -> List a -> Core Terminating
every check [] = pure IsTerminating
every check (x :: xs)
    = do IsTerminating <- check x
           | bad => pure bad
         every check xs

-- Whether all a type names may end, a function with no verdict yet asked
-- first: a type is evaluated only where all do.
endsIn : {auto c : Ref Ctxt Defs} -> Term vars -> Core Terminating
endsIn ty = every ends (keys (getRefs (Resolved (-1)) ty))
  where
    ends : Name -> Core Terminating
    ends n
        = do Just def <- lookupReached n
               | Nothing => pure IsTerminating
             IsTerminating <- calcTerminating def.location def.fullname
               | _ => pure (NotTerminating (BadCall [def.fullname]))
             pure IsTerminating

-- Whether no value of a type is a type or holds one: a primitive type's, and a
-- data type's whose parameters, and whose constructors' fields, are of such
-- types. A variable is a type not known, except as a constructor's own field
-- is read (`inField`): there it is a parameter, read where it is given, or an
-- earlier field, itself a type. Each data type's fields are read once (`met`).
holdsNoType : {auto c : Ref Ctxt Defs} ->
              Defs -> Question -> IORef (NameMap ()) -> (inField : Bool) -> ClosedNF -> Core Bool
holdsNoType defs tyns met inField (NPrimVal _ (PrT _)) = pure True
holdsNoType defs tyns met inField (NApp _ (NRef BoundName _) []) = pure inField
holdsNoType defs tyns met inField (NTCon _ tc_in _ args)
    = do tc <- getFullName tc_in
         False <- tyns.reaches [tc]
           | True => pure False
         Just (TCon _ params _ _ _ (Just cons) _) <- map definition <$> lookupReached tc
           | _ => pure False
         True <- allM (\(i, (_, x)) => if NatSet.elem i params
                                          then holdsNoType defs tyns met inField !(evalClosure defs x)
                                          else pure True)
                      (zip [0 .. length args] args)
           | False => pure False
         Nothing <- lookup tc <$> coreLift (readIORef met)
           | Just () => pure True
         coreLift (modifyIORef met (insert tc ()))
         allM fields cons
  where
    fields : Name -> Core Bool
    fields con
        = do Just (own, _) <- ownFields defs con
               | Nothing => pure False
             allM (\(_, ty) => holdsNoType defs tyns met True !(evalClosure defs ty)) own
holdsNoType defs tyns met inField nf@(VGlue {})
    = holdsNoType defs tyns met inField !(continueNF defs Env.empty nf)
holdsNoType _ _ _ _ _ = pure False

-- Whether what a function gives, applied, can be no type and hold none.
givesNoType : {auto c : Ref Ctxt Defs} ->
              Defs -> Question -> Name -> List ClosedClosure -> Core Bool
givesNoType defs tyns n args
    = do Just def <- lookupReached n
           | Nothing => pure False
         IsTerminating <- endsIn def.type
           | _ => pure False
         result args !(nf defs Env.empty def.type)
  where
    result : List ClosedClosure -> ClosedNF -> Core Bool
    result [] ty = holdsNoType defs tyns !(coreLift (newIORef empty)) False ty
    result (x :: xs) (NBind _ _ (Pi {}) sc) = result xs !(applyScope defs sc x)
    result _ _ = pure False

mutual
  nameIn : {auto c : Ref Ctxt Defs} ->
           Defs -> Question -> ClosedNF -> Core Bool
  nameIn defs tyns (NBind fc x b sc)
      = if !(anyM (nameInClosure defs tyns) (toList b))
           then pure True
           else do i <- intern ("NAMEIN_" ++ show x)
                   let nm = Ref fc Bound (MN i 0)
                   let arg = toClosure defaultOpts Env.empty nm
                   sc' <- applyScope defs sc arg
                   nameIn defs tyns sc'
  -- What `assert_total` is given is trusted; any other stuck function, forced
  -- or not, may compute any type its body reaches, where it can give a type.
  nameIn defs tyns (NApp _ (NRef _ n) args)
      = do False <- (== NS builtinNS (knownUN Kassert_total)) <$> getFullName n
             | True => pure False
           False <- tyns.reaches [n]
             | True => if !(givesNoType defs tyns n (map snd args)) then given else pure True
           given
    where
      given : Core Bool
      given = anyM (nameInClosure defs tyns . snd) args
  nameIn defs tyns (NApp _ (NMeta _ _ margs) args)
      = if !(anyM (nameInClosure defs tyns) margs)
           then pure True
           else anyM (nameInClosure defs tyns . snd) args
  nameIn defs tyns (NApp _ _ args) = anyM (nameInClosure defs tyns . snd) args
  nameIn defs tyns (NForce _ _ tm args)
      = if !(nameIn defs tyns tm)
           then pure True
           else anyM (nameInClosure defs tyns . snd) args
  nameIn defs tyns (NTCon _ n _ args)
      = if !(tyns.reaches [n])
           then pure True
           else anyM (nameInClosure defs tyns . snd) args
  -- A value's type says its parameters: `[]` over a type names it no more
  -- than the type of the list does.
  nameIn defs tyns (NDCon _ n _ _ args)
      = do Just (own, _) <- ownFields defs n
             | Nothing => pure True
           let held = [cl | (k, (_, cl)) <- zip [0 .. length args] args, any (isField (cast k) . fst) own]
           anyM (nameInClosure defs tyns) (openFields held)
    where
      isField : Int -> Name -> Bool
      isField k (MN _ j) = j == k
      isField _ _ = False
  nameIn defs tyns (NAs _ _ _ tm) = nameIn defs tyns tm
  nameIn defs tyns (NDelayed fc lr ty) = nameIn defs tyns ty
  nameIn defs tyns (NDelay fc lr ty tm)
      = if !(nameInClosure defs tyns ty)
           then pure True
           else nameInClosure defs tyns tm
  nameIn defs tyns (NErased _ (Dotted tm)) = nameIn defs tyns tm
  nameIn defs tyns (NErased _ _) = pure False
  nameIn defs tyns (NPrimVal {}) = pure False
  nameIn defs tyns (NType {}) = pure False
  -- Only a head is forced: a type under a delay, a dot or an alias may still
  -- be a definition's application, whose value may name anything.
  nameIn defs tyns nf@(VGlue {}) = nameIn defs tyns !(continueNF defs Env.empty nf)

  -- A closure's value read for the checked names (`nameIn`) where it may
  -- hold one (`mayName`), and never evaluated where it cannot.
  nameInClosure : {auto c : Ref Ctxt Defs} ->
                  Defs -> Question -> ClosedClosure -> Core Bool
  nameInClosure defs tyns cl
      = do True <- mayName tyns cl
             | False => pure False
           nameIn defs tyns !(evalClosure defs cl)

mutual
  ||| Whether a type names the checked things only where a value of it holds
  ||| values of them: as itself, as a function's result, or as a parameter of a
  ||| type that uses the parameter so. To the left of an arrow, in an index, or
  ||| given to a variable or a stuck function, it does not.
  posArg : {auto c : Ref Ctxt Defs} ->
           Defs -> Question -> ClosedNF -> Core Bool
  posArg defs tyns nf@(NTCon loc tc _ args)
    = do Just (TCon _ params _ _ _ _ _) <- map definition <$> lookupReached tc
           | _ => throw (GenericMsg loc (show tc ++ " not a data type"))
         allM (argPositive params) (zip [0 .. length args] (map snd args))
    where
      argPositive : NatSet -> (Nat, ClosedClosure) -> Core Bool
      argPositive params (i, x)
        = do True <- nameInClosure defs tyns x
               | False => pure True
             let True = NatSet.elem i params
               | False => pure False
             True <- usesWell defs tyns.usedWell tc i
               | False => pure False
             posArg defs tyns !(evalClosure defs x)
  posArg defs tyns nf@(NBind fc x b sc)
    = do False <- case b of
                       Lam {} => pure False
                       _ => nameInClosure defs tyns (binderType b)
           | True => pure False
         i <- intern ("POSCHECK_" ++ show x)
         posArg defs tyns !(applyScope defs sc (toClosure defaultOpts Env.empty (Ref fc Bound (MN i 1))))
  posArg defs tyns (NApp _ (NRef BoundName _) args)
    = not <$> anyM (nameInClosure defs tyns . snd) args
  posArg defs tyns (NDelayed fc lr ty) = posArg defs tyns ty
  posArg defs tyns nf@(VGlue {}) = posArg defs tyns !(continueNF defs Env.empty nf)
  posArg defs tyns nf = not <$> nameIn defs tyns nf

  -- Whether a type's constructors use its parameter `i` only positively. A
  -- type still to be given may come to use it in any way.
  usesWell : {auto c : Ref Ctxt Defs} ->
             Defs -> IORef (List (Name, Nat)) -> Name -> Nat -> Core Bool
  usesWell defs known tc_in i
    = do tc <- getFullName tc_in
         met <- coreLift (readIORef known)
         let False = (tc, i) `elem` met
           | True => pure True
         coreLift (writeIORef known ((tc, i) :: met))
         Just (TCon _ _ _ _ _ (Just cons) _) <- map definition <$> lookupReached tc
           | _ => pure False
         allM usedIn cons
    where
      -- A field the type gives as a parameter is read where the type is given.
      usedIn : Name -> Core Bool
      usedIn con
        = do Just (own, args) <- ownFields defs con
               | Nothing => pure False
             let (before, arg :: after) = splitAt i args
               | _ => pure False
             Just v <- variable defs (snd arg)
               | _ => pure False
             conPositive defs (MkQuestion (pure . elem v) known) own (before ++ after)

  -- Whether a constructor uses the checked things only positively: no argument
  -- of the type it builds names one, since a match learns what stands there
  -- (`Refl : x = x` makes a type's variable the type checked), and each field
  -- that can name one (`mayName`) is positive; one that cannot is not read.
  conPositive : {auto c : Ref Ctxt Defs} ->
                Defs -> Question -> List (Name, ClosedClosure) -> List (FC, ClosedClosure) -> Core Bool
  conPositive defs tyns tys args
    = do False <- anyM (nameInClosure defs tyns . snd) args
           | True => pure False
         allM (\(_, ty) => do True <- mayName tyns ty | False => pure True
                              posArg defs tyns !(evalClosure defs ty)) tys

checkCon : {auto c : Ref Ctxt Defs} ->
           FC -> Defs -> Question -> Name -> Core Terminating
checkCon loc defs tyns cn
    = do def <- definitionOf loc cn
         IsTerminating <- endsIn def.type
           | bad => pure bad
         tyNF <- keptType defs def.type
         (tys, NTCon _ _ _ args) <- fieldsOf defs 0 [] tyNF
           | _ => pure (NotTerminating NotStrictlyPositive)
         positive <- conPositive defs tyns tys args
         pure (if positive then IsTerminating else NotTerminating NotStrictlyPositive)

||| Whether a type uses its parameter `i` only positively, for a reader outside
||| a check: the one answer, `usesWell`'s, worked out when it is asked.
export
usesPositively : {auto c : Ref Ctxt Defs} -> Name -> Nat -> Core Bool
usesPositively tc i = usesWell !(get Ctxt) !(coreLift (newIORef [])) tc i

-- Calculate whether a type satisfies the strict positivity condition, and
-- return whether it's terminating, along with its data constructors
export
calcPositive : {auto c : Ref Ctxt Defs} ->
               FC -> Name -> Core (Terminating, List Name)
calcPositive loc n
    = do defs <- get Ctxt
         def <- definitionOf loc n
         let TCon _ _ _ _ tns cons _ = definition def
             | _ => throw (GenericMsg loc (show n ++ " not a data type"))
         let dcons = fromMaybe [] cons
         IsTerminating <- endsIn def.type
             | bad => pure (bad, dcons)
         full <- traverse getFullName (n :: tns)
         let closed = defs.gamma.closed
         none <- coreLift (newIORef (if any (isJust . (`lookup` closed)) full then empty else closed))
         known <- coreLift (newIORef [])
         t <- every (checkCon loc defs (MkQuestion (reachesAny full none) known)) dcons
         pure (t, dcons)
