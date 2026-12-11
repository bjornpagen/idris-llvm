-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Termination.Positivity

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Value

import Core.Termination.References

import Array
import Data.List.Quantifiers
import Data.Nat
import Data.String

import Libraries.Data.NameMap
import Libraries.Data.NatSet

%default covering

isAssertTotal : Ref Ctxt Defs => NHead vars -> Core Bool
isAssertTotal (NRef _ fn_in) =
  do fn <- getFullName fn_in
     pure (fn == NS builtinNS (knownUN Kassert_total))
isAssertTotal _ = pure False

||| What a positivity check asks of each value it meets: whether the value
||| names one of the type constructors it checks (`checked`, each also by its
||| full name, `checkedFull`). The answer is read off the value's normal form,
||| and a value names one there only where its term reaches one through the
||| definitions it unfolds to, which what each definition refers to says
||| (`referred`): a value that reaches none is never evaluated. The names
||| found to reach none are kept for the rest of the check
||| (`reachingNone`), so each definition is searched once. A listing of
||| 2^40 naturals reaches the list's constructors and the naturals', none
||| of the checked types, and no cell of it is formed.
record Question where
  constructor MkQuestion
  checked : List Name
  checkedFull : List Name
  reachingNone : IORef (NameMap ())

-- The names a definition refers to, once unfolded: those its checked body
-- recorded (`refersTo`); for a function not yet recorded (one of the block
-- being checked), its body's, read here, the unknowns it holds among them;
-- none for a definition with no body.
referred : {auto c : Ref Ctxt Defs} -> GlobalDef -> Core (List Name)
referred def = case refersToM def of
  Just refs => pure (keys refs)
  Nothing => case definition def of
    PMDef _ _ body => do
      t <- treeOf body
      pure (keys (CaseTree.addRefs (UN Underscore) (CaseTree.getMetas t) t))
    _ => pure []

-- Whether a checked name is reachable from `start` through what each
-- definition met refers to. A search that finds none has met every name
-- any of them reaches, so each reaches none, and is kept; one that finds
-- one stops there.
reachesAny : {auto c : Ref Ctxt Defs} -> Question -> List Name -> Core Bool
reachesAny a start = go empty start
  where
    go : NameMap () -> List Name -> Core Bool
    go met [] = do
      coreLift (modifyIORef a.reachingNone (\none => foldl (\m, n => insert n () m) none (keys met)))
      pure False
    go met (n_in :: ns) = do
      n <- getFullName n_in
      if n `elem` a.checkedFull then pure True else do
        none <- coreLift (readIORef a.reachingNone)
        if isJust (lookup n met) || isJust (lookup n none) then go met ns else do
          refs <- maybe (pure []) referred !(lookupReached n)
          go (insert n () met) (refs ++ ns)

-- Whether a closed closure's value can name a checked type constructor: a
-- natural held as its count names none; a term the evaluator has not run
-- can only where its term or a local it holds reaches one; a closure a run
-- read, as what was applied; a `let`'s shared variable, as its value; a
-- value already run may name any.
mayName : {auto c : Ref Ctxt Defs} -> Question -> ClosedClosure -> Core Bool
mayName a (MkNatClosure _ _) = pure False
mayName a (MkReadClosure applied _ _ _) = mayName a applied
mayName a (MkSharedClosure _ val) = mayName a val
mayName a (MkNFClosure _ _ _) = pure True
mayName a (MkClosure _ _ locs _ tm) =
  if !(reachesAny a (keys (TT.addRefs False (UN Underscore) (TT.getMetas tm) tm)))
     then pure True
     else locals locs
  where
    locals : LocalEnv [] vs -> Core Bool
    locals EmptyL = pure False
    locals (FrameL len _ vec) = go 0 len Refl
      where
        go : (done, left : Nat) -> (0 _ : done + left = len) -> Core Bool
        go _ Z _ = pure False
        go done (S left) eq =
          let 0 next = trans (plusSuccRightSucc done left) eq
              j = natToFinLT done {prf = replace {p = LTE (S done)} next (lteAddRight (S done))} in
          if !(mayName a (index1 vec j)) then pure True else go (S done) left next
    locals (ConsL cl cls) = if !(mayName a cl) then pure True else locals cls

mutual
  nameIn : {auto c : Ref Ctxt Defs} ->
           Defs -> Question -> ClosedNF -> Core Bool
  nameIn defs tyns (NBind fc x b sc)
      = if !(nameInClosure defs tyns (binderType b))
           then pure True
           else do i <- intern ("NAMEIN_" ++ show x)
                   let nm = Ref fc Bound (MN i 0)
                   let arg = toClosure defaultOpts Env.empty nm
                   sc' <- applyScope defs sc arg
                   nameIn defs tyns sc'
  nameIn defs tyns (NApp _ nh args)
      = do False <- isAssertTotal nh
             | True => pure False
           anyM (nameInClosure defs tyns . snd) args
  nameIn defs tyns (NTCon _ n _ args)
      = if n `elem` tyns.checked
           then pure True
           else anyM (nameInClosure defs tyns . snd) args
  nameIn defs tyns (NDCon _ n _ _ args)
      = anyM (nameInClosure defs tyns) (openFields (map snd args))
  nameIn defs tyns (NDelayed fc lr ty) = nameIn defs tyns ty
  nameIn defs tyns (NDelay fc lr ty tm) = nameInClosure defs tyns tm
  nameIn defs tyns _ = pure False

  -- A closure's value read for the checked names (`nameIn`) where it may
  -- hold one (`mayName`), and never evaluated where it cannot.
  nameInClosure : {auto c : Ref Ctxt Defs} ->
                  Defs -> Question -> ClosedClosure -> Core Bool
  nameInClosure defs tyns cl
      = do True <- mayName tyns cl
             | False => pure False
           nameIn defs tyns !(evalClosure defs cl)

-- Check an argument type doesn't contain a negative occurrence of any of
-- the given type names
posArg  : {auto c : Ref Ctxt Defs} ->
          Defs -> Question -> ClosedNF -> Core Terminating

-- A parameter that can name no checked type is positive, unread.
posArgs : {auto c : Ref Ctxt Defs} ->
          Defs -> Question -> List ClosedClosure -> Core Terminating
posArgs defs tyn [] = pure IsTerminating
posArgs defs tyn (x :: xs)
  = do True <- mayName tyn x
         | False => posArgs defs tyn xs
       xNF <- evalClosure defs x
       logNF "totality.positivity" 50 "Checking parameter for positivity" Env.empty xNF
       IsTerminating <- posArg defs tyn xNF
          | err => pure err
       posArgs defs tyn xs

-- a tyn can only appear in the parameter positions of
-- tc; report positivity failure if it appears anywhere else
posArg defs tyns nf@(NTCon loc tc _ args) =
  do logNF "totality.positivity" 50 "Found a type constructor" Env.empty nf
     testargs <- case !(lookupDefExact tc (gamma defs)) of
                    Just (TCon _ params _ _ _ _ _) => do
                         log "totality.positivity" 50 $
                           unwords [show tc, "has", show (size params), "parameters"]
                         pure $ NatSet.partition params (map snd args)
                    _ => throw (GenericMsg loc (show tc ++ " not a data type"))
     let (params, indices) = testargs
     False <- anyM (nameInClosure defs tyns) indices
       | True => pure (NotTerminating NotStrictlyPositive)
     posArgs defs tyns params
-- a tyn can not appear as part of ty
posArg defs tyns nf@(NBind fc x (Pi _ _ e ty) sc)
  = do logNF "totality.positivity" 50 "Found a Pi-type" Env.empty nf
       if !(nameInClosure defs tyns ty)
         then pure (NotTerminating NotStrictlyPositive)
         else do i <- intern ("POSCHECK_" ++ show x)
                 let nm = Ref fc Bound (MN i 1)
                 let arg = toClosure defaultOpts Env.empty nm
                 sc' <- applyScope defs sc arg
                 posArg defs tyns sc'
posArg defs tyns nf@(NApp fc nh args)
    = do False <- isAssertTotal nh
           | True => do logNF "totality.positivity" 50 "Trusting an assertion" Env.empty nf
                        pure IsTerminating
         logNF "totality.positivity" 50 "Found an application" Env.empty nf
         pure $ if !(anyM (nameInClosure defs tyns . snd) args)
           then NotTerminating NotStrictlyPositive
           else IsTerminating
posArg defs tyn (NDelayed fc lr ty) = posArg defs tyn ty
posArg defs tyn nf
  = do logNF "totality.positivity" 50 "Reached the catchall" Env.empty nf
       pure IsTerminating

-- A constructor's field checked positive where it can name a checked type
-- (`mayName`), and positive unread where it cannot.
fieldPositive : {auto c : Ref Ctxt Defs} ->
                Defs -> Question -> ClosedClosure -> Core Terminating
fieldPositive defs tyns ty
    = do True <- mayName tyns ty
           | False => pure IsTerminating
         posArg defs tyns !(evalClosure defs ty)

-- A constructor's fields, each as `fieldPositive` checks it.
checkPosArgs : {auto c : Ref Ctxt Defs} ->
               Defs -> Question -> ClosedNF -> Core Terminating
checkPosArgs defs tyns (NBind fc x (Pi _ _ e ty) sc)
    = case !(fieldPositive defs tyns ty) of
           IsTerminating =>
               do i <- intern ("POSCHECK_" ++ show x)
                  let nm = Ref fc Bound (MN i 0)
                  let arg = toClosure defaultOpts Env.empty nm
                  checkPosArgs defs tyns !(applyScope defs sc arg)
           bad => pure bad
checkPosArgs defs tyns nf
  = do logNF "totality.positivity" 50 "Giving up on non-Pi type" Env.empty nf
       pure IsTerminating

checkCon : {auto c : Ref Ctxt Defs} ->
           Defs -> Question -> Name -> Core Terminating
checkCon defs tyns cn
    = case !(lookupTyExact cn (gamma defs)) of
        Nothing => do log "totality.positivity" 20 $
                        "Couldn't find constructor " ++ show cn
                      pure Unchecked
        Just ty =>
          case !(totRefsIn ty) of
            IsTerminating =>
              do tyNF <- nf defs Env.empty ty
                 logNF "totality.positivity" 20 "Checking the type " Env.empty tyNF
                 checkPosArgs defs tyns tyNF
            bad => pure bad

checkData : {auto c : Ref Ctxt Defs} ->
            Defs -> Question -> List Name -> Core Terminating
checkData defs tyns [] = pure IsTerminating
checkData defs tyns (c :: cs)
    = do log "totality.positivity" 40 $
           "Checking positivity of constructor " ++ show c
         case !(checkCon defs tyns c) of
           IsTerminating => checkData defs tyns cs
           bad => pure bad

blockingAssertTotal : {auto c : Ref Ctxt Defs} -> FC -> Core a -> Core a
blockingAssertTotal loc ma
  = do defs <- get Ctxt
       let at = NS builtinNS (knownUN Kassert_total)
       Just _ <- lookupCtxtExact at (gamma defs)
         | Nothing => ma
       setVisibility loc at Private
       a <- ma
       setVisibility loc at Public
       pure a

-- Calculate whether a type satisfies the strict positivity condition, and
-- return whether it's terminating, along with its data constructors
export
calcPositive : {auto c : Ref Ctxt Defs} ->
               FC -> Name -> Core (Terminating, List Name)
calcPositive loc n
    = do defs <- get Ctxt
         logC "totality.positivity" 6 $ do pure $ "Calculating positivity: " ++ show !(toFullNames n)
         case !(lookupDefTyExact n (gamma defs)) of
              Just (TCon _ _ _ _ tns dcons _, ty) =>
                  let dcons = fromMaybe [] dcons in
                  case !(totRefsIn ty) of
                       IsTerminating =>
                            do logC "totality.positivity" 30 $
                                 do pure $ "Now checking constructors of " ++ show !(toFullNames n)
                               none <- coreLift (newIORef empty)
                               full <- traverse getFullName (n :: tns)
                               t <- blockingAssertTotal loc $ checkData defs (MkQuestion (n :: tns) full none) dcons
                               pure (t , dcons)
                       bad => pure (bad, dcons)
              Just _ => throw (GenericMsg loc (show n ++ " not a data type"))
              Nothing => throw (UndefinedName loc n)
