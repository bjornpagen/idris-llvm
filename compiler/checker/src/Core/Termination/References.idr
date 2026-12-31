-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Termination.References

import Core.Case.CaseTree
import Core.Context.Log
import Core.Value

import Control.Applicative.Const
import Libraries.Data.IntMap
import Libraries.Data.NameMap

-- The walk of every module the context reaches reads each module and reaches
-- the modules it imports in turn, each walked once: a descent in the modules
-- left to walk, which no argument of it shows. So what follows is covering.
%default covering

||| The definition of a name the termination check meets: the context's, or
||| one of a module the context reaches without importing it
||| (`Unimported`). A module's definitions name only what its own imports
||| reach, so every definition a loaded definition names is one of these:
||| where the lookup, which walks by the name's namespace, misses it, every
||| module the context reaches and has not walked is walked, and the name is
||| looked up again. Nothing for a name that is no definition: a variable a
||| definition binds, which its references hold beside the definitions it
||| names.
export
lookupReached : {auto c : Ref Ctxt Defs} -> Name -> Core (Maybe GlobalDef)
lookupReached n
    = do defs <- get Ctxt
         Nothing <- lookupCtxtExact n (gamma defs)
           | Just def => pure (Just def)
         case n of
              NS _ _ => do walkAll defs.gamma.unimported
                           lookupCtxtExact n (gamma defs)
              _ => pure Nothing
  where
    walkAll : IORef Unimported -> Core ()
    walkAll here
        = do (walks, u) <- takeAllUnwalked <$> coreLift (readIORef here)
             case walks of
                  [] => pure ()
                  _ => do coreLift (writeIORef here u)
                          traverse_ (\w => do walked <- coreLift w
                                              coreLift (modifyIORef here (applyWalked walked))) walks
                          walkAll here

unknownsIn : List (Name, MetaId) -> Term vars -> List (Name, MetaId)
unknownsIn = foldMetas (\n, i, found => (n, i) :: found)

-- An unknown is no definition, so its name leads nowhere: what its solution
-- refers to stands in its place, under every use the unknown is put to. One
-- still open keeps its name. A solution is read again only under a use it was
-- not read under. A tree names definitions by number and in full, some both
-- ways, so each is told once, by its full name.
throughUnknowns : {auto c : Ref Ctxt Defs} -> (aTotal : Name) ->
                  NameMap RefUse -> List (Name, MetaId) -> Core (NameMap RefUse)
throughUnknowns at = go empty
  where
    go : MetaMap (Name, RefUse) -> NameMap RefUse -> List (Name, MetaId) -> Core (NameMap RefUse)
    go read refs []
        = do gam <- gamma <$> get Ctxt
             foldlC (\told, (n, use) => pure (insertWith mergeUse !(full gam n) use told)) empty
                    (NameMap.toList (foldl (\left, solved => delete (fst solved) left) refs (values read)))
    go read refs ((n, i) :: rest)
        = do let use = fromMaybe PatternOnly (lookup n refs)
             let False = maybe False (\(_, was) => mergeUse was use == was) (lookup i read)
               | True => go read refs rest
             Just soln <- (>>= metaSolutionTerm) <$> lookupMeta i
               | Nothing => go read refs rest
             go (insert i (n, use) read) (addRefs use at refs soln) (unknownsIn rest soln)

||| The definitions a term refers to, through its unknowns' solutions.
export
termRefs : {auto c : Ref Ctxt Defs} -> (aTotal : Name) -> Term vars -> Core (NameMap RefUse)
termRefs at tm = throughUnknowns at (getRefs at tm) (unknownsIn [] tm)

||| The definitions a case tree refers to, through its unknowns' solutions.
export
treeRefs : {auto c : Ref Ctxt Defs} -> (aTotal : Name) -> CaseTree vars -> Core (NameMap RefUse)
treeRefs at tree = throughUnknowns at (CaseTree.addRefs at empty tree) (runConst unknowns)
  where
    unknowns : Const (List (Name, MetaId)) (CaseTree vars)
    unknowns = traverseTerms (const (MkConst [])) (MkConst . unknownsIn []) tree

||| Records whether a definition the check met terminates, in the context,
||| for as long as what the context binds stands.
export
setReachedTerminating : {auto c : Ref Ctxt Defs} ->
                        FC -> Name -> Terminating -> Core ()
setReachedTerminating loc n tot
    = do defs <- get Ctxt
         case getNameID n (gamma defs) of
              Just _ => setTerminating loc n tot
              Nothing =>
                do Just _ <- lookupReached n
                     | Nothing => throw (UndefinedName loc n)
                   recordReachedVerdict n tot

||| Whether a function ends and covers, as far as is known: the verdicts
||| recorded with its body or, while it has none, its declaration's promise,
||| which the file that gives the body is held to.
export
asPromised : GlobalDef -> Totality
asPromised def = case (definition def, findSetTotal (flags def)) of
  (None, Just Total) => MkTotality IsTerminating IsCovering
  (None, Just CoveringOnly) => MkTotality (NotTerminating (BadCall [fullname def])) IsCovering
  (None, _) => MkTotality (NotTerminating (BadCall [fullname def])) (NonCoveringCall [fullname def])
  _ => totality def

export
terminates : GlobalDef -> Terminating
terminates = isTerminating . asPromised

-- Check that the names a function refers to are terminating
export
totRefs : {auto c : Ref Ctxt Defs} ->
          List Name -> Core Terminating
totRefs [] = pure IsTerminating
totRefs (n :: ns)
    = do rest <- totRefs ns
         -- A name that is no definition, a variable, has no totality.
         Just d <- lookupReached n
              | Nothing => pure rest
         case terminates d of
              IsTerminating => pure rest
              Unchecked => do
                pure rest
              _ => case rest of
                          NotTerminating (BadCall ns)
                             => toFullNames $ NotTerminating (BadCall (n :: ns))
                          _ => toFullNames $ NotTerminating (BadCall [n])
