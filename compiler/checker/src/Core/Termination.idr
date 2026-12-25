-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Termination

import Core.Context.Log

import Core.Termination.CallGraph
import Core.Termination.Positivity
import Core.Termination.References
import Core.Termination.SizeChange

import Libraries.Data.NameMap

%default covering

-- Check whether a function is terminating, and record in the context
export
checkTerminating : {auto c : Ref Ctxt Defs} ->
                   FC -> Name -> Core Terminating
checkTerminating loc n
    = do tot <- getTotality loc n
         logC "totality.termination" 6 $ do pure $ "Checking termination: " ++ show !(toFullNames n)
         case isTerminating tot of
              Unchecked =>
                 do tot' <- calcTerminating loc n
                    setTerminating loc n tot'
                    pure tot'
              t => pure t

||| Makes ready to judge a function whose body this file gives and whose
||| declaration an earlier file made: the only one with a verdict before its
||| file is judged. Where the promise was that it ends, its users were judged
||| to end by it, and its body may call them: all the body reaches is judged
||| again with it, so a call back to it is met. A function it reaches with no
||| body yet could be given one that calls back where neither file sees the
||| other, so reaching one breaks the promise.
export
reopen : {auto c : Ref Ctxt Defs} -> Name -> Core ()
reopen n
    = do Just def <- lookupCtxtExact n (gamma !(get Ctxt))
              | Nothing => pure ()
         case (definition def, isTerminating (totality def)) of
              (PMDef {}, IsTerminating) => case !(reached empty [n]) of
                   Left bare => setTerminating EmptyFC n (NotTerminating (BadCall [bare]))
                   Right met => traverse_ (\m => setReachedTerminating EmptyFC m Unchecked) (keys met)
              (PMDef {}, NotTerminating _) => setTerminating EmptyFC n Unchecked
              _ => pure ()
  where
    reached : NameMap () -> List Name -> Core (Either Name (NameMap ()))
    reached met [] = pure (Right met)
    reached met (m :: ms)
        = do Just def <- lookupReached m
                  | Nothing => reached met ms
             case (definition def, lookup (fullname def) met) of
                  (None, _) => pure (Left (fullname def))
                  (PMDef {}, Nothing) =>
                      reached (insert (fullname def) () met) (map fnCall (sizeChange def) ++ ms)
                  _ => reached met ms

||| Records a type that is not strictly positive, before any function is
||| judged by the values of it that it builds. One found positive is judged
||| again in its turn, since what its constructors name is not judged yet.
export
refuteType : {auto c : Ref Ctxt Defs} -> Name -> Core ()
refuteType n
    = do Just (TCon {}) <- lookupDefExact n (gamma !(get Ctxt))
              | _ => pure ()
         (NotTerminating why, cons) <- calcPositive EmptyFC n
              | _ => pure ()
         traverse_ (\m => setTerminating EmptyFC m (NotTerminating why)) (n :: cons)

-- Check whether a data type satisfies the strict positivity condition, and
-- record in the context
export
checkPositive : {auto c : Ref Ctxt Defs} ->
                FC -> Name -> Core Terminating
checkPositive loc n_in
    = do n <- toResolvedNames n_in
         tot <- getTotality loc n
         logC "totality.positivity" 6 $ do pure $ "Checking positivity: " ++ show !(toFullNames n)
         case isTerminating tot of
              Unchecked =>
                  do (tot', cons) <- calcPositive loc n
                     setTerminating loc n tot'
                     traverse_ (\c => setTerminating loc c tot') cons
                     pure tot'
              t => pure t

-- Check and record totality of the given name; positivity if it's a data
-- type, termination if it's a function
export
checkTotal : {auto c : Ref Ctxt Defs} ->
             FC -> Name -> Core Terminating
checkTotal loc n_in
    = do Just (idx, def) <- lookupCtxtExactI n_in (gamma !(get Ctxt))
              | Nothing => throw (UndefinedName loc n_in)
         logC "totality" 5 $ do pure $ "Checking totality: " ++ show !(toFullNames n_in)
         case definition def of
              TCon {} => checkPositive loc (Resolved idx)
              _ => checkTerminating loc (Resolved idx)
