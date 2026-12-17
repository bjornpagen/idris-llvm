-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.Elab.Utils

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Normalise
import Core.Value

import TTImp.Elab.Check
import TTImp.TTImp

import Libraries.Data.NatSet
import Libraries.Data.VarSet

import Libraries.Data.List.SizeOf
import Libraries.Data.SnocList.SizeOf

%default covering

detagSafe : {auto c : Ref Ctxt Defs} ->
            Defs -> ClosedNF -> Core Bool
detagSafe defs (NTCon _ n _ args)
    = do Just (TCon _ _ _ _ _ _ (Just detags)) <- lookupDefExact n (gamma defs)
              | _ => pure False
         args' <- traverse (evalClosure defs . snd) args
         pure $ NatSet.isEmpty detags || notErased 0 detags args'
  where
    -- if any argument positions are in the non-empty(!) detaggable set, and unerased, then
    -- detagging is safe
    notErased : Nat -> NatSet -> List ClosedNF -> Bool
    notErased i ns [] = False
    notErased i ns (NErased _ Impossible :: rest)
        = notErased (i + 1) ns rest -- Can't detag here, look elsewhere
    notErased i ns (_ :: rest) -- Safe to detag via this argument
        = elem i ns || notErased (i + 1) ns rest
detagSafe defs _ = pure False

findErasedFrom : {auto c : Ref Ctxt Defs} ->
                 Defs -> Nat -> ClosedNF -> Core (NatSet, NatSet)
findErasedFrom defs pos (NBind fc x (Pi _ c _ aty) scf)
    = do -- In the scope, use 'Erased fc Impossible' to mean 'argument is erased'.
         -- It's handy here, because we can use it to tell if a detaggable
         -- argument position is available
         sc <- applyScope defs scf (toClosure defaultOpts Env.empty (Erased fc (ifThenElse (isErased c) Impossible Placeholder)))
         (erest, dtrest) <- findErasedFrom defs (1 + pos) sc
         let dt' = if !(detagSafe defs !(evalClosure defs aty))
                      then (insert pos dtrest) else dtrest
         pure $ if isErased c
                   then (insert pos erest, dt')
                   else (erest, dt')
findErasedFrom defs pos tm = pure (NatSet.empty, NatSet.empty)

-- Find the argument positions in the given type which are guaranteed to be
-- erasable
export
findErased : {auto c : Ref Ctxt Defs} ->
             ClosedTerm -> Core (NatSet, NatSet)
findErased tm
    = do defs <- get Ctxt
         tmnf <- nf defs Env.empty tm
         findErasedFrom defs 0 tmnf

export
updateErasable : {auto c : Ref Ctxt Defs} ->
                 Name -> Core ()
updateErasable n
    = do defs <- get Ctxt
         Just gdef <- lookupCtxtExact n (gamma defs)
              | Nothing => pure ()
         (es, dtes) <- findErased gdef.type
         ignore $ addDef n $
                    { eraseArgs := es,
                      safeErase := dtes } gdef

export
wrapErrorC : List ElabOpt -> (Error -> Error) -> Core a -> Core a
wrapErrorC opts err
    = if InCase `elem` opts
         then id
         else wrapError err

plicit : Binder (Term vars) -> PiInfo RawImp
plicit (Pi _ _ p _) = forgetDef p
plicit (PVar _ _ p _) = forgetDef p
plicit _ = Explicit

export
bindNotReq : {vs : _} ->
             FC -> Int -> Env Term vs -> (sub : Thin pre vs) ->
             List (PiInfo RawImp, Name) ->
             Term vs -> (List (PiInfo RawImp, Name), Term pre)
bindNotReq fc i [] Refl ns tm = (ns, embed tm)
bindNotReq fc i (b :: env) Refl ns tm
   = let tmptm = subst (Ref fc Bound (MN (known Karg) i)) tm
         (ns', btm) = bindNotReq fc (1 + i) env Refl ns tmptm in
         (ns', refToLocal (MN (known Karg) i) _ btm)
bindNotReq fc i (b :: env) (Keep p) ns tm
   = let tmptm = subst (Ref fc Bound (MN (known Karg) i)) tm
         (ns', btm) = bindNotReq fc (1 + i) env p ns tmptm in
         (ns', refToLocal (MN (known Karg) i) _ btm)
bindNotReq {vs = n :: _} fc i (b :: env) (Drop p) ns tm
   = bindNotReq fc i env p ((plicit b, n) :: ns)
       (Bind fc _ (Pi (binderLoc b) (multiplicity b) Explicit (binderType b)) tm)

||| The required part of an environment bound over a term in it: each
||| variable `sub` keeps, its binder from the environment of that part
||| (`env`, which holds a binder only for each kept variable), bound as an
||| explicit argument down to where `sub` keeps every variable left, where
||| the rest is abstracted as it is.
export
bindReq : {pre : _} ->
          FC -> Env Term pre -> (sub : Thin pre vs) ->
          List (PiInfo RawImp, Name) ->
          Term pre -> (List (PiInfo RawImp, Name), ClosedTerm)
bindReq {pre} fc env Refl ns tm
    = (ns, abstractEnvType fc env tm)
bindReq {pre = n :: _} fc (b :: env) (Keep p) ns tm
    = bindReq fc env p ((plicit b, n) :: ns)
         (Bind fc _ (Pi (binderLoc b) (multiplicity b) Explicit (binderType b)) tm)
bindReq fc env (Drop p) ns tm
    = bindReq fc env p ns tm

||| The arguments a `with` clause passes to its generated helper, in the order
||| `bindReq` and `bindNotReq` abstract them: outer environment variables
||| (non-lets, at `Refl`), required pattern variables (`Keep`), and remaining
||| pattern variables (`Drop`), each outermost first. Constructing `Local`
||| terms directly from `env` and `sub` preserves variable identity when a
||| local pattern shadows a name from an enclosing scope.
export
withCallArgs : {vs : Scope} -> FC -> Env Term vs -> Thin pre vs ->
               (List (Term vs), List (Term vs), List (Term vs))
withCallArgs fc env sub = go [<] env sub [] []
  where
    localAt : {0 seen : SnocList Name} -> {0 x : Name} -> {0 xs : Scope} ->
              Bool -> SizeOf seen -> Term (seen <>> x :: xs)
    localAt letVar s = let MkVar p = mkVarChiply {nm = x} s in Local fc (Just letVar) _ p

    notLetArgs : {0 seen : SnocList Name} -> {0 xs : Scope} -> SizeOf seen ->
                 Env Term xs -> List (Term (seen <>> xs)) -> List (Term (seen <>> xs))
    notLetArgs _ [] acc = acc
    notLetArgs s (b :: bs) acc
        = notLetArgs (s :< _) bs (if isLet b then acc else localAt False s :: acc)

    go : {0 seen : SnocList Name} -> {0 pre', xs : Scope} -> SizeOf seen ->
         Env Term xs -> Thin pre' xs ->
         List (Term (seen <>> xs)) -> List (Term (seen <>> xs)) ->
         (List (Term (seen <>> xs)), List (Term (seen <>> xs)), List (Term (seen <>> xs)))
    go s env Refl reqs notreqs = (notLetArgs s env [], reqs, notreqs)
    go s (b :: env) (Keep p) reqs notreqs
        = go (s :< _) env p (localAt (isLet b) s :: reqs) notreqs
    go s (b :: env) (Drop p) reqs notreqs
        = go (s :< _) env p reqs (localAt (isLet b) s :: notreqs)
