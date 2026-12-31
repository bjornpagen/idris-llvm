-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Termination

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.TT
import Core.Value

import Core.Termination.CallGraph
import Core.Termination.Positivity
import Core.Termination.References
import Core.Termination.SizeChange

import Data.List
import Data.Maybe
import Libraries.Data.IntMap
import Libraries.Data.NameMap

%default covering

-- Check whether a function is terminating, and record in the context
export
checkTerminating : {auto c : Ref Ctxt Defs} ->
                   FC -> Name -> Core Terminating
checkTerminating loc n
    = do tot <- getTotality loc n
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
         case definition def of
              TCon {} => checkPositive loc (Resolved idx)
              _ => checkTerminating loc (Resolved idx)

||| Result of checking whether a closed proof dependency closure is
||| predicatively universe-stratified (no `Type : Type` or universe cycles).
public export
data UniverseStratification
  = Stratified
  | Unstratified String

public export
Eq UniverseStratification where
  Stratified == Stratified = True
  Unstratified a == Unstratified b = a == b
  _ == _ = False

-- Collect strict universe constraints `u < v` across a closed proof closure
-- without changing source conversion rules.
record UnivGraph where
  constructor MkUnivGraph
  edges : NameMap (List Name)
  visited : NameMap ()
  solutions : MetaMap () -- the unknowns whose solutions are walked
  verdict : UniverseStratification -- the first reason met against it

data Universes : Type where

parameters {auto c : Ref Ctxt Defs} {auto g : Ref Universes UnivGraph}
  unstratified : String -> Core ()
  unstratified why = update Universes { verdict $= \v => if v == Stratified then Unstratified why else v }

  addUnivEdge : Name -> Name -> Core ()
  addUnivEdge u v =
    if u == topUniv || v == topUniv
       then unstratified ("Impredicative top universe constraint: " ++ show u ++ " < " ++ show v)
       else if u == v
               then unstratified ("Self-referential universe constraint: " ++ show u ++ " < " ++ show v)
               else update Universes { edges $= \edges => let prev = fromMaybe [] (lookup u edges) in
                                         if v `elem` prev then edges else insert u (v :: prev) edges }
    where
      topUniv : Name
      topUniv = MN (known Ktop) 0

  recordUnivsIn : (target : Name) -> Term vars -> Core ()
  recordUnivsIn target (TType _ u) = addUnivEdge u target
  recordUnivsIn target (Meta _ _ _ args) = traverse_ (recordUnivsIn target) args
  recordUnivsIn target (Bind _ _ b sc)
      = do traverse_ (recordUnivsIn target) (toList b)
           recordUnivsIn target sc
  recordUnivsIn target (App _ f a) = do recordUnivsIn target f; recordUnivsIn target a
  recordUnivsIn target (As _ _ a p) = do recordUnivsIn target a; recordUnivsIn target p
  recordUnivsIn target (TDelayed _ _ t) = recordUnivsIn target t
  recordUnivsIn target (TDelay _ _ ty t) = do recordUnivsIn target ty; recordUnivsIn target t
  recordUnivsIn target (TForce _ _ t) = recordUnivsIn target t
  recordUnivsIn target (Erased _ (Dotted t)) = recordUnivsIn target t
  recordUnivsIn _ _ = pure ()

  checkDomains : Name -> Term vars -> Core ()
  checkDomains target (Bind _ _ (Pi _ _ _ dom) sc)
      = do recordUnivsIn target dom; checkDomains target sc
  checkDomains _ _ = pure ()

  -- The arguments of something of this type, each at the universe it is given.
  matchSpine : ClosedTerm -> List (Term vars) -> Core ()
  matchSpine type args = do defs <- get Ctxt; go defs !(nf defs Env.empty type) args
    where
      go : Defs -> ClosedNF -> List (Term vars) -> Core ()
      go defs (NBind _ _ (Pi _ _ _ dom) sc) (a :: as) = do
        NType _ v <- evalClosure defs dom | _ => next as
        recordUnivsIn v a
        next as
        where
          next : List (Term vars) -> Core ()
          next [] = pure ()
          next as = go defs !(applyScope defs sc (toClosure defaultOpts Env.empty (Erased EmptyFC Placeholder))) as
      go _ _ _ = pure ()

  -- An unknown stands for its solution, which is walked with its type where it
  -- is first met. A proof that holds an open one is not finished.
  walkTermUniv : Term vars -> Core ()
  walkUnknown : Name -> MetaId -> List (Term vars) -> Core ()
  walkUnknown n i args = do
    Just (type, soln) <- (>>= \entry => (entry.type,) <$> metaSolutionTerm entry) <$> lookupMeta i
      | Nothing => unstratified ("Open hole in proof closure: " ++ show n)
    walked <- lookup i . solutions <$> get Universes
    update Universes { solutions $= insert i () }
    when (isNothing walked) $ do walkTermUniv type; walkTermUniv soln
    matchSpine type args

  walkTermUniv tm@(App _ _ _) = do
    let (hd, args) = getFnArgs tm
    case hd of
         Ref _ _ fn => do Just def <- lookupReached fn | Nothing => pure ()
                          matchSpine def.type args
         Meta _ n i margs => do walkUnknown n i (margs ++ args)
                                traverse_ walkTermUniv margs
         _ => walkTermUniv hd
    traverse_ walkTermUniv args
  walkTermUniv (Bind _ _ b sc) = do traverse_ walkTermUniv (toList b); walkTermUniv sc
  walkTermUniv (Meta _ n i args) = do walkUnknown n i args; traverse_ walkTermUniv args
  walkTermUniv (As _ _ a p) = do walkTermUniv a; walkTermUniv p
  walkTermUniv (TDelayed _ _ t) = walkTermUniv t
  walkTermUniv (TDelay _ _ ty t) = do walkTermUniv ty; walkTermUniv t
  walkTermUniv (TForce _ _ t) = walkTermUniv t
  walkTermUniv (Erased _ (Dotted t)) = walkTermUniv t
  walkTermUniv _ = pure ()

  walkDefs : (aTotal : Name) -> List Name -> Core ()
  walkDefs _ [] = pure ()
  walkDefs aTotal (n :: ns) = do
    Just def <- lookupReached n | Nothing => walkDefs aTotal ns
    let key = fullname def
    MkUnivGraph _ visited _ Stratified <- get Universes | _ => pure ()
    if isJust (lookup key visited) then walkDefs aTotal ns else do
      update Universes { visited $= insert key () }
      when (isEscapeHatch def) $ unstratified ("Escape hatch in proof closure: " ++ show key)
      walkTermUniv def.type
      tyRefs <- keys <$> termRefs aTotal def.type
      let rest = map fst (refersTo def) ++ tyRefs ++ ns
      case definition def of
           TCon _ _ _ _ _ mcons _ => do
             let cons = fromMaybe [] mcons
             defs <- get Ctxt
             (_, NType _ univ) <- signature defs Env.empty !(nf defs Env.empty def.type)
               | _ => walkDefs aTotal (cons ++ tyRefs ++ ns)
             for_ cons $ \cn => do Just con <- lookupReached cn | Nothing => pure ()
                                   checkDomains univ con.type
             walkDefs aTotal (cons ++ tyRefs ++ ns)
           PMDef _ _ body => do
             tree <- treeOf body
             ignore $ traverseTerms @{Applicative.CORE} pure (\tm => tm <$ walkTermUniv tm) tree
             walkDefs aTotal (keys !(treeRefs aTotal tree) ++ rest)
           -- Declared, and given no meaning here or not yet.
           None => unstratified ("Open definition in proof closure: " ++ show key)
           Hole => unstratified ("Open definition in proof closure: " ++ show key)
           _ => walkDefs aTotal rest

hasUnivCycle : NameMap (List Name) -> Either String ()
hasUnivCycle edges = map (const ()) (visit empty empty (keys edges))
  where
    visit : (above, done : NameMap ()) -> List Name -> Either String (NameMap ())
    visit _ done [] = Right done
    visit above done (u :: us) =
      if isJust (lookup u above) then Left ("Cyclic universe constraint at " ++ show u)
         else if isJust (lookup u done) then visit above done us
         else do done <- visit (insert u () above) done (fromMaybe [] (lookup u edges))
                 visit above (insert u () done) us

||| Fail-closed universe stratification check over the transitive dependency
||| closure of `roots`. Does not alter `Convert` or claim the unstratified
||| surface theory is consistent.
export
checkProofStratified : {auto c : Ref Ctxt Defs} ->
                       List Name -> Core UniverseStratification
checkProofStratified roots = do
  aTotal <- toResolvedNames (NS builtinNS (knownUN Kassert_total))
  _ <- newRef Universes (MkUnivGraph empty empty empty Stratified)
  walkDefs aTotal roots
  MkUnivGraph edges _ _ Stratified <- get Universes | found => pure found.verdict
  pure $ either Unstratified (const Stratified) (hasUnivCycle edges)
