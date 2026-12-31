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

topUniv : Name
topUniv = MN (known Ktop) 0

addUnivEdge : Name -> Name -> UnivGraph -> Either String UnivGraph
addUnivEdge u v g =
  if u == topUniv || v == topUniv
     then Left ("Impredicative top universe constraint: " ++ show u ++ " < " ++ show v)
     else if u == v
             then Left ("Self-referential universe constraint: " ++ show u ++ " < " ++ show v)
             else let prev = fromMaybe [] (lookup u g.edges)
                      edges' = if v `elem` prev then g.edges else insert u (v :: prev) g.edges
                  in Right ({ edges := edges' } g)

foldlEither : Foldable t => (a -> b -> Either e a) -> a -> t b -> Either e a
foldlEither f acc xs = foldl (\m, x => m >>= \a => f a x) (Right acc) xs

foldlEitherC : Foldable t => (a -> b -> Core (Either e a)) -> a -> t b -> Core (Either e a)
foldlEitherC f acc xs = foldlC (\m, x => case m of { Left e => pure (Left e); Right a => f a x }) (Right acc) xs

recordUnivsIn : (target : Name) -> Term vars -> UnivGraph -> Either String UnivGraph
recordUnivsIn target (TType _ u) g = addUnivEdge u target g
recordUnivsIn target (Meta _ _ _ args) g = foldlEither (\acc, a => recordUnivsIn target a acc) g args
recordUnivsIn target (Bind _ _ b sc) g
    = do g1 <- foldlEither (\acc, t => recordUnivsIn target t acc) g b
         recordUnivsIn target sc g1
recordUnivsIn target (App _ f a) g = recordUnivsIn target f g >>= recordUnivsIn target a
recordUnivsIn target (As _ _ a p) g = recordUnivsIn target a g >>= recordUnivsIn target p
recordUnivsIn target (TDelayed _ _ t) g = recordUnivsIn target t g
recordUnivsIn target (TDelay _ _ ty t) g = recordUnivsIn target ty g >>= recordUnivsIn target t
recordUnivsIn target (TForce _ _ t) g = recordUnivsIn target t g
recordUnivsIn target (Erased _ (Dotted t)) g = recordUnivsIn target t g
recordUnivsIn _ _ g = Right g

checkDomains : Name -> Term vars -> UnivGraph -> Either String UnivGraph
checkDomains target (Bind _ _ (Pi _ _ _ dom) sc) g
    = recordUnivsIn target dom g >>= checkDomains target sc
checkDomains _ _ g = Right g

matchSpine : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
             Defs -> ClosedNF -> List (Term vars) -> UnivGraph ->
             Core (Either String UnivGraph)
matchSpine defs (NBind _ _ (Pi _ _ _ dom) sc) (a :: as) acc = do
  Right acc1 <- case !(evalClosure defs dom) of
                     NType _ v => pure (recordUnivsIn v a acc)
                     _ => pure (Right acc)
    | Left err => pure (Left err)
  case as of
       [] => pure (Right acc1)
       _ => do scNF <- applyScope defs sc (toClosure defaultOpts Env.empty (Erased EmptyFC Placeholder))
               matchSpine defs scNF as acc1
matchSpine _ _ _ acc = pure (Right acc)

walkTermUniv : {auto c : Ref Ctxt Defs} -> UnivGraph -> Term vars -> Core (Either String UnivGraph)

-- An unknown stands for its solution, which is walked with its type where it
-- is first met. A proof that holds an open one is not finished.
walkUnknown : {auto c : Ref Ctxt Defs} ->
              UnivGraph -> Name -> MetaId -> List (Term vars) -> Core (Either String UnivGraph)
walkUnknown g n i args = do
  Just entry <- lookupMeta i | Nothing => pure unsolved
  let Just soln = metaSolutionTerm entry | Nothing => pure unsolved
  let unwalked = if isJust (lookup i g.solutions) then [] else [entry.type, soln]
  Right g1 <- foldlEitherC walkTermUniv ({ solutions $= insert i () } g) unwalked
    | Left err => pure (Left err)
  defs <- get Ctxt
  matchSpine defs !(nf defs Env.empty entry.type) args g1
  where
    unsolved : Either String UnivGraph
    unsolved = Left ("Open hole in proof closure: " ++ show n)

walkTermUniv g tm@(App _ _ _) = do
  let (hd, args) = getFnArgs tm
  Right g1 <- case hd of
                   Ref _ _ fn => do
                     Just fnDef <- lookupReached fn | Nothing => pure (Right g)
                     defs <- get Ctxt
                     matchSpine defs !(nf defs Env.empty fnDef.type) args g
                   Meta _ n i margs => do
                     Right g0 <- walkUnknown g n i (margs ++ args) | Left err => pure (Left err)
                     foldlEitherC walkTermUniv g0 margs
                   _ => walkTermUniv g hd
    | Left err => pure (Left err)
  foldlEitherC walkTermUniv g1 args
walkTermUniv g (Bind _ _ b sc) = do
  Right g1 <- foldlEitherC walkTermUniv g b | Left err => pure (Left err)
  walkTermUniv g1 sc
walkTermUniv g (Meta _ n i args) = do
  Right g1 <- walkUnknown g n i args | Left err => pure (Left err)
  foldlEitherC walkTermUniv g1 args
walkTermUniv g (As _ _ a p) = do
  Right g1 <- walkTermUniv g a | Left err => pure (Left err)
  walkTermUniv g1 p
walkTermUniv g (TDelayed _ _ t) = walkTermUniv g t
walkTermUniv g (TDelay _ _ ty t) = do
  Right g1 <- walkTermUniv g ty | Left err => pure (Left err)
  walkTermUniv g1 t
walkTermUniv g (TForce _ _ t) = walkTermUniv g t
walkTermUniv g (Erased _ (Dotted t)) = walkTermUniv g t
walkTermUniv g _ = pure (Right g)

hasUnivCycle : NameMap (List Name) -> Either String ()
hasUnivCycle edgeMap = map (const ()) (dfsList empty empty (keys edgeMap))
  where
    mutual
      dfsList : NameMap () -> NameMap () -> List Name -> Either String (NameMap ())
      dfsList _ done [] = Right done
      dfsList visiting done (x :: xs) = do
        done' <- dfsNode visiting done x
        dfsList visiting done' xs

      dfsNode : NameMap () -> NameMap () -> Name -> Either String (NameMap ())
      dfsNode visiting done u =
        if isJust (lookup u visiting)
           then Left ("Cyclic universe constraint at " ++ show u)
           else if isJust (lookup u done)
                   then Right done
                   else do
                     let nexts = fromMaybe [] (lookup u edgeMap)
                     done' <- dfsList (insert u () visiting) done nexts
                     Right (insert u () done')

||| Fail-closed universe stratification check over the transitive dependency
||| closure of `roots`. Does not alter `Convert` or claim the unstratified
||| surface theory is consistent.
export
checkProofStratified : {auto c : Ref Ctxt Defs} ->
                       List Name -> Core UniverseStratification
checkProofStratified roots = do
  atotal <- toResolvedNames (NS builtinNS (knownUN Kassert_total))
  res <- walkDefs atotal (MkUnivGraph empty empty empty) roots
  pure $ case res of
              Left err => Unstratified err
              Right g => case hasUnivCycle g.edges of
                              Left err => Unstratified err
                              Right () => Stratified
  where
    walkDefs : Name -> UnivGraph -> List Name -> Core (Either String UnivGraph)
    walkDefs _ g [] = pure (Right g)
    walkDefs atotal g (n :: ns) = do
      Just def <- lookupReached n | Nothing => walkDefs atotal g ns
      let key = fullname def
      if isJust (lookup key g.visited)
         then walkDefs atotal g ns
         else if isEscapeHatch def
                 then pure (Left ("Escape hatch in proof closure: " ++ show key))
                 else do
                   let g0 = { visited $= insert key () } g
                   Right g1 <- walkTermUniv g0 def.type | Left err => pure (Left err)
                   tyRefs <- keys <$> termRefs atotal def.type
                   let rest = map fst (refersTo def) ++ tyRefs ++ ns
                   case definition def of
                        TCon _ _ _ _ _ mcons _ => do
                          let cons = fromMaybe [] mcons
                          defs <- get Ctxt
                          (_, retNF) <- signature defs Env.empty !(nf defs Env.empty def.type)
                          case retNF of
                               NType _ tUniv => do
                                 Right g2 <- foldlEitherC (checkCtor tUniv) g1 cons
                                   | Left err => pure (Left err)
                                 walkDefs atotal g2 (cons ++ tyRefs ++ ns)
                               _ => walkDefs atotal g1 (cons ++ tyRefs ++ ns)
                        PMDef _ _ body => do
                          tree <- treeOf body
                          Right g2 <- walkTreeUniv g1 tree | Left err => pure (Left err)
                          bodyRefs <- keys <$> treeRefs atotal tree
                          walkDefs atotal g2 (bodyRefs ++ rest)
                        ExternDef {} => walkDefs atotal g1 rest
                        ForeignDef {} => walkDefs atotal g1 rest
                        Builtin {} => walkDefs atotal g1 rest
                        DCon {} => walkDefs atotal g1 rest
                        UniverseLevel {} => walkDefs atotal g1 rest
                        -- Declared, and given no meaning here or not yet.
                        _ => pure (Left ("Open definition in proof closure: " ++ show key))
      where
        checkCtor : Name -> UnivGraph -> Name -> Core (Either String UnivGraph)
        checkCtor tUniv acc cn = do
          Just cdef <- lookupReached cn | Nothing => pure (Right acc)
          pure (checkDomains tUniv cdef.type acc)

        walkTreeUniv : {0 args : Scope} -> UnivGraph -> CaseTree args -> Core (Either String UnivGraph)
        walkTreeUniv acc (STerm _ tm) = walkTermUniv acc tm
        walkTreeUniv acc (Case _ _ scTy alts) = do
          Right acc1 <- walkTermUniv acc scTy | Left err => pure (Left err)
          foldlEitherC walkAlt acc1 alts
          where
            walkAlt : UnivGraph -> CaseAlt args -> Core (Either String UnivGraph)
            walkAlt a (ConCase _ _ _ sc) = walkTreeUniv a sc
            walkAlt a (DelayCase _ _ sc) = walkTreeUniv a sc
            walkAlt a (ConstCase _ sc) = walkTreeUniv a sc
            walkAlt a (DefaultCase sc) = walkTreeUniv a sc
        walkTreeUniv acc Unmatched = pure (Right acc)
        walkTreeUniv acc Impossible = pure (Right acc)
