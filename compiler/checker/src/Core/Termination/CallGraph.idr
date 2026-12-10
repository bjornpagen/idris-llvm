-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Termination.CallGraph

import Core.Case.CaseTree
import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Normalise.Run
import Core.Options
import Core.Value

import Libraries.Data.List.SizeOf
import Libraries.Data.SparseMatrix

import Data.List1
import Data.SortedMap
import Data.SortedSet
import Data.String

%default covering

-- The label of a comparison's memo of the pairs it has compared.
data SizeMemo : Type where

-- A step from a term into one of its parts: into the term a dotted pattern
-- holds, into either side of an as pattern, into a metavariable's
-- solution, or into an application's argument, by its position.
data Step = Undotted | AsPattern | AsTerm | Solution | Argument Nat

Eq Step where
  Undotted == Undotted = True
  AsPattern == AsPattern = True
  AsTerm == AsTerm = True
  Solution == Solution = True
  Argument i == Argument j = i == j
  _ == _ = False

Ord Step where
  compare (Argument i) (Argument j) = compare i j
  compare x y = compare (kind x) (kind y)
    where
      kind : Step -> Nat
      kind Undotted = 0
      kind AsPattern = 1
      kind AsTerm = 2
      kind Solution = 3
      kind (Argument _) = 4

data Guardedness = Toplevel | Unguarded | Guarded | InDelay

Eq Guardedness where
  x == y = rank x == rank y
    where
      rank : Guardedness -> Nat
      rank Toplevel = 0
      rank Unguarded = 1
      rank Guarded = 2
      rank InDelay = 3

Ord Guardedness where
  compare x y = compare (rank x) (rank y)
    where
      rank : Guardedness -> Nat
      rank Toplevel = 0
      rank Unguarded = 1
      rank Guarded = 2
      rank InDelay = 3

-- The label of the set of the normal form's `let`s whose value's calls have
-- been read, by the `let`'s place among the normal form's binders and the
-- guardedness it was read at: a value is read once at each guardedness its
-- variable is used at, however often it is used (`findSC`).
data LetsRead : Type where

Show Guardedness where
  show Toplevel = "Toplevel"
  show Unguarded = "Unguarded"
  show Guarded = "Guarded"
  show InDelay = "InDelay"

-- Each kind of node that holds terms is compared by a function of its own,
-- so that every recursive call is on a part of its arguments.
mutual
  total
  sizeEqPi : {auto 0 cv : CompatibleVars rhsVars lhsVars} ->
             PiInfo (Term rhsVars) -> PiInfo (Term lhsVars) -> Bool
  sizeEqPi Implicit Implicit = True
  sizeEqPi Explicit Explicit = True
  sizeEqPi AutoImplicit AutoImplicit = True
  sizeEqPi (DefImplicit t) (DefImplicit t') = sizeEq t t'
  sizeEqPi _ _ = False

  total
  sizeEqBinder : {auto 0 cv : CompatibleVars rhsVars lhsVars} ->
                 Binder (Term rhsVars) -> Binder (Term lhsVars) -> Bool
  sizeEqBinder (Lam _ c p ty) (Lam _ c' p' ty')
      = c == c' && sizeEqPi p p' && sizeEq ty ty'
  sizeEqBinder (Let _ c v ty) (Let _ c' v' ty')
      = c == c' && sizeEq v v' && sizeEq ty ty'
  sizeEqBinder (Pi _ c p ty) (Pi _ c' p' ty')
      = c == c' && sizeEqPi p p' && sizeEq ty ty'
  sizeEqBinder (PVar _ c p ty) (PVar _ c' p' ty')
      = c == c' && sizeEqPi p p' && sizeEq ty ty'
  sizeEqBinder (PLet _ c v ty) (PLet _ c' v' ty')
      = c == c' && sizeEq v v' && sizeEq ty ty'
  sizeEqBinder (PVTy _ c ty) (PVTy _ c' ty') = c == c' && sizeEq ty ty'
  sizeEqBinder _ _ = False

  -- Pairwise, as `zip` pairs: what one list holds past the other's end is
  -- not compared.
  total
  sizeEqTerms : {auto 0 cv : CompatibleVars rhsVars lhsVars} ->
                List (Term rhsVars) -> List (Term lhsVars) -> Bool
  sizeEqTerms (t :: ts) (u :: us) = sizeEq t u && sizeEqTerms ts us
  sizeEqTerms _ _ = True

  total
  sizeEq : {auto 0 cv : CompatibleVars rhsVars lhsVars} ->
           Term rhsVars -> -- RHS
           Term lhsVars -> -- LHS: may contain dot-patterns, try both sides of as patterns
           Bool
  sizeEq (Local _ _ idx _) (Local _ _ idx' _) = idx == idx'
  sizeEq (Ref _ _ n) (Ref _ _ n') = n == n'
  sizeEq (Meta _ _ i args) (Meta _ _ i' args') = i == i' && sizeEqTerms args args'
  sizeEq (Bind _ _ b sc) (Bind _ _ b' sc') = sizeEqBinder b b' && sizeEq sc sc'
  sizeEq (App _ f a) (App _ f' a') = sizeEq f f' && sizeEq a a'
  sizeEq (As _ _ a p) p' = sizeEq p p'
  sizeEq p (As _ _ a p') = sizeEq p a || sizeEq p p'
  sizeEq (TDelayed _ _ t) (TDelayed _ _ t') = sizeEq t t'
  sizeEq (TDelay _ _ t x) (TDelay _ _ t' x') = sizeEq t t' && sizeEq x x'
  sizeEq (TForce _ _ t) (TForce _ _ t') = sizeEq t t'
  sizeEq (PrimVal _ c) (PrimVal _ c') = c == c'
  -- traverse dotted LHS terms
  sizeEq t (Erased _ (Dotted t')) = eqTerm t t' -- t' is no longer a pattern
  sizeEq (TType {}) (TType {}) = True
  sizeEq _ _ = False

-- Remove all force and delay annotations which are nothing to do with
-- coinduction meaning that all Delays left guard coinductive calls.
delazy : Defs -> Term vars -> Term vars
delazy defs (TDelayed fc r tm)
    = let tm' = delazy defs tm in
          case r of
               LInf => TDelayed fc r tm'
               _ => tm'
delazy defs (TDelay fc d ty tm)
    = let ty' = delazy defs ty
          tm' = delazy defs tm in
          case d.reason of
               LInf => TDelay fc d ty' tm'
               _ => tm'
delazy defs (TForce fc r t)
    = case r of
           LInf => TForce fc r (delazy defs t)
           _ => delazy defs t
delazy defs (Meta fc n i args) = Meta fc n i (map (delazy defs) args)
delazy defs (Bind fc x b sc)
    = Bind fc x (map (delazy defs) b) (delazy defs sc)
delazy defs (App fc f a) = App fc (delazy defs f) (delazy defs a)
delazy defs (As fc s a p) = As fc s (delazy defs a) (delazy defs p)
delazy defs tm = tm

-- A term as deep as `depth`, measured as `unfoldLets` measures, each part
-- below it erased: as much of it as a comparison with a pattern reads.
truncated : Nat -> Term vars -> Term vars
truncated Z tm = Erased (getLoc tm) Placeholder
truncated depth@(S k) (App fc f a) = App fc (truncated depth f) (truncated k a)
truncated depth (As fc s a p) = As fc s (truncated depth a) (truncated depth p)
truncated depth (Meta fc n i args) = Meta fc n i (map (truncated depth) args)
truncated (S k) (Bind fc x b sc) = Bind fc x (map (truncated k) b) (truncated k sc)
truncated (S k) (TDelayed fc r t) = TDelayed fc r (truncated k t)
truncated (S k) (TDelay fc r ty t) = TDelay fc r (truncated k ty) (truncated k t)
truncated (S k) (TForce fc r t) = TForce fc r (truncated k t)
truncated _ tm = tm

-- The normal form the graph is read off shares each `let`'s value, which
-- it reads back once, at the `let`, and refers to by the variable; the
-- term with every such value put in, which a comparison with a pattern
-- reads, is unfolded from it only as deep as the comparison reads: `depth`
-- deep, a function and the head of its application at one depth, each
-- argument one deeper. `inner` counts the normal form's own binders in
-- scope: a `let` of the clause's environment, past them, stays the
-- variable the normal form leaves it.
unfoldLets : {vars : _} -> Env Term vars -> (inner : Nat) -> Nat -> Term vars -> Term vars
unfoldLets env inner Z tm = tm
unfoldLets env inner depth tm@(Local _ _ idx p)
    = if idx >= inner then tm else
        case letValueAt p env of
             Just val => unfoldLets env inner depth val
             Nothing => tm
unfoldLets env inner depth@(S k) (App fc f a)
    = App fc (unfoldLets env inner depth f) (unfoldLets env inner k a)
unfoldLets env inner depth (As fc s a p)
    = As fc s (unfoldLets env inner depth a) (unfoldLets env inner depth p)
-- A metavariable's solution may put its arguments at any depth.
unfoldLets env inner depth (Meta fc n i args)
    = Meta fc n i (map (unfoldLets env inner depth) args)
-- A `let` inside the term: its scope with the value put in, each as deep
-- as it is read.
unfoldLets env inner depth (Bind fc x (Let _ _ v _) sc)
    = unfoldLets env inner depth (subst (truncated depth v) (truncated depth sc))
unfoldLets env inner (S k) (Bind fc x b sc)
    = Bind fc x (map (unfoldLets env inner k) b) (unfoldLets (b :: env) (S inner) k sc)
unfoldLets env inner (S k) (TDelayed fc r t) = TDelayed fc r (unfoldLets env inner k t)
unfoldLets env inner (S k) (TDelay fc r ty t)
    = TDelay fc r (unfoldLets env inner k ty) (unfoldLets env inner k t)
unfoldLets env inner (S k) (TForce fc r t) = TForce fc r (unfoldLets env inner k t)
unfoldLets env inner _ tm = tm

-- How deep a pattern is, measured as `unfoldLets` measures.
patternDepth : Term vars -> Nat
patternDepth (App _ f a) = max (patternDepth f) (S (patternDepth a))
patternDepth (As _ _ a p) = max (patternDepth a) (patternDepth p)
patternDepth (Erased _ (Dotted t)) = patternDepth t
patternDepth (Meta _ _ _ args) = S (foldr (max . patternDepth) Z args)
patternDepth (Bind _ _ b sc)
    = S (max (patternDepth (binderType b)) (patternDepth sc))
patternDepth (TDelayed _ _ t) = S (patternDepth t)
patternDepth (TDelay _ _ ty t) = S (max (patternDepth ty) (patternDepth t))
patternDepth (TForce _ _ t) = S (patternDepth t)
patternDepth _ = Z

-- The depth to which a term compared with the patterns is read: below the
-- deepest, where a comparison finds the term deeper than the pattern.
comparedDepth : List (Term vars) -> Nat
comparedDepth pats = S (S (foldr (max . patternDepth) Z pats))

-- The reads of the values of the `let`s bound below `level`, counted among
-- the normal form's binders: those at it or above were bound by binders
-- the walk has left. Each read is dropped once, so the reads of a
-- right-hand side cost what they are.
below : Nat -> SortedSet (Nat, Guardedness) -> SortedSet (Nat, Guardedness)
below level seen
    = case SortedSet.rightMost seen of
           Just read@(l, _) => if l >= level then below level (SortedSet.delete read seen) else seen
           Nothing => seen

mutual
  -- The calls the RHS makes, after `found`, in the order the walk meets
  -- them. Each is added once, where it is met, so the calls a term makes
  -- cost what they are, however deep the applications they stand in.
  -- `inner` counts the normal form's own binders the walk is under: a
  -- `let`'s place among them, from the outside, names its reads.
  findSC : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto lr : Ref LetsRead (SortedSet (Nat, Guardedness))} ->
           Defs -> Env Term vars -> (inner : Nat) -> Guardedness ->
           List (Term vars) -> -- LHS args
           Term vars -> -- RHS
           SnocList SCCall -> Core (SnocList SCCall)
  -- A `let`'s value is read where its variable is used, as the term with
  -- the value put in would show it (`letCalls`), not at the binder: a
  -- value nothing uses makes no call.
  findSC defs env inner g pats (Bind fc n b sc) found
       = do update LetsRead (below inner)
            findSC defs (b :: env) (S inner) g (map weaken pats) sc found
  -- If we're Guarded and find a Delay, continue with the argument as InDelay
  findSC defs env inner Guarded pats (TDelay _ _ _ tm) found
      = findSC defs env inner InDelay pats tm found
  findSC defs env inner g pats (TDelay _ _ _ tm) found
      = findSC defs env inner g pats tm found
  findSC defs env inner g pats (TForce _ _ tm) found
      = findSC defs env inner Unguarded pats tm found
  findSC {vars} defs env inner g pats tm found
      = do let (fn, args) = getFnArgs tm
           Nothing <- letCalls fn args
               | Just res => pure res
           False <- isAssertTotal fn
               | True => pure found
           -- if it's a 'case' or 'if' just go straight into the arguments
           Nothing <- handleCase fn args
               | Just res => pure res
           fn' <- conIfGuarded fn -- pretend it's a data constructor if
                                  -- it has the AllGuarded flag
           case (g, fn', args) of
    -- If we're InDelay and find a constructor (or a function call which is
    -- guaranteed to return a constructor; AllGuarded set), continue as InDelay
             (InDelay, Ref fc (DataCon {}) cn, args) =>
                 inArgs InDelay args
             -- If we're InDelay otherwise, just check the arguments, the
             -- function call is okay
             (InDelay, _, args) =>
                 inArgs Unguarded args
             (Guarded, Ref fc (DataCon {}) cn, args) =>
                    findSCcall defs env inner Guarded pats fc cn args found
             (Toplevel, Ref fc (DataCon {}) cn, args) =>
                    findSCcall defs env inner Guarded pats fc cn args found
             (_, Ref fc Func fn, args) =>
                 do logC "totality" 50 $
                       do pure $ "Looking up type of " ++ show !(toFullNames fn)
                    findSCcall defs env inner Unguarded pats fc fn args found
             (_, f, args) =>
                 inArgs Unguarded args
      where
        -- The calls of each argument in turn, after `found`.
        inArgs : Guardedness -> List (Term vars) -> Core (SnocList SCCall)
        inArgs h args = foldlC (\acc, arg => findSC defs env inner h pats arg acc) found args

        -- A variable a `let` of the normal form binds stands for its value:
        -- the calls its value makes, read once at each guardedness it is
        -- used at. The normal form refers to a shared value only where it
        -- stands unapplied.
        letCalls : Term vars -> List (Term vars) -> Core (Maybe (SnocList SCCall))
        letCalls (Local fc _ idx p) []
            = if idx >= inner then pure Nothing else
                case letValueAt p env of
                     Just val =>
                       do let key = (minus inner (S idx), g)
                          seen <- get LetsRead
                          if SortedSet.contains key seen
                             then pure (Just found)
                             else do put LetsRead (SortedSet.insert key seen)
                                     Just <$> findSC defs env inner g pats val found
                     Nothing => pure Nothing
        letCalls _ _ = pure Nothing

        handleCase : Term vars -> List (Term vars) -> Core (Maybe (SnocList SCCall))
        handleCase (Ref fc nt n) args
            = do n' <- toFullNames n
                 if caseFn n'
                    then Just <$> findSCcall defs env inner g pats fc n args found
                    else pure Nothing
        handleCase _ _ = pure Nothing

        isAssertTotal : Term vars -> Core Bool
        isAssertTotal (Ref fc Func fn)
            = pure $ !(toFullNames fn) == NS builtinNS (knownUN Kassert_total)
        isAssertTotal tm = pure False

        conIfGuarded : Term vars -> Core (Term vars)
        conIfGuarded (Ref fc Func n)
            = do defs <- get Ctxt
                 Just gdef <- lookupCtxtExact n (gamma defs)
                      | Nothing => pure $ Ref fc Func n
                 if AllGuarded `elem` flags gdef
                    then pure $ Ref fc (DataCon 0 0) n
                    else pure $ Ref fc Func n
        conIfGuarded tm = pure tm

  plusLazy : Core SizeChange -> Core SizeChange -> Core SizeChange
  plusLazy x y = case !x of Smaller => pure Smaller; x => pure $ x |+| !y

  -- Where a comparison stands: the steps from the term checked (the RHS)
  -- to the subterm compared, and from the argument it might be smaller
  -- than (the LHS) to its subterm, innermost first. The steps name the
  -- subterms, and a comparison is a function of the two, so each pair is
  -- compared once: the comparisons that descend the argument alone and
  -- those that descend both in step reach the same pair along every
  -- interleaving of the two, exponentially many in the depth of a
  -- constructor matched on both sides, and remembering each pair bounds
  -- the work by the product of the two terms' sizes.

  -- Return whether first argument is structurally smaller than the second.
  sizeCompare : {auto defs : Defs} ->
                {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                (rhsAt, lhsAt : List Step) ->
                Term vars -> -- RHS: term we're checking
                Term vars -> -- LHS: argument it might be smaller than
                Core SizeChange

  compareNew : {auto defs : Defs} ->
               {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
               (rhsAt, lhsAt : List Step) -> Term vars -> Term vars -> Core SizeChange
  sizeCompareCon : {auto defs : Defs} ->
                   {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                   (rhsAt, lhsAt : List Step) -> Term vars -> Term vars -> Core Bool
  sizeCompareTyCon : {auto defs : Defs} ->
                     {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                     (rhsAt, lhsAt : List Step) -> Term vars -> Term vars -> Core Bool
  sizeCompareConArgs : {auto defs : Defs} ->
                       {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                       (rhsAt, lhsAt : List Step) -> Term vars -> Nat -> List (Term vars) -> Core Bool
  sizeCompareProdConArgs : {auto defs : Defs} ->
                           {auto memo : Ref SizeMemo (SortedMap (List Step, List Step) SizeChange)} ->
                           (rhsAt, lhsAt : List Step) -> Nat ->
                           List (Term vars) -> List (Term vars) -> Core SizeChange

  sizeCompare rhsAt lhsAt s t
      = case lookup (rhsAt, lhsAt) !(get SizeMemo) of
             Just c => pure c
             Nothing => do c <- compareNew rhsAt lhsAt s t
                           update SizeMemo (insert (rhsAt, lhsAt) c)
                           pure c

  compareNew rs ls s (Erased _ (Dotted t)) = sizeCompare rs (Undotted :: ls) s t
  compareNew rs ls _ (Erased {}) = pure Unknown -- incomparable!
  -- for an as pattern, it's smaller if it's smaller than either part
  compareNew rs ls s (As _ _ p t)
      = pure $ !(sizeCompare rs (AsPattern :: ls) s p) |+| !(sizeCompare rs (AsTerm :: ls) s t)
  compareNew rs ls (As _ _ p s) t
      = pure $ !(sizeCompare (AsPattern :: rs) ls p t) |+| !(sizeCompare (AsTerm :: rs) ls s t)
  -- if they're both metas, let sizeEq check if they're the same
  compareNew rs ls s@(Meta {}) t@(Meta {}) = pure (if sizeEq s t then Same else Unknown)
  -- otherwise try to expand RHS meta
  compareNew rs ls s@(Meta n _ i args) t = do
    Just gdef <- lookupCtxtExact (Resolved i) (gamma defs) | _ => pure Unknown
    let (PMDef _ [] body) = definition gdef | _ => pure Unknown
    STerm _ tm <- treeOf body | _ => pure Unknown
    sizeCompare (Solution :: rs) ls (substMeta (embed tm) args zero Subst.empty) t
    where
      -- The solution applied to the arguments: each one it abstracts
      -- substituted, and the rest applied to what that leaves.
      substMeta : {0 drop, vs : _} ->
                  Term (drop ++ vs) -> List (Term vs) ->
                  SizeOf drop -> SubstEnv drop vs ->
                  Term vs
      substMeta (Bind bfc n (Lam _ c e ty) sc) (a :: as) drop env
          = substMeta sc as (suc drop) (a :: env)
      substMeta (Bind bfc n (Let _ c val ty) sc) as drop env
          = substMeta (subst val sc) as drop env
      substMeta rhs as drop env = apply (getLoc s) (substs drop env rhs) as

  -- Against a closed natural's literal, only a closed natural is smaller
  -- or the same, by its count, read at once (`literalCountIn`,
  -- `writtenCount`): a literal holds no variable, and presented a
  -- successor at a time it would cost its count. Otherwise each side is
  -- read by its constructors: a closed natural's literal as its
  -- outermost constructor over its predecessor (`presentedTerm`).
  compareNew rs ls s t
     = case !(literalCountIn defs t) of
         Just (m, k) => pure (case writtenCount m s of
                                Just j => if j < k then Smaller else if j == k then Same else Unknown
                                Nothing => Unknown)
         Nothing => do
           s <- presentedTerm defs s
           t <- presentedTerm defs t
           if !(sizeCompareTyCon rs ls s t) then pure Same
             else if !(sizeCompareCon rs ls s t)
               then pure Smaller
               else sizeCompareApp s t

  sizeCompareProdConArgs _ _ _ [] [] = pure Same
  sizeCompareProdConArgs rs ls i (x :: xs) (y :: ys) =
    case !(sizeCompare (Argument i :: rs) (Argument i :: ls) x y) of
      Unknown => pure Unknown
      t => (t |*|) <$> sizeCompareProdConArgs rs ls (S i) xs ys
  sizeCompareProdConArgs _ _ _ _ _ = pure Unknown

  sizeCompareTyCon rs ls s t =
    let (f, args) = getFnArgs t in
    let (g, args') = getFnArgs s in
    case f of
      Ref _ (TyCon {}) cn => case g of
        Ref _ (TyCon {}) cn' => if cn == cn'
            then (Unknown /=) <$> sizeCompareProdConArgs rs ls 0 args' args
            else pure False
        _ => pure False
      _ => pure False

  sizeCompareCon rs ls s t
      = let (f, args) = getFnArgs t in
        case f of
             Ref _ (DataCon t a) cn =>
                -- if s is smaller or equal to an arg, then it is smaller than t
                if !(sizeCompareConArgs rs ls s 0 args) then pure True
                else let (g, args') = getFnArgs s in
                    case g of
                        Ref _ (DataCon t' a') cn' => do
                                -- if s is a matching DataCon, applied to same number of args,
                                -- no Unknown args, and at least one Smaller
                                if cn == cn' && length args == length args'
                                  then (Smaller ==) <$> sizeCompareProdConArgs rs ls 0 args' args
                                  else pure False
                        _ => pure $ False
             _ => pure False

  sizeCompareConArgs _ _ s _ [] = pure False
  sizeCompareConArgs rs ls s i (t :: ts)
      = case !(sizeCompare rs (Argument i :: ls) s t) of
          Unknown => sizeCompareConArgs rs ls s (S i) ts
          _ => pure True

  sizeCompareApp : Term vars -> Term vars -> Core SizeChange
  sizeCompareApp f t =
    let (f,args) = getFnArgs f
        (t,args') = getFnArgs t
    in if sizeEq f t then checkArgs args args' else pure Unknown
    where
      checkArgs : List (Term vars) -> List (Term vars) -> Core SizeChange
      checkArgs Nil Nil = pure Same
      checkArgs (s :: ss) Nil = pure Same
      checkArgs (s :: ss) (t :: ts) = if sizeEq s t then checkArgs ss ts else pure Unknown
      checkArgs _ (t :: ts) = pure Unknown

  -- Compares a term with an argument it might be smaller than, each pair
  -- of their subterms once.
  compareRoot : {auto defs : Defs} -> Term vars -> Term vars -> Core SizeChange
  compareRoot s t
      = do memo <- newRef SizeMemo empty
           sizeCompare [] [] s t

  sizeCompareAsserted : {auto defs : Defs} -> Maybe (Term vars) -> Term vars -> Core SizeChange
  sizeCompareAsserted (Just s) t
      = pure $ case !(compareRoot s t) of
          Unknown => Unknown
          _ => Smaller
  sizeCompareAsserted Nothing _ = pure Unknown

  -- if the argument is an 'assert_smaller', return the thing it's smaller than
  asserted : Name -> Term vars -> Maybe (Term vars)
  asserted aSmaller tm
       = case getFnArgs tm of
              (Ref _ nt fn, [_, _, b, _])
                   => if fn == aSmaller
                         then Just b
                         else Nothing
              _ => Nothing

  -- Calculate the size change for the given argument.  i.e., return the
  -- relative size of the given argument to each entry in 'pats', each
  -- variable a `let` binds read as its value as deep as a pattern is.
  mkChange : {vars : _} -> Defs -> Env Term vars -> (inner : Nat) -> Name ->
             (pats : List (Term vars)) ->
             (arg : Term vars) ->
             Core (List SizeChange)
  mkChange defs env inner aSmaller pats arg_in
    = let arg = unfoldLets env inner (comparedDepth pats) arg_in in
          traverse (\p => plusLazy (sizeCompareAsserted (asserted aSmaller arg) p) (compareRoot arg p)) pats

  -- Given a name of a case function, and a list of the arguments being
  -- passed to it, update the pattern list so that it's referring to the LHS
  -- of the case block function and return the corresponding RHS.

  -- This way, we can build case blocks directly into the size change graph
  -- rather than treating the definitions separately.
  getCasePats : {auto c : Ref Ctxt Defs} ->
                {vars : _} ->
                Defs -> Name -> List (Term vars) ->
                List (Term vars) ->
                Core (Maybe (List (vs ** (Env Term vs,
                                         List (Term vs), Term vs))))

  getCasePats {vars} defs n pats args
      = do Just (PMDef _ _ body) <- lookupDefExact n (gamma defs)
             | _ => pure Nothing
           pdefs <- clausesOf body
           log "totality" 20 $
             unwords ["Looking at the", show (length pdefs), "cases of", show  n]
           let pdefs' = map matchArgs pdefs
           logC "totality" 20 $ do
              old <- for pdefs $ \ (_ ** (_, lhs, rhs)) => do
                       lhs <- toFullNames lhs
                       rhs <- toFullNames rhs
                       pure $ "    " ++ show lhs ++ " => " ++ show rhs
              new <- for pdefs' $ \ (_ ** (_, lhs, rhs)) => do
                       lhs <- traverse toFullNames lhs
                       rhs <- toFullNames rhs
                       pure $ "    " ++ show lhs ++ " => " ++ show rhs
              pure $ unlines $ "Updated" :: old ++ "  to:" :: new
           pure $ Just pdefs'

    where
      updateRHS : {vs, vs' : _} ->
                  List (Term vs, Term vs') -> Term vs -> Term vs'
      updateRHS {vs} {vs'} ms tm
          = case lookupTm tm ms of
                 Nothing => urhs tm
                 Just t => t
        where
          urhs : Term vs -> Term vs'
          urhs (Local fc _ _ _) = Erased fc Placeholder
          urhs (Ref fc nt n) = Ref fc nt n
          urhs (Meta fc m i margs) = Meta fc m i (map (updateRHS ms) margs)
          urhs (App fc f a) = App fc (updateRHS ms f) (updateRHS ms a)
          urhs (As fc s a p) = As fc s (updateRHS ms a) (updateRHS ms p)
          urhs (TDelayed fc r ty) = TDelayed fc r (updateRHS ms ty)
          urhs (TDelay fc r ty tm)
              = TDelay fc r (updateRHS ms ty) (updateRHS ms tm)
          urhs (TForce fc r tm) = TForce fc r (updateRHS ms tm)
          urhs (Bind fc x b sc)
              = Bind fc x (map (updateRHS ms) b)
                  (updateRHS (map (\vt => (weaken (fst vt), weaken (snd vt))) ms) sc)
          urhs (PrimVal fc c) = PrimVal fc c
          urhs (Erased fc Impossible) = Erased fc Impossible
          urhs (Erased fc Placeholder) = Erased fc Placeholder
          urhs (Erased fc (Dotted t)) = Erased fc (Dotted (updateRHS ms t))
          urhs (TType fc u) = TType fc u

          lookupTm : Term vs -> List (Term vs, Term vs') -> Maybe (Term vs')
          lookupTm tm [] = Nothing
          -- An @ in the parent keeps the variable and what its pattern
          -- says of the shape. A pattern that is a variable says nothing,
          -- and its @ compares as the variable alone, so the variable
          -- stands for it: kept, each case block nested in the last would
          -- wrap its own variable in one more @ round it.
          lookupTm (As fc s p tm) tms
              = do tm' <- lookupTm tm tms
                   Just $ case urhs tm of
                               Erased _ Placeholder => tm'
                               pat => As fc s tm' pat
          lookupTm tm ((As fc s p tm', v) :: tms)
              = if tm == p
                   then Just v
                   else do tm' <- lookupTm tm ((tm', v) :: tms)
                           Just $ As fc s (urhs p) tm'
          lookupTm tm ((tm', v) :: tms)
              = if tm == tm'
                   then Just v
                   else lookupTm tm tms

      updatePat : {vs, vs' : _} ->
                  List (Term vs, Term vs') -> Term vs -> Term vs'
      updatePat ms tm = updateRHS ms tm

      matchArgs : (vs ** (Env Term vs, Term vs, Term vs)) ->
                  (vs ** (Env Term vs, List (Term vs), Term vs))
      matchArgs (_ ** (env', lhs, rhs))
         = let patMatch = reverse (zip args (getArgs lhs)) in
               (_ ** (env', map (updatePat patMatch) pats, rhs))

  -- A call of a case block is read as the block's own clauses, its
  -- arguments' calls first; any other call is the call, made once its
  -- changes are compared, then its arguments' calls.
  findSCcall : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto lr : Ref LetsRead (SortedSet (Nat, Guardedness))} ->
               Defs -> Env Term vars -> (inner : Nat) -> Guardedness ->
               List (Term vars) ->
               FC -> Name -> List (Term vars) ->
               SnocList SCCall -> Core (SnocList SCCall)
  findSCcall defs env inner g pats fc fn_in args found
        -- Under 'assert_total' we assume that all calls are fine, so leave
        -- the size change list empty
      = do fn <- getFullName fn_in
           logC "totality.termination.sizechange" 10 $ do pure $ "Looking under " ++ show !(toFullNames fn)
           aSmaller <- resolved (gamma defs) (NS builtinNS (knownUN Kassert_smaller))
           if caseFn fn
              then do afterArgs <- foldlC (\acc, arg => findSC defs env inner g pats arg acc) found args
                      mps  <- getCasePats defs fn pats (map (unfoldLets env inner (comparedDepth pats)) args)
                      foldlC (\acc, alt => findInCase defs g alt acc) afterArgs (fromMaybe [] mps)
              else do changes <- traverse (mkChange defs env inner aSmaller pats) args
                      foldlC (\acc, arg => findSC defs env inner g pats arg acc)
                             (found :< MkSCCall fn (fromListList changes) fc) args

  findInCase : {auto c : Ref Ctxt Defs} ->
               Defs -> Guardedness ->
               (vs ** (Env Term vs, List (Term vs), Term vs)) ->
               SnocList SCCall -> Core (SnocList SCCall)
  findInCase defs g (_ ** (env, pats, tm)) found
     = do logC "totality" 10 $
                   do ps <- traverse toFullNames pats
                      pure ("Looking in case args " ++ show ps)
          logTermNF "totality" 10 "        =" env tm
          rhs <- normaliseOpts tcOnly defs env tm
          lr <- newRef LetsRead SortedSet.empty
          findSC defs env 0 g pats (delazy defs rhs) found

findCalls : {auto c : Ref Ctxt Defs} ->
            Defs -> SnocList SCCall -> (vars ** (Env Term vars, Term vars, Term vars)) ->
            Core (SnocList SCCall)
findCalls defs found (_ ** (env, lhs, rhs_in))
   = do let pargs = getArgs (delazy defs lhs)
        rhs <- normaliseOpts tcOnly defs env rhs_in
        lr <- newRef LetsRead SortedSet.empty
        findSC defs env 0 Toplevel pargs (delazy defs rhs) found

||| Each call once, the first of those `==` makes one (its callee and its
||| changes), in their order: the pairs met so far are an ordered set, so
||| each call is looked up once, by its callee and its changes.
distinctCalls : List SCCall -> List SCCall
distinctCalls = go empty
  where
    go : SortedSet (Name, Matrix SizeChange) -> List SCCall -> List SCCall
    go seen [] = []
    go seen (call :: calls)
        = let key = (fnCall call, fnArgs call) in
              if contains key seen
                 then go seen calls
                 else call :: go (insert key seen) calls

getSC : {auto c : Ref Ctxt Defs} ->
        Defs -> Def -> Core (List SCCall)
getSC defs (PMDef _ args body)
   = do found <- foldlC (findCalls defs) [<] !(clausesOf body)
        pure $ distinctCalls (found <>> [])
getSC defs _ = pure []

export
calculateSizeChange : {auto c : Ref Ctxt Defs} ->
                      FC -> Name -> Core (List SCCall)
calculateSizeChange loc n
    = do logC "totality.termination.sizechange" 5 $ do pure $ "Calculating Size Change: " ++ show !(toFullNames n)
         defs <- get Ctxt
         Just def <- lookupCtxtExact n (gamma defs)
              | Nothing => throw (UndefinedName loc n)
         getSC defs (definition def)
