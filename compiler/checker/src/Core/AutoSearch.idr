-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.AutoSearch

import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Normalise.Run
import Core.Unify
import Core.Value

import Data.Maybe
import Data.SnocList

import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.List.SizeOf
import Libraries.Data.WithDefault

%default covering

-- Why a step of the search found nothing: the error it threw, or the goal
-- it repeated.
data Failure = Threw Error | Repeats Repeat

-- A step's failure, given where it is what the search gives.
missed : Failure -> Core (Searched a)
missed (Threw err) = throw err
missed (Repeats r) = pure (Repeated r)

-- A step of the search, and what to try when it finds nothing. However it
-- finds nothing, by an error or a repeat, the state it made is undone
-- before the next is tried.
orElse : {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         Core (Searched a) -> (Failure -> Core (Searched a)) -> Core (Searched a)
orElse step next
    = case !(speculate [] step) of
           Threw err => next (Threw err)
           Gave (Repeated r) _ => next (Repeats r)
           Gave searched end =>
             do adopt [] end
                pure searched

tryUnifyUnambig' : {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   {default False preferLeftError : Bool} ->
                   Core (Searched a) -> (Failure -> Core (Searched a)) ->
                   Core (Searched a)
tryUnifyUnambig' left right = orElse left $ \case
  Threw e@(AmbiguousSearch {}) => throw e
  failure                      => if preferLeftError
                                    then orElse (right failure) (\_ => missed failure)
                                    else right failure

tryUnifyUnambig : {auto c : Ref Ctxt Defs} ->
                  {auto u : Ref UST UState} ->
                  {default False preferLeftError : Bool} ->
                  Core (Searched a) -> Core (Searched a) -> Core (Searched a)
tryUnifyUnambig left right = tryUnifyUnambig' {preferLeftError} left $ const right

tryNoDefaultsFirst : {auto c : Ref Ctxt Defs} ->
                     {auto u : Ref UST UState} ->
                     (Bool -> Core (Searched a)) -> Core (Searched a)
tryNoDefaultsFirst f = tryUnifyUnambig {preferLeftError=True} (f False) (f True)

-- The path rule. A search that never ends meets, on one of its paths, a
-- goal into which an earlier goal of the same type constructor embeds
-- (Kruskal's tree theorem, over finitely many labels), so the search stops
-- at the first such pair, by construction and with no count: the later goal
-- repeats the earlier (convertible: that step fails, as upstream's cycle
-- check does), or grows from it through unknowns a later round may fix (the
-- search waits), or grows with everything known (the program is refused).
-- What the stock Idris answers with a large enough depth is answered the
-- same, but where its answer was its depth running out.

-- A goal's argument as the rule compares it: as the search holds it, holes'
-- solutions read in and no definition unfolded (`visit`), a finite tree
-- whatever the argument would compute. The labels are finitely many:
-- unknowns are one symbol, and so are the locals the search binds itself
-- (its Π goals add them without bound) and the goal's own binders' locals,
-- and a universe, whose level is a fresh name each time, is one symbol too.
-- A constant keeps its value, under an order with no infinite descent and no
-- infinite antichain: an integer by its magnitude, a string as a
-- subsequence, any other constant (of a finite type) by equality. A numeral
-- of a unary type is its constructors' tree already.
data Label
  = Named Name
  | RootLocal Nat
  | SearchLocal
  | Unsolved
  | Universe
  | Literal Constant
  | Binds Nat
  | LazyType
  | LazyValue
  | Forced
  | ErasedPart

-- Whether the earlier label is below the later one.
labelBelow : Label -> Label -> Bool
labelBelow (Named m) (Named n) = m == n
labelBelow (RootLocal i) (RootLocal j) = i == j
labelBelow SearchLocal SearchLocal = True
labelBelow Unsolved Unsolved = True
labelBelow Universe Universe = True
labelBelow (Literal c) (Literal d) = constantBelow c d
  where
    subsequence : List Char -> List Char -> Bool
    subsequence [] _ = True
    subsequence (_ :: _) [] = False
    subsequence (x :: xs) (y :: ys)
        = if x == y then subsequence xs ys else subsequence (x :: xs) ys

    constantBelow : Constant -> Constant -> Bool
    constantBelow (BI x) (BI y) = abs x <= abs y
    constantBelow (Str x) (Str y) = subsequence (unpack x) (unpack y)
    constantBelow x y = x == y
labelBelow (Binds i) (Binds j) = i == j
labelBelow LazyType LazyType = True
labelBelow LazyValue LazyValue = True
labelBelow Forced Forced = True
labelBelow ErasedPart ErasedPart = True
labelBelow _ _ = False

-- A shape, with how many nodes it has, counted once as it is made: an
-- embedding maps the earlier shape's nodes one to one into the later's, so
-- a shape of more nodes never embeds in one of fewer (`embeds` reads it
-- first).
data Shape = Shaped Nat Label (List Shape)

-- How many nodes a shape has.
nodes : Shape -> Nat
nodes (Shaped n _ _) = n

-- A shape of a label over its children.
shaped : Label -> List Shape -> Shape
shaped l cs = Shaped (S (foldl (\n, c => n + nodes c) 0 cs)) l cs

bindingKind : Binder (Term vs) -> Nat
bindingKind (Lam {}) = 0
bindingKind (Let {}) = 1
bindingKind (Pi {}) = 2
bindingKind (PVar {}) = 3
bindingKind (PLet {}) = 4
bindingKind (PVTy {}) = 5

mutual
  -- A goal's argument's shape, given how many of the innermost locals of
  -- its environment the search bound itself (`k`) and how many binders of
  -- the term itself are around it (`inner`).
  shapeIn : (k, inner : Nat) -> Term vs -> Shape
  shapeIn k inner (Local _ _ idx _)
      = if idx < inner + k
           then shaped SearchLocal []
           else shaped (RootLocal (minus idx (inner + k))) []
  shapeIn k inner (Ref _ _ n) = shaped (Named n) []
  shapeIn k inner (Meta {}) = shaped Unsolved []
  shapeIn k inner (Bind _ _ b sc)
      = shaped (Binds (bindingKind b)) [shapeIn k inner (binderType b), shapeIn k (S inner) sc]
  shapeIn k inner (App _ f a) = applied k inner f [shapeIn k inner a]
  shapeIn k inner (As _ _ _ p) = shapeIn k inner p
  shapeIn k inner (TDelayed _ _ t) = shaped LazyType [shapeIn k inner t]
  shapeIn k inner (TDelay _ _ t a) = shaped LazyValue [shapeIn k inner t, shapeIn k inner a]
  shapeIn k inner (TForce _ _ t) = shaped Forced [shapeIn k inner t]
  shapeIn k inner (PrimVal _ c) = shaped (Literal c) []
  shapeIn k inner (Erased {}) = shaped ErasedPart []
  shapeIn k inner (TType {}) = shaped Universe []

  -- An application's head takes its arguments as children; an unknown
  -- applied is an unknown.
  applied : (k, inner : Nat) -> Term vs -> List Shape -> Shape
  applied k inner (App _ f a) args = applied k inner f (shapeIn k inner a :: args)
  applied k inner (Meta {}) args = shaped Unsolved []
  applied k inner f args
      = case shapeIn k inner f of
             Shaped _ l cs => shaped l (cs ++ args)

mutual
  -- Homeomorphic embedding: the earlier shape is in a child of the later
  -- one, or the roots agree and the children embed, in order, into a
  -- subsequence of the later's (the leftmost match never loses one). Either
  -- way the earlier shape's nodes go one to one into the later's, so one of
  -- more nodes is refused before either is walked.
  embeds : Shape -> Shape -> Bool
  embeds s t@(Shaped n _ ts) = nodes s <= n && (couples s t || embedsChild s ts)

  embedsChild : Shape -> List Shape -> Bool
  embedsChild s [] = False
  embedsChild s (t :: ts) = embeds s t || embedsChild s ts

  couples : Shape -> Shape -> Bool
  couples (Shaped _ l ss) (Shaped _ l' ts) = labelBelow l l' && embedsAll ss ts

  embedsAll : List Shape -> List Shape -> Bool
  embedsAll [] _ = True
  embedsAll (_ :: _) [] = False
  embedsAll (s :: ss) (t :: ts)
      = if embeds s t then embedsAll ss ts else embedsAll (s :: ss) ts

hasUnknown : Shape -> Bool
hasUnknown (Shaped _ Unsolved _) = True
hasUnknown (Shaped _ _ cs) = anyUnknown cs
  where
    anyUnknown : List Shape -> Bool
    anyUnknown [] = False
    anyUnknown (c :: cs) = hasUnknown c || anyUnknown cs

-- Two argument lists of one type constructor, compared argument by
-- argument: tuples of a fixed arity, whose order is again a
-- well-quasi-order.
pointwise : List Shape -> List Shape -> Bool
pointwise [] [] = True
pointwise (s :: ss) (t :: ts) = embeds s t && pointwise ss ts
pointwise _ _ = False

-- How the search came to a goal.
data Via = AtTop | ByHint Name | ByLocal

viaHints : Via -> List Name
viaHints (ByHint n) = [n]
viaHints _ = []

-- A goal the search took up, as the path rule reads it. Its closed term is
-- built lazily because it is only inspected if a later goal grows from it.
record Visited where
  constructor MkVisited
  family : Name
  arguments : List Shape
  goal : () -> ClosedTerm
  reachedBy : Via

-- What the search knows of the path that led to the goal it is given: how
-- many of the innermost locals it bound itself, how it came to the goal, and
-- the goals before it, the latest first. Upstream's path (`trying`) starts
-- again under a Π goal; this one is kept whole.
record Track where
  constructor MkTrack
  bound : Nat
  via : Via
  visited : List Visited

-- The earliest goal of the path, scanning back, that embeds in a goal of
-- the given type constructor and arguments, with the hints between them.
grownFrom : Name -> List Shape -> Track -> Maybe (Visited, List Name)
grownFrom fam shapes track = scan (viaHints track.via) track.visited
  where
    scan : List Name -> List Visited -> Maybe (Visited, List Name)
    scan hints [] = Nothing
    scan hints (v :: vs)
        = if v.family == fam && pointwise v.arguments shapes
             then Just (v, hints)
             else scan (viaHints v.reachedBy ++ hints) vs

-- One step of the search after another; a repeat or a growth ends the path
-- where it is met, and what would have come after does not run.
andThen : Core (Searched a) -> (a -> Core (Searched b)) -> Core (Searched b)
andThen step next
    = step >>= \case
         Found x => next x
         Repeated r => pure (Repeated r)
         Grows g => pure (Grows g)

-- Each in turn, until one repeats or grows.
searchEach : (a -> Core (Searched ())) -> List a -> Core (Searched ())
searchEach f [] = pure (Found ())
searchEach f (x :: xs) = andThen (f x) $ \_ => searchEach f xs

searchType : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             FC -> RigCount ->
             (defaults : Bool) -> (trying : List (Term vars)) ->
             (track : Track) ->
             (defining : Name) ->
             (checkDets : Bool) -> (topTy : ClosedTerm) ->
             Env Term vars -> (target : Term vars) -> Core (Searched (Term vars))

public export
record ArgInfo (vars : Scope) where
  constructor MkArgInfo
  holeID : Int
  argRig : RigCount
  plicit : PiInfo (Closure vars)
  metaApp : Term vars
  argType : Term vars

mkArgs : {vars : _} ->
         {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         FC -> RigCount ->
         Env Term vars -> NF vars ->
         Core (List (ArgInfo vars), NF vars)
mkArgs fc rigc env (NBind nfc x (Pi fc' c p ty) sc)
    = do defs <- get Ctxt
         nm <- genName (known Ksa)
         argTy <- quoteCleared defs env ty
         let argRig = rigMult rigc c
         (idx, arg) <- newMeta fc' argRig env nm argTy
                               (Hole (length env) (holeInit False)) False
         setInvertible fc (Resolved idx)
         (rest, restTy) <- mkArgs fc rigc env
                              !(applyScope defs sc (toClosure defaultOpts env arg))
         pure (MkArgInfo idx argRig p arg argTy :: rest, restTy)
mkArgs fc rigc env ty = pure ([], ty)

impLast : List (ArgInfo vars) -> List (ArgInfo vars)
impLast xs = filter (not . impl) xs ++ filter impl xs
  where
      impl : ArgInfo vs -> Bool
      impl inf
          = case plicit inf of
                 Explicit => False
                 _ => True

searchIfHole : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               FC ->
               (defaults : Bool) -> List (Term vars) ->
               (ispair : Bool) -> (track : Track) ->
               (defining : Name) -> (topTy : ClosedTerm) -> Env Term vars ->
               (arg : ArgInfo vars) ->
               Core (Searched ())
searchIfHole fc defaults trying ispair track def top env arg
    = do let hole = holeID arg
         let rig = argRig arg

         defs <- get Ctxt
         Just gdef <- lookupCtxtExact (Resolved hole) (gamma defs)
              | Nothing => throw (CantSolveGoal fc (gamma !(get Ctxt)) Env.empty top Nothing)
         let Hole _ _ = definition gdef
              | _ => pure (Found ()) -- already solved
         top' <- if ispair
                    then do let ty = gdef.type
                            normaliseScope defs Env.empty ty
                    else pure top

         andThen (searchType fc rig defaults trying track def False top' env
                             !(normaliseScope defs env (argType arg))) $ \argdef =>
           do logTermNF "auto" 5 "Solved arg" env argdef
              logTermNF "auto" 5 "Arg meta" env (metaApp arg)
              ok <- solveIfUndefined env (metaApp arg) argdef
              if ok
                 then pure (Found ())
                 else do vs <- unify inTerm fc env (metaApp arg) argdef
                         let Nothing = constraints vs
                             | _ => throw (CantSolveGoal fc (gamma defs) Env.empty top Nothing)
                         pure (Found ())

-- Each alternative from the same state, with what each that found something
-- found and the state it ended in; one that fails, by an error or a repeat,
-- finds nothing, and the first that grows ends them all.
successful : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             List (Core (Searched (Term vars))) ->
             Core (Searched (List (Term vars, Moment [])))
successful [] = pure (Found [])
successful (elab :: elabs)
    = case !(speculate [] elab) of
           Gave (Grows g) _ => pure (Grows g)
           Gave (Found res) end =>
             -- Record success, and the moment it ended
             map ((res, end) ::) <$> successful elabs
           Gave (Repeated _) _ => successful elabs
           Threw _ => successful elabs

anyOne : {auto c : Ref Ctxt Defs} ->
         {auto u : Ref UST UState} ->
         FC -> Env Term vars -> (topTy : ClosedTerm) ->
         List (Core (Searched (Term vars))) ->
         Core (Searched (Term vars))
anyOne fc env top [] = throw (CantSolveGoal fc (gamma !(get Ctxt)) Env.empty top Nothing)
anyOne fc env top [elab]
    = catch elab $
         \case
           err@(CantSolveGoal {})   => throw err
           err@(AmbiguousSearch {}) => throw err
           _ => throw $ CantSolveGoal fc (gamma !(get Ctxt)) Env.empty top Nothing
anyOne fc env top (elab :: elabs)
    = orElse elab (\_ => anyOne fc env top elabs)

exactlyOne : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             FC -> Env Term vars -> (topTy : ClosedTerm) -> (target : NF vars) ->
             List (Core (Searched (Term vars))) ->
             Core (Searched (Term vars))
exactlyOne fc env top target [elab]
    = catch elab $
         \case
           err@(CantSolveGoal {}) => throw err
           _ => throw $ CantSolveGoal fc (gamma !(get Ctxt)) Env.empty top Nothing
exactlyOne {vars} fc env top target all
    = andThen (successful all) $ \elabs =>
        case nubBy ((==) `on` fst) elabs of
             [(res, end)] =>
                   do adopt [] end
                      pure (Found res)
             [] => throw (CantSolveGoal fc (gamma !(get Ctxt)) Env.empty top Nothing)
             rs => throw (AmbiguousSearch fc env !(quote !(get Ctxt) env target)
                            !(traverse normRes rs))
  where
    normRes : (Term vars, Moment []) -> Core (Term vars)
    normRes (tm, end) = normaliseHoles end.atCtxt env tm

-- We can only resolve things which are at unrestricted multiplicity. Expression
-- search happens before linearity checking and we can't guarantee that just
-- because something is apparently available now, it will be available by the
-- time we get to linearity checking.
-- It's also fine to use anything if we're working at multiplicity 0
getUsableEnv : FC -> RigCount ->
               SizeOf done ->
               Env Term vars ->
               List (Term (done ++ vars), Term (done ++ vars))
getUsableEnv fc rigc p [] = []
getUsableEnv {vars = v :: vs} {done} fc rigc p (b :: env)
   = let rest = getUsableEnv fc rigc (sucR p) env in
         if (multiplicity b == top || isErased rigc)
            then let 0 var = mkIsVar (hasLength p) in
                     (Local (binderLoc b) Nothing _ var,
                       rewrite appendAssociative done (Scope.single v) vs in
                          weakenNs (sucR p) (binderType b)) ::
                               rewrite appendAssociative done (Scope.single v) vs in rest
            else rewrite appendAssociative done (Scope.single v) vs in rest

||| The hints to try for the goals headed by `target`, in groups, each with
||| whether two of it may both succeed; the next group is tried where none
||| of one does (`tryGroups`). The determining
||| arguments and whether a hint of it may be ambiguous are its type
||| constructor's to say, as the context holds it: its own definitions,
||| those of the modules it imports (`lookupCtxtExactI`), never one of a
||| module it reaches without importing, which a reduction reads where it
||| misses a name (`lookupCtxtExact`'s unimported table). A goal headed by
||| a type constructor the context does not hold (one an imported type
||| names, of a module not imported here) is no goal the search can solve:
||| upstream's context holds no such definition either, and its search
||| fails there with the name undefined, as this one does, which the retry
||| turns into a failed goal.
||| The determining argument positions of the type constructor `target`
||| (empty when `defaults` is set, since default hints ignore determining
||| positions), read directly from its `TCon` entry without scanning hints.
getDetArgs : {auto c : Ref Ctxt Defs} ->
             FC -> (defaults : Bool) -> Name -> Core NatSet
getDetArgs fc defaults target
    = do defs <- get Ctxt
         Just (_, def) <- lookupCtxtExactI target (gamma defs)
           | Nothing => throw (UndefinedName fc target)
         let TCon _ _ dets _ _ _ _ = definition def
           | _ => throw (UndefinedName fc target)
         pure (if defaults then NatSet.empty else dets)

getSearchData : {auto c : Ref Ctxt Defs} ->
                FC -> (defaults : Bool) -> Name ->
                Core (List (Bool, List Name))
getSearchData fc defaults target
    = do defs <- get Ctxt
         Just (_, def) <- lookupCtxtExactI target (gamma defs)
           | Nothing => throw (UndefinedName fc target)
         let TCon _ _ _ u _ _ _ = definition def
           | _ => throw (UndefinedName fc target)
         let noHidden = NameMap.null (hidden (gamma defs))
         hs <- case lookup !(toFullNames target) (typeHints defs) of
                       Just hs => filterVisible noHidden (gamma defs) hs
                       Nothing => pure []
         if defaults
            then do defns <- map fst <$> filterVisible noHidden (gamma defs)
                                           (filter snd (toList (autoHints defs)))
                    pure [(False, defns)]
            else do opens <- map fst <$> filterVisible noHidden (gamma defs)
                                           (toList (openHints defs))
                    autos <- map fst <$> filterVisible noHidden (gamma defs)
                                           (filter (not . snd) (toList (autoHints defs)))
                    let tyhs = map fst (filter snd hs)
                    let chasers = map fst (filter (not . snd) hs)
                    pure (filter (isCons . snd)
                               [(False, opens),
                                (False, autos),
                                (not (uniqueAuto u), tyhs),
                                (True, chasers)])
  where
    ||| We don't want hidden (by `%hide`) names to appear in the search.
    ||| Lookup has to be done by a full qualified name, not a resolved ID.
    notHidden : forall a. (Name, a) -> Context -> Core Bool
    notHidden (n, _) ctxt = do
      fulln <- toFullNames n
      pure $ not (isHidden fulln ctxt)

    -- Skip per-hint `toFullNames` + `isHidden` lookups when nothing is hidden.
    filterVisible : forall a. Bool -> Context -> List (Name, a) -> Core (List (Name, a))
    filterVisible True _ xs = pure xs
    filterVisible False ctxt xs = filterM (\x => notHidden x ctxt) xs

-- A local is usable if it contains no holes in a determining argument position
usableLocal : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              (defaults : Bool) ->
              Env Term vars -> (locTy : NF vars) -> Core Bool
-- pattern variables count as concrete things!
usableLocal defaults env (NApp fc (NMeta (PV {}) _ _) args)
    = pure True
usableLocal defaults env (NApp fc (NMeta {}) args)
    = pure False
usableLocal {vars} defaults env (NTCon tfc n _ args)
    = do dets <- getDetArgs tfc (not defaults) n
         if not defaults
            then pure True
            else usableLocalArg 0 dets (map snd args)
  -- usable if none of the determining arguments of the local's type are
  -- holes
  where
    usableLocalArg : Nat -> NatSet -> List (Closure vars) -> Core Bool
    usableLocalArg i dets [] = pure True
    usableLocalArg i dets (c :: cs)
        = if i `elem` dets
             then do defs <- get Ctxt
                     u <- usableLocal defaults env !(evalClosure defs c)
                     if u
                        then usableLocalArg (1 + i) dets cs
                        else pure False
             else usableLocalArg (1 + i) dets cs
usableLocal defaults env (NDCon _ n _ _ args)
    = do defs <- get Ctxt
         us <- traverse (usableLocal defaults env)
                        !(traverse (evalClosure defs) $ openFields (map snd args))
         pure (all id us)
usableLocal defaults env (NApp _ (NLocal {}) args)
    = do defs <- get Ctxt
         us <- traverse (usableLocal defaults env)
                        !(traverse (evalClosure defs) $ map snd args)
         pure (all id us)
usableLocal defaults env (NBind fc x (Pi {}) sc)
    = do defs <- get Ctxt
         usableLocal defaults env
                !(applyScope defs sc (toClosure defaultOpts env (Erased fc Placeholder)))
usableLocal defaults env (NErased {}) = pure False
usableLocal _ _ _ = pure True

searchLocalWith : {vars : _} ->
                  {auto c : Ref Ctxt Defs} ->
                  {auto u : Ref UST UState} ->
                  FC -> RigCount ->
                  (defaults : Bool) -> List (Term vars) ->
                  (track : Track) ->
                  (defining : Name) -> (topTy : ClosedTerm) ->
                  Env Term vars -> (Term vars, NF vars) ->
                  (target : NF vars) -> Core (Searched (Term vars))
searchLocalWith {vars} fc rigc defaults trying track def top env (prf, nty) target
    = do defs <- get Ctxt
         findPos defs [<] nty target
  where
    clearEnvType : {idx : Nat} -> (0 p : IsVar nm idx vs) ->
                   FC -> Env Term vs -> Env Term vs
    clearEnvType First fc (b :: env)
        = Lam (binderLoc b) (multiplicity b) Explicit (Erased fc Placeholder) :: env
    clearEnvType (Later p) fc (b :: env) = b :: clearEnvType p fc env

    clearEnv : Term vars -> Env Term vars -> Env Term vars
    clearEnv (Local fc _ idx p) env
        = clearEnvType p fc env
    clearEnv _ env = env

    unfound : Defs -> Core a
    unfound defs = throw (CantSolveGoal fc (gamma defs) Env.empty top Nothing)

    -- What projections, each with its pair's types, find in the local. It writes
    -- all those types out, so it is made once, for a part whose type fits; a
    -- `let` in one stays a `let`, as in the types themselves.
    part : Defs -> SnocList (Name, Closure vars, Closure vars) -> Core (Term vars)
    part defs [<] = pure prf
    part defs path = quote defs env (partsShareLets !(nf defs env !(foldlC project prf path)))
      where
        project : Term vars -> (Name, Closure vars, Closure vars) -> Core (Term vars)
        project arg (proj, xty, yty) = pure $ apply fc (Ref fc Func proj)
            [!(quoteType defs env xty), !(quoteType defs env yty), arg]

    -- Two families never unify, and saying so would write both types out.
    clash : NF vars -> NF vars -> Bool
    clash (NTCon _ n _ _) (NTCon _ goal _ _) = n /= goal
    clash _ _ = False

    findDirect : Defs -> SnocList (Name, Closure vars, Closure vars) ->
                 NF vars ->  -- local's type
                 (target : NF vars) ->
                 Core (Searched (Term vars))
    findDirect defs path ty target
        = do when (clash ty target) $ unfound defs
             (args, appTy) <- mkArgs fc rigc env ty
             logTermNF "auto" 10 "Trying" env prf
             logNF "auto" 10 "Type" env ty
             logNF "auto" 10 "For target" env target
             ures <- unify inTerm fc env target appTy
             let Nothing = constraints ures
                 | _ => unfound defs
             -- We can only use the local if its type is not an unsolved hole
             if !(usableLocal defaults env ty)
                then do
                   let candidate = apply fc !(part defs path) (map metaApp args)
                   logTermNF "auto" 10 "Local var candidate " env candidate
                   -- Clear the local from the environment to avoid getting
                   -- into a loop repeatedly applying it
                   let env' = clearEnv prf env
                   -- Work right to left, because later arguments may solve
                   -- earlier ones by unification
                   andThen (searchEach (searchIfHole fc defaults trying False
                                            ({ via := ByLocal } track) def top env')
                                       (impLast args)) $ \_ =>
                     pure (Found candidate)
                else do logNF "auto" 10 "Can't use " env ty
                        unfound defs

    findPos : Defs -> SnocList (Name, Closure vars, Closure vars) ->
              NF vars ->  -- local's type
              (target : NF vars) ->
              Core (Searched (Term vars))
    findPos defs path nty@(NTCon _ pn _ [(_, xty), (_, yty)]) target
        = tryUnifyUnambig (findDirect defs path nty target) $
             do Just fname <- fstName | _ => unfound defs
                Just sname <- sndName | _ => unfound defs
                True <- isPairType pn | _ => unfound defs
                exactlyOne fc env top target
                    [evalClosure defs xty >>= \t => findPos defs (path :< (fname, xty, yty)) t target,
                     evalClosure defs yty >>= \t => findPos defs (path :< (sname, xty, yty)) t target]
    findPos defs f nty target
        = findDirect defs f nty target

-- Whether a local of the type can be found for a goal of the family `goal`:
-- what it gives is of the family or a pair (`findPos`), or is fixed by a
-- pattern. An unknown is not: `findDirect` would solve it to the goal, and
-- take a function that is only called for an instance.
mayMeet : {vars : _} -> {auto c : Ref Ctxt Defs} -> Name -> Env Term vars -> NF vars -> Core Bool
mayMeet goal _ (NTCon _ n _ _) = if n == goal then pure True else isPairType n
mayMeet goal _ (NApp _ (NMeta (PV {}) _ _) _) = pure True
mayMeet goal env (NBind fc _ (Pi {}) sc)
    = mayMeet goal env !(applyScope !(get Ctxt) sc (toClosure defaultOpts env (Erased fc Placeholder)))
mayMeet goal env (NErased _ (Dotted t)) = mayMeet goal env t
mayMeet _ _ _ = pure False

searchLocalVars : {vars : _} ->
                  {auto c : Ref Ctxt Defs} ->
                  {auto u : Ref UST UState} ->
                  FC -> RigCount ->
                  (defaults : Bool) -> List (Term vars) ->
                  (track : Track) ->
                  (defining : Name) -> (topTy : ClosedTerm) ->
                  Env Term vars ->
                  (target : NF vars) -> Core (Searched (Term vars))
searchLocalVars fc rig defaults trying track def top env target
    = do defs <- get Ctxt
         usable <- traverse (evaluated defs) (getUsableEnv fc rig zero env)
         candidates <- filterM (candidate . snd) usable
         let elabs = map (\t => searchLocalWith fc rig defaults trying track def
                                              top env t target)
                         candidates
         exactlyOne fc env top target elabs
  where
    -- A usable local with its type evaluated, once.
    evaluated : Defs -> (Term vars, Term vars) -> Core (Term vars, NF vars)
    evaluated defs (prf, ty)
        = do nty <- nf defs env ty
             pure (prf, nty)

    -- Whether a local of the type can be found for the target: for the
    -- goal of a family, where its type may meet the family (`mayMeet`);
    -- for any other target, every local.
    candidate : NF vars -> Core Bool
    candidate nty = case target of
                         NTCon _ goal _ _ => mayMeet goal env nty
                         _ => pure True

-- Whether a goal can unify with the type a hint gives. Two type constructors,
-- or two constants, unify only where they are one, whatever the unknowns
-- become. The last argument is read first, as `unifyArgs` does, and a goal's
-- argument is evaluated only where the hint gives one of the two there.
mayUnify : {auto c : Ref Ctxt Defs} -> Defs -> NF vars -> Term vs -> Core Bool
mayUnify defs goal ty
    = case (goal, getFnArgs ty) of
           (NTCon _ n _ args, (Ref _ (TyCon _) m, tys)) =>
             if n == m then each (map snd args) tys else pure False
           (NTCon {}, (PrimVal {}, _)) => pure False
           (NPrimVal {}, (Ref _ (TyCon _) _, _)) => pure False
           (NPrimVal _ c, (PrimVal _ d, _)) => pure (identicalConstants c d)
           _ => pure True
  where
    fixed : Term vs -> Bool
    fixed (Ref _ (TyCon _) _) = True
    fixed (PrimVal {}) = True
    fixed _ = False

    each : List (Closure vars) -> List (Term vs) -> Core Bool
    each (x :: xs) (t :: ts)
        = do True <- each xs ts | False => pure False
             let True = fixed (getFn t) | False => pure True
             mayUnify defs !(evalClosure defs x) t
    each _ _ = pure True

searchName : {vars : _} ->
             {auto c : Ref Ctxt Defs} ->
             {auto u : Ref UST UState} ->
             FC -> RigCount ->
             (defaults : Bool) -> List (Term vars) ->
             (track : Track) ->
             (defining : Name) -> (topTy : ClosedTerm) ->
             Env Term vars -> (target : NF vars) ->
             (Name, GlobalDef) ->
             Core (Searched (Term vars))
searchName fc rigc defaults trying track def top env target (n, ndef)
    = do defs <- get Ctxt
         let ty = ndef.type
         True <- givenBy ty
             | False => throw (CantSolveGoal fc (gamma defs) Env.empty top Nothing)
         nty <- nfClosed defs env ty
         logNF "auto" 10 ("Searching Name " ++ show n) env nty
         (args, appTy) <- mkArgs fc rigc env nty
         ures <- unify inTerm fc env target appTy
         let Nothing = constraints ures
             | _ => throw (CantSolveGoal fc (gamma defs) Env.empty top Nothing)
         ispair <- case appTy of
                        NTCon _ pn _ _ => isPairType pn
                        _ => pure False
         let candidate = apply fc (Ref fc (getDefNameType ndef) n) (map metaApp args)
         logTermNF "auto" 10 "Candidate " env candidate
         -- Work right to left, because later arguments may solve earlier
         -- dependencies by unification
         andThen (searchEach (searchIfHole fc defaults trying ispair
                                           ({ via := ByHint n } track) def top env)
                             (impLast args)) $ \_ =>
           pure (Found candidate)
  where
    givenBy : forall vs. Term vs -> Core Bool
    givenBy (Bind _ _ (Pi {}) sc) = givenBy sc
    givenBy ty = mayUnify !(get Ctxt) target ty

searchNames : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              FC -> RigCount ->
              (defaults : Bool) -> List (Term vars) ->
              (track : Track) ->
              (defining : Name) -> (topTy : ClosedTerm) ->
              Env Term vars -> Bool -> List Name ->
              (target : NF vars) -> Core (Searched (Term vars))
searchNames fc rigc defaults trying track defining topty env ambig [] target
    = throw (CantSolveGoal fc (gamma !(get Ctxt)) Env.empty topty Nothing)
searchNames fc rigc defaults trying track defining topty env ambig (n :: ns) target
    = do defs <- get Ctxt
         visnsm <- traverse (visible (gamma defs) (currentNS defs :: nestedNS defs)) (n :: ns)
         let visns = mapMaybe id visnsm
         let elabs = map (searchName fc rigc defaults trying track defining topty env target) visns
         if ambig
            then anyOne fc env topty elabs
            else exactlyOne fc env topty target elabs
  where
    -- Filter visibility, blocked hints, and erased types once up front before
    -- spawning speculative search branches in `anyOne` / `exactlyOne`.
    visible : Context ->
              List Namespace -> Name -> Core (Maybe (Name, GlobalDef))
    visible gam nspace n
        = do Just def <- lookupCtxtExact n gam
                  | Nothing => pure Nothing
             if visibleInAny nspace (fullname def) (collapseDefault $ visibility def)
                && not (BlockedHint `elem` flags def)
                && not (isErased def.type)
                then pure $ Just (n, def)
                else pure Nothing

concreteDets : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               FC -> Bool ->
               Env Term vars -> (top : ClosedTerm) ->
               (pos : Nat) -> (dets : NatSet) ->
               (args : List (Closure vars)) ->
               Core ()
concreteDets fc defaults env top pos dets [] = pure ()
concreteDets {vars} fc defaults env top pos dets (arg :: args)
    = do when (pos `elem` dets) $ do
           defs <- get Ctxt
           argnf <- evalClosure defs arg
           logNF "auto.determining" 10
             "Checking that the following argument is concrete"
             env argnf
           concrete defs argnf True
         concreteDets fc defaults env top (1 + pos) dets args
  where
    concrete : Defs -> NF vars -> (atTop : Bool) -> Core ()
    concrete defs (NBind nfc x b sc) atTop
        = do scnf <- applyScope defs sc (toClosure defaultOpts env (Erased nfc Placeholder))
             concrete defs scnf False
    concrete defs (NTCon _ n a args) atTop
        = do dets <- getDetArgs fc False n
             let args' = NatSet.take dets args
             traverse_ (\ parg => do argnf <- evalClosure defs parg
                                     concrete defs argnf False) (map snd args')
    concrete defs (NDCon nfc n t a args) atTop
        = do traverse_ (\ parg => do argnf <- evalClosure defs parg
                                     concrete defs argnf False) (openFields (map snd args))
    concrete defs (NApp _ (NMeta n i _) _) True
        = do Just (Hole _ b) <- lookupDefExact n (gamma defs)
                  | _ => throw (DeterminingArg fc n i Env.empty top)
             unless (implbind b) $
                  throw (DeterminingArg fc n i Env.empty top)
    concrete defs (NApp _ (NMeta n i _) _) False
        = do Just (Hole _ b) <- lookupDefExact n (gamma defs)
                  | def => throw (CantSolveGoal fc (gamma defs) Env.empty top Nothing)
             unless (implbind b) $
                  throw (CantSolveGoal fc (gamma defs) Env.empty top Nothing)
    concrete defs tm atTop = pure ()

checkConcreteDets : {vars : _} ->
                    {auto c : Ref Ctxt Defs} ->
                    FC -> Bool ->
                    Env Term vars -> (top : ClosedTerm) ->
                    NF vars ->
                    Core ()
checkConcreteDets fc defaults env top (NTCon tfc tyn a args)
    = do defs <- get Ctxt
         case (!(isPairType tyn), args) of
            (True, [(_, aty), (_, bty)]) =>
              do anf <- evalClosure defs aty
                 bnf <- evalClosure defs bty
                 checkConcreteDets fc defaults env top anf
                 checkConcreteDets fc defaults env top bnf
            _ =>
              do dets <- getDetArgs fc defaults tyn
                 logC "auto.determining" 10 $
                   do pure $ "Determining arguments for " ++ show !(toFullNames tyn)
                                 ++ " " ++ show dets
                 concreteDets fc defaults env top 0 dets (map snd args)
checkConcreteDets fc defaults env top _
    = pure ()

-- A goal convertible with one before it on its path repeats it: the step
-- finds nothing there for the goal sought, and the search tries what else
-- it has.
abandonIfCycle : {vars : _} ->
                 {auto c : Ref Ctxt Defs} ->
                 ClosedTerm ->
                 Env Term vars -> Term vars -> List (Term vars) ->
                 Core (Searched ())
abandonIfCycle top env tm [] = pure (Found ())
abandonIfCycle top env tm (ty :: tys)
    = do defs <- get Ctxt
         if !(convert defs env tm ty)
            then pure (Repeated (MkRepeat (gamma defs) top))
            else abandonIfCycle top env tm tys

-- Declared at the top
searchType fc rigc defaults trying track def checkdets top env (Bind nfc x b@(Pi fc' c p ty) sc)
    = map (Bind nfc x (Lam fc' c p ty)) <$>
        searchType fc rigc defaults [] ({ bound $= S } track) def checkdets top
                   (b :: env) sc
searchType fc rigc defaults trying track def checkdets top env (Bind nfc x b@(Let fc' c val ty) sc)
    = map (letUsed nfc x b) <$>
        searchType fc rigc defaults [] ({ bound $= S } track) def checkdets top
                   (b :: env) sc
searchType {vars} fc rigc defaults trying track def checkdets top env target
    = do defs <- get Ctxt
         andThen (abandonIfCycle top env target trying) $ \_ =>
           do let trying' = target :: trying
              nty <- nf defs env target
              case nty of
                   NTCon tfc tyn a args =>
                       if a == length args
                          then do logNF "auto" 10 "Next target" env nty
                                  andThen (visit tyn (map snd args)) $ \track' =>
                                    do groups <- getSearchData fc defaults tyn
                                       -- Check determining arguments are okay for 'args'
                                       when checkdets $
                                           checkConcreteDets fc defaults env top
                                                             (NTCon tfc tyn a args)
                                       if defaults && checkdets
                                          then tryGroups track' Nothing nty groups
                                          else tryUnifyUnambig
                                                 (searchLocalVars fc rigc defaults trying' track' def top env nty)
                                                 (tryGroups track' Nothing nty groups)
                          else throw (CantSolveGoal fc (gamma defs) Env.empty top Nothing)
                   _ => do logNF "auto" 10 "Next target: " env nty
                           searchLocalVars fc rigc defaults trying' track def top env nty
  where
    -- The path rule, before the goal is taken up: an earlier goal of the
    -- same type constructor that embeds in this one stops the search (the
    -- convertible ones were caught above); else the goal joins the path.
    -- Each argument is read back with holes' solutions and nothing else
    -- unfolded (`toHolesOnly`), as the search holds it: no step of the
    -- search reads its normal form, which may be of any size (a stuck
    -- application's erased argument computing a list of 2^64 cells).
    visit : Name -> List (Closure vars) -> Core (Searched Track)
    visit tyn args
        = do defs <- get Ctxt
             tms <- traverse (\a => quote defs env (toHolesOnly a)) args
             let shapes = map (shapeIn track.bound 0) tms
             case grownFrom tyn shapes track of
                  Nothing =>
                    pure (Found ({ visited $= (MkVisited tyn shapes (\() => abstractEnvType fc env target) track.via ::) } track))
                  Just (earlier, hints) =>
                    let growth = if any hasUnknown earlier.arguments || any hasUnknown shapes
                                    then ThroughUnknowns
                                    else Settled in
                        pure (Grows (MkGrown growth (gamma defs) (earlier.goal ()) (abstractEnvType fc env target) hints))

    -- Take the earliest failure (that's when we look inside pairs,
    -- typically, and it's best to be more precise)
    tryGroups : Track -> Maybe Failure ->
                NF vars -> List (Bool, List Name) -> Core (Searched (Term vars))
    tryGroups track' (Just failure) nty [] = missed failure
    tryGroups track' Nothing nty [] = throw (CantSolveGoal fc (gamma !(get Ctxt)) Env.empty top Nothing)
    tryGroups track' earliest nty ((ambigok, g) :: gs)
        = tryUnifyUnambig'
             (do logC "auto" 5
                        (do gn <- traverse getFullName g
                            pure ("Search: Trying " ++ show (length gn) ++
                                           " names " ++ show gn))
                 logNF "auto" 5 "For target" env nty
                 tryNoDefaultsFirst $ \d =>
                   searchNames fc rigc d (target :: trying) track' def top env ambigok g nty)
             (\failure => tryGroups track' (Just $ fromMaybe failure earliest) nty gs)

-- Declared in Core.Unify as:
-- search : {vars : _} ->
--          {auto c : Ref Ctxt Defs} ->
--          {auto u : Ref UST UState} ->
--          FC -> RigCount ->
--          (defaults : Bool) ->
--          (defining : Name) -> (topTy : Term vars) -> Env Term vars ->
--          Core (Searched (Term vars))
Core.Unify.search fc rigc defaults def top env
    = do countWork { searches $= S }
         logTermNF "auto" 3 "Initial target: " env top
         log "auto" 3 $ "Running search with defaults " ++ show defaults
         tried <- speculate [] (searchType fc rigc defaults [] (MkTrack 0 AtTop []) def
                                           True (abstractEnvType fc env top) env
                                           top)
         case tried of
              Threw err => throw err
              Gave (Found tm) end =>
                do adopt [] end
                   logTermNF "auto" 3 "Result" env tm
                   pure (Found tm)
              -- A search that found nothing, by a repeat or a growth, takes
              -- the unknowns and solutions its paths made with it.
              Gave nothing _ => pure nothing
