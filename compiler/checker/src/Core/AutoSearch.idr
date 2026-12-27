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

import Libraries.Data.IntMap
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

tryUnifyUnambig : {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                  {default False preferLeftError : Bool} ->
                  Core (Searched a) -> Core (Searched a) -> Core (Searched a)
tryUnifyUnambig left right = tryUnifyUnambig' {preferLeftError} left $ const right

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

-- A shape of a label over its children.
shaped : Label -> List Shape -> Shape
shaped l cs = Shaped (S (foldl (\n, (Shaped k _ _) => n + k) 0 cs)) l cs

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
  embeds s@(Shaped m l ss) (Shaped n l' ts)
      = m <= n && (if labelBelow l l' then embedsUnder s ss ts else any (embeds s) ts)

  -- `embeds` where the roots agree, given the children of `s` still to match.
  -- A child of `s` embeds wherever `s` does, so `s` is sought only where one
  -- did: seeking it in every child again is exponential in a chain's depth.
  embedsUnder : Shape -> List Shape -> List Shape -> Bool
  embedsUnder s [] _ = True
  embedsUnder s (_ :: _) [] = False
  embedsUnder s (c :: cs) (t :: ts)
      = if embeds c t then embedsUnder s cs ts || embeds s t else embedsUnder s (c :: cs) ts

cantSolve : {auto c : Ref Ctxt Defs} -> FC -> ClosedTerm -> Core a
cantSolve fc top = throw (CantSolveGoal fc (gamma !(get Ctxt)) Env.empty top Nothing)

hasUnknown : Shape -> Bool
hasUnknown (Shaped _ Unsolved _) = True
hasUnknown (Shaped _ _ cs) = any hasUnknown cs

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
                               (Hole (length env) Inference) False
         setInvertible fc (Resolved idx)
         (rest, restTy) <- mkArgs fc rigc env
                              !(applyScope defs sc (toClosure defaultOpts env arg))
         pure (MkArgInfo idx argRig p arg argTy :: rest, restTy)
mkArgs fc rigc env ty = pure ([], ty)

-- Single-pass partition: explicit arguments before implicit/auto/default ones.
impLast : List (ArgInfo vars) -> List (ArgInfo vars)
impLast = go [<] [<]
  where
    go : SnocList (ArgInfo vars) -> SnocList (ArgInfo vars) -> List (ArgInfo vars) -> List (ArgInfo vars)
    go exps imps [] = exps <>> (imps <>> [])
    go exps imps (x :: xs) = case plicit x of
      Explicit => go (exps :< x) imps xs
      _ => go exps (imps :< x) xs

-- Instantiate a candidate's Pi arguments as invertible holes and unify its
-- applied return type with `target`, failing cleanly if constraints remain.
unifyCandidate : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                 FC -> RigCount -> ClosedTerm -> Env Term vars -> NF vars -> NF vars ->
                 Core (List (ArgInfo vars), NF vars)
unifyCandidate fc rigc top env target nty
    = do (args, appTy) <- mkArgs fc rigc env nty
         ures <- unify inTerm fc env target appTy
         let Nothing = constraints ures | _ => cantSolve fc top
         pure (args, appTy)

-- Search remaining sub-goal holes of a candidate right to left (explicit first).
solveSubgoals : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                FC -> Bool -> List (Term vars) -> Bool -> Track ->
                Name -> ClosedTerm -> Env Term vars ->
                Term vars -> List (ArgInfo vars) -> Core (Searched (Term vars))
solveSubgoals fc defaults trying ispair track def top env head args
    = do let candidate = apply fc head (map metaApp args)
         andThen (searchEach searchArg (impLast args)) $ \_ => pure (Found candidate)
  where
    searchArg : ArgInfo vars -> Core (Searched ())
    searchArg arg
        = do defs <- get Ctxt
             Just gdef <- lookupCtxtExact (Resolved (holeID arg)) (gamma defs)
                  | Nothing => cantSolve fc top
             let Hole _ _ = definition gdef | _ => pure (Found ())
             top' <- if ispair then normaliseScope defs Env.empty gdef.type else pure top
             andThen (searchType fc (argRig arg) defaults trying track def False top' env
                                 !(normaliseScope defs env (argType arg))) $ \argdef =>
               do logTermNF "auto" 5 "Solved arg" env argdef
                  logTermNF "auto" 5 "Arg meta" env (metaApp arg)
                  ok <- solveIfUndefined env (metaApp arg) argdef
                  if ok then pure (Found ())
                     else do vs <- unify inTerm fc env (metaApp arg) argdef
                             let Nothing = constraints vs | _ => cantSolve fc top
                             pure (Found ())

-- Whether a group of candidates allows multiple distinct successes or requires
-- a unique solution (throwing `AmbiguousSearch` otherwise).
data AmbigPolicy = AllowAmbig | RequireUnique

-- Evaluate candidates directly with `run`, avoiding intermediate lists of
-- closures and skipping `speculate` on singletons.
tryCandidates : {vars : Scope} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                AmbigPolicy -> FC -> Env Term vars ->
                (topTy : ClosedTerm) -> (target : NF vars) ->
                (a -> Core (Searched (Term vars))) -> List a ->
                Core (Searched (Term vars))
tryCandidates _ fc _ top _ _ [] = cantSolve fc top
tryCandidates policy fc _ top _ run [x]
    = catch (run x) $ \case
        err@(CantSolveGoal {}) => throw err
        err@(AmbiguousSearch {}) => case policy of
          AllowAmbig => throw err
          RequireUnique => cantSolve fc top
        _ => cantSolve fc top
tryCandidates AllowAmbig fc env top target run (x :: xs)
    = orElse (run x) (\_ => tryCandidates AllowAmbig fc env top target run xs)
tryCandidates RequireUnique fc env top target run xs
    = andThen (collect xs) $ \elabs =>
        case nubBy ((==) `on` fst) elabs of
             [(res, end)] =>
                   do adopt [] end
                      pure (Found res)
             [] => cantSolve fc top
             rs => throw (AmbiguousSearch fc env !(quote !(get Ctxt) env target)
                            !(traverse (\(tm, end) => normaliseHoles end.atCtxt env tm) rs))
  where
    collect : List a -> Core (Searched (List (Term vars, Moment [])))
    collect [] = pure (Found [])
    collect (c :: cs)
        = case !(speculate [] (run c)) of
               Gave (Grows g) _ => pure (Grows g)
               Gave (Found res) end => map ((res, end) ::) <$> collect cs
               Gave (Repeated _) _ => collect cs
               Threw _ => collect cs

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

-- Look up a type constructor's determining positions and flags once, from
-- visible/imported context entries only (`lookupCtxtExactI`).
lookupTCon : Defs -> FC -> Name -> Core (NatSet, TypeFlags)
lookupTCon defs fc target
    = do Just (_, def) <- lookupCtxtExactI target (gamma defs)
           | Nothing => throw (UndefinedName fc target)
         let TCon _ _ dets u _ _ _ = definition def
           | _ => throw (UndefinedName fc target)
         pure (dets, u)

getSearchData : {auto c : Ref Ctxt Defs} ->
                Defs -> (defaults : Bool) -> Name -> TypeFlags ->
                Core (List (AmbigPolicy, List Name))
getSearchData defs defaults target u
    = do let gam = gamma defs
         let noHidden = NameMap.null (hidden gam)
         if defaults
            then do defns <- visibleNames noHidden gam (filter snd (NameMap.toList (autoHints defs)))
                    pure [(RequireUnique, defns)]
            else do hs <- case NameMap.lookup !(toFullNames target) (typeHints defs) of
                               Just hs => filterVisible noHidden gam hs
                               Nothing => pure []
                    opens <- visibleNames noHidden gam (NameMap.toList (openHints defs))
                    autos <- visibleNames noHidden gam (filter (not . snd) (NameMap.toList (autoHints defs)))
                    let tyPol = if uniqueAuto u then RequireUnique else AllowAmbig
                    pure (filter (isCons . snd)
                               [(RequireUnique, opens),
                                (RequireUnique, autos),
                                (tyPol, map fst (filter snd hs)),
                                (AllowAmbig, map fst (filter (not . snd) hs))])
  where
    notHidden : forall a. Context -> (Name, a) -> Core Bool
    notHidden ctxt (n, _) = not . flip isHidden ctxt <$> toFullNames n

    filterVisible : forall a. Bool -> Context -> List (Name, a) -> Core (List (Name, a))
    filterVisible True _ xs = pure xs
    filterVisible False ctxt xs = filterM (notHidden ctxt) xs

    visibleNames : forall a. Bool -> Context -> List (Name, a) -> Core (List Name)
    visibleNames noH ctxt xs = map fst <$> filterVisible noH ctxt xs

data FieldFilter = OpenOnly | AllFields | OnlyDets Nat NatSet

-- A local is usable if it contains no holes in a determining argument position.
-- Evaluates arguments lazily and short-circuits on the first unusable field.
mutual
  usableArgs : {vars : _} -> {auto c : Ref Ctxt Defs} ->
               Defs -> Bool -> Env Term vars -> FieldFilter ->
               List (FC, Closure vars) -> Core Bool
  usableArgs _ _ _ _ [] = pure True
  usableArgs defs defaults env (OnlyDets i dets) ((_, cl) :: cs)
      = if i `elem` dets
           then do True <- usableLocal defs defaults env !(evalClosure defs cl)
                     | False => pure False
                   usableArgs defs defaults env (OnlyDets (1 + i) dets) cs
           else usableArgs defs defaults env (OnlyDets (1 + i) dets) cs
  usableArgs defs defaults env flt ((_, cl) :: cs) = case (flt, fieldView cl) of
    (OpenOnly, HeldField _) => usableArgs defs defaults env flt cs
    _ => do True <- usableLocal defs defaults env !(evalClosure defs cl)
              | False => pure False
            usableArgs defs defaults env flt cs

  usableLocal : {vars : _} -> {auto c : Ref Ctxt Defs} ->
                Defs -> (defaults : Bool) ->
                Env Term vars -> (locTy : NF vars) -> Core Bool
  usableLocal _ _ _ (NApp _ (NMeta (PV {}) _ _) _) = pure True
  usableLocal _ _ _ (NApp _ (NMeta {}) _) = pure False
  usableLocal defs defaults env (NTCon tfc n _ args)
      = do (dets, _) <- lookupTCon defs tfc n
           if not defaults || NatSet.isEmpty dets
              then pure True
              else usableArgs defs defaults env (OnlyDets 0 dets) args
  usableLocal defs defaults env (NDCon _ _ _ _ args) = usableArgs defs defaults env OpenOnly args
  usableLocal defs defaults env (NApp _ (NLocal {}) args) = usableArgs defs defaults env AllFields args
  usableLocal defs defaults env (NBind fc _ (Pi {}) sc)
      = usableLocal defs defaults env
          !(applyScope defs sc (toClosure defaultOpts env (Erased fc Placeholder)))
  usableLocal _ _ _ (NErased {}) = pure False
  usableLocal _ _ _ _ = pure True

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

searchLocalVars : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
                  FC -> RigCount -> (defaults : Bool) -> List (Term vars) ->
                  (track : Track) -> (defining : Name) -> (topTy : ClosedTerm) ->
                  Env Term vars -> (target : NF vars) -> Core (Searched (Term vars))
searchLocalVars fc rig defaults trying track def top env target
    = do defs <- get Ctxt
         usable <- traverse (traversePair (nf defs env)) (getUsableEnv fc rig zero env)
         candidates <- filterM (candidate . snd) usable
         tryCandidates RequireUnique fc env top target (searchLocal defs) candidates
  where
    candidate : NF vars -> Core Bool
    candidate nty = case target of
                         NTCon _ goal _ _ => mayMeet goal env nty
                         _ => pure True

    clearEnvType : {idx : Nat} -> (0 p : IsVar nm idx vs) -> FC -> Env Term vs -> Env Term vs
    clearEnvType First fc (b :: env) = Lam (binderLoc b) (multiplicity b) Explicit (Erased fc Placeholder) :: env
    clearEnvType (Later p) fc (b :: env) = b :: clearEnvType p fc env

    clearEnv : Term vars -> Env Term vars -> Env Term vars
    clearEnv (Local fc _ _ p) env = clearEnvType p fc env
    clearEnv _ env = env

    clash : NF vars -> NF vars -> Bool
    clash (NTCon _ n _ _) (NTCon _ goal _ _) = n /= goal
    clash _ _ = False

    searchLocal : Defs -> (Term vars, NF vars) -> Core (Searched (Term vars))
    searchLocal defs (prf, nty) = findPos [<] nty
      where
        part : SnocList (Name, Closure vars, Closure vars) -> Core (Term vars)
        part [<] = pure prf
        part path = quote defs env (partsShareLets !(nf defs env !(foldlC project prf path)))
          where
            project : Term vars -> (Name, Closure vars, Closure vars) -> Core (Term vars)
            project arg (proj, xty, yty) = pure $ apply fc (Ref fc Func proj)
                [!(quoteType defs env xty), !(quoteType defs env yty), arg]

        findDirect : SnocList (Name, Closure vars, Closure vars) -> NF vars -> Core (Searched (Term vars))
        findDirect path ty
            = do when (clash ty target) $ cantSolve fc top
                 logTermNF "auto" 10 "Trying" env prf
                 logNF "auto" 10 "Type" env ty
                 logNF "auto" 10 "For target" env target
                 (args, _) <- unifyCandidate fc rig top env target ty
                 if !(usableLocal !(get Ctxt) defaults env ty)
                    then do head <- part path
                            logTermNF "auto" 10 "Local var candidate " env (apply fc head (map metaApp args))
                            solveSubgoals fc defaults trying False ({ via := ByLocal } track)
                                          def top (clearEnv prf env) head args
                    else do logNF "auto" 10 "Can't use " env ty
                            cantSolve fc top

        findPos : SnocList (Name, Closure vars, Closure vars) -> NF vars -> Core (Searched (Term vars))
        findPos path ty@(NTCon _ pn _ [(_, xty), (_, yty)])
            = tryUnifyUnambig (findDirect path ty) $
                 do Just fname <- fstName | _ => cantSolve fc top
                    Just sname <- sndName | _ => cantSolve fc top
                    True <- isPairType pn | _ => cantSolve fc top
                    tryCandidates RequireUnique fc env top target
                        (\(proj, cl) => evalClosure defs cl >>= \t => findPos (path :< (proj, xty, yty)) t)
                        [(fname, xty), (sname, yty)]
        findPos path ty = findDirect path ty

-- Lazily forced structural view of a goal, keyed by argument position in an
-- `IntMap` (zero `List Nat` path keys or `SortedMap`). Threaded purely across
-- hints in one `searchNames` group that all read the same `(Ctxt, UState)`
-- before any speculative branch mutates state.
data GoalView : Scope -> Type where
  GoalTCon : Name -> List (FC, Closure vars) -> IntMap (GoalView vars) -> GoalView vars
  GoalPrim : Constant -> GoalView vars
  GoalOther : GoalView vars

mkGoalView : NF vars -> GoalView vars
mkGoalView (NTCon _ n _ args) = GoalTCon n args IntMap.empty
mkGoalView (NPrimVal _ c) = GoalPrim c
mkGoalView _ = GoalOther

-- Whether a goal can unify with the return type a hint gives. Only distinct
-- `TyCon`/`PrimVal` heads prove a mismatch; unknowns (`GoalOther` or non-fixed
-- hint heads) are inconclusive (`True`). Checks head before unwinding arguments,
-- forces arguments right-to-left, and retains forced sub-views even on mismatch.
mayUnify : {auto c : Ref Ctxt Defs} ->
           Defs -> GoalView vars -> Term vs -> Core (Bool, GoalView vars)
mayUnify _ GoalOther _ = pure (True, GoalOther)
mayUnify defs gv (Bind _ _ (Pi {}) sc) = mayUnify defs gv sc
mayUnify _ gv@(GoalPrim c) ty = case getFn ty of
  Ref _ (TyCon _) _ => pure (False, gv)
  PrimVal _ d => pure (c == d, gv)
  _ => pure (True, gv)
mayUnify defs gv@(GoalTCon n args cache) ty = case getFn ty of
  PrimVal {} => pure (False, gv)
  Ref _ (TyCon _) m =>
    if n /= m
       then pure (False, gv)
       else do let (_, tys) = getFnArgs ty
               (ok, cache') <- each 0 cache args tys
               pure (ok, GoalTCon n args cache')
  _ => pure (True, gv)
  where
    fixed : Term ws -> Bool
    fixed (Ref _ (TyCon _) _) = True
    fixed (PrimVal {}) = True
    fixed _ = False

    each : Int -> IntMap (GoalView vars) ->
           List (FC, Closure vars) -> List (Term ws) ->
           Core (Bool, IntMap (GoalView vars))
    each i c ((_, x) :: xs) (t :: ts)
        = do (True, c1) <- each (i + 1) c xs ts
               | (False, c1) => pure (False, c1)
             if fixed (getFn t)
                then do (v, c2) <- case IntMap.lookup i c1 of
                          Just cached => pure (cached, c1)
                          Nothing => do forced <- mkGoalView <$> evalClosure defs x
                                        pure (forced, IntMap.insert i forced c1)
                        (ok, v') <- mayUnify defs v t
                        pure (ok, IntMap.insert i v' c2)
                else pure (True, c1)
    each _ c _ _ = pure (True, c)

searchNames : {vars : _} -> {auto c : Ref Ctxt Defs} -> {auto u : Ref UST UState} ->
              FC -> RigCount -> (defaults : Bool) -> List (Term vars) ->
              (track : Track) -> (defining : Name) -> (topTy : ClosedTerm) ->
              Env Term vars -> AmbigPolicy -> List Name ->
              (target : NF vars) -> Core (Searched (Term vars))
searchNames fc rigc defaults trying track defining topty env policy names target
    = do defs <- get Ctxt
         let nspace = currentNS defs :: nestedNS defs
         matched <- collectVisible defs nspace (mkGoalView target) names [<]
         tryCandidates policy fc env topty target searchOne matched
  where
    searchOne : (Name, GlobalDef) -> Core (Searched (Term vars))
    searchOne (n, ndef)
        = do defs <- get Ctxt
             nty <- nfClosed defs env ndef.type
             logNF "auto" 10 ("Searching Name " ++ show n) env nty
             (args, appTy) <- unifyCandidate fc rigc topty env target nty
             ispair <- case appTy of
                            NTCon _ pn _ _ => isPairType pn
                            _ => pure False
             let head = Ref fc (getDefNameType ndef) n
             logTermNF "auto" 10 "Candidate " env (apply fc head (map metaApp args))
             solveSubgoals fc defaults trying ispair ({ via := ByHint n } track) defining topty env head args

    -- Filter visibility, blocked hints, erased types, and read-only `mayUnify`
    -- in one pass before creating any speculative branch.
    collectVisible : Defs -> List Namespace -> GoalView vars -> List Name ->
                     SnocList (Name, GlobalDef) -> Core (List (Name, GlobalDef))
    collectVisible _ _ _ [] acc = pure (acc <>> [])
    collectVisible defs nspace gv (n :: ns) acc
        = case !(lookupCtxtExact n (gamma defs)) of
               Nothing => collectVisible defs nspace gv ns acc
               Just def =>
                 if visibleInAny nspace (fullname def) (collapseDefault $ visibility def)
                    && not (BlockedHint `elem` flags def)
                    && not (isErased def.type)
                    then do (ok, gv') <- mayUnify defs gv def.type
                            collectVisible defs nspace gv' ns (if ok then acc :< (n, def) else acc)
                    else collectVisible defs nspace gv ns acc

data DetDepth = TopDet | NestedDet

concreteDets : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               Defs -> FC ->
               Env Term vars -> (top : ClosedTerm) ->
               (pos : Nat) -> (dets : NatSet) ->
               (args : List (FC, Closure vars)) ->
               Core ()
concreteDets _ _ _ _ _ _ [] = pure ()
concreteDets {vars} defs fc env top pos dets ((_, arg) :: args)
    = do when (pos `elem` dets) $ do
           argnf <- evalClosure defs arg
           logNF "auto.determining" 10
             "Checking that the following argument is concrete"
             env argnf
           concrete argnf TopDet
         concreteDets defs fc env top (1 + pos) dets args
  where
    concrete : NF vars -> DetDepth -> Core ()
    concrete (NBind nfc _ _ sc) _
        = do scnf <- applyScope defs sc (toClosure defaultOpts env (Erased nfc Placeholder))
             concrete scnf NestedDet
    concrete (NTCon _ n _ targs) _
        = do (ndets, _) <- lookupTCon defs fc n
             unless (NatSet.isEmpty ndets) $
               traverse_ (\(_, parg) => evalClosure defs parg >>= \argnf => concrete argnf NestedDet)
                         (NatSet.take ndets targs)
    concrete (NDCon _ _ _ _ dargs) _ = checkOpen dargs
      where
        checkOpen : List (FC, Closure vars) -> Core ()
        checkOpen [] = pure ()
        checkOpen ((_, cl) :: cs) = case fieldView cl of
          HeldField _ => checkOpen cs
          OpenField o => do concrete !(evalClosure defs o) NestedDet
                            checkOpen cs
    concrete (NApp _ (NMeta n i _) _) depth
        = do Just (Hole _ ImplicitBinder) <- lookupDefExact (Resolved i) defs.gamma
                  | _ => case depth of
                              TopDet => throw (DeterminingArg fc n i Env.empty top)
                              NestedDet => throw (CantSolveGoal fc defs.gamma Env.empty top Nothing)
             pure ()
    concrete _ _ = pure ()

checkConcreteDetsWith : {vars : _} -> {auto c : Ref Ctxt Defs} ->
                        Defs -> FC -> Bool -> Env Term vars -> (top : ClosedTerm) ->
                        Name -> NatSet -> List (FC, Closure vars) -> Core ()
checkConcreteDetsWith defs fc defaults env top tyn dets args
    = case (!(isPairType tyn), args) of
           (True, [(_, aty), (_, bty)]) =>
             do checkSub !(evalClosure defs aty)
                checkSub !(evalClosure defs bty)
           _ =>
             do let active = if defaults then NatSet.empty else dets
                logC "auto.determining" 10 $
                  do pure $ "Determining arguments for " ++ show !(toFullNames tyn)
                                ++ " " ++ show active
                unless (NatSet.isEmpty active) $
                  concreteDets defs fc env top 0 active args
  where
    checkSub : NF vars -> Core ()
    checkSub (NTCon _ sub _ sargs)
        = do (sdets, _) <- lookupTCon defs fc sub
             checkConcreteDetsWith defs fc defaults env top sub sdets sargs
    checkSub _ = pure ()

-- A goal convertible with one before it on its path repeats it: the step
-- finds nothing there for the goal sought, and the search tries what else
-- it has.
abandonIfCycle : {vars : _} ->
                 {auto c : Ref Ctxt Defs} ->
                 Defs -> ClosedTerm ->
                 Env Term vars -> Term vars -> List (Term vars) ->
                 Core (Searched ())
abandonIfCycle _ _ _ _ [] = pure (Found ())
abandonIfCycle defs top env tm (ty :: tys)
    = if !(convert defs env tm ty)
         then pure (Repeated (MkRepeat (gamma defs) top))
         else abandonIfCycle defs top env tm tys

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
         andThen (abandonIfCycle defs top env target trying) $ \_ =>
           do let trying' = target :: trying
              nty <- nf defs env target
              case nty of
                   NTCon tfc tyn a args =>
                       if a == length args
                          then do logNF "auto" 10 "Next target" env nty
                                  andThen (visit defs tyn args) $ \track' =>
                                    do (dets, u) <- lookupTCon defs fc tyn
                                       -- Check determining arguments before scanning hints.
                                       when checkdets $ checkConcreteDetsWith defs fc defaults env top tyn dets args
                                       groups <- getSearchData defs defaults tyn u
                                       if defaults && checkdets
                                          then tryGroups track' Nothing nty groups
                                          else tryUnifyUnambig
                                                 (searchLocalVars fc rigc defaults trying' track' def top env nty)
                                                 (tryGroups track' Nothing nty groups)
                          else cantSolve fc top
                   _ => do logNF "auto" 10 "Next target: " env nty
                           searchLocalVars fc rigc defaults trying' track def top env nty
  where
    visit : Defs -> Name -> List (FC, Closure vars) -> Core (Searched Track)
    visit defs tyn args
        = do tms <- traverse (\(_, a) => quote defs env (toHolesOnly a)) args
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
                NF vars -> List (AmbigPolicy, List Name) -> Core (Searched (Term vars))
    tryGroups track' (Just failure) nty [] = missed failure
    tryGroups track' Nothing nty [] = cantSolve fc top
    tryGroups track' earliest nty ((policy, g) :: gs)
        = tryUnifyUnambig'
             (do logC "auto" 5
                        (do gn <- traverse getFullName g
                            pure ("Search: Trying " ++ show (length gn) ++
                                           " names " ++ show gn))
                 logNF "auto" 5 "For target" env nty
                 tryUnifyUnambig {preferLeftError=True}
                   (searchNames fc rigc False (target :: trying) track' def top env policy g nty)
                   (searchNames fc rigc True (target :: trying) track' def top env policy g nty))
             (\failure => tryGroups track' (Just $ fromMaybe failure earliest) nty gs)

-- Declared in Core.Unify as:
-- search : FC -> RigCount -> (defaults : Bool) ->
--          (defining : Name) -> (goal : ClosedTerm) -> Core (Searched ClosedTerm)
Core.Unify.search fc rigc defaults def goal
    = do countWork { searches $= S }
         logTermNF "auto" 3 "Initial target: " Env.empty goal
         log "auto" 3 $ "Running search with defaults " ++ show defaults
         andThen (searchType fc rigc defaults [] (MkTrack 0 AtTop []) def True goal Env.empty goal) $ \tm =>
           do logTermNF "auto" 3 "Result" Env.empty tm
              pure (Found tm)
