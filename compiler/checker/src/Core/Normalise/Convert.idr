-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Adapted from elaboration-zoo (GluedEval.hs) and smalltt (Unification.hs).
-- Copyright (c) 2016, 2020, 2021, 2026 András Kovács, Edwin Brady, Bjorn Pagen
module Core.Normalise.Convert

import public Core.Normalise.Eval
import public Core.Normalise.Quote

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Meta.Store
import Core.NbE
import Core.Normalise.Run
import Core.Value

import Data.List
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf

%default covering

||| How far two local functions are compared: at the arguments of two calls, or
||| at any arguments, their own calls being taken to convert where the arguments
||| of those do.
data Compared = AtCalls | AtAll

||| What a conversion is asked: which definitions it may look up, and which
||| pairs of local functions it is inside the bodies of. Under an `Inf` it reads
||| no local function's body: `Nothing`.
export
record Comparison where
  constructor MkComparison
  scope  : LookupScope
  within : Maybe (List ((Name, Name), Compared))

mutual
  -- The mark of what a closure stands for: a variable stands for what its own
  -- environment holds, and a closure already read for what was applied.
  markOf : Closure free -> Maybe Int
  markOf (MkMarkedClosure mark _) = Just mark
  markOf (MkReadClosure applied _ _ _) = markOf applied
  markOf (MkClosure _ _ locs _ (Local _ _ ix)) = markIn ix.unIx locs
  markOf _ = Nothing

  markIn : Int -> LocalEnv free vs -> Maybe Int
  markIn _ EmptyL = Nothing
  markIn i (ConsL x locs) = if i == 0 then markOf x else markIn (i - 1) locs

-- What two closures are with nothing run. Two counts of naturals are decided
-- by the counts, never by peeling one successor at a time. Otherwise only a
-- sure yes is given: one mark, or one variable that is no `let`'s.
decided : Closure vars -> Closure vars -> Maybe Bool
decided x y = case (heldCount x, heldCount y) of
  (Just i, Just j) => Just (i == j)
  _ => if same (markOf x) (markOf y) || same (variableOf x) (variableOf y) then Just True else Nothing
  where
    same : Eq a => Maybe a -> Maybe a -> Bool
    same (Just a) (Just b) = a == b
    same _ _ = False

    heldCount : Closure vars -> Maybe Integer
    heldCount (MkNatClosure _ i) = Just i
    heldCount (MkSharedClosure _ val) = heldCount val
    heldCount (MkMarkedClosure _ val) = heldCount val
    heldCount _ = Nothing

    variableOf : Closure vars -> Maybe Lvl
    variableOf (MkClosure Leaf _ _ _ _) = Nothing
    variableOf (MkClosure o _ EmptyL _ (Local _ (Just False) ix)) = Just (outerLvl 0 o ix)
    variableOf (MkSharedClosure _ val) = variableOf val
    variableOf (MkMarkedClosure _ val) = variableOf val
    variableOf _ = Nothing

||| The pairs of two spines left to compare once those decided without
||| running the evaluator are, or nothing where the spines differ.
undecided : List (Closure vars) -> List (Closure vars) -> Maybe (List (Closure vars, Closure vars))
undecided [] [] = Just []
undecided (x :: xs) (y :: ys) = case decided x y of
  Just False => Nothing
  Just True => undecided xs ys
  Nothing => ((x, y) ::) <$> undecided xs ys
undecided _ _ = Nothing

sameLength : List a -> List b -> Bool
sameLength [] [] = True
sameLength (_ :: xs) (_ :: ys) = sameLength xs ys
sameLength _ _ = False

allNbE : (a -> NbE Bool) -> List a -> NbE Bool
allNbE _ [] = pure True
allNbE f (x :: xs) = if !(f x) then allNbE f xs else pure False

anyNbE : (a -> NbE Bool) -> List a -> NbE Bool
anyNbE _ [] = pure False
anyNbE f (x :: xs) = if !(f x) then pure True else anyNbE f xs

-- The full names of two functions that stand inside definitions: case
-- blocks, `with` blocks and functions declared locally. One written type
-- elaborated twice makes two of each, so they are compared by what they hold.
bothLocalNbE : Defs -> Name -> Name -> NbE (Maybe (Name, Name))
bothLocalNbE defs n n' = do
  fn  <- fullNameNbE defs.gamma n
  fn' <- fullNameNbE defs.gamma n'
  pure ((fn, fn') <$ guard (local fn && local fn'))
  where
    local : Name -> Bool
    local (NS _ nm) = local nm
    local (Nested {}) = True
    local (CaseBlock {}) = True
    local (WithBlock {}) = True
    local _ = False

export
bothLocal : Defs -> Name -> Name -> Core (Maybe (Name, Name))
bothLocal defs n n' = liftNbE (bothLocalNbE defs n n')

-- Whether a name is that of the written goal `mid`.
namesGoal : Defs -> MetaId -> Name -> NbE Bool
namesGoal defs mid n = do
  fn <- fullNameNbE defs.gamma n
  (== Just mid) <$> liftIO (lookupGoal defs.metas fn)

-- `lvl` is the next level nothing in either value names. A binder crossed
-- takes it for its variable, and a pair of split values for its mark.
parameters {0 vars : Scope} (defs : Defs) (env : Env Term vars)
  freshLevels : (lvl : Int) -> List Name -> (Int, Stack vars)
  freshLevels lvl [] = (lvl, [])
  freshLevels lvl (n :: ns) =
    let (next, rest) = freshLevels (lvl + 1) ns
    in (next, (EmptyFC, freshLvlClosure n EmptyFC env (MkLvl lvl)) :: rest)

  mutual
    convClosures : (lvl : Int) -> Comparison -> Closure vars -> Closure vars -> NbE Bool
    convClosures lvl ask x y = case decided x y of
      Just answer => pure answer
      Nothing => convNF lvl ask !(evalClosureGlued ask.scope defs x) !(evalClosureGlued ask.scope defs y)

    -- Inspect heads in argument order. A mismatch ends the comparison
    -- before forcing later arguments. Deep conversion then consumes the
    -- same values in the opposite order.
    convPending : (lvl : Int) -> Comparison -> Maybe (List (Closure vars, Closure vars)) -> NbE Bool
    convPending _ _ Nothing = pure False
    convPending lvl ask (Just pending) = heads [] pending
      where
        quickConvHead : NHead vars -> NHead vars -> NbE Bool
        quickConvHead (NLocal _ l _) (NLocal _ l' _) = pure (l == l')
        quickConvHead (NRef _ n) (NRef _ n') =
          if n == n' then pure True else isJust <$> bothLocalNbE defs n n'
        quickConvHead (NMeta _ i _) (NMeta _ i' _) = pure (i == i')
        quickConvHead (NMeta _ i _) (NRef _ n) = namesGoal defs i n
        quickConvHead (NRef _ n) (NMeta _ i _) = namesGoal defs i n
        quickConvHead _ _ = pure False

        quickConvArg : NF vars -> NF vars -> NbE Bool
        quickConvArg (NBind {}) _ = pure True -- let's not worry about eta here...
        quickConvArg _ (NBind {}) = pure True
        quickConvArg (NApp _ h _) (NApp _ h' _) = quickConvHead h h'
        quickConvArg (NDCon _ n _ _ xs) (NDCon _ n' _ _ ys) = pure (n == n' && sameLength xs ys)
        quickConvArg (NTCon _ n _ xs) (NTCon _ n' _ ys) = pure (n == n' && sameLength xs ys)
        quickConvArg (NAs _ _ _ t) (NAs _ _ _ t') = quickConvArg t t'
        quickConvArg (NDelayed _ r t) (NDelayed _ r' t') =
          if compatible r r' then quickConvArg t t' else pure False
        quickConvArg (NDelay _ d _ _) (NDelay _ d' _ _) = pure (compatible d.reason d'.reason)
        quickConvArg (NForce _ r t xs) (NForce _ r' t' ys) =
          if compatible r r' && sameLength xs ys then quickConvArg t t' else pure False
        quickConvArg (NPrimVal _ c) (NPrimVal _ c') = pure (c == c')
        quickConvArg (NType {}) (NType {}) = pure True
        quickConvArg (NErased {}) _ = pure True
        quickConvArg _ (NErased {}) = pure True
        quickConvArg _ _ = pure False

        read : Closure vars -> NbE (NF vars)
        read cl = evalClosureGlued ask.scope defs cl >>= forceWHNF defs ask.scope

        heads : List (NF vars, NF vars) -> List (Closure vars, Closure vars) -> NbE Bool
        heads ready [] = allNbE (\(x, y) => convWHNF lvl ask x y) ready
        heads ready ((a, b) :: rest) = do
          -- Compare arguments as written before unfolding their definitions.
          -- An erased index can name a list too large to ever materialise.
          False <- case ask.scope of
                     ReturnsEvery => convClosures lvl ({ scope := ReturnsReducing } ask) a b
                     ReturnsReducing => pure False
            | True => heads ready rest
          x <- read a
          y <- read b
          if !(quickConvArg x y) then heads ((x, y) :: ready) rest else pure False

    convAll : (lvl : Int) -> Comparison -> List (Closure vars) -> List (Closure vars) -> NbE Bool
    convAll lvl ask xs ys = convPending lvl ask (undecided xs ys)

    convSpines : (lvl : Int) -> Comparison -> Stack vars -> Stack vars -> NbE Bool
    convSpines lvl ask xs ys = convAll lvl ask (map snd xs) (map snd ys)

    -- Whether the trees of two functions compute convertible values, each at its
    -- own call's arguments: they split convertible values alike and end in
    -- convertible leaves, a pattern's variables being the same fresh levels in
    -- both. The leaves are asked `inside`. `Just False` where they split values
    -- that differ, `Nothing` where the shape or a leaf does. Two values split
    -- are compared once: each environment then holds its own with one new mark,
    -- which no other closure has, and both end with this walk.
    convTree : {0 held, held' : Scoped} -> {0 args, args' : Scope} ->
               Leaves held -> Leaves held' -> (inside, ask : Comparison) -> (lvl : Int) ->
               LocalEnv vars args -> LocalEnv vars args' ->
               CaseTree' held args -> CaseTree' held' args' -> NbE (Maybe Bool)
    convTree lv lv' inside ask lvl loc loc' (Case idx p _ alts) (Case idx' p' _ alts') =
      let x = argumentAt idx p loc
          x' = argumentAt idx' p' loc'
      in case decided x x' of
           Just True => convAlts lvl loc loc' alts alts'
           Just False => pure (Just False)
           Nothing =>
             if !(convClosures lvl ask x x')
                then convAlts (lvl + 1) (withArgument idx p (MkMarkedClosure lvl x) loc)
                              (withArgument idx' p' (MkMarkedClosure lvl x') loc') alts alts'
                else pure (Just False)
      where
        under : (lvl : Int) -> LocalEnv vars args -> LocalEnv vars args' -> (xs, xs' : List Name) ->
                CaseTree' held (Scope.addInner args xs) ->
                CaseTree' held' (Scope.addInner args' xs') -> NbE (Maybe Bool)
        under lvl loc loc' xs xs' t t' =
          let (next, fresh) = freshLevels lvl xs
          in case (caseBound defaultOpts env fresh xs loc, caseBound defaultOpts env fresh xs' loc') of
               (Just inner, Just inner') => convTree lv lv' inside ask next inner inner' t t'
               _ => pure Nothing

        convAlt : (lvl : Int) -> LocalEnv vars args -> LocalEnv vars args' ->
                  CaseAlt' held args -> CaseAlt' held' args' -> NbE (Maybe Bool)
        convAlt lvl loc loc' (ConCase n _ xs t) (ConCase n' _ xs' t') =
          if n == n' then under lvl loc loc' xs xs' t t' else pure Nothing
        convAlt lvl loc loc' (DelayCase ty x t) (DelayCase ty' x' t') = under lvl loc loc' [ty, x] [ty', x'] t t'
        convAlt lvl loc loc' (ConstCase k t) (ConstCase k' t') =
          if k == k' then under lvl loc loc' [] [] t t' else pure Nothing
        convAlt lvl loc loc' (DefaultCase t) (DefaultCase t') = under lvl loc loc' [] [] t t'
        convAlt _ _ _ _ _ = pure Nothing

        convAlts : (lvl : Int) -> LocalEnv vars args -> LocalEnv vars args' ->
                   List (CaseAlt' held args) -> List (CaseAlt' held' args') -> NbE (Maybe Bool)
        convAlts _ _ _ [] [] = pure (Just True)
        convAlts lvl loc loc' (a :: as) (a' :: as') = do
          Just True <- convAlt lvl loc loc' a a' | answer => pure answer
          convAlts lvl loc loc' as as'
        convAlts _ _ _ _ _ = pure Nothing
    convTree lv lv' inside _ lvl loc loc' (STerm _ x) (STerm _ x') = do
      same <- convClosures lvl inside (MkClosure Leaf defaultOpts loc env !(lv.leafTermNbE x))
                                      (MkClosure Leaf defaultOpts loc' env !(lv'.leafTermNbE x'))
      pure (True <$ guard same)
    convTree _ _ _ _ _ _ _ Unmatched Unmatched = pure (Just True)
    convTree _ _ _ _ _ _ _ Impossible Impossible = pure (Just True)
    convTree _ _ _ _ _ _ _ _ _ = pure Nothing

    -- Whether two calls of local functions convert. The answer rests on what
    -- the functions hold and on the arguments, never on where they were written.
    -- A pair met again inside its own bodies is compared once more at any
    -- arguments, and from there on by the arguments alone: the pairs are
    -- finitely many, so walks inside walks end. One function called twice is a
    -- pair too: arguments that convert with nothing unfolded give one value, so
    -- its body is not walked; an argument it has no use for is no difference,
    -- unless it holds an unknown that only the arguments can solve. `Nothing`
    -- where the bodies do not tell.
    chkConvCaseBlock : (lvl : Int) -> Comparison -> NHead vars -> List (Closure vars) ->
                       NHead vars -> List (Closure vars) -> NbE (Maybe Bool)
    chkConvCaseBlock lvl ask (NRef _ n) nargs (NRef _ n') nargs' = do
      let Just pairs = ask.within | Nothing => pure Nothing
      Just pair <- bothLocalNbE defs n n' | Nothing => pure Nothing
      let same = fst pair == snd pair
      False <- (if same then convAll lvl (MkComparison ReturnsReducing Nothing) nargs nargs' else pure False)
        | True => pure (Just True)
      False <- (if same then anyNbE holdsUnknown (nargs ++ nargs') else pure False)
        | True => pure Nothing
      Just (PMDef _ args body) <- lookupDefNbE (fst pair) defs.gamma | _ => pure Nothing
      Just (PMDef _ args' body') <- lookupDefNbE (snd pair) defs.gamma | _ => pure Nothing
      let bodies : (lvl : Int) -> Compared -> List (Closure vars) -> List (Closure vars) -> NbE (Maybe Bool)
          bodies lvl reading xs ys = do
            let Just (loc, rest) = bound args xs | Nothing => pure Nothing
            let Just (loc', rest') = bound args' ys | Nothing => pure Nothing
            let inside = { within := Just ((pair, reading) :: pairs) } ask
            Just True <- walkTreeNbE body (\lv, t => walkTreeNbE body' (\lv', t' =>
                           convTree lv lv' inside ask lvl loc loc' t t'))
              | answer => pure answer
            Just <$> convAll lvl ask rest rest'
      case lookup pair pairs of
        Nothing => bodies lvl AtCalls nargs nargs'
        Just AtCalls => do
          True <- convAll lvl ask nargs nargs' | False => pure (Just False)
          if same then pure (Just True)
             else let (next, any) = freshLevels lvl args
                  in bodies next AtAll (map snd any) (map snd any)
        Just AtAll => Just <$> convAll lvl ask nargs nargs'
      where
        -- What an implicitly bound name stands for is no argument's to solve.
        solvable : Maybe MetaEntry -> Bool
        solvable Nothing = True
        solvable (Just entry) = isUnsolvedMeta entry && case entry.kind of
          MetaImpBind => False
          _ => True

        holdsUnknown : Closure vars -> NbE Bool
        holdsUnknown cl = anyNbE (\i => solvable <$> readMetaNbE defs.metas i)
                                 (IntMap.keys (closureMetas IntMap.empty cl))

        -- A function's own arguments, and those its value is applied to
        bound : (as : Scope) -> List (Closure vars) -> Maybe (LocalEnv vars as, List (Closure vars))
        bound [] xs = Just (EmptyL, xs)
        bound (_ :: as) (x :: xs) = mapFst (ConsL x) <$> bound as xs
        bound (_ :: _) [] = Nothing
    chkConvCaseBlock _ _ _ _ _ _ = pure Nothing

    convHead : (lvl : Int) -> Comparison -> NHead vars -> NHead vars -> NbE Bool
    convHead _ _ (NLocal _ l _) (NLocal _ l' _) = pure (l == l')
    convHead _ _ (NRef _ n) (NRef _ n') = pure (n == n')
    convHead lvl ask (NMeta _ i args) (NMeta _ i' args') =
      if i == i' then convAll lvl ask args args' else pure False
    convHead _ _ _ _ = pure False

    convBinders : (lvl : Int) -> Comparison -> Binder (Closure vars) -> Binder (Closure vars) -> NbE Bool
    convBinders lvl ask bx by =
      if sameBinders bx by && multiplicity bx == multiplicity by
         then if !(convPiInfo (piInfo bx) (piInfo by))
                 then convClosures lvl ask (binderType bx) (binderType by)
                 else pure False
         else pure False
      where
        sameBinders : Binder (Closure vars) -> Binder (Closure vars) -> Bool
        sameBinders (Pi {}) (Pi {}) = True
        sameBinders (Lam {}) (Lam {}) = True
        sameBinders _ _ = False

        convPiInfo : PiInfo (Closure vars) -> PiInfo (Closure vars) -> NbE Bool
        convPiInfo Implicit Implicit = pure True
        convPiInfo Explicit Explicit = pure True
        convPiInfo AutoImplicit AutoImplicit = pure True
        convPiInfo (DefImplicit x) (DefImplicit y) = convClosures lvl ask x y
        convPiInfo _ _ = pure False

    ||| Two values, whose heads may be glued. One call made twice converts
    ||| where its arguments do as written, and then nothing of it is run. That
    ||| is only ever a yes: anything else is decided by what the calls run to.
    convNF : (lvl : Int) -> Comparison -> NF vars -> NF vars -> NbE Bool
    convNF lvl ask x0 y0 = do
      x <- forceNone defs defaultOpts ask.scope env x0
      y <- forceNone defs defaultOpts ask.scope env y0
      if !(oneCall x y) then pure True
         else convWHNF lvl ask !(forceWHNF defs ask.scope x) !(forceWHNF defs ask.scope y)
      where
        asWritten : List (Closure vars) -> List (Closure vars) -> NbE Bool
        asWritten = convAll lvl (MkComparison ReturnsReducing Nothing)

        -- Not where the scope is as narrow as `asWritten`'s: what it unfolds
        -- there, a nest of calls would compare again at each.
        oneCall : NF vars -> NF vars -> NbE Bool
        oneCall (VGlue _ h xs _ _) (VGlue _ h' ys _ _) = case (ask.scope, h, h') of
          (ReturnsEvery, UHTopVar n, UHTopVar n') =>
            if n == n' then asWritten (map snd xs) (map snd ys) else pure False
          (ReturnsEvery, UHSolved _ i margs, UHSolved _ i' margs') =>
            if i == i' then asWritten (margs ++ map snd xs) (margs' ++ map snd ys) else pure False
          _ => pure False
        oneCall _ _ = pure False

    -- Two values with no glue at the head.
    convWHNF : (lvl : Int) -> Comparison -> NF vars -> NF vars -> NbE Bool
    convWHNF lvl ask (NErased _ (Dotted t)) u = convNF lvl ask t u
    convWHNF lvl ask t (NErased _ (Dotted u)) = convNF lvl ask t u
    convWHNF _ _ (NErased {}) _ = pure True
    convWHNF _ _ _ (NErased {}) = pure True
    convWHNF lvl ask (NBind fc x b sc) (NBind _ _ b' sc') =
      if !(convBinders lvl ask b b')
         then let var = freshLvlClosure x fc env (MkLvl lvl)
              in convNF (lvl + 1) ask !(applyScopeGlued ask.scope defs sc var)
                                      !(applyScopeGlued ask.scope defs sc' var)
         else pure False
    convWHNF lvl ask (NBind fc x (Lam {}) sc) tmy =
      let var = freshLvlClosure x fc env (MkLvl lvl)
      in convNF (lvl + 1) ask !(applyScopeGlued ask.scope defs sc var)
                              !(applyToStackGlued defs defaultOpts ask.scope env tmy [(fc, var)])
    convWHNF lvl ask tmx (NBind fc y (Lam {}) sc) =
      let var = freshLvlClosure y fc env (MkLvl lvl)
      in convNF (lvl + 1) ask !(applyToStackGlued defs defaultOpts ask.scope env tmx [(fc, var)])
                              !(applyScopeGlued ask.scope defs sc var)
    -- A written goal, where it stands and by its name, is one function: the
    -- variables it was written under are the name's first arguments.
    convWHNF lvl ask (NApp _ (NMeta _ i under) args) (NApp _ (NRef _ n) args') =
      if !(namesGoal defs i n) then convAll lvl ask (under ++ map snd args) (map snd args') else pure False
    convWHNF lvl ask (NApp _ (NRef _ n) args) (NApp _ (NMeta _ i under) args') =
      if !(namesGoal defs i n) then convAll lvl ask (map snd args) (under ++ map snd args') else pure False
    convWHNF lvl ask (NApp _ hd sp) (NApp _ hd' sp') = do
      let (args, args') = (map snd sp, map snd sp')
      same <- convHead lvl ask hd hd'
      case (if same then undecided args args' else Nothing) of
        Just [] => pure True
        pending => do
          Nothing <- chkConvCaseBlock lvl ask hd args hd' args' | Just answer => pure answer
          convPending lvl ask pending
    convWHNF lvl ask (NDCon _ n _ _ args) (NDCon _ n' _ _ args') =
      if n == n' then convSpines lvl ask args args' else pure False
    convWHNF lvl ask (NTCon _ n _ args) (NTCon _ n' _ args') =
      if n == n' then convSpines lvl ask args args' else pure False
    convWHNF lvl ask (NAs _ _ _ tm) (NAs _ _ _ tm') = convNF lvl ask tm tm'
    convWHNF lvl ask (NDelayed _ r arg) (NDelayed _ r' arg') =
      if compatible r r' then convNF lvl ask arg arg' else pure False
    -- Where a delay came from is not part of its value: only the reasons
    -- are compared.
    convWHNF lvl ask (NDelay _ d _ arg) (NDelay _ d' _ arg') =
      if compatible d.reason d'.reason
         then -- if it's codata, don't reduce the argument or we might
              -- go for ever, if it's infinite
              let within = case (d.reason, d'.reason) of
                             (LLazy, LLazy) => ask
                             _ => MkComparison ReturnsReducing Nothing
              in convClosures lvl within arg arg'
         else pure False
    convWHNF lvl ask (NForce _ r arg args) (NForce _ r' arg' args') =
      if compatible r r' && !(convNF lvl ask arg arg') then convSpines lvl ask args args' else pure False
    convWHNF _ _ (NPrimVal _ c) (NPrimVal _ c') = pure (c == c')
    -- Universes are not stratified: every universe converts with every other.
    convWHNF _ _ (NType {}) (NType {}) = pure True
    convWHNF _ _ _ _ = pure False

public export
interface Convert tm where
  convGen : {0 vars : Scope} -> Comparison -> (lvl : Int) -> Defs -> Env Term vars ->
            tm vars -> tm vars -> NbE Bool

export
Convert NF where
  convGen ask lvl defs env = convNF defs env lvl ask

export
Convert Term where
  convGen ask lvl defs env x y =
    if eqTerm x y then pure True
       else convNF defs env lvl ask !(nfGluedWith ask.scope defs env x) !(nfGluedWith ask.scope defs env y)

export
Convert Closure where
  convGen ask lvl defs env = convClosures defs env lvl ask

||| Whether two terms convert whose levels from `lvl` on are free: the binders
||| crossed since `env` were bound to levels below it.
export
convertAt : Convert tm => {0 vars : Scope} -> (lvl : Int) -> Defs -> Env Term vars -> tm vars -> tm vars -> Core Bool
convertAt lvl defs env x y = liftNbE (convGen (MkComparison ReturnsEvery (Just [])) lvl defs env x y)

||| `convertAt`, seeing only `alwaysReduce` definitions, without copying `Defs`/`Context`.
export
convertClearedAt : Convert tm => {0 vars : Scope} -> (lvl : Int) -> Defs -> Env Term vars -> tm vars -> tm vars -> Core Bool
convertClearedAt lvl defs env x y = liftNbE (convGen (MkComparison ReturnsReducing (Just [])) lvl defs env x y)

export
convert : Convert tm => {0 vars : Scope} -> Defs -> Env Term vars -> tm vars -> tm vars -> Core Bool
convert defs env = convertAt (lengthInt env) defs env

export
convertCleared : Convert tm => {0 vars : Scope} -> Defs -> Env Term vars -> tm vars -> tm vars -> Core Bool
convertCleared defs env = convertClearedAt (lengthInt env) defs env
