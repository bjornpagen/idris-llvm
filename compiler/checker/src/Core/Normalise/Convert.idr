-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Normalise.Convert

import public Core.Normalise.Eval
import public Core.Normalise.Quote

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Normalise.Run
import Core.Value

import Data.List

import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap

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
  scope : LookupScope
  within : Maybe (List ((Name, Name), Compared))

public export
interface Convert tm where
  convert : {auto c : Ref Ctxt Defs} ->
            {0 vars : Scope} ->
            Defs -> Env Term vars ->
            tm vars -> tm vars -> Core Bool
  ||| Convert seeing only `alwaysReduce` definitions, without copying `Defs`/`Context`.
  convertCleared : {auto c : Ref Ctxt Defs} ->
                   {0 vars : Scope} ->
                   Defs -> Env Term vars ->
                   tm vars -> tm vars -> Core Bool

  convGen : {auto c : Ref Ctxt Defs} ->
            {0 vars : Scope} ->
            Comparison ->
            Ref QVar Int ->
            Defs -> Env Term vars ->
            tm vars -> tm vars -> Core Bool

  convert defs env tm tm'
      = do q <- newRef QVar 0
           convGen (MkComparison ReturnsEvery (Just [])) q defs env tm tm'

  convertCleared defs env tm tm'
      = do q <- newRef QVar 0
           convGen (MkComparison ReturnsReducing (Just [])) q defs env tm tm'

mutual
  -- The mark of what a closure stands for: a variable stands for what its own
  -- environment holds, and a closure already read for what was applied.
  markOf : Closure free -> Maybe Int
  markOf (MkMarkedClosure mark _) = Just mark
  markOf (MkReadClosure applied _ _ _) = markOf applied
  markOf (MkClosure _ _ locs _ (Local _ _ idx _)) = markIn idx locs
  markOf _ = Nothing

  markIn : Nat -> LocalEnv free vs -> Maybe Int
  markIn _ EmptyL = Nothing
  markIn Z (ConsL x _) = markOf x
  markIn (S idx) (ConsL _ locs) = markIn idx locs

-- A syntactic atom whose WHNF and conversion outcome against another such atom
-- are fixed without running the evaluator: constants, types, nullary data/type
-- constructors, bound names, non-let locals (at their outer index), closed
-- natural counts, and non-dotted erasures.
data ClosedAtom : Type where
  APrim    : Constant -> ClosedAtom
  AType    : ClosedAtom
  ADCon0   : Name -> ClosedAtom
  ATCon0   : Name -> ClosedAtom
  ABound   : Name -> ClosedAtom
  ALocal0  : Nat -> ClosedAtom
  ANat     : Integer -> ClosedAtom
  AErased0 : ClosedAtom

tyConAtom : Nat -> Name -> ClosedAtom
tyConAtom Z n = case knownRoot n of
  Just KType => AType
  _ => case isConstantType n of
         Just c => APrim (PrT c)
         Nothing => ATCon0 n
tyConAtom _ n = ATCon0 n

termAtom : Term vars -> Maybe ClosedAtom
termAtom (PrimVal _ c) = Just (APrim c)
termAtom (TType _ _) = Just AType
termAtom (Erased _ Placeholder) = Just AErased0
termAtom (Erased _ Impossible) = Just AErased0
termAtom (Ref _ (DataCon _ _) n) = Just (ADCon0 n)
termAtom (Ref _ (TyCon a) n) = Just (tyConAtom a n)
termAtom (Ref _ Bound n) = Just (ABound n)
termAtom (Local _ (Just False) idx _) = Just (ALocal0 idx)
termAtom _ = Nothing

nfAtom : NF vars -> Maybe ClosedAtom
nfAtom (NPrimVal _ c) = Just (APrim c)
nfAtom (NType _ _) = Just AType
nfAtom (NErased _ Placeholder) = Just AErased0
nfAtom (NErased _ Impossible) = Just AErased0
nfAtom (NDCon _ n _ _ []) = Just (ADCon0 n)
nfAtom (NTCon _ n _ []) = Just (ATCon0 n)
nfAtom (NApp _ (NRef BoundName n) []) = Just (ABound n)
nfAtom (NApp _ (NLocal (Just False) idx _) []) = Just (ALocal0 idx)
nfAtom _ = Nothing

closureAtom : Closure free -> Maybe ClosedAtom
closureAtom (MkNatClosure _ i) = Just (ANat i)
closureAtom (MkSharedClosure _ val) = closureAtom val
closureAtom (MkMarkedClosure _ val) = closureAtom val
closureAtom (MkClosure o _ locs _ tm) = case tm of
  Local _ (Just False) idx _ => case locs of
    EmptyL => case o of
      Whole => Just (ALocal0 idx)
      Tail shift _ => Just (ALocal0 (size shift + idx))
      Leaf => Nothing
    _ => Nothing
  _ => termAtom tm
closureAtom (MkNFClosure _ _ nf) = nfAtom nf
closureAtom (MkReadClosure _ _ _ nf) = nfAtom nf

compareAtom : ClosedAtom -> ClosedAtom -> Maybe Bool
compareAtom AErased0 _ = Just True
compareAtom _ AErased0 = Just True
compareAtom (APrim c) (APrim c') = Just (c == c')
compareAtom AType AType = Just True
compareAtom (ADCon0 n) (ADCon0 n') = Just (n == n')
compareAtom (ANat a) (ANat b) = Just (a == b)
compareAtom (ADCon0 _) (ANat _) = Nothing
compareAtom (ANat _) (ADCon0 _) = Nothing
compareAtom (ATCon0 n) (ATCon0 n') = Just (n == n')
compareAtom (ALocal0 i) (ALocal0 j) = Just (i == j)
compareAtom (ABound n) (ABound n') = if n == n' then Just True else Nothing
compareAtom _ _ = Just False

fastConvClosures : Closure free -> Closure free -> Maybe Bool
fastConvClosures x y
    = (do compareAtom !(closureAtom x) !(closureAtom y))
      <|> (do guard (!(markOf x) == !(markOf y)); Just True)

sameLength : List a -> List b -> Bool
sameLength [] [] = True
sameLength (_ :: xs) (_ :: ys) = sameLength xs ys
sameLength _ _ = False

||| The pairs of two spines left to compare once those decided without
||| running the evaluator are, or nothing where the spines differ.
checkSpine : (a -> Closure vars) -> List a -> List a -> Maybe (List (Closure vars, Closure vars))
checkSpine f [] [] = Just []
checkSpine f (x :: xs) (y :: ys) = case fastConvClosures (f x) (f y) of
  Just False => Nothing
  Just True => checkSpine f xs ys
  Nothing => ((f x, f y) ::) <$> checkSpine f xs ys
checkSpine _ _ _ = Nothing

mutual
  allConvNF : {auto c : Ref Ctxt Defs} ->
              {0 vars : Scope} ->
              Comparison -> Ref QVar Int -> Defs -> Env Term vars ->
              List (NF vars, NF vars) -> Core Bool
  allConvNF ask q defs env [] = pure True
  allConvNF ask q defs env ((x, y) :: rest)
      = do ok <- allConvNF ask q defs env rest
           if ok then convGen ask q defs env x y
                 else pure False

  -- return False if anything differs at the head, to quickly find
  -- conversion failures without going deeply into all the arguments.
  -- True means they might still match, as two local functions might.
  quickConv : {auto c : Ref Ctxt Defs} ->
              {0 vars : Scope} ->
              Defs -> List (NF vars, NF vars) -> Core Bool
  quickConv defs [] = pure True
  quickConv defs ((x, y) :: rest)
      = if !(quickConvArg x y) then quickConv defs rest else pure False
    where
      quickConvHead : NHead vars -> NHead vars -> Core Bool
      quickConvHead (NLocal _ idx _) (NLocal _ idx' _) = pure $ idx == idx'
      quickConvHead (NRef _ n) (NRef _ n')
          = if n == n' then pure True else isJust <$> bothLocal defs n n'
      quickConvHead (NMeta _ i _) (NMeta _ i' _) = pure $ i == i'
      quickConvHead (NMeta _ i _) (NRef _ n) = pure $ getNameID n defs.gamma == Just i
      quickConvHead (NRef _ n) (NMeta _ i _) = pure $ getNameID n defs.gamma == Just i
      quickConvHead _ _ = pure False

      quickConvArg : NF vars -> NF vars -> Core Bool
      quickConvArg (NBind {}) _ = pure True -- let's not worry about eta here...
      quickConvArg _ (NBind {}) = pure True
      quickConvArg (NApp _ h _) (NApp _ h' _) = quickConvHead h h'
      quickConvArg (NDCon _ n _ _ xs) (NDCon _ n' _ _ ys) = pure $ n == n' && sameLength xs ys
      quickConvArg (NTCon _ n _ xs) (NTCon _ n' _ ys) = pure $ n == n' && sameLength xs ys
      quickConvArg (NAs _ _ _ t) (NAs _ _ _ t') = quickConvArg t t'
      quickConvArg (NDelayed _ r t) (NDelayed _ r' t')
          = if compatible r r' then quickConvArg t t' else pure False
      quickConvArg (NDelay _ d _ _) (NDelay _ d' _ _) = pure $ compatible d.reason d'.reason
      quickConvArg (NForce _ r t xs) (NForce _ r' t' ys)
          = if compatible r r' && sameLength xs ys then quickConvArg t t' else pure False
      quickConvArg (NPrimVal _ c) (NPrimVal _ c') = pure $ c == c'
      quickConvArg (NType {}) (NType {}) = pure True
      quickConvArg (NErased {}) _ = pure True
      quickConvArg _ (NErased {}) = pure True
      quickConvArg _ _ = pure False

  runSpineCheck : {auto c : Ref Ctxt Defs} ->
                  {0 vars : Scope} ->
                  Comparison -> Ref QVar Int -> Defs -> Env Term vars ->
                  Maybe (List (Closure vars, Closure vars)) -> Core Bool
  runSpineCheck _ _ _ _ Nothing = pure False
  runSpineCheck ask q defs env (Just rest)
      = do nfs <- traverse (\(x, y) => (,) <$> evalClosureWith ask.scope defs x <*> evalClosureWith ask.scope defs y) rest
           if !(quickConv defs nfs) then allConvNF ask q defs env nfs else pure False

  allConv : {auto c : Ref Ctxt Defs} ->
            {0 vars : Scope} ->
            Comparison -> Ref QVar Int -> Defs -> Env Term vars ->
            (a -> Closure vars) -> List a -> List a -> Core Bool
  allConv ask q defs env f xs ys = runSpineCheck ask q defs env (checkSpine f xs ys)

  -- The full names of two functions that stand inside definitions: case
  -- blocks, `with` blocks and functions declared locally. One written type
  -- elaborated twice makes two of each, so they are compared by what they hold.
  export
  bothLocal : {auto c : Ref Ctxt Defs} -> Defs -> Name -> Name -> Core (Maybe (Name, Name))
  bothLocal defs n n'
      = do n <- full (gamma defs) n
           n' <- full (gamma defs) n'
           pure ((n, n') <$ guard (local n && local n'))
    where
      local : Name -> Bool
      local (NS _ n) = local n
      local (Nested {}) = True
      local (CaseBlock {}) = True
      local (WithBlock {}) = True
      local _ = False

  -- A name for each of these, that nothing else has
  freshFor : {auto q : Ref QVar Int} -> {0 vars : Scope} ->
             Env Term vars -> List a -> Core (List (Closure vars))
  freshFor env = traverse (\_ => pure (MkClosure Whole defaultOpts LocalEnv.empty env
                                          (Ref EmptyFC Bound !(genName (known Kconv)))))

  -- Whether the trees of two functions compute convertible values, each at its
  -- own call's arguments: they split convertible values alike and end in
  -- convertible leaves, a pattern's variables being the same fresh names in
  -- both. The leaves are asked `inside`. `Just False` where they split values
  -- that differ, `Nothing` where the shape or a leaf does. Two values split
  -- are compared once: each environment then holds its own with one new mark,
  -- which no other closure has, and both end with this walk.
  convTree : {auto c : Ref Ctxt Defs} ->
             {0 held, held' : Scoped} -> {0 args, args', vars : Scope} ->
             Leaves held -> Leaves held' -> (inside : Comparison) ->
             Comparison -> Ref QVar Int -> Defs -> Env Term vars ->
             LocalEnv vars args -> LocalEnv vars args' ->
             CaseTree' held args -> CaseTree' held' args' -> Core (Maybe Bool)
  convTree lv lv' inside ask q defs env loc loc' (Case idx p _ alts) (Case idx' p' _ alts')
      = let x = argumentAt idx p loc
            x' = argumentAt idx' p' loc' in
        case fastConvClosures x x' of
             Just True => convAlts loc loc' alts alts'
             Just False => pure (Just False)
             Nothing =>
               do True <- convGen ask q defs env x x'
                     | False => pure (Just False)
                  mark <- get QVar
                  put QVar (mark + 1)
                  convAlts (withArgument idx p (MkMarkedClosure mark x) loc)
                           (withArgument idx' p' (MkMarkedClosure mark x') loc') alts alts'
    where
      under : LocalEnv vars args -> LocalEnv vars args' -> (xs, xs' : List Name) ->
              CaseTree' held (Scope.addInner args xs) ->
              CaseTree' held' (Scope.addInner args' xs') -> Core (Maybe Bool)
      under loc loc' xs xs' t t'
          = do fresh <- map (map (EmptyFC,)) (freshFor env xs)
               let Just inner = caseBound defaultOpts env fresh xs loc
                   | Nothing => pure Nothing
               let Just inner' = caseBound defaultOpts env fresh xs' loc'
                   | Nothing => pure Nothing
               convTree lv lv' inside ask q defs env inner inner' t t'

      convAlt : LocalEnv vars args -> LocalEnv vars args' ->
                CaseAlt' held args -> CaseAlt' held' args' -> Core (Maybe Bool)
      convAlt loc loc' (ConCase n _ xs t) (ConCase n' _ xs' t')
          = if n == n' then under loc loc' xs xs' t t' else pure Nothing
      convAlt loc loc' (DelayCase ty x t) (DelayCase ty' x' t') = under loc loc' [ty, x] [ty', x'] t t'
      convAlt loc loc' (ConstCase k t) (ConstCase k' t')
          = if k == k' then under loc loc' [] [] t t' else pure Nothing
      convAlt loc loc' (DefaultCase t) (DefaultCase t') = under loc loc' [] [] t t'
      convAlt _ _ _ _ = pure Nothing

      convAlts : LocalEnv vars args -> LocalEnv vars args' ->
                 List (CaseAlt' held args) -> List (CaseAlt' held' args') -> Core (Maybe Bool)
      convAlts loc loc' [] [] = pure (Just True)
      convAlts loc loc' (a :: as) (a' :: as')
          = do Just True <- convAlt loc loc' a a'
                  | answer => pure answer
               convAlts loc loc' as as'
      convAlts _ _ _ _ = pure Nothing
  convTree lv lv' inside ask q defs env loc loc' (STerm _ x) (STerm _ x')
      = do same <- convGen inside q defs env
                           (MkClosure Leaf defaultOpts loc env !(leafTerm lv x))
                           (MkClosure Leaf defaultOpts loc' env !(leafTerm lv' x'))
           pure (True <$ guard same)
  convTree _ _ _ _ _ _ _ _ _ Unmatched Unmatched = pure (Just True)
  convTree _ _ _ _ _ _ _ _ _ Impossible Impossible = pure (Just True)
  convTree _ _ _ _ _ _ _ _ _ _ _ = pure Nothing

  -- Whether two calls of local functions convert. The answer rests on what
  -- the functions hold and on the arguments, never on where they were written.
  -- A pair met again inside its own bodies is compared once more at any
  -- arguments, and from there on by the arguments alone: the pairs are
  -- finitely many, so walks inside walks end. One function called twice is a
  -- pair too: arguments that convert with nothing unfolded give one value, so
  -- its body is not walked; an argument it has no use for is no difference,
  -- unless it holds an unknown that only the arguments can solve. `Nothing`
  -- where the bodies do not tell.
  chkConvCaseBlock : {auto c : Ref Ctxt Defs} ->
                     {0 vars : Scope} ->
                     Comparison -> Ref QVar Int -> Defs -> Env Term vars ->
                     NHead vars -> List (Closure vars) ->
                     NHead vars -> List (Closure vars) -> Core (Maybe Bool)
  chkConvCaseBlock ask q defs env (NRef _ n) nargs (NRef _ n') nargs'
      = do let Just pairs = ask.within
              | Nothing => pure Nothing
           Just pair <- bothLocal defs n n'
              | Nothing => pure Nothing
           let same = fst pair == snd pair
           alike <- if same then allConv (MkComparison ReturnsReducing Nothing) q defs env id nargs nargs' else pure False
           let False = alike
              | True => pure (Just True)
           unknown <- if same then anyM holdsUnknown (nargs ++ nargs') else pure False
           let False = unknown
              | True => pure Nothing
           Just (PMDef _ args body) <- lookupDefExact (fst pair) (gamma defs)
              | _ => pure Nothing
           Just (PMDef _ args' body') <- lookupDefExact (snd pair) (gamma defs)
              | _ => pure Nothing
           let bodies : Compared -> List (Closure vars) -> List (Closure vars) -> Core (Maybe Bool)
               bodies reading xs ys
                   = do let Just (loc, rest) = bound args xs
                            | Nothing => pure Nothing
                        let Just (loc', rest') = bound args' ys
                            | Nothing => pure Nothing
                        let inside = { within := Just ((pair, reading) :: pairs) } ask
                        Just True <- walkTree body (\lv, t => walkTree body' (\lv', t' =>
                                  convTree lv lv' inside ask q defs env loc loc' t t'))
                           | answer => pure answer
                        Just <$> allConv ask q defs env id rest rest'
           case lookup pair pairs of
                Nothing => bodies AtCalls nargs nargs'
                Just AtCalls => do True <- allConv ask q defs env id nargs nargs'
                                      | False => pure (Just False)
                                   let False = same
                                      | True => pure (Just True)
                                   any <- freshFor env args
                                   bodies AtAll any any
                Just AtAll => Just <$> allConv ask q defs env id nargs nargs'
    where
      holdsUnknown : Closure vars -> Core Bool
      holdsUnknown cl = hasUnkClosure IntMap.empty cl
        where
          isUnkMeta : Int -> Core Bool
          isUnkMeta i = maybe True (\case Hole {} => True; Guess {} => True; BySearch {} => True; _ => False)
                              <$> lookupDefExact (Resolved i) (gamma defs)

          mutual
            hasUnkTerm : Term vs -> Core Bool
            hasUnkTerm (Meta _ _ i args) = do
              u <- isUnkMeta i
              if u then pure True else anyM hasUnkTerm args
            hasUnkTerm (Bind _ _ b sc) = do
              u <- anyM hasUnkTerm (toList b)
              if u then pure True else hasUnkTerm sc
            hasUnkTerm (App _ f a) = do
              u <- hasUnkTerm f
              if u then pure True else hasUnkTerm a
            hasUnkTerm (As _ _ a p) = do
              u <- hasUnkTerm a
              if u then pure True else hasUnkTerm p
            hasUnkTerm (TDelayed _ _ t) = hasUnkTerm t
            hasUnkTerm (TDelay _ _ ty a) = do
              u <- hasUnkTerm ty
              if u then pure True else hasUnkTerm a
            hasUnkTerm (TForce _ _ t) = hasUnkTerm t
            hasUnkTerm (Erased _ (Dotted t)) = hasUnkTerm t
            hasUnkTerm _ = pure False

            hasUnkLocs : IntMap () -> LocalEnv free vs -> Core Bool
            hasUnkLocs _ EmptyL = pure False
            hasUnkLocs seen (ConsL c cs) = do
              u <- hasUnkClosure seen c
              if u then pure True else hasUnkLocs seen cs

            hasUnkStack : IntMap () -> List (FC, Closure vs) -> Core Bool
            hasUnkStack seen = anyM (\(_, c) => hasUnkClosure seen c)

            hasUnkScope : IntMap () -> ScopeClosure vs -> Core Bool
            hasUnkScope seen (Evaluating _ _ _ locs sc stk) = do
              u1 <- hasUnkLocs seen locs
              if u1 then pure True else do
                u2 <- hasUnkTerm sc
                if u2 then pure True else hasUnkStack seen stk
            hasUnkScope seen (Applied _ _ sc stk) = do
              u1 <- hasUnkScope seen sc
              if u1 then pure True else hasUnkStack seen stk
            hasUnkScope seen (Sharing val sc) = do
              u1 <- hasUnkClosure seen val
              if u1 then pure True else hasUnkScope seen sc

            hasUnkHead : IntMap () -> NHead vs -> Core Bool
            hasUnkHead seen (NMeta _ i args) = do
              u <- isUnkMeta i
              if u then pure True else anyM (hasUnkClosure seen) args
            hasUnkHead _ _ = pure False

            hasUnkNF : IntMap () -> NF vs -> Core Bool
            hasUnkNF seen (NBind _ _ b sc) = do
              u1 <- anyM (hasUnkClosure seen) (toList b)
              if u1 then pure True else hasUnkScope seen sc
            hasUnkNF seen (NApp _ hd args) = do
              u1 <- hasUnkHead seen hd
              if u1 then pure True else hasUnkStack seen args
            hasUnkNF seen (NDCon _ _ _ _ args) = hasUnkStack seen args
            hasUnkNF seen (NTCon _ _ _ args) = hasUnkStack seen args
            hasUnkNF seen (NAs _ _ a p) = do
              u1 <- hasUnkNF seen a
              if u1 then pure True else hasUnkNF seen p
            hasUnkNF seen (NDelayed _ _ t) = hasUnkNF seen t
            hasUnkNF seen (NDelay _ _ ty a) = do
              u1 <- hasUnkClosure seen ty
              if u1 then pure True else hasUnkClosure seen a
            hasUnkNF seen (NForce _ _ t args) = do
              u1 <- hasUnkNF seen t
              if u1 then pure True else hasUnkStack seen args
            hasUnkNF seen (NErased _ (Dotted t)) = hasUnkNF seen t
            hasUnkNF _ _ = pure False

            hasUnkClosure : IntMap () -> Closure vs -> Core Bool
            hasUnkClosure seen (MkClosure _ _ locs _ tm) = do
              u1 <- hasUnkLocs seen locs
              if u1 then pure True else hasUnkTerm tm
            hasUnkClosure seen (MkNFClosure _ _ nf) = hasUnkNF seen nf
            hasUnkClosure _ (MkNatClosure _ _) = pure False
            hasUnkClosure seen (MkReadClosure applied _ _ nf) = do
              u1 <- hasUnkClosure seen applied
              if u1 then pure True else hasUnkNF seen nf
            hasUnkClosure seen (MkSharedClosure var val) = do
              u1 <- hasUnkClosure seen var
              if u1 then pure True else hasUnkClosure seen val
            hasUnkClosure seen (MkMarkedClosure mark val) =
              if isJust (IntMap.lookup mark seen) then pure False
              else hasUnkClosure (IntMap.insert mark () seen) val

      -- A function's own arguments, and those its value is applied to
      bound : (as : Scope) -> List (Closure vars) ->
              Maybe (LocalEnv vars as, List (Closure vars))
      bound [] xs = Just (EmptyL, xs)
      bound (_ :: as) (x :: xs) = mapFst (ConsL x) <$> bound as xs
      bound (_ :: _) [] = Nothing
  chkConvCaseBlock _ _ _ _ _ _ _ _ = pure Nothing

  chkConvHead : {auto c : Ref Ctxt Defs} ->
                {0 vars : Scope} ->
                Comparison -> Ref QVar Int -> Defs -> Env Term vars ->
                NHead vars -> NHead vars -> Core Bool
  chkConvHead _ _ _ _ (NLocal _ idx _) (NLocal _ idx' _) = pure $ idx == idx'
  chkConvHead _ _ _ _ (NRef _ n) (NRef _ n') = pure $ n == n'
  chkConvHead ask q defs env (NMeta n i args) (NMeta n' i' args')
     = if i == i'
          then allConv ask q defs env id args args'
          else pure False
  chkConvHead _ _ _ _ _ _ = pure False

  convPiInfo : {auto c : Ref Ctxt Defs} ->
               {0 vars : Scope} ->
               Comparison -> Ref QVar Int -> Defs -> Env Term vars ->
               PiInfo (Closure vars) -> PiInfo (Closure vars) -> Core Bool
  convPiInfo _ _ _ _ Implicit Implicit = pure True
  convPiInfo _ _ _ _ Explicit Explicit = pure True
  convPiInfo _ _ _ _ AutoImplicit AutoImplicit = pure True
  convPiInfo ask q defs env (DefImplicit x) (DefImplicit y) = convGen ask q defs env x y
  convPiInfo _ _ _ _ _ _ = pure False

  convBinders : {auto c : Ref Ctxt Defs} ->
                {0 vars : Scope} ->
                Comparison -> Ref QVar Int -> Defs -> Env Term vars ->
                Binder (Closure vars) -> Binder (Closure vars) -> Core Bool
  convBinders ask q defs env bx by
    = if sameBinders bx by && multiplicity bx == multiplicity by
         then do okPi <- convPiInfo ask q defs env (piInfo bx) (piInfo by)
                 if okPi then convGen ask q defs env (binderType bx) (binderType by)
                         else pure False
         else pure False
    where
      sameBinders : Binder (Closure vars) -> Binder (Closure vars) -> Bool
      sameBinders (Pi {}) (Pi {}) = True
      sameBinders (Lam {}) (Lam {}) = True
      sameBinders _ _ = False

  export
  Convert NF where
    convGen ask q defs env (NBind fc x b sc) (NBind _ x' b' sc')
        = do var <- genName (known Kconv)
             let arg = MkClosure Whole defaultOpts LocalEnv.empty env (Ref fc Bound var)
             bok <- convBinders ask q defs env b b'
             if bok
                then do bsc <- applyScopeWith ask.scope defs sc arg
                        bsc' <- applyScopeWith ask.scope defs sc' arg
                        convGen ask q defs env bsc bsc'
                else pure False

    convGen ask q defs env tmx@(NBind fc x b@(Lam {}) _) tmy = convGen ask q defs env tmx (etaExpanded fc x b env tmy)
    convGen ask q defs env tmx tmy@(NBind fc y b@(Lam {}) _) = convGen ask q defs env (etaExpanded fc y b env tmx) tmy

    -- A written goal, where it stands and by its name, is one function: the
    -- variables it was written under are the name's first arguments.
    convGen ask q defs env (NApp _ (NMeta _ i under) args) (NApp _ (NRef _ n) args')
        = if getNameID n defs.gamma == Just i
             then allConv ask q defs env id (under ++ map snd args) (map snd args')
             else pure False
    convGen ask q defs env x@(NApp _ (NRef {}) _) y@(NApp _ (NMeta {}) _) = convGen ask q defs env y x
    convGen ask q defs env (NApp _ val args) (NApp _ val' args')
        = case (if !(chkConvHead ask q defs env val val') then checkSpine snd args args' else Nothing) of
               Just [] => pure True
               spine =>
                 do Nothing <- chkConvCaseBlock ask q defs env val (map snd args) val' (map snd args')
                       | Just answer => pure answer
                    runSpineCheck ask q defs env spine

    convGen ask q defs env (NDCon _ nm _ _ args) (NDCon _ nm' _ _ args')
        = if nm == nm'
             then allConv ask q defs env snd args args'
             else pure False
    convGen ask q defs env (NTCon _ nm _ args) (NTCon _ nm' _ args')
        = if nm == nm'
             then allConv ask q defs env snd args args'
             else pure False
    convGen ask q defs env (NAs _ _ _ tm) (NAs _ _ _ tm')
        = convGen ask q defs env tm tm'

    convGen ask q defs env (NDelayed _ r arg) (NDelayed _ r' arg')
        = if compatible r r'
             then convGen ask q defs env arg arg'
             else pure False
    -- Where a delay came from is not part of its value: only the reasons
    -- are compared.
    convGen ask q defs env (NDelay _ d _ arg) (NDelay _ d' _ arg')
        = if compatible d.reason d'.reason
             then do -- if it's codata, don't reduce the argument or we might
                     -- go for ever, if it's infinite
                     let within = case (d.reason, d'.reason) of
                                       (LLazy, LLazy) => ask
                                       _ => MkComparison ReturnsReducing Nothing
                     convGen within q defs env arg arg'
             else pure False
    convGen ask q defs env (NForce _ r arg args) (NForce _ r' arg' args')
        = if compatible r r'
             then if !(convGen ask q defs env arg arg')
                     then allConv ask q defs env snd args args'
                     else pure False
             else pure False

    convGen _ _ _ _ (NPrimVal _ c) (NPrimVal _ c') = pure (c == c')
    convGen ask q defs env (NErased _ (Dotted t)) u = convGen ask q defs env t u
    convGen ask q defs env t (NErased _ (Dotted u)) = convGen ask q defs env t u
    convGen _ _ _ _ (NErased {}) _ = pure True
    convGen _ _ _ _ _ (NErased {}) = pure True
    convGen _ _ _ _ (NType _ ul) (NType _ ur)
        = -- Universes are not stratified: every universe converts
          -- with every other.
          pure True
    convGen _ _ _ _ _ _ = pure False

  export
  Convert Term where
    convGen ask q defs env x y
        = if eqTerm x y then pure True
          else case (do compareAtom !(termAtom x) !(termAtom y)) of
                    Just res => pure res
                    Nothing => convGen ask q defs env !(nfWith ask.scope defs env x) !(nfWith ask.scope defs env y)

  export
  Convert Closure where
    convGen ask q defs env x y
        = case fastConvClosures x y of
               Just res => pure res
               Nothing => convGen ask q defs env !(evalClosureWith ask.scope defs x) !(evalClosureWith ask.scope defs y)
