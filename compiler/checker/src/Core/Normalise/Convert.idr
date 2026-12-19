-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module Core.Normalise.Convert

import public Core.Normalise.Eval
import public Core.Normalise.Quote

import Core.Case.CaseTree
import Core.Context
import Core.Env
import Core.Value

import Data.List

import Libraries.Data.NatSet
import Libraries.Data.List.SizeOf

%default covering

||| Whether a conversion compares the arguments a definition can infer from
||| the rest, or skips them, the caller having checked the types they are
||| inferred from first.
public export
data Inferrable = ComparesInferrable | SkipsInferrable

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
  convertInf : {auto c : Ref Ctxt Defs} ->
               {0 vars : Scope} ->
               Defs -> Env Term vars ->
               tm vars -> tm vars -> Core Bool

  convGen : {auto c : Ref Ctxt Defs} ->
            {0 vars : Scope} ->
            LookupScope ->
            Ref QVar Int ->
            Inferrable ->
            Defs -> Env Term vars ->
            tm vars -> tm vars -> Core Bool

  convert defs env tm tm'
      = do q <- newRef QVar 0
           convGen ReturnsEvery q ComparesInferrable defs env tm tm'

  convertCleared defs env tm tm'
      = do q <- newRef QVar 0
           convGen ReturnsReducing q ComparesInferrable defs env tm tm'

  convertInf defs env tm tm'
      = do q <- newRef QVar 0
           convGen ReturnsEvery q SkipsInferrable defs env tm tm'

tryUpdate : {0 vars, vars' : Scope} ->
            List (Var vars, Var vars') ->
            Term vars -> Maybe (Term vars')
tryUpdate ms (Local fc l idx p)
    = do MkVar p' <- findIdx ms (MkVar p)
         pure $ Local fc l _ p'
  where
    findIdx : List (Var vars, Var vars') -> Var vars -> Maybe (Var vars')
    findIdx [] _ = Nothing
    findIdx ((old, v) :: ps) n
        = if old == n then Just v else findIdx ps n
tryUpdate ms (Ref fc nt n) = pure $ Ref fc nt n
tryUpdate ms (Meta fc n i args) = pure $ Meta fc n i !(traverse (tryUpdate ms) args)
tryUpdate ms (Bind fc x b sc)
    = do b' <- tryUpdateB b
         pure $ Bind fc x b' !(tryUpdate (map weakenP ms) sc)
  where
    tryUpdatePi : PiInfo (Term vars) -> Maybe (PiInfo (Term vars'))
    tryUpdatePi Explicit = pure Explicit
    tryUpdatePi Implicit = pure Implicit
    tryUpdatePi AutoImplicit = pure AutoImplicit
    tryUpdatePi (DefImplicit t) = pure $ DefImplicit !(tryUpdate ms t)

    tryUpdateB : Binder (Term vars) -> Maybe (Binder (Term vars'))
    tryUpdateB (Lam fc r p t) = pure $ Lam fc r !(tryUpdatePi p) !(tryUpdate ms t)
    tryUpdateB (Let fc r v t) = pure $ Let fc r !(tryUpdate ms v) !(tryUpdate ms t)
    tryUpdateB (Pi fc r p t) = pure $ Pi fc r !(tryUpdatePi p) !(tryUpdate ms t)
    tryUpdateB _ = Nothing

    weakenP : {0 n : Name} -> (Var vars, Var vars') ->
              (Var (n :: vars), Var (n :: vars'))
    weakenP (v, vs) = (weaken v, weaken vs)
tryUpdate ms (App fc f a) = pure $ App fc !(tryUpdate ms f) !(tryUpdate ms a)
tryUpdate ms (As fc s a p) = pure $ As fc s !(tryUpdate ms a) !(tryUpdate ms p)
tryUpdate ms (TDelayed fc r tm) = pure $ TDelayed fc r !(tryUpdate ms tm)
tryUpdate ms (TDelay fc r ty tm) = pure $ TDelay fc r !(tryUpdate ms ty) !(tryUpdate ms tm)
tryUpdate ms (TForce fc r tm) = pure $ TForce fc r !(tryUpdate ms tm)
tryUpdate ms (PrimVal fc c) = pure $ PrimVal fc c
tryUpdate ms (Erased fc a) = Erased fc <$> traverse (tryUpdate ms) a
tryUpdate ms (TType fc u) = pure $ TType fc u

-- A leaf a walk of a case tree reaches, as a term in the leaf's own scope.
leafAt : {0 vs : Scope} -> Leaves held -> held vs -> Core (Term vs)
leafAt leaves x
    = do tm <- leafTerm leaves x
         pure (replace {p = Term} (appendNilRightNeutral vs) tm)

-- A syntactic atom whose WHNF and conversion outcome against another such atom
-- are fixed without running the evaluator: constants, types, nullary data/type
-- constructors, bound names, non-let locals (at their outer index), closed
-- natural counts, and non-dotted erasures.
data ClosedAtom : Type where
  APrim    : Constant -> ClosedAtom
  AType    : ClosedAtom
  ADCon0   : Int -> ClosedAtom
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
termAtom (Ref _ (DataCon t _) _) = Just (ADCon0 t)
termAtom (Ref _ (TyCon a) n) = Just (tyConAtom a n)
termAtom (Ref _ Bound n) = Just (ABound n)
termAtom (Local _ (Just False) idx _) = Just (ALocal0 idx)
termAtom _ = Nothing

nfAtom : NF vars -> Maybe ClosedAtom
nfAtom (NPrimVal _ c) = Just (APrim c)
nfAtom (NType _ _) = Just AType
nfAtom (NErased _ Placeholder) = Just AErased0
nfAtom (NErased _ Impossible) = Just AErased0
nfAtom (NDCon _ _ t _ []) = Just (ADCon0 t)
nfAtom (NTCon _ n _ []) = Just (ATCon0 n)
nfAtom (NApp _ (NRef BoundName n) []) = Just (ABound n)
nfAtom (NApp _ (NLocal (Just False) idx _) []) = Just (ALocal0 idx)
nfAtom _ = Nothing

closureAtom : Closure free -> Maybe ClosedAtom
closureAtom (MkNatClosure _ i) = Just (ANat i)
closureAtom (MkSharedClosure _ val) = closureAtom val
closureAtom (MkClosure o _ locs _ tm) = case tm of
  PrimVal _ c => Just (APrim c)
  TType _ _ => Just AType
  Erased _ Placeholder => Just AErased0
  Erased _ Impossible => Just AErased0
  Ref _ (DataCon t _) _ => Just (ADCon0 t)
  Ref _ (TyCon a) n => Just (tyConAtom a n)
  Ref _ Bound n => Just (ABound n)
  Local _ (Just False) idx _ => case locs of
    EmptyL => case o of
      Whole => Just (ALocal0 idx)
      Tail shift _ => Just (ALocal0 (size shift + idx))
      Leaf => Nothing
    _ => Nothing
  _ => Nothing
closureAtom (MkNFClosure _ _ nf) = nfAtom nf
closureAtom (MkReadClosure _ _ _ nf) = nfAtom nf

compareAtom : ClosedAtom -> ClosedAtom -> Maybe Bool
compareAtom AErased0 _ = Just True
compareAtom _ AErased0 = Just True
compareAtom (APrim c) (APrim c') = Just (identicalConstants c c')
compareAtom AType AType = Just True
compareAtom (ADCon0 t) (ADCon0 t') = Just (t == t')
compareAtom (ANat a) (ANat b) = Just (a == b)
compareAtom (ADCon0 _) (ANat _) = Nothing
compareAtom (ANat _) (ADCon0 _) = Nothing
compareAtom (ATCon0 n) (ATCon0 n') = Just (n == n')
compareAtom (ALocal0 i) (ALocal0 j) = Just (i == j)
compareAtom (ABound n) (ABound n') = if n == n' then Just True else Nothing
compareAtom _ _ = Just False

fastConvClosures : Closure free -> Closure free -> Maybe Bool
fastConvClosures x y = do
  ax <- closureAtom x
  ay <- closureAtom y
  compareAtom ax ay

data SpineCheck : Type -> Type where
  SpineNeq     : SpineCheck a
  SpineEq      : SpineCheck a
  SpineSingle  : a -> a -> SpineCheck a
  SpinePending : List a -> List a -> SpineCheck a

sameLength : List a -> List b -> Bool
sameLength [] [] = True
sameLength (_ :: xs) (_ :: ys) = sameLength xs ys
sameLength _ _ = False

checkSpine : List (Closure vars) -> List (Closure vars) -> SpineCheck (Closure vars)
checkSpine [] [] = SpineEq
checkSpine [x] [y] = case fastConvClosures x y of
  Just True => SpineEq
  Just False => SpineNeq
  Nothing => SpineSingle x y
checkSpine xs ys = go xs ys
  where
    go : List (Closure vars) -> List (Closure vars) -> SpineCheck (Closure vars)
    go [] [] = SpineEq
    go (x :: xs) (y :: ys) = case fastConvClosures x y of
      Just False => SpineNeq
      Just True => go xs ys
      Nothing => case go xs ys of
        SpineNeq => SpineNeq
        SpineEq => SpineSingle x y
        SpineSingle x' y' => SpinePending (x :: [x']) (y :: [y'])
        SpinePending rx ry => SpinePending (x :: rx) (y :: ry)
    go _ _ = SpineNeq

checkSpineFC : List (FC, Closure vars) -> List (FC, Closure vars) -> SpineCheck (Closure vars)
checkSpineFC [] [] = SpineEq
checkSpineFC [(_, x)] [(_, y)] = case fastConvClosures x y of
  Just True => SpineEq
  Just False => SpineNeq
  Nothing => SpineSingle x y
checkSpineFC xs ys = go xs ys
  where
    go : List (FC, Closure vars) -> List (FC, Closure vars) -> SpineCheck (Closure vars)
    go [] [] = SpineEq
    go ((_, x) :: xs) ((_, y) :: ys) = case fastConvClosures x y of
      Just False => SpineNeq
      Just True => go xs ys
      Nothing => case go xs ys of
        SpineNeq => SpineNeq
        SpineEq => SpineSingle x y
        SpineSingle x' y' => SpinePending (x :: [x']) (y :: [y'])
        SpinePending rx ry => SpinePending (x :: rx) (y :: ry)
    go _ _ = SpineNeq

mutual
  allConvNF : {auto c : Ref Ctxt Defs} ->
              {0 vars : Scope} ->
              LookupScope -> Ref QVar Int -> Inferrable -> Defs -> Env Term vars ->
              List (NF vars) -> List (NF vars) -> Core Bool
  allConvNF scope q i defs env [] [] = pure True
  allConvNF scope q i defs env (x :: xs) (y :: ys)
      = do ok <- allConvNF scope q i defs env xs ys
           if ok then convGen scope q i defs env x y
                 else pure False
  allConvNF _ _ _ _ _ _ _ = pure False

  -- return False if anything differs at the head, to quickly find
  -- conversion failures without going deeply into all the arguments.
  -- True means they might still match. Two constants differ at the head
  -- when they are two constants (`identicalConstants`).
  quickConv : List (NF vars) -> List (NF vars) -> Bool
  quickConv [] [] = True
  quickConv (x :: xs) (y :: ys) = quickConvArg x y && quickConv xs ys
    where
      quickConvHead : NHead vars -> NHead vars -> Bool
      quickConvHead (NLocal _ idx _) (NLocal _ idx' _) = idx == idx'
      quickConvHead (NRef _ n) (NRef _ n') = n == n'
      quickConvHead (NMeta _ i _) (NMeta _ i' _) = i == i'
      quickConvHead _ _ = False

      quickConvArg : NF vars -> NF vars -> Bool
      quickConvArg (NBind {}) _ = True -- let's not worry about eta here...
      quickConvArg _ (NBind {}) = True
      quickConvArg (NApp _ h _) (NApp _ h' _) = quickConvHead h h'
      quickConvArg (NDCon _ _ t _ xs) (NDCon _ _ t' _ ys) = t == t' && sameLength xs ys
      quickConvArg (NTCon _ n _ xs) (NTCon _ n' _ ys) = n == n' && sameLength xs ys
      quickConvArg (NAs _ _ _ t) (NAs _ _ _ t') = quickConvArg t t'
      quickConvArg (NDelayed _ r t) (NDelayed _ r' t') = compatible r r' && quickConvArg t t'
      quickConvArg (NDelay _ d _ _) (NDelay _ d' _ _) = compatible d.reason d'.reason
      quickConvArg (NForce _ r t xs) (NForce _ r' t' ys) =
        compatible r r' && sameLength xs ys && quickConvArg t t'
      quickConvArg (NPrimVal _ c) (NPrimVal _ c') = identicalConstants c c'
      quickConvArg (NType {}) (NType {}) = True
      quickConvArg (NErased {}) _ = True
      quickConvArg _ (NErased {}) = True
      quickConvArg _ _ = False
  quickConv _ _ = False

  runSpineCheck : {auto c : Ref Ctxt Defs} ->
                  {0 vars : Scope} ->
                  LookupScope -> Ref QVar Int -> Inferrable -> Defs -> Env Term vars ->
                  SpineCheck (Closure vars) -> Core Bool
  runSpineCheck _ _ _ _ _ SpineNeq = pure False
  runSpineCheck _ _ _ _ _ SpineEq = pure True
  runSpineCheck scope q i defs env (SpineSingle x y) = convGen scope q i defs env x y
  runSpineCheck scope q i defs env (SpinePending xs ys)
      = do xsnf <- traverse (evalClosureWith scope defs) xs
           ysnf <- traverse (evalClosureWith scope defs) ys
           if quickConv xsnf ysnf
              then allConvNF scope q i defs env xsnf ysnf
              else pure False

  allConv : {auto c : Ref Ctxt Defs} ->
            {0 vars : Scope} ->
            LookupScope -> Ref QVar Int -> Inferrable -> Defs -> Env Term vars ->
            List (Closure vars) -> List (Closure vars) -> Core Bool
  allConv scope q i defs env xs ys = runSpineCheck scope q i defs env (checkSpine xs ys)

  allConvFC : {auto c : Ref Ctxt Defs} ->
              {0 vars : Scope} ->
              LookupScope -> Ref QVar Int -> Inferrable -> Defs -> Env Term vars ->
              List (FC, Closure vars) -> List (FC, Closure vars) -> Core Bool
  allConvFC scope q i defs env xs ys = runSpineCheck scope q i defs env (checkSpineFC xs ys)

  -- If the case trees match in structure, get the list of variables which
  -- have to match in the call. The trees are walked as they are held: a
  -- leaf is read only where the walk reaches it, as far as the structures
  -- match.
  getMatchingVarAlt : {auto c : Ref Ctxt Defs} ->
                      {0 held, held' : Scoped} -> {0 args : Scope} -> {args' : Scope} ->
                      Leaves held -> Leaves held' ->
                      Defs ->
                      List (Var args, Var args') ->
                      CaseAlt' held args -> CaseAlt' held' args' ->
                      Core (Maybe (List (Var args, Var args')))
  getMatchingVarAlt lv lv' defs ms (ConCase n tag cargs t) (ConCase n' tag' cargs' t')
      = if n == n'
           then do let Just ms' = extend cargs cargs' ms
                        | Nothing => pure Nothing
                   Just ms <- getMatchingVars lv lv' defs ms' t t'
                        | Nothing => pure Nothing
                   -- drop the prefix from cargs/cargs' since they won't
                   -- be in the caller
                   pure (Just (mapMaybe (dropP (mkSizeOf cargs) (mkSizeOf cargs')) ms))
           else pure Nothing
    where
      weakenP : {0 c, c' : _} -> {0 args, args' : Scope} ->
                (Var args, Var args') ->
                (Var (c :: args), Var (c' :: args'))
      weakenP (v, vs) = (weaken v, weaken vs)

      extend : (cs : List Name) -> (cs' : List Name) ->
               (List (Var args, Var args')) ->
               Maybe (List (Var (cs ++ args), Var (cs' ++ args')))
      extend [] [] ms = pure ms
      extend (c :: cs) (c' :: cs') ms
          = do rest <- extend cs cs' ms
               pure ((first, first) :: map weakenP rest)
      extend _ _ _ = Nothing

      dropP : SizeOf cs -> SizeOf cs' ->
              (Var (cs ++ args), Var (cs' ++ args')) ->
              Maybe (Var args, Var args')
      dropP cs cs' (x, y) = pure (!(strengthenNs cs x), !(strengthenNs cs' y))

  getMatchingVarAlt lv lv' defs ms (ConstCase c t) (ConstCase c' t')
      = if identicalConstants c c'
           then getMatchingVars lv lv' defs ms t t'
           else pure Nothing
  getMatchingVarAlt lv lv' defs ms (DefaultCase t) (DefaultCase t')
      = getMatchingVars lv lv' defs ms t t'
  getMatchingVarAlt _ _ defs _ _ _ = pure Nothing

  getMatchingVarAlts : {auto c : Ref Ctxt Defs} ->
                       {0 held, held' : Scoped} -> {0 args : Scope} -> {args' : Scope} ->
                       Leaves held -> Leaves held' ->
                       Defs ->
                       List (Var args, Var args') ->
                       List (CaseAlt' held args) -> List (CaseAlt' held' args') ->
                       Core (Maybe (List (Var args, Var args')))
  getMatchingVarAlts lv lv' defs ms [] [] = pure (Just ms)
  getMatchingVarAlts lv lv' defs ms (a :: as) (a' :: as')
      = do Just ms <- getMatchingVarAlt lv lv' defs ms a a'
                | Nothing => pure Nothing
           getMatchingVarAlts lv lv' defs ms as as'
  getMatchingVarAlts _ _ defs _ _ _ = pure Nothing

  getMatchingVars : {auto c : Ref Ctxt Defs} ->
                    {0 held, held' : Scoped} -> {0 args : Scope} -> {args' : Scope} ->
                    Leaves held -> Leaves held' ->
                    Defs ->
                    List (Var args, Var args') ->
                    CaseTree' held args -> CaseTree' held' args' ->
                    Core (Maybe (List (Var args, Var args')))
  getMatchingVars lv lv' defs ms (Case _ p _ alts) (Case _ p' _ alts')
      = getMatchingVarAlts lv lv' defs ((MkVar p, MkVar p') :: ms) alts alts'
  getMatchingVars lv lv' defs ms (STerm i x) (STerm i' x')
      = do tm <- leafAt lv x
           let Just tm'' = tryUpdate ms tm
               | Nothing => pure Nothing
           tm' <- leafAt lv' x'
           if !(convert defs (mkEnv (getLoc tm) args') tm'' tm')
              then pure (Just ms)
              else pure Nothing
  getMatchingVars _ _ defs ms Unmatched Unmatched = pure (Just ms)
  getMatchingVars _ _ defs ms Impossible Impossible = pure (Just ms)
  getMatchingVars _ _ _ _ _ _ = pure Nothing

  chkSameDefs : {auto c : Ref Ctxt Defs} ->
                {0 vars : Scope} ->
                LookupScope -> Ref QVar Int -> Inferrable -> Defs -> Env Term vars ->
                Name -> Name ->
                List (Closure vars) -> List (Closure vars) -> Core Bool
  chkSameDefs scope q i defs env n n' nargs nargs'
     = do Just (PMDef _ args body) <- lookupDefExactWith effective n (gamma defs)
               | _ => pure False
          Just (PMDef _ args' body') <- lookupDefExactWith effective n' (gamma defs)
               | _ => pure False

          -- If the two case blocks match in structure, get which variables
          -- correspond. If corresponding variables convert, the two case
          -- blocks convert.
          Just ms <- walkTree body (\lv, ct =>
                       walkTree body' (\lv', ct' => getMatchingVars lv lv' defs [] ct ct'))
               | Nothing => pure False
          convertMatches ms
     where
       effective : LookupScope
       effective = case scope of
         ReturnsReducing => ReturnsReducing
         ReturnsEvery => lookupReturns (gamma defs)

       -- We've only got the index into the argument list, and the indices
       -- don't match up, which is annoying. But it'll always be there!
       getArgPos : Nat -> List (Closure vars) -> Maybe (Closure vars)
       getArgPos _ [] = Nothing
       getArgPos Z (c :: cs) = pure c
       getArgPos (S k) (c :: cs) = getArgPos k cs

       convertMatches : {0 vs, vs' : Scope} ->
                        List (Var vs, Var vs') ->
                        Core Bool
       convertMatches [] = pure True
       convertMatches ((MkVar {varIdx = ix} p, MkVar {varIdx = iy} p') :: vs)
          = do let Just varg = getArgPos ix nargs
                   | Nothing => pure False
               let Just varg' = getArgPos iy nargs'
                   | Nothing => pure False
               pure $ !(convGen scope q i defs env varg varg') &&
                      !(convertMatches vs)

  -- If two names are standing for case blocks, check the blocks originate
  -- from the same place, and have the same scrutinee
  chkConvCaseBlock : {auto c : Ref Ctxt Defs} ->
                     {0 vars : Scope} ->
                     LookupScope -> FC -> Ref QVar Int -> Inferrable -> Defs -> Env Term vars ->
                     NHead vars -> List (Closure vars) ->
                     NHead vars -> List (Closure vars) -> Core Bool
  chkConvCaseBlock ReturnsReducing _ _ _ _ _ _ _ _ _ = pure False
  chkConvCaseBlock ReturnsEvery fc q i defs env (NRef _ n) nargs (NRef _ n') nargs'
      = do NS _ (CaseBlock {}) <- full (gamma defs) n
              | _ => pure False
           NS _ (CaseBlock {}) <- full (gamma defs) n'
              | _ => pure False
           False <- chkSameDefs ReturnsEvery q i defs env n n' nargs nargs'
              | True => pure True
           -- both case operators. Due to the way they're elaborated, two
           -- blocks might arise from the same source but have different
           -- names. So we consider them the same if the scrutinees convert,
           -- and the functions are defined at the same location. This is a
           -- bit of a hack - and relies on the location being stored in the
           -- term accurately - but otherwise it's a quick way to find out!
           Just def <- lookupCtxtExact n (gamma defs)
                | _ => pure False
           Just def' <- lookupCtxtExact n' (gamma defs)
                | _ => pure False
           let PMDef _ _ body = definition def
                | _ => pure False
           let PMDef _ _ body' = definition def'
                | _ => pure False
           Just scpos <- walkTree body (\_, tree => pure (findArgPos tree))
                | Nothing => pure False
           Just scpos' <- walkTree body' (\_, tree => pure (findArgPos tree))
                | Nothing => pure False
           let Just sc = getScrutinee scpos nargs
                | Nothing => pure False
           let Just sc' = getScrutinee scpos' nargs'
                | Nothing => pure False
           ignore $ convGen ReturnsEvery q i defs env sc sc'
           pure (location def == location def')
    where
      -- Need to find the position of the scrutinee to see if they are the
      -- same
      findArgPos : CaseTree' held as -> Maybe Nat
      findArgPos (Case idx p _ _) = Just idx
      findArgPos _ = Nothing

      getScrutinee : Nat -> List (Closure vs) -> Maybe (Closure vs)
      getScrutinee Z (x :: xs) = Just x
      getScrutinee (S k) (x :: xs) = getScrutinee k xs
      getScrutinee _ _ = Nothing
  chkConvCaseBlock _ _ _ _ _ _ _ _ _ _ = pure False

  chkConvHead : {auto c : Ref Ctxt Defs} ->
                {0 vars : Scope} ->
                LookupScope -> Ref QVar Int -> Inferrable -> Defs -> Env Term vars ->
                NHead vars -> NHead vars -> Core Bool
  chkConvHead _ _ _ _ _ (NLocal _ idx _) (NLocal _ idx' _) = pure $ idx == idx'
  chkConvHead _ _ _ _ _ (NRef _ n) (NRef _ n') = pure $ n == n'
  chkConvHead scope q inf defs env (NMeta n i args) (NMeta n' i' args')
     = if i == i'
          then allConv scope q inf defs env args args'
          else pure False
  chkConvHead _ _ _ _ _ _ _ = pure False

  convPiInfo : {auto c : Ref Ctxt Defs} ->
               {0 vars : Scope} ->
               LookupScope -> Ref QVar Int -> Inferrable -> Defs -> Env Term vars ->
               PiInfo (Closure vars) -> PiInfo (Closure vars) -> Core Bool
  convPiInfo _ _ _ _ _ Implicit Implicit = pure True
  convPiInfo _ _ _ _ _ Explicit Explicit = pure True
  convPiInfo _ _ _ _ _ AutoImplicit AutoImplicit = pure True
  convPiInfo scope q i defs env (DefImplicit x) (DefImplicit y) = convGen scope q i defs env x y
  convPiInfo _ _ _ _ _ _ _ = pure False

  convBinders : {auto c : Ref Ctxt Defs} ->
                {0 vars : Scope} ->
                LookupScope -> Ref QVar Int -> Inferrable -> Defs -> Env Term vars ->
                Binder (Closure vars) -> Binder (Closure vars) -> Core Bool
  convBinders scope q i defs env bx by
    = if sameBinders bx by && multiplicity bx == multiplicity by
         then do okPi <- convPiInfo scope q i defs env (piInfo bx) (piInfo by)
                 if okPi then convGen scope q i defs env (binderType bx) (binderType by)
                         else pure False
         else pure False
    where
      sameBinders : Binder (Closure vars) -> Binder (Closure vars) -> Bool
      sameBinders (Pi {}) (Pi {}) = True
      sameBinders (Lam {}) (Lam {}) = True
      sameBinders _ _ = False

  export
  Convert NF where
    convGen scope q i defs env (NBind fc x b sc) (NBind _ x' b' sc')
        = do var <- genName (known Kconv)
             let arg = MkClosure Whole defaultOpts LocalEnv.empty env (Ref fc Bound var)
             bok <- convBinders scope q i defs env b b'
             if bok
                then do bsc <- applyScopeWith scope defs sc arg
                        bsc' <- applyScopeWith scope defs sc' arg
                        convGen scope q i defs env bsc bsc'
                else pure False

    convGen scope q i defs env tmx@(NBind fc x (Lam fc' c ix tx) scx) tmy
        = do etay <- nfWith scope defs env
                       (Bind fc x (Lam fc' c !(traverse (quoteCleared defs env) ix) !(quoteCleared defs env tx))
                          (App fc (weaken !(quoteCleared defs env tmy))
                               (Local fc Nothing _ First)))
             convGen scope q i defs env tmx etay
    convGen scope q i defs env tmx tmy@(NBind fc y (Lam fc' c iy ty) scy)
        = do etax <- nfWith scope defs env
                       (Bind fc y (Lam fc' c !(traverse (quoteCleared defs env) iy) !(quoteCleared defs env ty))
                          (App fc (weaken !(quoteCleared defs env tmx))
                               (Local fc Nothing _ First)))
             convGen scope q i defs env etax tmy

    convGen scope q inf defs env (NApp fc val []) (NApp _ val' [])
        = if !(chkConvHead scope q inf defs env val val')
             then pure True
             else chkConvCaseBlock scope fc q inf defs env val [] val' []
    convGen scope q inf defs env (NApp fc val args) (NApp _ val' args')
        = if !(chkConvHead scope q inf defs env val val')
             then case inf of
                       ComparesInferrable => allConvFC scope q inf defs env args args'
                       SkipsInferrable =>
                         do i <- getInfPos val
                            if NatSet.isEmpty i
                               then allConvFC scope q inf defs env args args'
                               else allConvFC scope q inf defs env (drop i args) (drop i args')
             else chkConvCaseBlock scope fc q inf defs env val (map snd args) val' (map snd args')
        where
          getInfPos : NHead vars -> Core NatSet
          getInfPos (NRef _ n)
              = do let eff = case scope of
                               ReturnsReducing => ReturnsReducing
                               ReturnsEvery => lookupReturns (gamma defs)
                   Just gdef <- lookupCtxtExactWith eff n (gamma defs)
                        | _ => pure NatSet.empty
                   pure (inferrable gdef)
          getInfPos _ = pure NatSet.empty

    convGen _ _ _ _ _ (NDCon _ nm tag _ []) (NDCon _ nm' tag' _ [])
        = pure (tag == tag')
    convGen scope q i defs env (NDCon _ nm tag _ args) (NDCon _ nm' tag' _ args')
        = if tag == tag'
             then allConvFC scope q i defs env args args'
             else pure False
    convGen _ _ _ _ _ (NTCon _ nm _ []) (NTCon _ nm' _ [])
        = pure (nm == nm')
    convGen scope q i defs env (NTCon _ nm _ args) (NTCon _ nm' _ args')
        = if nm == nm'
             then allConvFC scope q i defs env args args'
             else pure False
    convGen scope q i defs env (NAs _ _ _ tm) (NAs _ _ _ tm')
        = convGen scope q i defs env tm tm'

    convGen scope q i defs env (NDelayed _ r arg) (NDelayed _ r' arg')
        = if compatible r r'
             then convGen scope q i defs env arg arg'
             else pure False
    -- Where a delay came from is not part of its value: only the reasons
    -- are compared.
    convGen scope q i defs env (NDelay _ d _ arg) (NDelay _ d' _ arg')
        = if compatible d.reason d'.reason
             then do -- if it's codata, don't reduce the argument or we might
                     -- go for ever, if it's infinite
                     let ascope = case d.reason of
                                       LLazy => scope
                                       _ => ReturnsReducing
                     convGen ascope q i defs env arg arg'
             else pure False
    convGen scope q i defs env (NForce _ r arg args) (NForce _ r' arg' args')
        = if compatible r r'
             then if !(convGen scope q i defs env arg arg')
                     then allConvFC scope q i defs env args args'
                     else pure False
             else pure False

    convGen _ _ _ _ _ (NPrimVal _ c) (NPrimVal _ c') = pure (identicalConstants c c')
    convGen scope q i defs env (NErased _ (Dotted t)) u = convGen scope q i defs env t u
    convGen scope q i defs env t (NErased _ (Dotted u)) = convGen scope q i defs env t u
    convGen _ _ _ _ _ (NErased {}) _ = pure True
    convGen _ _ _ _ _ _ (NErased {}) = pure True
    convGen _ _ _ _ _ (NType _ ul) (NType _ ur)
        = -- Universes are not stratified: every universe converts
          -- with every other.
          pure True
    convGen _ _ _ _ _ _ _ = pure False

  export
  Convert Term where
    convGen scope q i defs env x y
        = case (termAtom x, termAtom y) of
               (Just ax, Just ay) =>
                 case compareAtom ax ay of
                      Just res => pure res
                      Nothing => convGen scope q i defs env !(nfWith scope defs env x) !(nfWith scope defs env y)
               _ => convGen scope q i defs env !(nfWith scope defs env x) !(nfWith scope defs env y)

  export
  Convert Closure where
    convGen scope q i defs env x y
        = case fastConvClosures x y of
               Just res => pure res
               Nothing => convGen scope q i defs env !(evalClosureWith scope defs x) !(evalClosureWith scope defs y)
