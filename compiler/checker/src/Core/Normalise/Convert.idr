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

data Compared = AtCalls | AtAll

export
record Comparison where
  constructor MkComparison
  scope  : LookupScope
  within : Maybe (List ((Name, Name), Compared))

public export
data ConvMode = ConvApprox | ConvFull

anyNbE : (a -> NbE Bool) -> List a -> NbE Bool
anyNbE _ [] = pure False
anyNbE f (x :: xs) = if !(f x) then pure True else anyNbE f xs

mutual
  markOf : Closure free -> Maybe Int
  markOf (MkMarkedClosure mark _) = Just mark
  markOf (MkReadClosure applied _ _ _) = markOf applied
  markOf (MkClosure _ _ locs _ (Local _ _ ix)) = markIn ix.unIx locs
  markOf _ = Nothing

  markIn : Int -> LocalEnv free vs -> Maybe Int
  markIn _ EmptyL = Nothing
  markIn i (ConsL x locs) = if i <= 0 then markOf x else markIn (i - 1) locs

eqUnfoldHeadAtom : UnfoldHead vars -> UnfoldHead vars -> Bool
eqUnfoldHeadAtom (UHTopVar n) (UHTopVar n') = n == n'
eqUnfoldHeadAtom (UHSolved _ i []) (UHSolved _ i' []) = i == i'
eqUnfoldHeadAtom _ _ = False

canEtaOrUnfold : NF vars -> Bool
canEtaOrUnfold (VGlue {}) = True
canEtaOrUnfold (NBind _ _ (Lam {}) _) = True
canEtaOrUnfold (NApp _ (NRef (StuckOn _) _) _) = True
canEtaOrUnfold (NApp _ (NMeta {}) _) = True
canEtaOrUnfold (NForce {}) = True
canEtaOrUnfold (NErased {}) = True
canEtaOrUnfold (NAs {}) = True
canEtaOrUnfold _ = False

||| Pure, infallible structural fast path (`0` `NbE`, `0` `IORef` reads/writes,
||| `0` unfolding; directly callable from `AutoSearch`, `CaseBuilder.saysBeyond`,
||| `Unify.fastConvert`, and inner `convNF`):
||| - `Just True`: identical without unfolding.
||| - `Just False`: rigid head mismatch (never returned on `VGlue`, `NMeta`,
|||   stuck `NRef`, `NBind` `Lam`, `NForce`, or `NErased`).
||| - `Nothing`: requires `convNF` unfolding / binder stepping.
export
approxConv : (lvl : Int) -> NF vars -> NF vars -> Maybe Bool
approxConv lvl (NErased _ (Dotted t)) u = approxConv lvl t u
approxConv lvl t (NErased _ (Dotted u)) = approxConv lvl t u
approxConv _ (NErased {}) _ = Just True
approxConv _ _ (NErased {}) = Just True
approxConv lvl (NAs _ _ _ t) u = approxConv lvl t u
approxConv lvl t (NAs _ _ _ u) = approxConv lvl t u
approxConv _ (NPrimVal _ c) (NPrimVal _ c') = Just (c == c')
approxConv _ (NType _ _) (NType _ _) = Just True
approxConv _ (NApp _ (NLocal _ l _) []) (NApp _ (NLocal _ l' _) []) = Just (l == l')
approxConv _ (NApp _ (NRef BoundName n) []) (NApp _ (NRef BoundName n') []) =
  if n == n' then Just True else Nothing
approxConv _ (VGlue _ h [] _) (VGlue _ h' [] _) =
  if eqUnfoldHeadAtom h h' then Just True else Nothing
approxConv _ (NDCon _ n tag _ []) (NDCon _ n' tag' _ []) = Just (tag == tag' && n == n')
approxConv _ (NTCon _ n _ []) (NTCon _ n' _ []) = Just (n == n')
approxConv _ (NDCon _ n tag _ xs) (NDCon _ n' tag' _ ys) =
  if tag /= tag' || n /= n' || length xs /= length ys then Just False else Nothing
approxConv _ (NTCon _ n _ xs) (NTCon _ n' _ ys) =
  if n /= n' || length xs /= length ys then Just False else Nothing
approxConv lvl (NDelayed _ r a) (NDelayed _ r' b) =
  if not (compatible r r') then Just False else approxConv lvl a b
approxConv _ x y =
  if canEtaOrUnfold x || canEtaOrUnfold y then Nothing else Just False

approxClosure : Closure vars -> Closure vars -> Maybe Bool
approxClosure (MkNatClosure _ a) (MkNatClosure _ b) = Just (a == b)
approxClosure (MkSharedClosure _ a) b = approxClosure a b
approxClosure a (MkSharedClosure _ b) = approxClosure a b
approxClosure x y = case (markOf x, markOf y) of
  (Just mx, Just my) => if mx == my then Just True else approxNF x y
  _ => approxNF x y
  where
    outerLocalIx : Outer vars ext -> Int -> Maybe Int
    outerLocalIx Whole ix = Just ix
    outerLocalIx (Tail shift _) ix = Just (shift.sizeInt + ix)
    outerLocalIx Leaf _ = Nothing

    approxNF : Closure vars -> Closure vars -> Maybe Bool
    approxNF (MkClosure ox _ EmptyL _ (Local _ (Just False) ix))
             (MkClosure oy _ EmptyL _ (Local _ (Just False) iy)) =
      (==) <$> outerLocalIx ox ix.unIx <*> outerLocalIx oy iy.unIx
    approxNF (MkNFClosure _ _ vx) (MkNFClosure _ _ vy) = approxConv 0 vx vy
    approxNF (MkReadClosure _ _ _ vx) (MkReadClosure _ _ _ vy) = approxConv 0 vx vy
    approxNF _ _ = Nothing

rezipEvaluated : Stack vars -> List (NF vars) -> Env Term vars -> Stack vars
rezipEvaluated [] _ _ = []
rezipEvaluated stk [] _ = stk
rezipEvaluated ((fc, cl) :: cls) (v :: vs) env =
  (fc, readClosure defaultOpts env cl v) :: rezipEvaluated cls vs env

export
bothLocalNbE : Defs -> Name -> Name -> NbE (Maybe (Name, Name))
bothLocalNbE defs n n' = do
  fn  <- fullNameNbE defs.gamma n
  fn' <- fullNameNbE defs.gamma n'
  pure ((fn, fn') <$ guard (isLocal fn && isLocal fn'))
  where
    isLocal : Name -> Bool
    isLocal (NS _ nm) = isLocal nm
    isLocal (Nested {}) = True
    isLocal (CaseBlock {}) = True
    isLocal (WithBlock {}) = True
    isLocal _ = False

export
bothLocal : {auto c : Ref Ctxt Defs} -> Defs -> Name -> Name -> Core (Maybe (Name, Name))
bothLocal defs n n' = liftNbE (bothLocalNbE defs n n')

freshLevels : (lvl : Int) -> Env Term vars -> List Name -> (Int, List (Closure vars))
freshLevels lvl _ [] = (lvl, [])
freshLevels lvl env (nm :: xs) =
  let (lvl', rest) = freshLevels (lvl + 1) env xs
  in (lvl', freshLvlClosure nm EmptyFC env (MkLvl lvl) :: rest)

goalMatchesRef : Defs -> Int -> Name -> NbE Bool
goalMatchesRef defs mid n = do
  fn <- fullNameNbE defs.gamma n
  mg <- liftIO (lookupGoal defs.metas fn)
  pure (mg == Just mid)

sameGlueHead : Defs -> UnfoldHead vars -> Stack vars ->
               UnfoldHead vars -> Stack vars ->
               NbE (Maybe (List (Closure vars), List (Closure vars)))
sameGlueHead _ (UHTopVar n) sp (UHTopVar n') sp' =
  pure (if n == n' then Just (map snd sp, map snd sp') else Nothing)
sameGlueHead _ (UHSolved _ i ma) sp (UHSolved _ i' ma') sp' =
  pure (if i == i' then Just (ma ++ map snd sp, ma' ++ map snd sp') else Nothing)
sameGlueHead defs (UHSolved _ i ma) sp (UHTopVar n') sp' =
  (\ok => if ok then Just (ma ++ map snd sp, map snd sp') else Nothing) <$> goalMatchesRef defs i n'
sameGlueHead defs (UHTopVar n) sp (UHSolved _ i' ma') sp' =
  (\ok => if ok then Just (map snd sp, ma' ++ map snd sp') else Nothing) <$> goalMatchesRef defs i' n

mutual
  convClosures : {0 vars : Scope} ->
                 ConvMode -> (lvl : Int) -> Comparison -> Defs -> Env Term vars ->
                 Closure vars -> Closure vars -> NbE Bool
  convClosures mode lvl ask defs env x y = case approxClosure x y of
    Just res => pure res
    Nothing => convNF mode lvl ask defs env !(evalClosureGlued ask.scope defs x)
                                            !(evalClosureGlued ask.scope defs y)

  convClosureList : {0 vars : Scope} ->
                    ConvMode -> (lvl : Int) -> Comparison -> Defs -> Env Term vars ->
                    List (Closure vars) -> List (Closure vars) -> NbE Bool
  convClosureList _ _ _ _ _ [] [] = pure True
  convClosureList mode lvl ask defs env (x :: xs) (y :: ys) =
    if !(convClosures mode lvl ask defs env x y)
       then convClosureList mode lvl ask defs env xs ys
       else pure False
  convClosureList _ _ _ _ _ _ _ = pure False

  approxSpineEval : {0 vars : Scope} ->
                    (lvl : Int) -> Comparison -> Defs -> Env Term vars ->
                    List (Closure vars) -> List (Closure vars) ->
                    NbE (Bool, List (NF vars), List (NF vars))
  approxSpineEval _ _ _ _ [] [] = pure (True, [], [])
  approxSpineEval _ _ _ _ [] (_ :: _) = pure (False, [], [])
  approxSpineEval _ _ _ _ (_ :: _) [] = pure (False, [], [])
  approxSpineEval lvl ask defs env (a :: as) (b :: bs) = case approxClosure a b of
    Just True => do
      (ok, vas, vbs) <- approxSpineEval lvl ask defs env as bs
      if ok then pure (True, [], [])
         else (\va, vb => (False, va :: vas, vb :: vbs))
                <$> evalClosureGlued ask.scope defs a <*> evalClosureGlued ask.scope defs b
    Just False =>
      (\va, vb => (False, [va], [vb]))
        <$> evalClosureGlued ask.scope defs a <*> evalClosureGlued ask.scope defs b
    Nothing => do
      va <- evalClosureGlued ask.scope defs a
      vb <- evalClosureGlued ask.scope defs b
      if !(convNF ConvApprox lvl ask defs env va vb)
         then do
           (ok, vas, vbs) <- approxSpineEval lvl ask defs env as bs
           pure (ok, if ok then [] else va :: vas, if ok then [] else vb :: vbs)
         else pure (False, [va], [vb])

  convEvaluatedPrefix : {0 vars : Scope} ->
                        (lvl : Int) -> Comparison -> Defs -> Env Term vars ->
                        List (NF vars) -> List (NF vars) ->
                        List (Closure vars) -> List (Closure vars) -> NbE Bool
  convEvaluatedPrefix lvl ask defs env (vx :: vxs) (vy :: vys) (_ :: xs) (_ :: ys) =
    if !(convNF ConvFull lvl ask defs env vx vy)
       then convEvaluatedPrefix lvl ask defs env vxs vys xs ys
       else pure False
  convEvaluatedPrefix lvl ask defs env _ _ xs ys =
    convClosureList ConvFull lvl ask defs env xs ys

  convTree : {0 held, held' : Scoped} -> {0 args, args', vars : Scope} ->
             Leaves held -> Leaves held' -> (inside : Comparison) ->
             Comparison -> (lvl : Int) -> Defs -> Env Term vars ->
             LocalEnv vars args -> LocalEnv vars args' ->
             CaseTree' held args -> CaseTree' held' args' -> NbE (Maybe Bool)
  convTree lv lv' inside ask lvl defs env loc loc' (Case idx p _ alts) (Case idx' p' _ alts') =
    let x  = argumentAt idx p loc
        x' = argumentAt idx' p' loc'
    in case approxClosure x x' of
         Just True => convAlts lvl loc loc' alts alts'
         Just False => pure (Just False)
         Nothing =>
           if !(convClosures ConvFull lvl ask defs env x x')
              then convAlts (lvl + 1)
                            (withArgument idx p (MkMarkedClosure lvl x) loc)
                            (withArgument idx' p' (MkMarkedClosure lvl x') loc')
                            alts alts'
              else pure (Just False)
    where
      under : Int -> LocalEnv vars args -> LocalEnv vars args' -> (xs, xs' : List Name) ->
              CaseTree' held (Scope.addInner args xs) ->
              CaseTree' held' (Scope.addInner args' xs') -> NbE (Maybe Bool)
      under curLvl l l' xs xs' t t' =
        let (nextLvl, fresh) = freshLevels curLvl env xs
            stk = map (EmptyFC,) fresh
        in case (caseBound defaultOpts env stk xs l, caseBound defaultOpts env stk xs' l') of
             (Just inner, Just inner') => convTree lv lv' inside ask nextLvl defs env inner inner' t t'
             _ => pure Nothing

      convAlt : Int -> LocalEnv vars args -> LocalEnv vars args' ->
                CaseAlt' held args -> CaseAlt' held' args' -> NbE (Maybe Bool)
      convAlt curLvl l l' (ConCase n _ xs t) (ConCase n' _ xs' t') =
        if n == n' then under curLvl l l' xs xs' t t' else pure Nothing
      convAlt curLvl l l' (DelayCase ty x t) (DelayCase ty' x' t') =
        under curLvl l l' [ty, x] [ty', x'] t t'
      convAlt curLvl l l' (ConstCase k t) (ConstCase k' t') =
        if k == k' then under curLvl l l' [] [] t t' else pure Nothing
      convAlt curLvl l l' (DefaultCase t) (DefaultCase t') =
        under curLvl l l' [] [] t t'
      convAlt _ _ _ _ _ = pure Nothing

      convAlts : Int -> LocalEnv vars args -> LocalEnv vars args' ->
                 List (CaseAlt' held args) -> List (CaseAlt' held' args') -> NbE (Maybe Bool)
      convAlts _ _ _ [] [] = pure (Just True)
      convAlts curLvl l l' (a :: as) (a' :: as') = do
        Just True <- convAlt curLvl l l' a a' | answer => pure answer
        convAlts curLvl l l' as as'
      convAlts _ _ _ _ _ = pure Nothing
  convTree lv lv' inside _ lvl defs env loc loc' (STerm _ x) (STerm _ x') = do
    same <- convClosures ConvFull lvl inside defs env
                         (MkClosure Leaf defaultOpts loc env !(lv.leafTermNbE x))
                         (MkClosure Leaf defaultOpts loc' env !(lv'.leafTermNbE x'))
    pure (True <$ guard same)
  convTree _ _ _ _ _ _ _ _ _ Unmatched Unmatched = pure (Just True)
  convTree _ _ _ _ _ _ _ _ _ Impossible Impossible = pure (Just True)
  convTree _ _ _ _ _ _ _ _ _ _ _ = pure Nothing

  chkConvCaseBlock : {0 vars : Scope} ->
                     (lvl : Int) -> Comparison -> Defs -> Env Term vars ->
                     Name -> List (Closure vars) ->
                     Name -> List (Closure vars) -> NbE (Maybe Bool)
  chkConvCaseBlock lvl ask defs env n nargs n' nargs' = do
    let Just pairs = ask.within | Nothing => pure Nothing
    Just pair <- bothLocalNbE defs n n' | Nothing => pure Nothing
    let same = fst pair == snd pair
    True <- pure (not !(if same
                           then convClosureList ConvApprox lvl (MkComparison ReturnsReducing Nothing) defs env nargs nargs'
                           else pure False))
      | False => pure (Just True)
    False <- if same then anyNbE holdsUnknown (nargs ++ nargs') else pure False
      | True => pure Nothing
    Just (PMDef _ args body) <- lookupDefNbE (fst pair) defs.gamma | _ => pure Nothing
    Just (PMDef _ args' body') <- lookupDefNbE (snd pair) defs.gamma | _ => pure Nothing
    let bodies : Int -> Compared -> List (Closure vars) -> List (Closure vars) -> NbE (Maybe Bool)
        bodies curLvl reading xs ys = do
          let Just (loc, rest) = bound args xs | Nothing => pure Nothing
          let Just (loc', rest') = bound args' ys | Nothing => pure Nothing
          let inside = { within := Just ((pair, reading) :: pairs) } ask
          Just True <- walkTreeNbE body (\lv, t => walkTreeNbE body' (\lv', t' =>
                         convTree lv lv' inside ask curLvl defs env loc loc' t t'))
            | answer => pure answer
          Just <$> convClosureList ConvFull curLvl ask defs env rest rest'
    case lookup pair pairs of
      Nothing => bodies lvl AtCalls nargs nargs'
      Just AtCalls => do
        True <- convClosureList ConvFull lvl ask defs env nargs nargs' | False => pure (Just False)
        if same then pure (Just True)
           else let (nextLvl, anyArgs) = freshLevels lvl env args
                in bodies nextLvl AtAll anyArgs anyArgs
      Just AtAll => Just <$> convClosureList ConvFull lvl ask defs env nargs nargs'
    where
      holdsUnknown : Closure vars -> NbE Bool
      holdsUnknown cl =
        anyNbE (\mid => maybe False isUnsolvedMeta <$> readMetaNbE defs.metas mid)
               (IntMap.keys (closureMetas IntMap.empty cl))

      bound : (as : Scope) -> List (Closure vars) -> Maybe (LocalEnv vars as, List (Closure vars))
      bound [] xs = Just (EmptyL, xs)
      bound (_ :: as) (x :: xs) = mapFst (ConsL x) <$> bound as xs
      bound (_ :: _) [] = Nothing

  convHead : {0 vars : Scope} ->
             ConvMode -> (lvl : Int) -> Comparison -> Defs -> Env Term vars ->
             NHead vars -> List (FC, Closure vars) ->
             NHead vars -> List (FC, Closure vars) -> NbE Bool
  convHead mode lvl ask defs env (NLocal _ l _) sp (NLocal _ l' _) sp' =
    if l == l' then convClosureList mode lvl ask defs env (map snd sp) (map snd sp') else pure False
  convHead mode lvl ask defs env (NMeta _ i ma) sp (NMeta _ i' ma') sp' =
    if i == i' then convClosureList mode lvl ask defs env (ma ++ map snd sp) (ma' ++ map snd sp') else pure False
  convHead mode lvl ask defs env (NMeta _ i ma) sp (NRef _ n) sp' =
    if !(goalMatchesRef defs i n) then convClosureList mode lvl ask defs env (ma ++ map snd sp) (map snd sp') else pure False
  convHead mode lvl ask defs env (NRef _ n) sp (NMeta _ i' ma') sp' =
    if !(goalMatchesRef defs i' n) then convClosureList mode lvl ask defs env (map snd sp) (ma' ++ map snd sp') else pure False
  convHead mode lvl ask defs env (NRef _ n) sp (NRef _ n') sp' = do
    let (args, args') = (map snd sp, map snd sp')
    if n == n'
       then do
         (ok, vx, vy) <- approxSpineEval lvl ask defs env args args'
         if ok then pure True
            else case mode of
              ConvApprox => pure False
              ConvFull => maybe (convEvaluatedPrefix lvl ask defs env vx vy args args') pure
                                !(chkConvCaseBlock lvl ask defs env n args n' args')
       else case mode of
         ConvApprox => pure False
         ConvFull => fromMaybe False <$> chkConvCaseBlock lvl ask defs env n args n' args'
  convHead _ _ _ _ _ _ _ _ _ = pure False

  convBinders : {0 vars : Scope} ->
                ConvMode -> (lvl : Int) -> Comparison -> Defs -> Env Term vars ->
                Binder (Closure vars) -> Binder (Closure vars) -> NbE Bool
  convBinders mode lvl ask defs env bx by =
    if sameKind bx by && multiplicity bx == multiplicity by
       then if !(convPi (piInfo bx) (piInfo by))
               then convClosures mode lvl ask defs env (binderType bx) (binderType by)
               else pure False
       else pure False
    where
      sameKind : Binder (Closure vars) -> Binder (Closure vars) -> Bool
      sameKind (Pi {}) (Pi {}) = True
      sameKind (Lam {}) (Lam {}) = True
      sameKind _ _ = False

      convPi : PiInfo (Closure vars) -> PiInfo (Closure vars) -> NbE Bool
      convPi Implicit Implicit = pure True
      convPi Explicit Explicit = pure True
      convPi AutoImplicit AutoImplicit = pure True
      convPi (DefImplicit x) (DefImplicit y) = convClosures mode lvl ask defs env x y
      convPi _ _ = pure False

  convNF : {0 vars : Scope} ->
           ConvMode -> (lvl : Int) -> Comparison -> Defs -> Env Term vars ->
           NF vars -> NF vars -> NbE Bool
  convNF mode lvl ask defs env x0 y0 = do
    x <- forceNone defs x0
    y <- forceNone defs y0
    case approxConv lvl x y of
      Just ans => pure ans
      Nothing => step x y
    where
      tryCaseBlocks : UnfoldHead vars -> List (Closure vars) ->
                      UnfoldHead vars -> List (Closure vars) -> NbE (Maybe Bool)
      tryCaseBlocks (UHTopVar n) a (UHTopVar n') b = chkConvCaseBlock lvl ask defs env n a n' b
      tryCaseBlocks _ _ _ _ = pure Nothing

      step : NF vars -> NF vars -> NbE Bool
      step (NErased _ (Dotted t)) u = convNF mode lvl ask defs env t u
      step t (NErased _ (Dotted u)) = convNF mode lvl ask defs env t u
      step (NErased {}) _ = pure True
      step _ (NErased {}) = pure True
      step (NAs _ _ _ t) u = convNF mode lvl ask defs env t u
      step t (NAs _ _ _ u) = convNF mode lvl ask defs env t u

      step gx@(VGlue fc h sp cell) gy@(VGlue fc' h' sp' cell') =
        case !(sameGlueHead defs h sp h' sp') of
          Just (argsL, argsR) => do
            (ok, evalL, evalR) <- approxSpineEval lvl ask defs env argsL argsR
            if ok then pure True
               else case mode of
                 ConvApprox => pure False
                 ConvFull => do
                   Nothing <- tryCaseBlocks h argsL h' argsR | Just ans => pure ans
                   let gx' = case h of { UHTopVar _ => VGlue fc h (rezipEvaluated sp evalL env) cell; UHSolved {} => gx }
                       gy' = case h' of { UHTopVar _ => VGlue fc' h' (rezipEvaluated sp' evalR env) cell'; UHSolved {} => gy }
                   mx <- forceStep defs defaultOpts ask.scope env gx'
                   my <- forceStep defs defaultOpts ask.scope env gy'
                   case (mx, my) of
                     (Nothing, Nothing) => convEvaluatedPrefix lvl ask defs env evalL evalR argsL argsR
                     _ => convNF ConvFull lvl ask defs env (fromMaybe gx' mx) (fromMaybe gy' my)
          Nothing => case mode of
            ConvApprox => pure False
            ConvFull => do
              Nothing <- tryCaseBlocks h (map snd sp) h' (map snd sp') | Just ans => pure ans
              mx <- forceStep defs defaultOpts ask.scope env gx
              my <- forceStep defs defaultOpts ask.scope env gy
              case (mx, my) of
                (Nothing, Nothing) => pure False
                _ => convNF ConvFull lvl ask defs env (fromMaybe gx mx) (fromMaybe gy my)

      step gx@(VGlue _ h sp _) y = case (h, y) of
        (UHSolved _ i ma, NApp _ (NRef _ n) sp') =>
          if !(goalMatchesRef defs i n)
             then convClosureList mode lvl ask defs env (ma ++ map snd sp) (map snd sp')
             else forceLeft
        _ => forceLeft
        where
          forceLeft : NbE Bool
          forceLeft = case mode of
            ConvApprox => case y of
              NBind bfc yn (Lam {}) sc => do
                let v = freshLvlClosure yn bfc env (MkLvl lvl)
                convNF ConvApprox (lvl + 1) ask defs env
                       !(applyToStackGlued defs defaultOpts ask.scope env gx [(bfc, v)])
                       !(applyScopeGlued ask.scope defs sc v)
              _ => pure False
            ConvFull => case !(forceStep defs defaultOpts ask.scope env gx) of
              Just x' => convNF ConvFull lvl ask defs env x' y
              Nothing => convNF ConvFull lvl ask defs env (demoteGlueHead gx) y

      step x gy@(VGlue {}) = convNF mode lvl ask defs env gy x

      step (NBind fc x b sc) (NBind _ _ b' sc') =
        if !(convBinders mode lvl ask defs env b b')
           then let arg = freshLvlClosure x fc env (MkLvl lvl)
                in convNF mode (lvl + 1) ask defs env
                          !(applyScopeGlued ask.scope defs sc arg)
                          !(applyScopeGlued ask.scope defs sc' arg)
           else pure False
      step (NBind fc x (Lam {}) sc) tmy =
        let arg = freshLvlClosure x fc env (MkLvl lvl)
        in convNF mode (lvl + 1) ask defs env
                  !(applyScopeGlued ask.scope defs sc arg)
                  !(applyToStackGlued defs defaultOpts ask.scope env tmy [(fc, arg)])
      step tmx (NBind fc y (Lam {}) sc') =
        let arg = freshLvlClosure y fc env (MkLvl lvl)
        in convNF mode (lvl + 1) ask defs env
                  !(applyToStackGlued defs defaultOpts ask.scope env tmx [(fc, arg)])
                  !(applyScopeGlued ask.scope defs sc' arg)

      step (NApp _ hd sp) (NApp _ hd' sp') = convHead mode lvl ask defs env hd sp hd' sp'
      step (NDCon _ nm tag _ sp) (NDCon _ nm' tag' _ sp') =
        if tag == tag' && nm == nm' then convClosureList mode lvl ask defs env (map snd sp) (map snd sp') else pure False
      step (NTCon _ nm _ sp) (NTCon _ nm' _ sp') =
        if nm == nm' then convClosureList mode lvl ask defs env (map snd sp) (map snd sp') else pure False
      step (NDelayed _ r a) (NDelayed _ r' b) =
        if compatible r r' then convNF mode lvl ask defs env a b else pure False
      step (NDelay _ d _ a) (NDelay _ d' _ b) =
        if compatible d.reason d'.reason
           then let subAsk = case (d.reason, d'.reason) of
                               (LLazy, LLazy) => ask
                               _ => MkComparison ReturnsReducing Nothing
                in convClosures mode lvl subAsk defs env a b
           else pure False
      step (NForce _ r t sp) (NForce _ r' t' sp') =
        if compatible r r' && !(convNF mode lvl ask defs env t t')
           then convClosureList mode lvl ask defs env (map snd sp) (map snd sp')
           else pure False
      step (NPrimVal _ c) (NPrimVal _ c') = pure (c == c')
      step (NType _ _) (NType _ _) = pure True
      step _ _ = pure False

public export
interface Convert tm where
  convGenNbE : {0 vars : Scope} ->
               Comparison -> (lvl : Int) -> Defs -> Env Term vars ->
               tm vars -> tm vars -> NbE Bool

  convert : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
            Defs -> Env Term vars -> tm vars -> tm vars -> Core Bool
  convert defs env x y =
    liftNbE (convGenNbE (MkComparison ReturnsEvery (Just [])) (lengthInt env) defs env x y)

  convertCleared : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
                   Defs -> Env Term vars -> tm vars -> tm vars -> Core Bool
  convertCleared defs env x y =
    liftNbE (convGenNbE (MkComparison ReturnsReducing (Just [])) (lengthInt env) defs env x y)

export
Convert NF where
  convGenNbE ask lvl defs env x y = convNF ConvFull lvl ask defs env x y

export
Convert Term where
  convGenNbE ask lvl defs env x y =
    if eqTerm x y then pure True
       else convNF ConvFull lvl ask defs env !(nfGluedWith ask.scope defs env x)
                                             !(nfGluedWith ask.scope defs env y)

export
Convert Closure where
  convGenNbE ask lvl defs env x y = convClosures ConvFull lvl ask defs env x y
