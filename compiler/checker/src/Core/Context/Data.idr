-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Computing the parameters

module Core.Context.Data

import Core.Context.Log
import Core.Env
import Core.Normalise
import Core.Normalise.Run
import Core.Value

import Libraries.Data.NatSet
import Libraries.Data.WithDefault

%default covering

-- A constructor's type is read one binder at a time, each binder's type and
-- the type past the last read to their heads, so a type that reaches its
-- binders through a definition (`a -@ LList a -@ LList a`) shows them, and
-- an argument of the family, which may compute a value of any size (a proof
-- into a listing of 2^40 cells), is read no further than its head. A binder
-- the reading crosses binds the variable `levelName level`, the levels
-- counting the binders crossed, so a parameter candidate is that variable.

-- The variable an argument of the family is, read to its head.
boundVar : {auto _ : Ref Ctxt Defs} -> Defs -> ClosedClosure -> Core (Maybe Name)
boundVar defs arg
    = pure $ case !(evalClosure defs arg) of
                  NApp _ (NRef BoundName n) [] => Just n
                  _ => Nothing

-- The variable an argument of the family is, read to its head, or the one
-- a function there eta-contracts to.
argVar : {auto _ : Ref Ctxt Defs} -> Defs -> ClosedClosure -> Core (Maybe Name)
argVar defs arg
    = case !(evalClosure defs arg) of
           NApp _ (NRef BoundName n) [] => pure (Just n)
           fn@(NBind _ _ (Lam {}) _) =>
               pure $ case !(etaContract !(quote defs Env.empty fn)) of
                           Ref _ Bound n => Just n
                           _ => Nothing
           _ => pure Nothing

-- If a variable appears more than once in an argument list, only the first
-- is considered a parameter. The variables already seen are carried, so
-- each argument is decided as it is reached, on the rest of the list.
dropRepsAfter : List Name -> List (Maybe Name) -> List (Maybe Name)
dropRepsAfter seen [] = []
dropRepsAfter seen (Just n :: xs)
    = if n `elem` seen
         then Nothing :: dropRepsAfter seen xs
         else Just n :: dropRepsAfter (n :: seen) xs
dropRepsAfter seen (Nothing :: xs) = Nothing :: dropRepsAfter seen xs

dropReps : List (Maybe Name) -> List (Maybe Name)
dropReps = dropRepsAfter []

-- The candidates an application of the family leaves: at the first, the
-- variable each argument is (Nothing, a position that can't be a
-- parameter); after it, a candidate kept only where the application's
-- argument is the same variable.
updateParams : {auto _ : Ref Ctxt Defs} -> Defs ->
               Maybe (List (Maybe Name)) -> List ClosedClosure ->
               Core (List (Maybe Name))
updateParams defs Nothing args = dropReps <$> traverse (argVar defs) args
updateParams defs (Just cands) args = dropReps <$> merged cands args
  where
    merged : List (Maybe Name) -> List ClosedClosure -> Core (List (Maybe Name))
    merged (Just n :: ns) (arg :: as)
        = do v <- boundVar defs arg
             rest <- merged ns as
             pure ((if v == Just n then Just n else Nothing) :: rest)
    merged (Nothing :: ns) (_ :: as) = (Nothing ::) <$> merged ns as
    merged _ _ = pure []

-- The candidates a type read at `level` leaves: where it applies the family,
-- its arguments' (`updateParams`); where it is a function type, those its
-- codomain leaves, but none that is the variable it binds, which is no
-- binder of the constructor's.
getPs : {auto _ : Ref Ctxt Defs} -> Defs -> Name -> Int ->
        Maybe (List (Maybe Name)) -> ClosedNF ->
        Core (Maybe (List (Maybe Name)))
getPs defs tyn level acc (NBind fc _ (Pi {}) sc)
    = do sc' <- applyScope defs sc (toClosure defaultOpts Env.empty (Ref fc Bound (levelName level)))
         scPs <- getPs defs tyn (level + 1) acc sc'
         pure $ map (map (>>= \n => if n == levelName level then Nothing else Just n)) scPs
getPs defs tyn level acc (NTCon _ n _ args)
    = if n == tyn
         then Just <$> updateParams defs acc (map snd args)
         else pure acc
getPs defs tyn level acc _ = pure acc

toPos : Maybe (List (Maybe a)) -> NatSet
toPos Nothing = NatSet.empty
toPos (Just ns) = justPos 0 ns NatSet.empty
  where
    justPos : Nat -> List (Maybe a) -> NatSet -> NatSet
    justPos i [] acc = acc
    justPos i (Just x :: xs) acc = justPos (1 + i) xs (insert i acc)
    justPos i (Nothing :: xs) acc = justPos (1 + i) xs acc

-- The positions a constructor's type leaves as parameter candidates, read
-- from `level`: each binder's type, then the type past the last.
getConPs : {auto _ : Ref Ctxt Defs} -> Defs -> Name -> Int ->
           Maybe (List (Maybe Name)) -> ClosedNF -> Core NatSet
getConPs defs tyn level acc (NBind fc _ (Pi _ _ _ ty) sc)
    = do bacc <- getPs defs tyn level acc !(evalClosure defs ty)
         sc' <- applyScope defs sc (toClosure defaultOpts Env.empty (Ref fc Bound (levelName level)))
         getConPs defs tyn (level + 1) bacc sc'
getConPs defs tyn level acc tm = toPos <$> getPs defs tyn level acc tm

-- The positions every constructor's type leaves as parameters.
paramPos : {auto _ : Ref Ctxt Defs} -> Name -> (dcons : List ClosedTerm) ->
           Core (Maybe NatSet)
paramPos tyn [] = pure Nothing -- no constructor!
paramPos tyn dcons = do
  defs <- get Ctxt
  candidates <- traverse (\dcon => getConPs defs tyn 0 Nothing !(nf defs Env.empty dcon)) dcons
  pure $ Just $ NatSet.intersectAll candidates

export
addData : {auto c : Ref Ctxt Defs} ->
          Scope -> Visibility -> Int -> DataDef -> Core Int
addData vars vis tidx (MkData con datacons)
    = do defs <- get Ctxt
         let tyName = con.name.val
         let allPos = NatSet.allLessThan con.arity
         -- In case there are no constructors, all the positions are parameter positions!
         let paramPositions = fromMaybe allPos !(paramPos (Resolved tidx) (map val datacons))
         log "declare.data.parameters" 20 $
            "Positions of parameters for datatype" ++ show tyName ++
            ": " ++ show paramPositions
         let tydef = newDef con.fc tyName top vars con.val (specified vis)
                            (TCon con.arity
                                  paramPositions
                                  allPos
                                  defaultFlags [] (Just $ map (.name.val) datacons) Nothing)
         (idx, gam') <- addCtxt tyName tydef (gamma defs)
         gam'' <- addDataConstructors 0 datacons gam'
         put Ctxt ({ gamma := gam'' } defs)
         pure idx
  where
    conVisibility : Visibility -> Visibility
    conVisibility Export = Private
    conVisibility x = x

    addDataConstructors : (tag : Int) -> List Constructor ->
                          Context -> Core Context
    addDataConstructors tag [] gam = pure gam
    addDataConstructors tag (con :: cs) gam
        = do let conName = con.name.val
             let condef = newDef con.fc conName top vars con.val (specified $ conVisibility vis) (DCon tag con.arity Nothing)
             -- Check 'n' is undefined
             Nothing <- lookupCtxtExact conName gam
                 | Just gdef => throw (AlreadyDefined con.fc conName)
             (idx, gam') <- addCtxt conName condef gam
             addDataConstructors (tag + 1) cs gam'
