-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
module TTImp.Elab.Record

import Core.Env
import Core.Normalise
import Core.Unify
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Delayed
import TTImp.TTImp

import Data.SortedSet
import Libraries.Data.IntMap

%default covering

getRecordType : {0 vars : Scope} -> Defs -> Env Term vars -> NF vars -> Core (Maybe Name)
getRecordType defs env nfRaw = do
  v <- liftNbE (whnfView defs env nfRaw)
  pure $ case v of
    NTCon _ n _ _ => Just n
    _ => Nothing

getNames : {auto c : Ref Ctxt Defs} -> Defs -> ClosedNF -> Core (SortedSet Name)
getNames defs nfRaw = do
  v <- liftNbE (whnfView defs Env.empty nfRaw)
  case v of
    NApp _ hd args => do
      eargs <- traverse (evalClosure defs . snd) args
      pure (nheadNames hd `union` concat !(traverse (getNames defs) eargs))
    NDCon _ _ _ _ args => do
      eargs <- traverse (evalClosure defs) (openFields (map snd args))
      pure (concat !(traverse (getNames defs) eargs))
    NTCon _ _ _ args => do
      eargs <- traverse (evalClosure defs . snd) args
      pure (concat !(traverse (getNames defs) eargs))
    NDelayed _ _ tm => getNames defs tm
    _ => pure empty
  where
    nheadNames : NHead Scope.empty -> SortedSet Name
    nheadNames (NRef BoundName n) = singleton n
    nheadNames _ = empty

data Rec : Type where
  Field  : Maybe Name -> Ident -> RawImp -> Rec
  Constr : Maybe Name -> Name -> List (Ident, Maybe Name, Rec) -> Rec

toLHS' : FC -> Rec -> (Maybe Name, RawImp)
toLHS' loc (Field mn@(Just _) n _) =
  (mn, IAs loc (virtualiseFC loc) UseRight (UN (Basic n)) (Implicit loc True))
toLHS' loc (Field mn n _) =
  (mn, IBindVar (virtualiseFC loc) (UN (Basic n)))
toLHS' loc (Constr mn con args) =
  (mn, gapply (IVar loc con) (map (\(_, _, r) => toLHS' loc r) args))

toLHS : FC -> Rec -> RawImp
toLHS fc r = snd (toLHS' fc r)

toRHS' : FC -> Rec -> (Maybe Name, RawImp)
toRHS' _   (Field mn _ val) = (mn, val)
toRHS' loc (Constr mn con args) =
  (mn, gapply (IVar loc con) (map (\(_, _, r) => toRHS' loc r) args))

toRHS : FC -> Rec -> RawImp
toRHS fc r = snd (toRHS' fc r)

findConName : Defs -> Name -> Core (Maybe Name)
findConName defs tyn = case !(lookupDefExact tyn (gamma defs)) of
  Just (TCon _ _ _ _ _ (Just [con]) _) => pure (Just con)
  _ => pure Nothing

findFieldsAndTypeArgs : {auto c : Ref Ctxt Defs} ->
                        Defs -> Name ->
                        Core (Maybe (List (Ident, Maybe Name, Maybe Name), SortedSet Name))
findFieldsAndTypeArgs defs con = case !(lookupTyExact con (gamma defs)) of
  Just t => do
    (params, ret) <- telescope (\fc => Ref fc Bound) defs Env.empty !(nf defs Env.empty t)
    fields <- traverse field params
    pure (Just (map fst fields, foldl union !(getNames defs ret) (map snd fields)))
  _ => pure Nothing
  where
    field : Parameter Scope.empty -> Core ((Ident, Maybe Name, Maybe Name), SortedSet Name)
    field p = do
      ty <- evalClosure defs (binderType p.binder)
      let given = toMaybe (isImplicit (piInfo p.binder)) p.name
      recTy <- getRecordType defs Env.empty ty
      pure ((!(rootIdent p.name), given, recTy), !(getNames defs ty))

genFieldName : {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               String -> Core Ident
genFieldName root = do
  ust <- get UST
  put UST ({ nextName $= (+ 1) } ust)
  intern (root ++ show (nextName ust))

findPath : {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState} ->
           FC -> List Ident -> List Ident -> Maybe Name ->
           (Ident -> RawImp) ->
           Rec -> Core Rec
findPath _ [] _ _ val (Field mn lhs _) = pure (Field mn lhs (val lhs))
findPath loc [] full _ _ _ = throw (IncompatibleFieldUpdate loc (map (.text) full))
findPath loc (p :: _) _ Nothing _ (Field {}) = throw (NotRecordField loc p.text Nothing)
findPath loc (p :: ps) full (Just tyn) val (Field mn _ _) = do
  defs <- get Ctxt
  Just con <- findConName defs tyn | Nothing => throw (NotRecordType loc tyn)
  Just (fs, tyArgs) <- findFieldsAndTypeArgs defs con | Nothing => throw (NotRecordType loc tyn)
  args <- mkArgs fs tyArgs
  findPath loc (p :: ps) full (Just tyn) val (Constr mn con args)
  where
    mkArgs : List (Ident, Maybe Name, Maybe Name) -> SortedSet Name ->
             Core (List (Ident, Maybe Name, Rec))
    mkArgs [] _ = pure []
    mkArgs ((q, imp, ty) :: rest) tyArgs = do
      fldn <- genFieldName q.text
      args' <- mkArgs rest tyArgs
      let arg = case flip contains tyArgs <$> imp of
                  Just True => Implicit loc False
                  _ => IVar (virtualiseFC loc) (UN (Basic fldn))
      pure ((q, ty, Field imp fldn arg) :: args')
findPath loc (p :: ps) full tyn val (Constr mn con args) =
  Constr mn con <$> updateField args
  where
    updateField : List (Ident, Maybe Name, Rec) -> Core (List (Ident, Maybe Name, Rec))
    updateField [] = throw (NotRecordField loc p.text tyn)
    updateField (f@(k, ty, r) :: fs) =
      if p == k
        then (\r' => (p, ty, r') :: fs) <$> findPath loc ps full ty val r
        else (f ::) <$> updateField fs

getSides : {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState} ->
           FC -> IFieldUpdate -> Name -> Rec -> Core Rec
getSides loc (ISetField path val) tyn rec = findPath loc path path (Just tyn) (const val) rec
getSides loc (ISetFieldApp path val) tyn rec =
  findPath loc path path (Just tyn) (\n => apply val [IVar (virtualiseFC loc) (UN (Basic n))]) rec

getAllSides : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              FC -> List IFieldUpdate -> Name -> Rec -> Core Rec
getAllSides _ [] _ rec = pure rec
getAllSides loc (u :: upds) tyn rec = getAllSides loc upds tyn !(getSides loc u tyn rec)

checkForDuplicates : List IFieldUpdate -> (seen, dups : SortedSet (List Ident)) ->
                     SortedSet (List Ident)
checkForDuplicates [] _ dups = dups
checkForDuplicates (x :: xs) seen dups =
  let path = getFieldUpdatePath x
      dups' = if contains path seen then insert path dups else dups
  in checkForDuplicates xs (insert path seen) dups'

-- Retires `GlueTail` via `gnfTail`!
updatedRecord : {vars : _} ->
                {auto c : Ref Ctxt Defs} ->
                FC -> Env Term vars -> (rec : RawImp) -> (grecty : Glued vars) ->
                Core Name
updatedRecord fc env rec grecty = do
  defs <- get Ctxt
  case !(getRecordType defs env !(getNF grecty)) of
    Just n => pure n
    Nothing => case rec of
      IVar _ v => case defined v env of
        Just (MkBinderTail same shift b _) =>
          case !(getRecordType defs env !(getNF (gnfTail same shift env (binderType b)))) of
            Just n => pure n
            Nothing => throw (RecordTypeNeeded fc env)
        Nothing => throw (RecordTypeNeeded fc env)
      _ => throw (RecordTypeNeeded fc env)

recUpdate : {auto c : Ref Ctxt Defs} ->
            {auto u : Ref UST UState} ->
            FC -> List IFieldUpdate -> (rec : RawImp) -> (rectyn : Name) ->
            Core RawImp
recUpdate iloc flds rec rectyn = do
  let dups = checkForDuplicates flds empty empty
  unless (null dups) $
    throw (DuplicatedRecordUpdatePath iloc (map (map (.text)) (sortBy contentOrder (Prelude.toList dups))))
  fldn <- genFieldName "__fld"
  let vloc = virtualiseFC iloc
  sides <- getAllSides iloc flds rectyn (Field Nothing fldn (IVar vloc (UN (Basic fldn))))
  pure (ICase vloc [] rec (Implicit vloc False) [PatClause vloc (toLHS vloc sides) (toRHS vloc sides)])

needType : Error -> Bool
needType err = case innermost err of
  RecordTypeNeeded {} => True
  _ => False

checkUpdateDelayed : {vars : _} ->
                     {auto c : Ref Ctxt Defs} ->
                     {auto u : Ref UST UState} ->
                     {auto dl : Ref DLY DelayedElabs} ->
                     {auto e : Ref EST EState} ->
                     {auto s : Ref Syn SyntaxInfo} ->
                     {auto o : Ref ROpts REPLOpts} ->
                     RigCount -> ElabInfo ->
                     NestedNames vars -> Env Term vars ->
                     FC -> List IFieldUpdate -> RawImp -> UnifyInfo ->
                     (given : Bool) -> (recty : Glued vars) ->
                     Core (Term vars, Glued vars)
checkUpdateDelayed rig elabinfo nest env fc upds rec solvemode given recty = do
  ust0 <- get UST
  unless (IntMap.isEmpty (constraints ust0)) $ solveConstraints solvemode Normal
  rcase <- recUpdate fc upds rec !(updatedRecord fc env rec recty)
  check rig (clearContHint elabinfo) nest env rcase (if given then Just recty else Nothing)

export
checkUpdate : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto e : Ref EST EState} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              RigCount -> ElabInfo ->
              NestedNames vars -> Env Term vars ->
              FC -> List IFieldUpdate -> RawImp -> Maybe (Glued vars) ->
              Core (Term vars, Glued vars)
checkUpdate rig elabinfo nest env fc upds rec expected = do
  recty <- case expected of
             Just ret => pure ret
             Nothing  => snd <$> checkImp rig (clearContHint elabinfo) nest env rec Nothing
  let solvemode = if onLHS (elabMode elabinfo) then inLHS else inTerm
      given = isJust expected
  delayOnFailure fc rig env recty needType RecordUpdate $ \dl, _, recty' =>
    checkUpdateDelayed {dl} rig elabinfo nest env fc upds rec solvemode given recty'
