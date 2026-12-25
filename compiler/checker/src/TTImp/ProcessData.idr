-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.ProcessData

import Core.CompileExpr
import Core.Context.Data
import Core.Env
import Core.UnifyState
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.BindImplicits
import TTImp.Elab.Check
import TTImp.Elab.Utils
import TTImp.Elab
import TTImp.TTImp

import Data.Vect
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Data.WithDefault

%default covering

processDataOpt : {auto c : Ref Ctxt Defs} ->
                 FC -> Name -> DataOpt -> Core ()
processDataOpt fc n NoHints
    = pure ()
processDataOpt fc ndef (SearchBy dets)
    = setDetermining fc ndef dets
processDataOpt fc ndef UniqueSearch
    = setUniqueSearch fc ndef True
processDataOpt fc ndef External
    = setExternal fc ndef True
processDataOpt fc ndef NoNewtype
    = pure ()

checkRetType : {auto c : Ref Ctxt Defs} -> {vars : _} ->
               Env Term vars -> NF vars ->
               (NF vars -> Core ()) -> Core ()
checkRetType env (NBind fc x (Pi _ _ _ ty) sc) chk
    = do defs <- get Ctxt
         checkRetType env !(applyScope defs sc (toClosure defaultOpts env (Erased fc Placeholder))) chk
checkRetType env nf chk = chk nf

checkIsType : {auto c : Ref Ctxt Defs} -> {vars : _} ->
              FC -> Name -> Env Term vars -> NF vars -> Core ()
checkIsType loc n env nf
    = checkRetType env nf $
         \case
           NType {} => pure ()
           _ => throw $ BadTypeConType loc n

checkFamily : {auto c : Ref Ctxt Defs} -> {vars : _} ->
              FC -> Name -> Name -> Env Term vars -> NF vars -> Core ()
checkFamily loc cn tn env nf
    = checkRetType env nf $
         \case
           NType {} => throw $ BadDataConType loc cn tn
           NTCon _ n' _ _ =>
                 if tn == n'
                    then pure ()
                    else throw $ BadDataConType loc cn tn
           _ => throw $ BadDataConType loc cn tn

updateNS : Name -> Name -> RawImp -> RawImp
updateNS orig ns (IPi fc c p n ty sc) = IPi fc c p n ty (updateNS orig ns sc)
updateNS orig ns tm = updateNSApp tm
  where
    updateNSApp : RawImp -> RawImp
    updateNSApp (IVar fc n) -- data type type, must be defined in this namespace
        = if n == orig
             then IVar fc ns
             else IVar fc n
    updateNSApp (IApp fc f arg) = IApp fc (updateNSApp f) arg
    updateNSApp (IAutoApp fc f arg) = IAutoApp fc (updateNSApp f) arg
    updateNSApp (INamedApp fc f n arg) = INamedApp fc (updateNSApp f) n arg
    updateNSApp t = t

checkCon : {vars : _} ->
           {auto c : Ref Ctxt Defs} ->
           {auto u : Ref UST UState} ->
           {auto dl : Ref DLY DelayedElabs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           List ElabOpt -> NestedNames vars ->
           Env Term vars -> Visibility -> (orig : Name) -> (resolved : Name) ->
           ImpTy -> Core Constructor
checkCon {vars} opts nest env vis tn_in tn ty_raw
    = do let cn_in = ty_raw.tyName
         let fc = ty_raw.fc
         cn <- inCurrentNS cn_in.val
         let ty_raw = updateNS tn_in tn ty_raw.val
         log "declare.data.constructor" 5 $ "Checking constructor type " ++ show cn ++ " : " ++ show ty_raw
         log "declare.data.constructor" 10 $ "Updated " ++ show (tn_in, tn)

         defs <- get Ctxt
         -- Check 'cn' is undefined
         Nothing <- lookupCtxtExact cn (gamma defs)
             | Just gdef => throw (AlreadyDefined fc cn)
         u <- uniVar fc
         ty <-
             wrapErrorC opts (InCon cn_in) $
                   checkTerm !(resolveName cn) InType opts nest env
                              (IBindHere fc (PI erased) ty_raw)
                              (gType fc u)

         -- Check 'ty' returns something in the right family
         checkFamily fc cn tn env !(nf defs env ty)
         let fullty = abstractEnvType fc env ty
         logTermNF "declare.data.constructor" 5 ("Constructor " ++ show cn) Env.empty fullty

         traverse_ addToSave (keys (getMetas ty))
         addToSave cn
         log "declare.data.constructor" 10 $ "Saving from " ++ show cn ++ ": " ++ show (keys (getMetas ty))

         pure (MkWithFCNameArity fc (NoFC cn) !(getArity defs Env.empty fullty) fullty)

-- Get the indices of the constructor type (with non-constructor parts erased)
getIndexPats : {auto c : Ref Ctxt Defs} ->
               ClosedTerm -> Core (List ClosedNF)
getIndexPats tm
    = do defs <- get Ctxt
         tmnf <- nf defs Env.empty tm
         ret <- getRetType defs tmnf
         getPats defs ret
  where
    getRetType : Defs -> ClosedNF -> Core ClosedNF
    getRetType defs (NBind fc _ (Pi {}) sc)
        = do sc' <- applyScope defs sc (toClosure defaultOpts Env.empty (Erased fc Placeholder))
             getRetType defs sc'
    getRetType defs t = pure t

    getPats : Defs -> ClosedNF -> Core (List ClosedNF)
    getPats defs (NTCon fc _ _ args)
        = do args' <- traverse (evalClosure defs . snd) args
             pure (toList args')
    getPats defs _ = pure [] -- Can't happen if we defined the type successfully!

getDetags : {auto c : Ref Ctxt Defs} ->
            FC -> List ClosedTerm -> Core (Maybe NatSet)
getDetags fc [] = pure (Just NatSet.empty) -- empty type, trivially detaggable
getDetags fc [t] = pure (Just NatSet.empty) -- one constructor, trivially detaggable
getDetags fc tys
   = do ps <- traverse getIndexPats tys
        ds <- getDisjointPos 0 (transpose ps)
        pure $ ds <$ guard (not (isEmpty ds))
  where
    mutual
      disjointArgs : List ClosedClosure -> List ClosedClosure -> Core Bool
      disjointArgs [] _ = pure False
      disjointArgs _ [] = pure False
      disjointArgs (a :: args) (a' :: args')
          = if !(disjointField a a')
               then pure True
               else disjointArgs args args'

      -- Two held counts are disjoint exactly where the counts differ
      -- (`FieldView`); any other two fields are taken apart.
      disjointField : ClosedClosure -> ClosedClosure -> Core Bool
      disjointField a a' = case (fieldView a, fieldView a') of
        (HeldField i, HeldField j) => pure (i /= j)
        _ => do defs <- get Ctxt
                disjoint !(evalClosure defs a) !(evalClosure defs a')

      disjoint : ClosedNF -> ClosedNF -> Core Bool
      disjoint (NDCon _ _ t _ args) (NDCon _ _ t' _ args')
          = if t /= t'
               then pure True
               else disjointArgs (map snd args) (map snd args')
      disjoint (NTCon _ n _ args) (NTCon _ n' _ args')
          = if n /= n'
               then pure True
               else disjointArgs (map snd args) (map snd args')
      disjoint (NPrimVal _ c) (NPrimVal _ c') = pure (c /= c')
      disjoint _ _ = pure False

    allDisjointWith : ClosedNF -> List ClosedNF -> Core Bool
    allDisjointWith val [] = pure True
    allDisjointWith (NErased {}) _ = pure False
    allDisjointWith val (nf :: nfs)
        = do ok <- disjoint val nf
             if ok then allDisjointWith val nfs
                   else pure False

    allDisjoint : List ClosedNF -> Core Bool
    allDisjoint [] = pure True
    allDisjoint (NErased _ _ :: _) = pure False
    allDisjoint (nf :: nfs)
        = do ok <- allDisjoint nfs
             if ok then allDisjointWith nf nfs
                   else pure False

    -- Which argument positions have completely disjoint contructors
    getDisjointPos : Nat -> List (List ClosedNF) -> Core NatSet
    getDisjointPos i [] = pure NatSet.empty
    getDisjointPos i (args :: argss)
        = do rest <- getDisjointPos (1 + i) argss
             if !(allDisjoint args)
                then pure (NatSet.insert i rest)
                else pure rest

-- If exactly one argument is unerased, return its position
getRelevantArg : {auto c : Ref Ctxt Defs} ->
                 Defs -> Nat -> Maybe Nat -> Bool -> ClosedNF ->
                 Core (Maybe (Bool, Nat))
getRelevantArg defs i rel world (NBind fc _ (Pi _ rig _ val) sc)
    = branchZero (getRelevantArg defs (1 + i) rel world
                              !(applyScope defs sc (toClosure defaultOpts Env.empty (Erased fc Placeholder))))
                 (case !(evalClosure defs val) of
                       -- %World is never inspected, so might as well be deleted from data types,
                       -- although it needs care when compiling to ensure that the function that
                       -- returns the IO/%World type isn't erased
                       (NPrimVal _ $ PrT WorldType) =>
                           getRelevantArg defs (1 + i) rel False
                               !(applyScope defs sc (toClosure defaultOpts Env.empty (Erased fc Placeholder)))
                       _ =>
                       -- if we haven't found a relevant argument yet, make
                       -- a note of this one and keep going. Otherwise, we
                       -- have more than one, so give up.
                           maybe (do sc' <- applyScope defs sc (toClosure defaultOpts Env.empty (Erased fc Placeholder))
                                     getRelevantArg defs (1 + i) (Just i) False sc')
                                 (const (pure Nothing))
                                 rel)
                 rig
getRelevantArg defs i rel world tm
    = pure ((world,) <$> rel)

-- If there's one constructor with only one non-erased argument, flag it as
-- a newtype for optimisation
findNewtype : {auto c : Ref Ctxt Defs} ->
              List Constructor -> Core ()
findNewtype [con]
    = do defs <- get Ctxt
         Just arg <- getRelevantArg defs 0 Nothing True !(nf defs Env.empty con.val)
              | Nothing => pure ()
         updateDef con.name.val $
               \case
                 DCon t a _ => Just $ DCon t a $ Just arg
                 _ => Nothing
findNewtype _ = pure ()

||| The types of a constructor's relevant arguments, in order, each read to
||| its head, its type read one binder at a time: what the type holds past
||| its last binder, the family's indices, is never evaluated, as an index
||| may compute a value of any size (a proof into a listing of 2^40 cells).
relevantArgs : {auto c : Ref Ctxt Defs} ->
               Defs -> ClosedNF -> Core (List ClosedNF)
relevantArgs defs (NBind fc _ (Pi _ rig _ val) sc)
    = do rest <- relevantArgs defs
                   !(applyScope defs sc (toClosure defaultOpts Env.empty (Erased fc Placeholder)))
         if isErased rig
            then pure rest
            else pure (!(evalClosure defs val) :: rest)
relevantArgs defs _ = pure []

-- The family a type's head form names.
headFamily : ClosedNF -> Maybe Name
headFamily (NTCon _ n _ _) = Just n
headFamily _ = Nothing

-- The first constructor of a shape that takes no relevant argument.
takingNone : List (Name, List ClosedNF) -> Maybe Name
takingNone [] = Nothing
takingNone ((n, []) :: _) = Just n
takingNone (_ :: rest) = takingNone rest

-- The first constructor of a shape that takes one relevant argument, with
-- that argument's type.
takingOne : List (Name, List ClosedNF) -> Maybe (Name, ClosedNF)
takingOne [] = Nothing
takingOne ((n, [ty]) :: _) = Just (n, ty)
takingOne (_ :: rest) = takingOne rest

||| Flags the constructors of a `Nat`-like type, its zero and successor:
||| of two constructors, one takes no relevant argument and the other one,
||| of the type itself.
calcNaty : {auto c : Ref Ctxt Defs} ->
           FC -> Name -> List Constructor -> Core ()
calcNaty fc tyCon cs@[_, _]
    = do defs <- get Ctxt
         shapes <- traverse (\con => do args <- relevantArgs defs !(nf defs Env.empty con.val)
                                        pure (con.name.val, args)) cs
         let Just zero = takingNone shapes
               | Nothing => pure ()
         let Just (succ, argTy) = takingOne shapes
               | Nothing => pure ()
         when (headFamily argTy == Just tyCon) $
           do setFlag fc zero (ConType ZERO)
              setFlag fc succ (ConType SUCC)
calcNaty _ _ _ = pure ()

||| A data type declared ahead of its definition: its type, as the context
||| holds it.
export
processDataLater : {vars : _} ->
                   {auto c : Ref Ctxt Defs} ->
                   {auto u : Ref UST UState} ->
                   {auto dl : Ref DLY DelayedElabs} ->
                   {auto s : Ref Syn SyntaxInfo} ->
                   {auto o : Ref ROpts REPLOpts} ->
                   List ElabOpt -> NestedNames vars ->
                   Env Term vars -> FC ->
                   WithDefault Visibility Private -> Maybe TotalReq ->
                   (dfc : FC) -> Name -> RawImp -> Core ClosedTerm
processDataLater {vars} eopts nest env fc def_vis mbtot dfc n_in ty_raw
    = do n <- inCurrentNS n_in
         ty_raw <- bindTypeNames fc [] (toList vars) ty_raw

         defs <- get Ctxt
         -- Check 'n' is undefined
         Nothing <- lookupCtxtExact n (gamma defs)
             | Just gdef => throw (AlreadyDefined fc n)

         u <- uniVar fc
         (ty, _) <-
             wrapErrorC eopts (InCon $ MkFCVal dfc n) $
                    elabTerm !(resolveName n) InType eopts nest env
                              (IBindHere fc (PI erased) ty_raw)
                              (Just (gType dfc u))
         let fullty = abstractEnvType dfc env ty
         logTermNF "declare.data" 5 ("data " ++ show n) Env.empty fullty

         checkIsType fc n env !(nf defs env ty)
         arity <- getArity defs Env.empty fullty

         -- Add the type constructor as a placeholder
         tidx <- addDef n (newDef fc n top vars fullty def_vis
                          (TCon arity NatSet.empty NatSet.empty defaultFlags [] Nothing Nothing))
         addMutData (Resolved tidx)
         defs <- get Ctxt
         traverse_ (\n => setMutWith fc n (mutData defs)) (mutData defs)

         traverse_ addToSave (keys (getMetas ty))
         addToSave n
         log "declare.data" 10 $ "Saving from " ++ show n ++ ": " ++ show (keys (getMetas ty))

         whenJust mbtot $ \ tot => do
             log "declare.data" 5 $ "setting totality flag for data declaration with name \{show n}"
             setFlag fc n (SetTotal tot)
         pure fullty

||| A data type's definition: its constructors as the context holds them,
||| one for each written.
export
processDataDef : {vars : _} ->
                 {auto c : Ref Ctxt Defs} ->
                 {auto u : Ref UST UState} ->
                 {auto dl : Ref DLY DelayedElabs} ->
                 {auto s : Ref Syn SyntaxInfo} ->
                 {auto o : Ref ROpts REPLOpts} ->
                 List ElabOpt -> NestedNames vars ->
                 Env Term vars -> FC ->
                 WithDefault Visibility Private -> Maybe TotalReq ->
                 (dfc : FC) -> Name -> Maybe RawImp -> List DataOpt ->
                 Vect k ImpTy -> Core (Vect k Constructor)
processDataDef {vars} eopts nest env fc def_vis mbtot dfc n_in mty_raw opts cons_raw
    = do n <- inCurrentNS n_in

         log "declare.data" 1 $ "Processing " ++ show n
         defs <- get Ctxt

         mmetasfullty <- flip traverseOpt mty_raw $ \ ty_raw => do
           ty_raw <- bindTypeNames fc [] (toList vars) ty_raw

           u <- uniVar fc
           (ty, _) <-
               wrapErrorC eopts (InCon $ MkFCVal fc n) $
                      elabTerm !(resolveName n) InType eopts nest env
                                (IBindHere fc (PI erased) ty_raw)
                                (Just (gType dfc u))
           checkIsType fc n env !(nf defs env ty)

           pure (keys (getMetas ty), abstractEnvType dfc env ty)

         let metas = maybe empty fst mmetasfullty
         let mfullty = map snd mmetasfullty

         -- If n exists, check it's the same type as we have here, is
         -- a type constructor, and has either the same visibility and totality
         -- or we don't define them.
         -- When looking up, note the data types which were undefined at the
         -- point of declaration.
         ndefm <- lookupCtxtExact n (gamma defs)
         (mw, vis, tot, fullty) <- the (Core (List Name, Visibility, Maybe TotalReq, ClosedTerm)) $ case ndefm of
                  Nothing => case mfullty of
                    Nothing => throw (GenericMsg fc "Missing telescope for data definition \{show n_in}")
                    Just fullty => pure ([], collapseDefault def_vis, mbtot, fullty)
                  Just ndef => do
                    vis <- the (Core Visibility) $ case collapseDefaults ndef.visibility def_vis of
                      Right finalVis => pure finalVis
                      Left (oldVis, newVis) => do
                        -- The language accepts the mismatch with a warning, and
                        -- the wider visibility holds.
                        recordWarning (IncompatibleVisibility fc oldVis newVis n)
                        pure (max oldVis newVis)

                    let declTot = findSetTotal $ ndef.flags
                    tot <- case (mbtot, declTot) of
                      (Just oldTot, Just newTot) => do
                        when (oldTot /= newTot) $ throw $ GenericMsgSol fc
                          "Data \{show n_in} has been forward-declared with totality `\{show oldTot}`, cannot change to `\{show newTot}`"
                          "Possible solutions"
                          [ "Use the same totality modifiers"
                          , "Remove the totality modifier from the declaration"
                          , "Remove the totality modifier from the definition"
                          ]
                        pure mbtot
                      _ => pure $ mbtot <|> declTot

                    case definition ndef of
                      TCon _ _ _ flags mw Nothing _ => do
                        let nty = ndef.type
                        case mfullty of
                          Nothing => pure (mw, vis, tot, nty)
                          Just fullty =>
                              do ok <- convert !(get Ctxt) Env.empty fullty nty
                                 if ok then pure (mw, vis, tot, fullty)
                                       else do logTermNF "declare.data" 1 "Previous" Env.empty nty
                                               logTermNF "declare.data" 1 "Now" Env.empty fullty
                                               throw (CantConvert fc (gamma defs) Env.empty nty fullty)
                      _ => throw (AlreadyDefined fc n)

         logTermNF "declare.data" 5 ("data " ++ show n) Env.empty fullty

         arity <- getArity defs Env.empty fullty

         -- Add the type constructor as a placeholder while checking
         -- data constructors
         tidx <- addDef n (newDef fc n linear vars fullty (specified vis)
                          (TCon arity NatSet.empty NatSet.empty defaultFlags [] Nothing Nothing))
         -- Constructors are private if the data type as a whole is
         -- export
         let cvis = if vis == Export then Private else vis
         checked <- traverseVect (checkCon eopts nest env cvis n_in (Resolved tidx)) cons_raw
         let cons = toList checked

         let ddef = MkData (MkWithFCNameArity dfc (NoFC n) arity fullty) cons
         ignore $ addData vars vis tidx ddef

         -- Flag data type as a newtype, if possible (See `findNewtype` for criteria).
         -- Skip optimisation if the data type has specified `noNewtype` in its
         -- options list.
         when (not (NoNewtype `elem` opts)) $
              findNewtype cons

         -- Type is defined mutually with every data type undefined at the
         -- point it was declared, and every data type undefined right now
         defs <- get Ctxt
         let mutWith = nub (mw ++ mutData defs)
         log "declare.data" 3 $ show n ++ " defined in a mutual block with " ++ show mw
         setMutWith fc (Resolved tidx) mw

         traverse_ (processDataOpt fc (Resolved tidx)) opts
         dropMutData (Resolved tidx)

         detags <- getDetags fc (map val cons)
         setDetags fc (Resolved tidx) detags

         traverse_ addToSave metas
         addToSave n
         log "declare.data" 10 $
           "Saving from " ++ show n ++ ": " ++ show metas

         let connames = map (.name.val) cons
         unless (NoHints `elem` opts) $
              traverse_ (\x => addHintFor fc (Resolved tidx) x True False) connames

         calcNaty fc (Resolved tidx) cons
         traverse_ updateErasable (Resolved tidx :: connames)

         -- #1404
         whenJust tot $ \ tot => do
             log "declare.data" 5 $ "setting totality flag for \{show n} and its constructors"
             for_ (n :: map (.name.val) cons) $ \ n => setFlag fc n (SetTotal tot)
         pure checked

export
processData : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              List ElabOpt -> NestedNames vars ->
              Env Term vars -> FC ->
              WithDefault Visibility Private -> Maybe TotalReq ->
              ImpData -> Core ()
processData eopts nest env fc def_vis mbtot (MkImpLater dfc n_in ty_raw)
    = ignore $ processDataLater eopts nest env fc def_vis mbtot dfc n_in ty_raw
processData eopts nest env fc def_vis mbtot (MkImpData dfc n_in mty_raw opts cons_raw)
    = ignore $ processDataDef eopts nest env fc def_vis mbtot dfc n_in mty_raw opts (fromList cons_raw)
