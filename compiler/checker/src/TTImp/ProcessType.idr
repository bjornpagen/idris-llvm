-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.ProcessType

import Core.Env
import Core.UnifyState
import Core.Value

import Idris.REPL.Opts
import Idris.Syntax

import TTImp.Elab.Check
import TTImp.Elab.Utils
import TTImp.Elab
import TTImp.ProcessFnOpt
import TTImp.TTImp

import Data.String
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Data.SortedMap
import Libraries.Data.WithDefault

%default covering
getFnString : {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
               RawImp -> Core String
getFnString (IPrimVal _ (Str st)) = pure st
getFnString tm
    = do inidx <- resolveName (knownUN KForeign)
         let fc = getFC tm
         let gstr = gnf Env.empty (PrimVal fc $ PrT StringType)
         etm <- checkTerm inidx InExpr [] (MkNested []) Env.empty tm gstr
         defs <- get Ctxt
         case !(nfOpts withAll defs Env.empty etm) of
              NPrimVal fc (Str st) => pure st
              x => throw (GenericMsg fc "%foreign calling convention must evaluate to a String (\{ show x })")

-- If it's declared as externally defined, set the definition to
-- ExternFn <arity>, where the arity is assumed to be fixed (i.e.
-- not dependent on any of the arguments)
-- Similarly set foreign definitions.
initDef : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          {auto dl : Ref DLY DelayedElabs} ->
          {auto s : Ref Syn SyntaxInfo} ->
          {auto o : Ref ROpts REPLOpts} ->
          FC -> Name -> Env Term vars -> Term vars -> List FnOpt -> Core Def
initDef fc n env ty []
    = pure None
initDef fc n env ty (ExternFn :: opts)
    = do defs <- get Ctxt
         a <- getArity defs env ty
         pure (ExternDef a)
initDef fc n env ty (ForeignFn cs :: opts)
    = do defs <- get Ctxt
         a <- getArity defs env ty
         cs' <- traverse getFnString cs
         pure (ForeignDef a cs')
initDef fc n env ty (_ :: opts) = initDef fc n env ty opts

checkForShadowing : (env : SortedMap Ident FC) -> RawImp -> SortedMap Ident (FC, FC)
checkForShadowing env (IPi fc _ _ nm argTy retTy)
    = do let argShadowing = checkForShadowing empty argTy
         let retShadowing =
            case nm of
              (Just (UN (Basic name))) =>
                case lookup name env of
                  Just origFc => insert name (origFc, fc) $ checkForShadowing env retTy
                  Nothing => checkForShadowing (insert name fc env) retTy
              _ => checkForShadowing env retTy
         argShadowing `mergeLeft` retShadowing
checkForShadowing env _ = empty

||| The entry of the definition a nested function was declared in
||| elaborating, which its name holds; none for a name of any other kind.
outerOf : Name -> Maybe Int
outerOf (NS _ n) = outerOf n
outerOf (Nested (outer, _) _) = Just outer
outerOf _ = Nothing

||| The entry of a name to be defined, refused where it is defined already.
export
undefinedEntry : {auto c : Ref Ctxt Defs} -> FC -> Name -> Core Int
undefinedEntry fc n
    = do idx <- resolveName n
         defs <- get Ctxt
         Nothing <- lookupCtxtExact (Resolved idx) (gamma defs)
              | Just gdef => throw (AlreadyDefined fc n)
         pure idx

||| Record a warning for each argument of a type as written whose name hides
||| an earlier one's.
export
warnShadowing : {auto c : Ref Ctxt Defs} -> FC -> RawImp -> Core ()
warnShadowing fc ty
    = when (showShadowingWarning !getSession) $
         whenJust (fromList $ map (\ (n, at) => (n.text, at)) $ sortBy (\x, y => contentOrder (fst x) (fst y))
                     $ SortedMap.toList $ checkForShadowing empty ty)
             $ recordWarning . ShadowingLocalBindings fc

||| Declares a name at a type already checked, over the arguments in `env`.
||| `locals` is the scope the declaration stands in.
export
declareType : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              (locals : Scope) -> List ElabOpt -> FC -> (tfc : FC) ->
              RigCount -> Visibility -> List FnOpt ->
              Name -> (entry : Int) -> Env Term vars -> Term vars -> Core ()
declareType locals eopts fc tfc rig vis opts n idx env ty
    = do logTermNF "declare.type" 3 ("Type of " ++ show n) Env.empty (abstractFullEnvType tfc env ty)

         def <- initDef fc n env ty opts
         let fullty = abstractFullEnvType tfc env ty

         erased <- findErased fullty

         -- A function a local block (`where`, a local definition) declares
         -- is a block of the definition elaborated around it, whose entry
         -- its name holds (`Nested`).
         belonging <- case outerOf n of
                           Just outer => BlockOf <$> blockOwner outer
                           Nothing => pure OwnDefinition
         -- The default totality holds unless an option states another.
         tot <- getDefaultTotalityOption
         ignore $ addDef (Resolved idx)
                ({ eraseArgs := erased,
                   flags := if any isTotalityReq opts then [] else [SetTotal tot],
                   belongsTo := belonging }
                 (newDef fc n rig locals fullty (specified vis) def))
         -- Flag it as checked, because we're going to check the clauses
         -- from the top level.
         -- But, if it's a case block, it'll be checked as part of the top
         -- level check so don't set the flag.
         unless (InCase `elem` eopts) $ setLinearCheck idx True

         log "declare.type" 2 $ "Setting options for " ++ show n ++ ": " ++ show opts
         let name = Resolved idx
         traverse_ (processFnOpt fc (isNothing (outerOf n)) name) opts
         -- A function the evaluator computes on the counts of closed
         -- naturals is one by its full name, flagged once, where its type
         -- is declared, with the constructors its value is built of, named
         -- as the context names them there, where the Prelude defines them.
         -- Require the declaring module to be loaded with Prelude enabled
         -- and every constructor name to resolve to a real definition.
         whenJust (naturalOperationNamed n) $ \op =>
           do defs <- get Ctxt
              when (not defs.options.session.noprelude) $
                do built <- traverseConstructors Core.pure Core.(<*>) (resolved (gamma defs)) (writtenConstructors (operationValued op))
                   let isResolved : Name -> Bool
                       isResolved (Resolved _) = True
                       isResolved _ = False
                       allResolved : {v : _} -> ValueConstructors v -> Bool
                       allResolved (NaturalOf z s) = isResolved z && isResolved s
                       allResolved (TruthOf f t) = isResolved f && isResolved t
                       allResolved (OrderingOf lt eq gt) = isResolved lt && isResolved eq && isResolved gt
                       allResolved IntegerOf = True
                   when (allResolved built) $
                     setFlag fc name (NaturalPrimitive (op ** built))

         traverse_ addToSave (keys (getMetas ty))
         addToSave n
         log "declare.type" 10 $ "Saving from " ++ show n ++ ": " ++ show (keys (getMetas ty))

export
processType : {vars : _} ->
              {auto c : Ref Ctxt Defs} ->
              {auto u : Ref UST UState} ->
              {auto dl : Ref DLY DelayedElabs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              List ElabOpt -> NestedNames vars -> Env Term vars ->
              FC -> RigCount -> Visibility ->
              List FnOpt -> ImpTy -> Core ()
processType {vars} eopts nest env fc rig vis opts ty_raw
    = do n <- inCurrentNS ty_raw.tyName.val

         log "declare.type" 1 $ "Processing " ++ show n
         log "declare.type" 5 $ unwords ["Checking type decl:", show rig, show n, ":", show ty_raw]
         idx <- undefinedEntry fc n

         u <- uniVar fc
         ty <-
             wrapErrorC eopts (InType fc n) $
                   checkTerm idx InType (HolesOkay :: eopts) nest env
                             (IBindHere fc (PI erased) ty_raw.val)
                             (gType fc u)
         declareType vars eopts fc ty_raw.fc rig vis opts n idx env ty
         warnShadowing fc ty_raw.val
