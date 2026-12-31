-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
module TTImp.ProcessDecls

import Core.Directory
import Core.Env
import Core.Termination
import Core.Unify
import Core.UnifyState

import Data.List1

import Idris.Error
import Idris.Syntax

import TTImp.BindImplicits
import TTImp.Elab.Check
import TTImp.ProcessBuiltin
import TTImp.ProcessData
import TTImp.ProcessDef
import TTImp.ProcessParams
import TTImp.ProcessRecord
import TTImp.ProcessTransform
import TTImp.ProcessType
import TTImp.TTImp

import TTImp.ProcessDecls.Totality

%default covering

processFailing :
  {vars : _} ->
  {auto c : Ref Ctxt Defs} ->
  {auto u : Ref UST UState} ->
  {auto dl : Ref DLY DelayedElabs} ->
  {auto s : Ref Syn SyntaxInfo} ->
  List ElabOpt ->
  NestedNames vars -> Env Term vars ->
  FC -> Maybe String ->  List ImpDecl -> Core ()
processFailing eopts nest env fc mmsg decls
    = do -- We expect the block to fail, and whatever it does, what it
         -- introduced is discarded once we leave it: its elaboration is a
         -- trial, always taken back, which gives the error the file is to
         -- report, where the block did not fail or failed with another error
         -- than the expected one.
         tried <- speculate [dl, s] $ do
              e :: es <- catch blockErrors (\err => pure [err])
                | [] => pure (Just (FailingDidNotFail fc))
              wrongFailure fc mmsg (e ::: es)
         whenJust !(given tried) throw
  where
    blockErrors : Core (List Error)
    blockErrors
        = do -- What the file left unsolved before the block is not its failure
             update UST { delayedHoles := [], pendingQtt := [] }
             Gave judged end <- speculate [] (catch (Right <$> judge) (pure . Left))
                  | Threw err => throw err
             -- Nor is what the totality check already found wrong in it: the
             -- file as it was is judged where the block is taken back.
             before <- case judged of
                            Right (_ :: _) => given !(speculate [] getTotalityErrors)
                            _ => pure []
             adopt [] end
             after <- either throw pure judged
             case after \\ before of
                  -- It had better have left holes unsolved
                  [] => toList <$> checkDelayedHoles
                  errs => pure errs
      where
        judge : Core (List Error)
        judge = traverse_ (processDecl eopts nest env) decls *> drainAllPendingQtt *> getTotalityErrors

-- Implemented in Idris.Desugar, which makes every pragma and sees the
-- interface and implementation elaborators, above this module
export
processPragma : {vars : _} ->
                {auto c : Ref Ctxt Defs} ->
                {auto u : Ref UST UState} ->
                {auto dl : Ref DLY DelayedElabs} ->
                {auto s : Ref Syn SyntaxInfo} ->
                FC -> NestedNames vars -> Env Term vars -> Pragma -> Core ()

-- Implements processDecl, declared in TTImp.Elab.Check
process : {vars : _} ->
          {auto c : Ref Ctxt Defs} ->
          {auto u : Ref UST UState} ->
          {auto dl : Ref DLY DelayedElabs} ->
          {auto s : Ref Syn SyntaxInfo} ->
          List ElabOpt ->
          NestedNames vars -> Env Term vars -> ImpDecl -> Core ()
process eopts nest env (IClaim dat@(MkFCVal fc (MkIClaimData rig vis opts ty)))
    = processType eopts nest env dat.fc rig vis opts ty
process eopts nest env (IData fc vis mbtot ddef)
    = processData eopts nest env fc vis mbtot ddef
process eopts nest env (IDef fc fname def)
    = processDef eopts nest env fc fname def
process eopts nest env (IParameters fc ps decls)
    = processParams nest env fc (forget ps) decls
process eopts nest env (IRecord fc ns vis mbtot rec)
    = processRecord eopts nest env ns vis mbtot rec
process eopts nest env (IFail fc msg decls)
    = processFailing eopts nest env fc msg decls
process eopts nest env (INamespace fc ns decls)
    = withExtendedNS ns $
         traverse_ (processDecl eopts nest env) decls
process eopts nest env (ITransform fc n lhs rhs)
    = processTransform eopts nest env fc n lhs rhs
process eopts nest env (IPragma fc _ p)
    = processPragma fc nest env p
process eopts nest env (ILog _)
    = pure ()
process eopts nest env (IBuiltin fc type name)
    = processBuiltin fc type name

TTImp.Elab.Check.processDecl = process

export
processDecls : {vars : _} ->
               {auto c : Ref Ctxt Defs} ->
               {auto u : Ref UST UState} ->
               {auto dl : Ref DLY DelayedElabs} ->
               {auto s : Ref Syn SyntaxInfo} ->
               NestedNames vars -> Env Term vars -> List ImpDecl -> Core ()
processDecls nest env decls = traverse_ (processDecl [] nest env) decls
