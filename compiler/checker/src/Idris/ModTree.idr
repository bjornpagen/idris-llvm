-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
||| Unified module checking facade delegating every CLI, package, and editor
||| workflow to the single `Idris.Snapshot.checkSnapshot` pipeline.
module Idris.ModTree

import Core.Binary
import Core.Directory
import Core.InitPrimitives
import Core.UnifyState

import Idris.ProcessIdr
import Idris.REPL.Common
import public Idris.Snapshot
import Idris.Syntax

import Data.List
import Data.Maybe
import Typecomb.Core.Cursor

%default covering

public export
record CheckedSource where
  constructor MkCheckedSource
  dependencies : List String
  declarations : List (Name, FC)
  reload : Core ()

||| Check an editor buffer without publishing a TTC to disk or reloading the root.
||| Uses the same snapshot resolver, dependency walk, KT128 reuse policy, and
||| diagnostic lifecycle as `buildAll` and `buildMain`.
export
checkSource : {auto c : Ref Ctxt Defs} ->
              {auto s : Ref Syn SyntaxInfo} ->
              {auto o : Ref ROpts REPLOpts} ->
              Maybe GoalReporter -> ModuleIdent -> String -> SourceBuf -> Core CheckedSource
checkSource reporter name file bytes = do
  ust <- newRef UST initUState
  delayed <- newRef DLY (the DelayedElabs [])
  resetContext
  let snap = singleOverlaySnapshot name file bytes Nothing
      obs  = MkObservableNeeds reporter True True
  res <- checkSnapshot snap PublishSessionOnly obs noMemoryCache (Just name) [(name, Just file)]
  pure (MkCheckedSource res.dependencies res.declarations res.reload)

||| Check every declared root in one snapshot walk, publishing verified TTCs
||| atomically to disk under KT128 content build keys.
export
buildAll : {auto c : Ref Ctxt Defs} ->
           {auto s : Ref Syn SyntaxInfo} ->
           {auto o : Ref ROpts REPLOpts} ->
           List (ModuleIdent, String) -> Core ()
buildAll roots = do
  let snap = emptySnapshot Nothing
      obs  = MkObservableNeeds Nothing False True
  ignore (checkSnapshot snap PublishDisk obs noMemoryCache Nothing (map (\(m, f) => (m, Just f)) roots))

||| Check every declared module and reload only the entry point for lowering,
||| even when the last module checked was unrelated to the program.
export
buildMain : {auto c : Ref Ctxt Defs} ->
            {auto s : Ref Syn SyntaxInfo} ->
            {auto o : Ref ROpts REPLOpts} ->
            ModuleIdent -> String -> List (ModuleIdent, String) -> Core ()
buildMain entry file others = do
  u <- newRef UST initUState
  dl <- newRef DLY (the DelayedElabs [])
  resetContext
  let snap = emptySnapshot Nothing
      obs  = MkObservableNeeds Nothing False True
      allRoots = map (\(m, f) => (m, Just f)) ((entry, file) :: others)
  res <- checkSnapshot snap PublishDisk obs noMemoryCache (Just entry) allRoots
  res.reload
