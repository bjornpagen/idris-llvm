-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| The checker's one answer to whether a constructor can build a value of a
||| type (`Host.constructorFit`), which the frontend reads where it decides
||| which constructors a match on a value of that type must handle: Sel.idr,
||| built by the checker, fitted to `Sel A`, the type of `probe`'s argument.
||| `SA` builds one; `SB`'s return type, `Sel B`, puts at the index a
||| constructor no value of `Sel A` holds there, so it conflicts.
module Main

import Core.Context
import Core.Core
import Core.Coverage
import Core.Directory
import Core.Env
import Core.InitPrimitives
import Core.Normalise.Decoded
import Core.Options
import Idris.Host
import Idris.ModTree
import Idris.REPL.Opts
import Idris.Syntax
import Libraries.Data.IntMap

import Data.DPair

||| A name of module Sel, by its text.
inSel : {auto c : Ref Ctxt Defs} -> String -> Core Name
inSel n = pure (NS !(internNamespace "Sel") (UN !(internUserName n)))

||| What the fit of a constructor to the type says, as one line.
said : String -> Fit vars -> String
said con Conflicts = con ++ ": conflicts with Sel A"
said con (Fits _ _ _) = con ++ ": fits Sel A"

fit : {auto c : Ref Ctxt Defs} -> {auto s : Ref Syn SyntaxInfo} -> {auto o : Ref ROpts REPLOpts} ->
      Core ()
fit = do
  setWorkingDir "."
  setSession ({ noprelude := True } !getSession)
  Reloaded _ <- host.buildMain !(ctxtPathToNS "Sel.idr") "Sel.idr"
    | NotBuilt _ => coreLift (putStrLn "Sel.idr: not built")
  defs <- get Ctxt
  Just probe <- lookupCtxtExact !(inSel "probe") (gamma defs)
    | Nothing => coreLift (putStrLn "probe: not defined")
  let Bind _ _ (Pi _ _ _ argType) _ = probe.type
    | _ => coreLift (putStrLn "probe: its type is no function's")
  Element fz _ <- frozenFrom IntMap.empty
  for_ ["SA", "SB"] $ \con =>
    do f <- host.constructorFit fz [] NoBinders argType !(inSel con)
       coreLift (putStrLn (said con f))

main : IO ()
main = coreRun run (\_ => putStrLn "the checker failed") pure
  where
    run : Core ()
    run = do
      c <- newRef Ctxt !initDefs
      s <- newRef Syn initSyntax
      o <- newRef ROpts (defaultOpts NoneLvl)
      addPrimitives
      catch fit (\err => do text <- host.errorText err
                            coreLift (putStrLn text))
