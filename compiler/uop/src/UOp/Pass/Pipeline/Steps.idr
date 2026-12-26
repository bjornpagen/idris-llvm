-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| One scheduled step at a time, for tests alone. The pipeline package
||| leaves this module out, so nothing it ships can hand over its work.
module UOp.Pass.Pipeline.Steps

import Data.List
import UOp.Arena
import UOp.Check
import UOp.ExtSym
import UOp.Op
import UOp.Pass
import UOp.Pass.Demand
import UOp.Pass.ExpandReuse
import UOp.Pass.Inline
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Perceus
import UOp.Pass.ProfileHints
import UOp.Pass.Rewrite
import UOp.Pass.SoAUnbox
import UOp.Pass.StaticPromote
import UOp.Pass.Tail
import UOp.Pass.Transition
import UOp.TargetProofs

%default total

public export
findFn : String -> UIRModule -> Tested FnGraph
findFn nm m = maybe (Left (Broken ("missing function " ++ nm))) Right (find (\fg => fg.fnName == nm) m.fns)

export
(.entryName) : UIRModule -> String
(.entryName) m = maybe "no entry" (.fnName) (find (\fg => fg.fnId == m.entry) m.fns)

||| Run a pass between two admissions of a program whose entry keeps its name.
export
through : (ph : Phase) -> (VerifiedModule ph UOp.ExtSym.noImports -> (UIRModule, stats)) -> UIRModule -> Tested (UIRModule, FnGraph, stats)
through ph pass m = do
  input <- assertOk ("input of " ++ m.entryName) (verifyModule ph noImports m)
  let (out, stats) = pass input
  _ <- assertOk ("output of " ++ m.entryName) (verifyModule ph noImports out)
  map (\entry => (out, entry, stats)) (findFn m.entryName out)

export
checkedEntry : UIRModule -> Tested FnGraph
checkedEntry m = assertOk ("verify @" ++ m.entryName) (verifyModule PhPostDefunc noImports m) *> findFn m.entryName m

-- The production loop, and the program it keeps from before a copied body.
export
refined : UIRModule -> Tested ((UIRModule, FnGraph, InlineStats), Maybe UIRModule)
refined m = do
  _ <- assertOk ("input @" ++ m.entryName) (verifyModule PhPreDefunc noImports m)
  closed <- assertOk "open closed input" (openProgram PhPostDefunc noImports m)
  linked <- assertOk "verify closed input" (linkProgram closed)
  done <- assertOk "inline" (runInlining OptNotesOff emptyProfileHints noImports (Begin StartInline (OptNotesOff, emptyProfileHints) closed) linked)
  kept <- assertOk "keep the uncopied program" (beforeRetained noImports (Begin PinOriginal () done))
  let (out ** _) = done.inlinedModule
  entry <- checkedEntry out
  Right ((out, entry, done.inlinedStats), map fst kept)

export
transitions : (m : VerifiedModule PhPostDefunc UOp.ExtSym.noImports) -> Either VerifyError (BodyRevision (\_ => ()) m.mod.fns)
transitions m = optimizeTransitions (Begin (TransitionsAt SelectedPath) () m)

export
columns : (m : VerifiedModule PhPostDefunc UOp.ExtSym.noImports) -> Unboxed m
columns m = runSoAUnbox (Begin (ColumnsAt SelectedPath) () m)

export
unboxed : UIRModule -> Tested (UIRModule, FnGraph, SoAStats)
unboxed = through PhPostDefunc (\m => let done = columns m in (unboxedModule done, unboxedStats done))

export
rewritten : (hw : HwTarget) -> (m : VerifiedModule PhPostArrays UOp.ExtSym.noImports) -> Simplified hw OptNotesOff m.mod
rewritten hw m = simplifyAfterArrays hw OptNotesOff (Begin (SimplifyAt SelectedPath) (hw, OptNotesOff) m)

export
simplified : HwTarget -> UIRModule -> Tested (UIRModule, FnGraph, RewriteStats, ScalarSplitStats)
simplified hw = through PhPostArrays $ \m => let done = rewritten hw m in (done.simplified, done.rewriteStats, done.splitStats)

export
promoted : (m : UIRModule) -> LinkedProof PhPostArrays UOp.ExtSym.noImports m -> Either VerifyError (Promotion UOp.ExtSym.noImports m)
promoted m = runStaticPromotion (Begin (PromoteAt SelectedPath) noImports m)

||| Linked memory that pays every credit.
owned : LayoutTable -> (m : UIRModule) -> Tested (LinkedProof PhPostMemory UOp.ExtSym.noImports m)
owned table m = do
  linked <- assertOk "check lowered graph" (checkLinked PhPostMemory noImports m)
  linked <$ assertOk "check ownership" (verifyModulePerceus table m linked)

export
placed : UIRModule -> Tested (UIRModule, MemoryStats)
placed m = do
  let demands = observeCalls m
      table = computeLayouts m targetAppleM6
      every = the (FnId -> Bool) (const False)
  linked <- assertOk ("input of " ++ m.entryName) (checkLinked PhPostArrays noImports (demandProgram demands))
  let (out, stats) = memoryOutput (allocateRowsWithNotes OptNotesOff every table (Begin (MemoryAt (Allocate SelectedPath)) (OptNotesOff, every, table) demands) linked)
  (out, stats) <$ owned table out

||| The tail lowering of a program whose memory is linked and paid.
export
tailed : LayoutTable -> UIRModule -> Tested (UIRModule, TailStats)
tailed table m = do
  linked <- owned table m
  let (out, stats, _) = tailOutput (runTailPassWithNotes OptNotesOff table (Begin TailAt (OptNotesOff, table) (MkVerifiedModule m linked)))
  (out, stats) <$ assertOk ("tails of " ++ m.entryName) (verifyModule PhPostTRMC noImports out)
