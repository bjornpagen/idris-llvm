-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Observe checked subjects. Local stage probes return data for the evaluator,
||| never a revision, a source authorization or an emission image.
module UOp.Pass.Pipeline.Steps

import Data.List
import UOp.Arena
import UOp.Check
import UOp.ExtSym
import UOp.Op
import UOp.Pass.Body
import UOp.Pass.Carrier
import UOp.Pass.ExpandReuse
import UOp.Pass.Layout
import UOp.Pass.Perceus
import UOp.Pass.Pipeline
import UOp.Pass.Rewrite
import UOp.Pass.Sweep
import UOp.Pass.Tail
import UOp.TargetProofs

%default total

public export
findFn : String -> UIRModule -> Tested FnGraph
findFn nm m = maybe (Left (Broken ("missing function " ++ nm))) Right (find (\fg => fg.fnName == nm) m.fns)

export
(.entryName) : UIRModule -> String
(.entryName) m = maybe "no entry" (.fnName) (find (\fg => fg.fnId == m.entry) m.fns)

export
fixture : ImageKind -> String -> UIRModule -> Tested (Subject UOp.TargetProofs.targetAppleM6 UOp.ExtSym.noImports)
fixture image label m = do
  input <- assertOk label (verifyModule PhPreDefunc noImports m)
  Right (Optimize input image True label)

export
observe : OptNotesConfig -> (src : Subject UOp.TargetProofs.targetAppleM6 UOp.ExtSym.noImports) ->
          (VerifiedModule PhPostTRMC UOp.ExtSym.noImports ->
           PipelineResult UOp.ExtSym.noImports UOp.TargetProofs.targetAppleM6 src -> a) ->
          Either PipelineError a
observe cfg src view = do
  arrays <- prepareArrays cfg targetAppleM6 noImports src
  allocate <- finishProgram src arrays view
  frame <- allocate ()
  frame ()

export
probeMemory : UIRModule -> Tested (UIRModule, MemoryStats)
probeMemory m = do
  _ <- assertOk "allocation input" (checkLinked PhPostArrays noImports m)
  let d = observeCalls m
      layouts = computeLayouts m targetAppleM6
  (rows, stats, _) <- assertOk "allocation" (allocateRowsWithNotes noImports OptNotesOff (const False) layouts d)
  let out = ownedGraph d rows
  linked <- assertOk "allocated bodies" (checkLinked PhPostMemory noImports out)
  _ <- assertOk "uniqueness" (checkUniquenessPromises out linked)
  _ <- assertOk "credits" (verifyModulePerceus layouts out linked)
  Right (out, stats)

export
probeTail : LayoutTable -> UIRModule -> Tested (UIRModule, TailStats)
probeTail layouts m = do
  _ <- assertOk "tail input" (checkLinked PhPostMemory noImports m)
  (rows, end, stats, _) <- assertOk "tail workers" (runTailPassWithNotes OptNotesOff layouts m)
  let out = loopGraph m end rows
  linked <- assertOk "tail linkage" (checkLinked PhPostTRMC noImports out)
  _ <- assertOk "tail credits" (verifySpecializations layouts out linked)
  Right (out, stats)

export
probeSimplify : (hw : HwTarget) -> (m : UIRModule) -> Tested (Simplified hw OptNotesOff m)
probeSimplify hw m = do
  _ <- assertOk "rewrite input" (checkLinked PhPostArrays noImports m)
  done <- assertOk "simplify" (simplifyAfterArrays hw OptNotesOff m)
  _ <- assertOk "rewritten bodies" (checkLinked PhPostArrays noImports done.simplified)
  Right done
