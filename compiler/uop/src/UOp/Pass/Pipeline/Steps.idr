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
import UOp.Wire
import UOp.WireProofs

%default total

public export
findFn : String -> UIRModule -> Tested FnGraph
findFn nm m = maybe (Left (Broken ("missing function " ++ nm))) Right (find (\fg => fg.fnName == nm) m.fns)

export
entryGraph : UIRModule -> Tested FnGraph
entryGraph m = maybe (Left (Broken ("missing entry " ++ show m.entry))) Right (find (\fg => fg.fnId == m.entry) m.fns)

export
(.entryName) : UIRModule -> String
(.entryName) m = either (const "no entry") (.fnName) (entryGraph m)

export
roundTrip : String -> Phase -> UIRModule -> Tested (UIRModule, String)
roundTrip label ph m = do
  (written, _) <- assertOk (label ++ " numbering") (numbered m)
  Because _ <- assertOk (label ++ " codec proof") (wireModuleRoundtrip written)
  decoded <- assertOk (label ++ " decode") (decodeModule (encodeModule written))
  _ <- assertOk (label ++ " linkage") (checkLinked ph noImports decoded)
  msg <- assertEq label True (decoded == written)
  Right (decoded, msg)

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
  suspend <- finishProgram src arrays view
  promote <- suspend ()
  layout <- promote ()
  allocate <- layout ()
  reuse <- allocate ()
  tail <- reuse ()
  frame <- tail ()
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
  input <- assertOk "tail input" (checkLinked PhPostMemory noImports m)
  _ <- assertOk "tail input credits" (verifyModulePerceus layouts m input)
  (ext, stats, _) <- assertOk "tail workers" (runTailPassWithNotes OptNotesOff layouts m)
  let out = extendedModule m ext
  linked <- assertOk "tail linkage" (checkExtension UpgradeTRMC noImports m input ext)
  _ <- assertOk "tail credits" (verifySpecializations layouts out linked)
  Right (out, stats)

export
probeSimplify : (hw : HwTarget) -> (m : UIRModule) -> Tested (Simplified hw OptNotesOff m)
probeSimplify hw m = do
  _ <- assertOk "rewrite input" (checkLinked PhPostArrays noImports m)
  done <- assertOk "simplify" (simplifyAfterArrays hw OptNotesOff m)
  _ <- assertOk "rewritten bodies" (checkLinked PhPostArrays noImports done.simplified)
  Right done

export
rewriteEntry : UIRModule -> Tested (UIRModule, FnGraph, RewriteStats, ScalarSplitStats)
rewriteEntry m = do
  done <- probeSimplify targetAppleM6 m
  first <- entryGraph done.simplified
  Right (done.simplified, first, done.rewriteStats, done.splitStats)
