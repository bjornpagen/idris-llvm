-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| What can stop a command. The stage that fails names the cause with its
||| data, and only the command line turns it into text.
module UOp.Emit.Error

import Concurrent.Process
import public Control.Monad.Either
import Data.List1
import Data.String
import System
import System.File
import UOp.Arena
import UOp.Contract
import UOp.ExtSym
import UOp.Pass.Pipeline
import Front.Request
import UOp.Rust
import UOp.TargetProofs
import UOp.Types

%default total

||| Closed wasm64 freestanding boundary refusal causes.
public export
data WasmRefusal
  = RefUnsupportedWireTy Ty
  | RefCompositeWireTy
  | RefTypeMismatch Ty Ty
  | RefExpectedSum Ty
  | RefExpectedTaggedEither
  | RefMissingLibraryRoot
  | RefContractArityMismatch
  | RefNativeRustImport String
  | RefUnavailableBuiltin BuiltinSym
  | RefCafLifetime
  | RefResidualMemoDelay
  | RefResidualMemoForce
  | RefResidualMemoValue
  | RefMissingType
  | RefMissingCtorField
  | RefCtorArityMismatch
  | RefMissingLayout
  | RefCtorCountMismatch
  | RefInconsistentShape

public export
Show WasmRefusal where
  show (RefUnsupportedWireTy t)  = "unsupported wire type " ++ show t
  show RefCompositeWireTy        = "composite wire type"
  show (RefTypeMismatch exp got) = "contract expects " ++ show exp ++ ", operation has " ++ show got
  show (RefExpectedSum t)        = "contract expects a sum, operation has " ++ show t
  show RefExpectedTaggedEither   = "expected a tagged Either result"
  show RefMissingLibraryRoot     = "missing library root"
  show RefContractArityMismatch  = "contract arity mismatch"
  show (RefNativeRustImport nm)  = "native Rust import " ++ nm
  show (RefUnavailableBuiltin s) = "unavailable runtime primitive " ++ symName s
  show RefCafLifetime            = "CAF storage requires the native program lifetime"
  show RefResidualMemoDelay      = "memo delay after closure conversion"
  show RefResidualMemoForce      = "memo force after closure conversion"
  show RefResidualMemoValue      = "memo value after closure conversion"
  show RefMissingType            = "missing type"
  show RefMissingCtorField       = "missing constructor field"
  show RefCtorArityMismatch      = "constructor arity mismatch"
  show RefMissingLayout          = "missing layout"
  show RefCtorCountMismatch      = "constructor count mismatch"
  show RefInconsistentShape      = "inconsistent shape"

||| The name of a file or directory. It is never blank.
export
data FileName : Type where
  Named : String -> FileName

export
fileName : String -> Maybe FileName
fileName text = if trim text == "" then Nothing else Just (Named text)

export
(.text) : FileName -> String
(.text) (Named text) = text

public export
data FileUse
  = OpenRequest String | WriteOutput String | WriteStdout | ReadCopy
  | WriteScratch String | ReadFrames String | ReadReactorStack
  | ReadHostTarget String | WriteOptNotes String

Show FileUse where
  show (OpenRequest path)    = "cannot open input file '" ++ path ++ "': "
  show (WriteOutput path)    = "cannot write '" ++ path ++ "': "
  show WriteStdout           = ""
  show ReadCopy              = "cannot read temp output: "
  show (WriteScratch path)   = "cannot write " ++ path ++ ": "
  show (ReadFrames path)     = "cannot read " ++ path ++ ": "
  show ReadReactorStack      = "missing reactor stack report: "
  show (ReadHostTarget path) = "cannot read host target descriptor " ++ path ++ ": "
  show (WriteOptNotes path)  = "cannot write opt-notes file '" ++ path ++ "': "

public export
data Place = StartDirectory | OutputDirectory | RustDirectory

Show Place where
  show StartDirectory  = "cannot determine working directory"
  show OutputDirectory = "cannot return to the output directory"
  show RustDirectory   = "cannot resolve Rust package directory"

||| Explicit failure while attempting to restore or remove a partially committed output.
public export
data RestoreError
  = RestoreMoveFailed String ToolFailure
  | RestoreReadFailed String FileError
  | RestoreDigestMismatch String
  | RestoreRemoveFailed String FileError

public export
Show RestoreError where
  show (RestoreMoveFailed p e)   = "restore '" ++ p ++ "' failed: " ++ show e
  show (RestoreReadFailed p e)   = "verify restored '" ++ p ++ "' failed: " ++ show e
  show (RestoreDigestMismatch p) = "restored '" ++ p ++ "' digest mismatch"
  show (RestoreRemoveFailed p e) = "remove partial '" ++ p ++ "' failed: " ++ show e

public export
data CompileError
  = MiddleEnd PipelineError | BrokenGraph AdmitError
  | CheckerFailed ExitCode String
  | StaleRequest String
  | FileFailed FileUse FileError | NotWritable String RequestError | NoPlace Place | NoSpace Int | OutputIsDirectory String
  | ToolFailed ToolFailure | BadBudget BudgetError | NoBudget | BadCache
  | NoLinkBudget | NoLinkFlags
  | UnreadReport String | UnreadFrames String String | CutFrames String | UnownedFrame String
  | UnownedObjectSymbols String (List String) | BadArchive String String
  | MissingFrameReceipt String
  | BadReactorStack | StackCycle String | StackMoved
  | EmptyUnits Nat Nat | WrongUnits | TracyNeedsDarwin | WrongImage | MetalElsewhere | PtxElsewhere
  | CheckedWasm | WasmContract ContractError | WasmRefused String WasmRefusal
  | UnknownHost String String | RuntimeTargetMismatch ConcreteTarget ConcreteTarget | MissingBinding String
  | MissingArtifact String | ArtifactWriteFailed String
  | PublishRollbackFailed CompileError (List1 RestoreError)
  | BadRustReceipt | BadRustPackage RustDecodeError | RustChanged String | RustConflict ExtSymError

export
Show CompileError where
  show (CheckerFailed _ text) = text
  show (MiddleEnd e)          = "middle-end failed: " ++ show e
  show (BrokenGraph e)        = show e
  show (StaleRequest path)    = "request differs from the current checked translation: " ++ path
  show (FileFailed use e)     = show use ++ show e
  show (NotWritable path e)   = "cannot write " ++ path ++ ": " ++ show e
  show (NoPlace place)        = show place
  show (NoSpace n)            = "failed to allocate " ++ show n ++ "-byte output buffer"
  show (OutputIsDirectory p)  = "output is a directory: " ++ p
  show (ToolFailed e)         = show e
  show (BadBudget e)          = show e
  show NoBudget               = "missing tool process budget request"
  show BadCache               = "cannot allocate the selected linker cache"
  show NoLinkBudget           = "native link flags require --tool-processes=N"
  show NoLinkFlags            = "unsupported link flags for this target or process request"
  show (UnreadReport line)    = "cannot read LLVM's report: stack frame size (" ++ line
  show (UnreadFrames path l)  = "cannot read the stack-size report for " ++ path ++ " at " ++ l
  show (CutFrames path)       = "cannot read the stack-size report for " ++ path ++ " at its end"
  show (UnownedFrame fn)      = "internal error: no function in the stack plan owns the frame of " ++ fn
  show (UnownedObjectSymbols path syms) = "unowned code symbols in " ++ path ++ ": " ++ unwords syms
  show (BadArchive path msg)  = "invalid archive " ++ path ++ ": " ++ msg
  show (MissingFrameReceipt p) = "missing frame receipt for " ++ p
  show BadReactorStack        = "invalid reactor stack report"
  show (StackCycle fn)        = "unbounded native stack cycle through " ++ fn
  show StackMoved             = "stack plan changed while linking"
  show (EmptyUnits n most)    = "--cgu=" ++ show n ++ " exceeds the nonempty units of this program: " ++ show most
  show TracyNeedsDarwin       = "--tracy requires an arm64 macOS target"
  show WrongUnits             = "invalid code generation unit count"
  show WrongImage             = "target cannot emit this product"
  show MetalElsewhere         = "Metal emission is handled by UOp.Emit.Metal (use --emit=llvm/obj/asm/exe here)"
  show PtxElsewhere           = "PTX emission is handled by UOp.Emit.PTX (use --emit=llvm/obj/asm/exe here)"
  show CheckedWasm            = "the native checked runtime cannot be linked into wasm64"
  show (WasmContract e)       = show e
  show (WasmRefused fn why)   =
    "unsupported (wasm): " ++ show why ++ "\n  where: " ++ fn
    ++ "\n  why: wasm\n  guidance: use a closed data type with freestanding operations"
  show (UnknownHost path txt) = "unrecognized host target descriptor in " ++ path ++ ": " ++ txt
  show (RuntimeTargetMismatch want got) =
    "runtime target mismatch: requested " ++ targetName want ++ ", runtime built for " ++ targetName got
  show (MissingBinding key)   = "supply an absolute path for " ++ key
  show (MissingArtifact p)    = "missing required runtime/output artifact: " ++ p
  show (ArtifactWriteFailed p) = "final artifact write verification failed: " ++ p
  show (PublishRollbackFailed cause errs) =
    show cause ++ "; rollback failed: " ++ joinBy "; " (map show (forget errs))
  show BadRustReceipt         = "invalid Rust package binding receipt"
  show (BadRustPackage e)     = show e
  show (RustChanged dir)      = "Rust package contract changed at " ++ dir
  show (RustConflict e)       = show e

||| Whether an option's value was the next word or followed its `=`.
public export
data ValuePlace = After String | Beside String

Show ValuePlace where
  show (After option)  = "after " ++ option
  show (Beside option) = "for " ++ option ++ "="

||| What is wrong with the words of a command.
public export
data UsageError
  = UnknownOption String | UnknownEmit String | UnknownTarget String
  | BadUnits String | BadProcesses BudgetError | RepeatedProcesses | ProcessesUnused | TracyNeedsLink
  | MissingValue String | EmptyPath ValuePlace
  | NoInput | ManyInputs | ManyActions | PackageFile | PackageTarget | InspectionOutput
  | SaveAndRequest | SavePath | RequestPath | RequestSource

export
Show UsageError where
  show (UnknownOption option) = "unknown option: " ++ option
  show (UnknownEmit kind)     = "unknown emit kind: " ++ kind
  show (UnknownTarget target) = "unknown target: " ++ target
  show (BadUnits count)       = "invalid --cgu value: " ++ count ++ " (expected positive integer)"
  show (BadProcesses e)       = show e
  show RepeatedProcesses      = "duplicate --tool-processes"
  show TracyNeedsLink         = "--tracy requires a native executable"
  show ProcessesUnused        = "--tool-processes requires a native link"
  show (MissingValue option)  = "missing argument after " ++ option
  show (EmptyPath place)      = "empty path " ++ show place
  show NoInput                = "expected an Idris source file (try --help)"
  show ManyInputs             = "multiple input files specified"
  show ManyActions            = "select exactly one checking, compilation or package action"
  show PackageFile            = "a package action takes only a package file"
  show PackageTarget          = "package executables require a native CPU target"
  show InspectionOutput       = "checking and interface queries do not write output files"
  show SaveAndRequest         = "select one request operation"
  show SavePath               = "a request requires a distinct file path"
  show RequestPath            = "--emit=request requires -o <path>"
  show RequestSource          = "supply the Idris source and --replay-request=<path> to revalidate a capture"

||| A step of a build. The first failure ends it.
public export
Build : Type -> Type
Build = EitherT CompileError IO

export
onFile : FileUse -> IO (Either FileError a) -> Build a
onFile use = MkEitherT . map (mapFst (FileFailed use))
