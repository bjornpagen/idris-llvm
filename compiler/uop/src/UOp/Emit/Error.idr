-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| What can stop a command. The stage that fails names the cause with its
||| data, and only the command line turns it into text.
module UOp.Emit.Error

import Concurrent.Process
import public Control.Monad.Either
import Data.String
import System.File
import UOp.Arena
import UOp.Contract
import UOp.ExtSym
import UOp.Pass.Pipeline
import UOp.Request
import UOp.Rust
import UOp.Types
import UOp.Wire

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
  = OpenRequest String | WriteRequest String | WriteOutput String | WriteStdout | ReadCopy
  | WriteScratch String | ReadFrames String | ReadReactorStack
  | ReadHostTarget String | ReadProfile String | WriteOptNotes String

Show FileUse where
  show (OpenRequest path)    = "cannot open input file '" ++ path ++ "': "
  show (WriteRequest path)   = "failed writing " ++ path ++ ": "
  show (WriteOutput path)    = "cannot write '" ++ path ++ "': "
  show WriteStdout           = ""
  show ReadCopy              = "cannot read temp output: "
  show (WriteScratch path)   = "cannot write " ++ path ++ ": "
  show (ReadFrames path)     = "cannot read " ++ path ++ ": "
  show ReadReactorStack      = "missing reactor stack report: "
  show (ReadHostTarget path) = "cannot read host target descriptor " ++ path ++ ": "
  show (ReadProfile path)    = "cannot read profile file '" ++ path ++ "': "
  show (WriteOptNotes path)  = "cannot write opt-notes file '" ++ path ++ "': "

public export
data Place = StartDirectory | OutputDirectory | RustDirectory

Show Place where
  show StartDirectory  = "cannot determine working directory"
  show OutputDirectory = "cannot return to the output directory"
  show RustDirectory   = "cannot resolve Rust package directory"

public export
data CompileError
  = MiddleEnd PipelineError | BrokenGraph AdmitError
  | BadRequest RequestError | NotAdmitted AdmitError
  | FileFailed FileUse FileError | NotWritable String WireError | NoPlace Place | NoSpace Int | OutputIsDirectory String
  | ToolFailed ToolFailure | BadBudget BudgetError | NoBudget | BadFingerprints
  | NoLinkBudget | NoLinkFlags
  | UnreadReport String | UnreadFrames String String | CutFrames String | UnownedFrame String
  | BadReactorStack | StackCycle String | StackMoved
  | UnitLimit Nat | EmptyUnits | WrongUnits | MetalElsewhere | PtxElsewhere
  | CheckedWasm | WasmContract ContractError | WasmRefused String WasmRefusal
  | UnknownHost String String
  | BadRustReceipt | BadRustPackage RustDecodeError | RustChanged String | RustConflict ExtSymError

export
Show CompileError where
  show (MiddleEnd e)          = "middle-end failed: " ++ show e
  show (BrokenGraph e)        = show e
  show (BadRequest e)         = "decode failed: " ++ show e
  show (NotAdmitted e)        = "decode failed: " ++ show e
  show (FileFailed use e)     = show use ++ show e
  show (NotWritable path e)   = "cannot write " ++ path ++ ": " ++ show e
  show (NoPlace place)        = show place
  show (NoSpace n)            = "failed to allocate " ++ show n ++ "-byte output buffer"
  show (OutputIsDirectory p)  = "output is a directory: " ++ p
  show (ToolFailed e)         = show e
  show (BadBudget e)          = show e
  show NoBudget               = "missing tool process budget request"
  show BadFingerprints        = "invalid or incomplete codegen fingerprints"
  show NoLinkBudget           = "native link flags require --tool-processes=N"
  show NoLinkFlags            = "unsupported link flags for this target or process request"
  show (UnreadReport line)    = "cannot read LLVM's report: stack frame size (" ++ line
  show (UnreadFrames path l)  = "cannot read the stack-size report for " ++ path ++ " at " ++ l
  show (CutFrames path)       = "cannot read the stack-size report for " ++ path ++ " at its end"
  show (UnownedFrame fn)      = "internal error: no function in the stack plan owns the frame of " ++ fn
  show BadReactorStack        = "invalid reactor stack report"
  show (StackCycle fn)        = "unbounded native stack cycle through " ++ fn
  show StackMoved             = "stack plan changed while linking"
  show (UnitLimit n)          = "--cgu exceeds available partitions: " ++ show n
  show EmptyUnits             = "cannot produce requested nonempty CGUs"
  show WrongUnits             = "invalid code generation unit count"
  show MetalElsewhere         = "Metal emission is handled by UOp.Emit.Metal (use --emit=llvm/obj/asm/exe here)"
  show PtxElsewhere           = "PTX emission is handled by UOp.Emit.PTX (use --emit=llvm/obj/asm/exe here)"
  show CheckedWasm            = "the native checked runtime cannot be linked into wasm64"
  show (WasmContract e)       = show e
  show (WasmRefused fn why)   =
    "unsupported (wasm): " ++ show why ++ "\n  where: " ++ fn
    ++ "\n  why: wasm\n  guidance: use a closed data type with freestanding operations"
  show (UnknownHost path txt) = "unrecognized host target descriptor in " ++ path ++ ": " ++ txt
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
  | BadUnits String | BadProcesses BudgetError | RepeatedProcesses | ProcessesUnused
  | MissingValue String | MissingRule | EmptyPath ValuePlace | EmptyName ValuePlace
  | NoInput | ManyInputs | ManyActions | PackageFile | PackageTarget | InspectionOutput
  | SaveAndRequest | SavePath | SaveSource | RequestPath | RequestSource | ReplayOptions

export
Show UsageError where
  show (UnknownOption option) = "unknown option: " ++ option
  show (UnknownEmit kind)     = "unknown emit kind: " ++ kind
  show (UnknownTarget target) = "unknown target: " ++ target
  show (BadUnits count)       = "invalid --cgu value: " ++ count ++ " (expected positive integer)"
  show (BadProcesses e)       = show e
  show RepeatedProcesses      = "duplicate --tool-processes"
  show ProcessesUnused        = "--tool-processes requires a native link"
  show (MissingValue option)  = "missing argument after " ++ option
  show MissingRule            = "missing rule name after --rewrite-rule"
  show (EmptyPath place)      = "empty path " ++ show place
  show (EmptyName place)      = "empty name " ++ show place
  show NoInput                = "expected an Idris source or a binary request (try --help)"
  show ManyInputs             = "multiple input files specified"
  show ManyActions            = "select exactly one checking, compilation or package action"
  show PackageFile            = "a package action takes only a package file"
  show PackageTarget          = "package executables require a native CPU target"
  show InspectionOutput       = "checking and interface queries do not write output files"
  show SaveAndRequest         = "--save-request and --emit=request are mutually exclusive"
  show SavePath               = "--save-request requires a distinct file path"
  show SaveSource             = "--save-request expects an Idris source"
  show RequestPath            = "--emit=request requires -o <path>"
  show RequestSource          = "--emit=request expects an Idris source"
  show ReplayOptions          = "saved requests cannot validate source, package or rewrite options"

||| A step of a build. The first failure ends it.
public export
Build : Type -> Type
Build = EitherT CompileError IO

export
onFile : FileUse -> IO (Either FileError a) -> Build a
onFile use = MkEitherT . map (mapFst (FileFailed use))
