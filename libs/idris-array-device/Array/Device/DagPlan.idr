-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| General multi-kernel Apple Metal DAG `plan.tsv` emitter.
|||
||| Compiles every `FnGraph` node in a `DagPlan` through `verifyKernel`,
||| `bindLaunch`, and `UOp.Emit.Metal.emitMetal`, validates buffer slot and
||| layout metadata, and emits self-contained `.metal` kernels alongside an
||| `idris-ml-run --plan <outDir>/plan.tsv` execution manifest.
module Array.Device.DagPlan

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedSet as SS
import Data.String
import System.Directory
import System.File
import UOp.Arena
import UOp.Emit.GpuCommon
import UOp.Emit.Metal
import UOp.Schedule.Contraction
import UOp.Schedule.Physical
import UOp.Schedule.Spec
import UOp.TargetProofs

%default total

------------------------------------------------------------------------------
-- Pure-Idris Multi-Kernel DAG Plan Data Model
------------------------------------------------------------------------------

||| Buffer lifetime & mutability role matching `idris::ml::BufferRole`.
public export
data DagRole
  = RoleWeight
  | RoleState
  | RoleInput
  | RoleOutput
  | RoleScratch

public export
Eq DagRole where
  RoleWeight  == RoleWeight  = True
  RoleState   == RoleState   = True
  RoleInput   == RoleInput   = True
  RoleOutput  == RoleOutput  = True
  RoleScratch == RoleScratch = True
  _           == _           = False

public export
Show DagRole where
  show RoleWeight  = "readonly_weight"
  show RoleState   = "mutable_state"
  show RoleInput   = "caller_input"
  show RoleOutput  = "caller_output"
  show RoleScratch = "scratch_workspace"

||| Physical allocation backing matching `idris::ml::AllocSpec::backing`.
public export
data DagBacking
  = BackZero
  | BackCaller
  | BackSafetensors String String
  | BackAlias String Nat

public export
Eq DagBacking where
  BackZero            == BackZero            = True
  BackCaller          == BackCaller          = True
  BackSafetensors p t == BackSafetensors q u = p == q && t == u
  BackAlias a o       == BackAlias b p       = a == b && o == p
  _                   == _                   = False

public export
Show DagBacking where
  show BackZero                   = "zero"
  show BackCaller                 = "caller"
  show (BackSafetensors path ten) = "safetensors:" ++ path ++ "#" ++ ten
  show (BackAlias parent off)     = "alias:" ++ parent ++ "+" ++ show off

||| Logical buffer allocation in a Metal DAG plan.
public export
record DagAlloc where
  constructor MkDagAlloc
  id      : String
  role    : DagRole
  bytes   : Nat
  align   : Nat
  backing : DagBacking

||| Typed 2D strided view over a `DagAlloc`.
public export
record DagView where
  constructor MkDagView
  id         : String
  allocId    : String
  dtype      : String
  rows       : Nat
  cols       : Nat
  rowStride  : Nat
  colStride  : Nat
  byteOffset : Nat
  transposed : Bool

||| Convenience constructor for a contiguous row-major `DagView` at byte offset 0.
public export
contiguousView : (id, allocId, dtype : String) -> (rows, cols : Nat) -> DagView
contiguousView id allocId dtype rows cols =
  MkDagView id allocId dtype rows cols cols 1 0 False

||| Kernel buffer access mode matching `idris::ml::BindingAccess`.
public export
data DagAccess
  = AccRead
  | AccWrite
  | AccReadWrite

public export
Eq DagAccess where
  AccRead      == AccRead      = True
  AccWrite     == AccWrite     = True
  AccReadWrite == AccReadWrite = True
  _            == _            = False

public export
Show DagAccess where
  show AccRead      = "r"
  show AccWrite     = "w"
  show AccReadWrite = "rw"

||| Kernel argument binding at a Metal `[[buffer(slot)]]` index.
public export
data DagBinding
  = BindBuf Nat String DagAccess
  | BindU32 Nat Bits32
  | BindI64 Nat Integer
  | BindF32 Nat Double

||| Single compiled kernel node in a multi-kernel Metal DAG.
public export
record DagKernel where
  constructor MkDagKernel
  id         : String
  graph      : FnGraph
  launchArgs : List LaunchArg
  arith      : String
  deps       : List String
  bindings   : List DagBinding

||| Complete multi-kernel Metal DAG plan.
public export
record DagPlan where
  constructor MkDagPlan
  name    : String
  allocs  : List DagAlloc
  views   : List DagView
  kernels : List DagKernel

------------------------------------------------------------------------------
-- Pure Validation, Compilation, and `plan.tsv` Rendering
------------------------------------------------------------------------------

isPow2Nat : Nat -> Bool
isPow2Nat Z = False
isPow2Nat n =
  let u : Bits64 = cast n
  in (u .&. (u - 1)) == 0

validDType : String -> Bool
validDType dt = elem dt ["f32", "f16", "bf16", "f64", "i64", "i32", "u8"]

validArith : String -> Bool
validArith ac = elem ac ["strict_order", "contract_only", "reassoc_only", "relaxed_mma"]

bindingSlot : DagBinding -> Nat
bindingSlot (BindBuf s _ _) = s
bindingSlot (BindU32 s _)   = s
bindingSlot (BindI64 s _)   = s
bindingSlot (BindF32 s _)   = s

renderBinding : DagBinding -> Either String String
renderBinding (BindBuf slot viewId acc) =
  if viewId == ""
    then Left ("empty view id at buffer slot " ++ show slot)
    else Right ("buf:" ++ show slot ++ ":" ++ viewId ++ ":" ++ show acc)
renderBinding (BindU32 slot val) = Right ("u32:" ++ show slot ++ ":" ++ show val)
renderBinding (BindI64 slot val) = Right ("i64:" ++ show slot ++ ":" ++ show val)
renderBinding (BindF32 slot val) =
  let txt = show val
  in if txt == "NaN" || txt == "Infinity" || txt == "-Infinity" || val /= val
       then Left ("non-finite f32 literal at slot " ++ show slot)
       else Right ("f32:" ++ show slot ++ ":" ++ txt)

renderAlloc : DagAlloc -> Either String String
renderAlloc a = do
  when (a.id == "") (Left "empty allocation id")
  unless (isPow2Nat a.align)
    (Left ("allocation '" ++ a.id ++ "' alignment " ++ show a.align ++ " must be a power of two"))
  Right (joinBy "\t" ["alloc", a.id, show a.role, show a.bytes, show a.align, show a.backing])

renderView : DagView -> Either String String
renderView v = do
  when (v.id == "" || v.allocId == "")
    (Left "view id and allocId must be non-empty")
  unless (validDType v.dtype)
    (Left ("view '" ++ v.id ++ "' has unknown dtype '" ++ v.dtype ++ "'"))
  let tr = if v.transposed then "1" else "0"
  Right (joinBy "\t"
    [ "view", v.id, v.allocId, v.dtype
    , show v.rows, show v.cols, show v.rowStride, show v.colStride
    , show v.byteOffset, tr
    ])

checkBindingsCoverage : String -> GpuKernelSpec -> List DagBinding -> Either String ()
checkBindingsCoverage kid spec bs = do
  let ig = indexKernel spec
      expected = length spec.params + (if ig.hasImplicitOut then 1 else 0)
      slots = map bindingSlot bs
  goDistinct SS.empty slots
  checkRange 0 expected slots
  where
    goDistinct : SS.SortedSet Nat -> List Nat -> Either String ()
    goDistinct _ [] = Right ()
    goDistinct seen (s :: rest) =
      if SS.contains s seen
        then Left ("kernel '" ++ kid ++ "' has duplicate binding for slot " ++ show s)
        else goDistinct (SS.insert s seen) rest

    checkRange : Nat -> Nat -> List Nat -> Either String ()
    checkRange _ Z _ = Right ()
    checkRange idx (S rem) slots =
      if elem idx slots
        then checkRange (S idx) rem slots
        else Left ("kernel '" ++ kid ++ "' is missing binding for Metal buffer slot " ++ show idx)

compileDagKernel : DagKernel -> Either String ((String, String), String)
compileDagKernel k = do
  when (k.id == "") (Left "empty kernel id")
  unless (validArith k.arith)
    (Left ("kernel '" ++ k.id ++ "' has invalid arith contract '" ++ k.arith ++ "'"))
  verified <- verifyKernel (targetHardware (TgtMetal MetalM2)) k.graph
  bound <- case bindLaunch verified k.launchArgs of
    Left err => Left ("kernel '" ++ k.id ++ "' bindLaunch failed: " ++ show err)
    Right ok => Right ok
  let Submitted spec grid _ _ = bound
  checkBindingsCoverage k.id spec k.bindings
  msl <- emitMetal [spec]
  let relPath = "kernels/" ++ sanitizeKernelName k.id ++ ".metal"
      (gridStr, tgStr, shapeClass) = case grid of
        DispatchEmpty =>
          ("const:0;const:0;const:0", "1x1x1", "empty")
        DispatchRun gx gy gz bx by bz =>
          ( "const:" ++ show gx ++ ";const:" ++ show gy ++ ";const:" ++ show gz
          , show bx ++ "x" ++ show by ++ "x" ++ show bz
          , "static_" ++ show gx ++ "x" ++ show gy ++ "x" ++ show gz
          )
      -- UOp.Emit.Metal declares static `threadgroup` storage inside MSL and
      -- never emits dynamic `[[threadgroup(0)]]` parameters; `SessionLaunch`
      -- col 10 is dynamic threadgroup memory, which must therefore be 0.
      tgMemStr = "0"
      depsStr = if null k.deps then "-" else joinBy "," k.deps
  bindStrs <- traverse renderBinding k.bindings
  let bindsStr = if null bindStrs then "-" else joinBy "," bindStrs
      row = joinBy "\t"
              [ "kernel", k.id, relPath, spec.name, k.arith
              , launchModeName spec.launch, shapeClass
              , gridStr, tgStr, tgMemStr, depsStr, bindsStr
              ]
  Right ((relPath, msl), row)

checkUniqueStrings : String -> List String -> Either String ()
checkUniqueStrings label = go SS.empty
  where
    go : SS.SortedSet String -> List String -> Either String ()
    go _ [] = Right ()
    go seen (x :: xs) =
      if SS.contains x seen
        then Left ("duplicate " ++ label ++ ": '" ++ x ++ "'")
        else go (SS.insert x seen) xs

||| Purely compile and render a `DagPlan` to `(List (relMslPath, mslSource), planTsvText)`.
export
renderMetalDagPlan : DagPlan -> Either String (List (String, String), String)
renderMetalDagPlan plan = do
  when (plan.name == "") (Left "empty plan name")
  checkUniqueStrings "allocation id" (map (.id) plan.allocs)
  checkUniqueStrings "view id" (map (.id) plan.views)
  checkUniqueStrings "kernel id" (map (.id) plan.kernels)
  checkUniqueStrings "sanitized kernel filename" (map (sanitizeKernelName . (.id)) plan.kernels)
  allocLines <- traverse renderAlloc plan.allocs
  viewLines <- traverse renderView plan.views
  compiled <- traverse compileDagKernel plan.kernels
  let mslFiles = map fst compiled
      kernelLines = map snd compiled
      header = [ "# Generated by Array.Device.DagPlan (idris-llvm Metal backend)"
               , "plan\t" ++ plan.name
               ]
      tsv = fastUnlines (header ++ allocLines ++ viewLines ++ kernelLines)
  Right (mslFiles, tsv)

------------------------------------------------------------------------------
-- Filesystem Materialization
------------------------------------------------------------------------------

ensureDir : String -> IO (Either String ())
ensureDir path = do
  res <- createDir path
  case res of
    Right () => pure (Right ())
    Left FileExists => pure (Right ())
    Left err => pure (Left ("failed to create directory '" ++ path ++ "': " ++ show err))

writeTextFile : String -> String -> IO (Either String ())
writeTextFile path content = do
  res <- writeFile path content
  case res of
    Right () => pure (Right ())
    Left err => pure (Left ("failed to write '" ++ path ++ "': " ++ show err))

writeMslFiles : String -> List (String, String) -> IO (Either String ())
writeMslFiles _ [] = pure (Right ())
writeMslFiles outDir ((relPath, src) :: rest) = do
  Right () <- writeTextFile (outDir ++ "/" ++ relPath) src
    | Left err => pure (Left err)
  writeMslFiles outDir rest

||| Verify, bind, and emit all `.metal` shaders and `<outDir>/plan.tsv` for a
||| multi-kernel Metal DAG ready for `idris-ml-run --plan <outDir>/plan.tsv`.
export
emitMetalDagPlan : (outDir : String) -> DagPlan -> IO (Either String ())
emitMetalDagPlan outDir plan =
  case renderMetalDagPlan plan of
    Left err => pure (Left err)
    Right (mslFiles, tsv) => do
      Right () <- ensureDir outDir | Left err => pure (Left err)
      Right () <- ensureDir (outDir ++ "/kernels") | Left err => pure (Left err)
      Right () <- writeMslFiles outDir mslFiles | Left err => pure (Left err)
      writeTextFile (outDir ++ "/plan.tsv") tsv
