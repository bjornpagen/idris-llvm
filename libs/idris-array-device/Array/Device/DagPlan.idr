-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| General multi-kernel Apple Metal DAG `plan.tsv` emitter.
|||
||| Compiles every `FnGraph` node in a `DagPlan` through `verifyKernel`,
||| `bindLaunch`, and `UOp.Emit.Metal.emitMetal`, validates buffer slot and
||| layout metadata, and emits self-contained `.metal` kernels alongside an
||| `idris-ml-run --plan <outDir>/plan.tsv` execution manifest.
module Array.Device.DagPlan

import public Array.ML.Contract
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
  arith      : ArithPolicy
  deps       : List String
  bindings   : List DagBinding

||| Complete multi-kernel Metal DAG plan.
public export
record DagPlan where
  constructor MkDagPlan
  tier    : MetalTier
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

checkBindingsCoverage : String -> GpuKernelSpec p -> List DagBinding -> Either String ()
checkBindingsCoverage kid spec bs = do
  let ig = indexKernel spec
      expected = length spec.params + (if ig.hasImplicitOut then 1 else 0)
      slots = map bindingSlot bs
  goDistinct SS.empty slots
  unless (length slots == expected) (Left ("kernel '" ++ kid ++ "' binding count mismatch"))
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

compileDagKernel : (p : GpuProfileId) -> {auto 0 apple : gpuBackend p = BackendMetal} ->
                   DagKernel -> Either String ((String, String), String)
compileDagKernel p k = do
  when (k.id == "") (Left "empty kernel id")
  verified <- verifyKernel (gpuProfileTarget p) k.graph
  let request : PlanRequest p = case k.arith of
        RelaxedMma _ => ReqMatrixAuto
        _ => ReqElement
  Right spec <- pure (planGpuKernel p request verified)
    | Left err => Left ("kernel '" ++ k.id ++ "' plan failed: " ++ show err)
  bound <- case bindLaunch spec k.launchArgs of
    Left err => Left ("kernel '" ++ k.id ++ "' bindLaunch failed: " ++ show err)
    Right ok => Right ok
  let grid = boundGrid bound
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
              [ "kernel", k.id, relPath, spec.name, arithPolicyTag k.arith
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

||| One compiled kernel graph can be bound to multiple weight files.
||| Only the name, output directory and file path vary across installations.
public export
record WeightSet where
  constructor MkWeightSet
  outDir : String
  planName : String
  safetensorsPath : String

validField : String -> Bool
validField s = s /= "" && not (any (\c => elem c ['\t','\n','\r','\0']) (unpack s))

bindWeight : String -> String -> DagAlloc -> Either String DagAlloc
bindWeight src dst a = case a.backing of
  BackSafetensors path key => do
    unless (path == src && a.role == RoleWeight && validField key && not (isInfixOf "#" key))
      (Left "inconsistent weight source or tensor name")
    pure ({backing := BackSafetensors dst key} a)
  _ => Right a

manifestFor : DagPlan -> String -> List String -> WeightSet -> Either String (String, String)
manifestFor plan src rows target = do
  unless (validField target.planName && validField target.outDir &&
          validField target.safetensorsPath && not (isInfixOf "#" target.safetensorsPath))
    (Left "invalid output name or weight path")
  allocs <- traverse (bindWeight src target.safetensorsPath) plan.allocs
  allocLines <- traverse renderAlloc allocs
  viewLines <- traverse renderView plan.views
  let header = ["plan\t" ++ target.planName, "profile\t" ++ targetName (TgtMetal plan.tier)]
  pure (target.outDir, fastUnlines (header ++ allocLines ++ viewLines ++ rows))

compileSets : DagPlan -> WeightSet -> List WeightSet ->
              Either String (List (String, String), List (String, String))
compileSets plan first more = do
  let targets = first :: more
  unless (plan.name == first.planName) (Left "wrong primary plan")
  checkUniqueStrings "plan name" (map (.planName) targets)
  checkUniqueStrings "plan directory" (map (.outDir) targets)
  checkUniqueStrings "allocation id" (map (.id) plan.allocs)
  checkUniqueStrings "view id" (map (.id) plan.views)
  checkUniqueStrings "kernel id" (map (.id) plan.kernels)
  checkUniqueStrings "sanitized kernel filename" (map (sanitizeKernelName . (.id)) plan.kernels)
  compiled <- case plan.tier of
    MetalM2 => traverse (compileDagKernel ProfMetalM2Max) plan.kernels
    MetalM5 => traverse (compileDagKernel ProfMetalM5Ultra) plan.kernels
  manifests <- traverse (manifestFor plan first.safetensorsPath (map snd compiled)) targets
  pure (map fst compiled, manifests)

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

writePlans : List (String, String) -> List (String, String) -> IO (Either String ())
writePlans files [] = pure (Right ())
writePlans files ((dir, tsv) :: rest) = do
  Right () <- ensureDir dir | Left e => pure (Left e)
  Right () <- ensureDir (dir ++ "/kernels") | Left e => pure (Left e)
  Right () <- writeMslFiles dir files | Left e => pure (Left e)
  Right () <- writeTextFile (dir ++ "/plan.tsv") tsv | Left e => pure (Left e)
  writePlans files rest

||| All manifests must validate before any directory is created.
export
emitWeightSets : DagPlan -> WeightSet -> List WeightSet -> IO (Either String (Nat, Nat))
emitWeightSets plan first more = case compileSets plan first more of
  Left err => pure (Left err)
  Right (files, manifests) => do
    Right () <- writePlans files manifests | Left err => pure (Left err)
    pure (Right (length files, length manifests))
