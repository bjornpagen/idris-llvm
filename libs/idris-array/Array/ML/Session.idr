-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Resident-weight session lifecycle for array-backed ML projections.
|||
||| Weights are bound once (`bindWeight`) with a stable physical `backingId`,
||| programs are validated and compiled once per `(target, arithPolicy,
||| precision, shape, orientations, dtypes, packing)` key (`prepareProjection`,
||| strictly excluding runtime tensor data), and repeated invocations
||| (`runPrepared`) reuse resident weights with zero weight reallocation,
||| zero weight transfer, and zero silent CPU fallback when an unlinked device
||| target is requested.
module Array.ML.Session

import Array
import Array.Core
import Array.ML.Contract
import Array.ML.View
import Array.ML.Ops
import Data.List

%default total

------------------------------------------------------------------------------
-- Execution kind and driver availability
------------------------------------------------------------------------------

||| Distinguishes genuine device execution from the pure Idris CPU reference.
public export
data ExecutionKind
  = PureCpuReference
  | NativeDeviceDriver String

public export
Eq ExecutionKind where
  PureCpuReference     == PureCpuReference     = True
  NativeDeviceDriver a == NativeDeviceDriver b = a == b
  _                    == _                    = False

public export
executionKindTag : ExecutionKind -> String
executionKindTag PureCpuReference       = "pure_cpu_reference"
executionKindTag (NativeDeviceDriver d) = "native_device_driver:" ++ d

public export
Show ExecutionKind where
  show = executionKindTag

||| Linked device driver registry for a session.
public export
record DriverRegistry where
  constructor MkDriverRegistry
  linkedDrivers : List (DeviceTarget, String)

||| Default registry when no external GPU/TPU runtime archive is linked.
public export
cpuOnlyDrivers : DriverRegistry
cpuOnlyDrivers = MkDriverRegistry []

lookupDriver : DeviceTarget -> List (DeviceTarget, String) -> Maybe String
lookupDriver _ [] = Nothing
lookupDriver target ((t, drv) :: rest) =
  if t == target then Just drv else lookupDriver target rest

missingDriverRefusal : DeviceTarget -> String -> Refusal
missingDriverRefusal TargetCpuNative whereLoc =
  MkRefusal
    "CPU native reference unexpectedly unavailable"
    whereLoc
    MissingDriver
    "Use TargetCpuNative with initSession."
missingDriverRefusal TargetMetalApple whereLoc =
  MkRefusal
    "Apple Metal device runtime is not linked into this executable"
    whereLoc
    MissingDriver
    "Link the Apple Metal ML runtime driver or pass --target=cpu to run the pure CPU reference."
missingDriverRefusal TargetNvidiaSm86 whereLoc =
  MkRefusal
    "NVIDIA sm_86 PTX device runtime is not linked into this executable"
    whereLoc
    MissingDriver
    "Link the NVIDIA sm_86 ML runtime driver on a CUDA host or pass --target=cpu to run the pure CPU reference."
missingDriverRefusal TargetTpuStableHlo whereLoc =
  MkRefusal
    "TPU StableHLO device runtime is not linked into this executable"
    whereLoc
    MissingDriver
    "Link the TPU StableHLO runtime driver or pass --target=cpu to run the pure CPU reference."

||| Resolve the execution backend for `target` without ever falling back to CPU
||| when a non-CPU device was explicitly requested.
public export
resolveDriver : DriverRegistry -> DeviceTarget -> (whereLoc : String) -> Either Refusal ExecutionKind
resolveDriver _ TargetCpuNative _ = Right PureCpuReference
resolveDriver reg target whereLoc =
  case lookupDriver target reg.linkedDrivers of
    Just drv => Right (NativeDeviceDriver drv)
    Nothing  => Left (missingDriverRefusal target whereLoc)

------------------------------------------------------------------------------
-- Compilation cache key (strictly independent of runtime tensor data)
------------------------------------------------------------------------------

||| Key uniquely identifying a compiled projection kernel.
||| Contains ONLY structural shape, view orientation, scalar types, packing,
||| arithmetic policy, precision contract, and target — never tensor values or
||| per-allocation IDs.
public export
record ProgramKey where
  constructor MkProgramKey
  target         : DeviceTarget
  arithPolicy    : ArithPolicy
  precision      : PrecisionSpec
  lhsRows        : Nat
  contractDim    : Nat
  rhsCols        : Nat
  lhsOrientation : Orientation
  rhsOrientation : Orientation
  lhsDType       : DType
  rhsDType       : DType
  weightPacking  : PackingPolicy

public export
Eq ProgramKey where
  a == b =
    a.target         == b.target         &&
    a.arithPolicy    == b.arithPolicy    &&
    a.precision      == b.precision      &&
    a.lhsRows        == b.lhsRows        &&
    a.contractDim    == b.contractDim    &&
    a.rhsCols        == b.rhsCols        &&
    a.lhsOrientation == b.lhsOrientation &&
    a.rhsOrientation == b.rhsOrientation &&
    a.lhsDType       == b.lhsDType       &&
    a.rhsDType       == b.rhsDType       &&
    a.weightPacking  == b.weightPacking

------------------------------------------------------------------------------
-- Session state, resident weights, prepared programs, and call receipts
------------------------------------------------------------------------------

||| Persistent session state tracking allocation identities, compiled program
||| keys, per-program call counters, and cumulative bind/compile counts.
public export
record Session where
  constructor MkSession
  drivers           : DriverRegistry
  nextBackingId     : Nat
  nextProgramId     : Nat
  compiledKeys      : List ProgramKey
  programCallCounts : List (Nat, Nat)
  totalBindAllocs   : Nat
  totalBindBytes    : Nat
  totalCompiles     : Nat

||| Create an empty session backed by the pure CPU reference (`cpuOnlyDrivers`).
public export
initSession : Session
initSession = MkSession cpuOnlyDrivers 1 1 [] [] 0 0 0

||| Create an empty session with an explicit linked driver registry.
public export
initSessionWithDrivers : DriverRegistry -> Session
initSessionWithDrivers reg = MkSession reg 1 1 [] [] 0 0 0

||| A read-only resident weight bound once into a `Session` with a stable
||| physical `backingId`.
public export
record ResidentWeight (m : Nat) (n : Nat) (a : Type) where
  constructor MkResidentWeight
  weightId       : Nat
  view           : MatrixView m n a
  uploadedBytes  : Nat
  bindAllocCount : Nat

||| A projection validated and compiled once for a fixed `ProgramKey` and bound
||| to a persistent `ResidentWeight`.
public export
record PreparedProgram (m : Nat) (k : Nat) (n : Nat) (a : Type) where
  constructor MkPreparedProgram
  programId      : Nat
  programName    : String
  key            : ProgramKey
  lhsExtents     : Extents [<m, k]
  weight         : ResidentWeight k n a
  plan           : ExecutionPlanDesc
  compiledOnPrep : Nat

||| Per-invocation telemetry returned with every `runPrepared` receipt.
public export
record CallStats where
  constructor MkCallStats
  callIndex              : Nat
  allocations            : Nat
  weightAllocations      : Nat
  compilations           : Nat
  weightBytesTransferred : Nat
  inputBytesTransferred  : Nat
  outputBytesTransferred : Nat
  dispatches             : Nat
  waits                  : Nat
  executedDevice         : DeviceTarget
  executionKind          : ExecutionKind
  arithPolicy            : ArithPolicy
  precision              : PrecisionSpec
  weightBackingId        : Nat
  outputBackingId        : Nat

public export
formatCallStats : CallStats -> String
formatCallStats s =
  "call=" ++ show s.callIndex ++
  " allocs=" ++ show s.allocations ++
  " weightAllocs=" ++ show s.weightAllocations ++
  " compiles=" ++ show s.compilations ++
  " weightBytesTransferred=" ++ show s.weightBytesTransferred ++
  " inputBytesTransferred=" ++ show s.inputBytesTransferred ++
  " outputBytesTransferred=" ++ show s.outputBytesTransferred ++
  " dispatches=" ++ show s.dispatches ++
  " waits=" ++ show s.waits ++
  " device=" ++ deviceTargetTag s.executedDevice ++
  " exec=" ++ executionKindTag s.executionKind ++
  " policy=" ++ arithPolicyTag s.arithPolicy ++
  " backingId=" ++ show s.weightBackingId ++
  " outBackingId=" ++ show s.outputBackingId

public export
Show CallStats where
  show = formatCallStats

||| Result of one prepared execution: materialized output view, per-call
||| telemetry, and live declarative execution plan.
public export
record RunReceipt (m : Nat) (n : Nat) (a : Type) where
  constructor MkRunReceipt
  output : MatrixView m n a
  stats  : CallStats
  plan   : ExecutionPlanDesc

------------------------------------------------------------------------------
-- Lifecycle operations
------------------------------------------------------------------------------

||| Bind a contiguous `Array.Core.Matrix` once as a persistent read-only
||| resident weight, charging its one-time allocation and byte footprint here.
export
bindWeight : Session
          -> DType
          -> PackingPolicy
          -> Matrix m n a
          -> (Session, ResidentWeight m n a)
bindWeight sess dt pack mat =
  let bid   = sess.nextBackingId
      view0 = withPacking pack (rowMajorView bid dt ResidentReadOnly mat)
      bytes = totalResidentBytes view0
      rw    = MkResidentWeight bid view0 bytes 1
      sess' = { nextBackingId   := S bid
              , totalBindAllocs := S sess.totalBindAllocs
              , totalBindBytes  := sess.totalBindBytes + bytes
              } sess
  in (sess', rw)

||| Bind an existing `MatrixView` once as a persistent read-only resident weight
||| under a fresh session allocation identity without copying its backing array.
export
bindWeightView : Session
              -> PackingPolicy
              -> MatrixView m n a
              -> (Session, ResidentWeight m n a)
bindWeightView sess pack v =
  let bid   = sess.nextBackingId
      view0 = withPacking pack (withPlacement ResidentReadOnly (withBackingId bid v))
      bytes = totalResidentBytes view0
      rw    = MkResidentWeight bid view0 bytes 1
      sess' = { nextBackingId   := S bid
              , totalBindAllocs := S sess.totalBindAllocs
              , totalBindBytes  := sess.totalBindBytes + bytes
              } sess
  in (sess', rw)

||| O(1) zero-copy transposed view of a bound resident weight.
||| Preserves the exact underlying `Array`, `weightId`, and `backingId`, with
||| zero additional allocation or byte upload.
public export
transposeResident : ResidentWeight m n a -> ResidentWeight n m a
transposeResident rw =
  MkResidentWeight
    { weightId       = rw.weightId
    , view           = transposeView rw.view
    , uploadedBytes  = 0
    , bindAllocCount = 0
    }

||| Witness that `transposeResident` shares the exact physical `backingId`.
export
0 transposeResidentPreservesBackingId :
  (rw : ResidentWeight m n a) ->
  (transposeResident rw).view.backingId = rw.view.backingId
transposeResidentPreservesBackingId rw = transposePreservesBackingId rw.view

hasProgramKey : ProgramKey -> List ProgramKey -> Bool
hasProgramKey _ [] = False
hasProgramKey k (x :: xs) = if k == x then True else hasProgramKey k xs

bumpCallCount : Nat -> List (Nat, Nat) -> (Nat, List (Nat, Nat))
bumpCallCount pid [] = (1, [(pid, 1)])
bumpCallCount pid ((p, c) :: rest) =
  if p == pid
    then (S c, (p, S c) :: rest)
    else let (n, rest') = bumpCallCount pid rest
         in (n, (p, c) :: rest')

placeholderLhsBinding : Extents [<m, k] -> Orientation -> DType -> TensorBindingDesc
placeholderLhsBinding [<r, c] orient dt =
  let elems = r * c
      rs    = case orient of RowMajor => c; Transposed => 1
      cs    = case orient of RowMajor => 1; Transposed => r
  in MkTensorBindingDesc
       { slotName       = "lhs"
       , role           = RoleLhsInput
       , backingId      = 0
       , rows           = r
       , cols           = c
       , offset         = 0
       , rowStride      = rs
       , colStride      = cs
       , orientation    = orient
       , dtype          = dt
       , placement      = CallerInput
       , packing        = KeepStrided
       , backingElems   = elems
       , backingBytes   = elems * dtypeBytes dt
       , extraPackBytes = 0
       }

||| Validate the arithmetic contract and compile/cache a projection program
||| once for `(target, arithPolicy, precision, shape, orientations, dtypes,
||| packing)` over a bound resident weight.
export
prepareProjection : Session
                 -> (programName : String)
                 -> DeviceTarget
                 -> ArithPolicy
                 -> PrecisionSpec
                 -> (lhsExtents : Extents [<m, k])
                 -> (lhsOrientation : Orientation)
                 -> (lhsDType : DType)
                 -> ResidentWeight k n Double
                 -> Either Refusal (Session, PreparedProgram m k n Double)
prepareProjection sess name target policy prec lhsExt lhsOrient lhsDt rw = do
  validateProjectionContract "Array.ML.Session.prepareProjection" prec lhsDt rw.view.dtype
  let [<r, k] = lhsExt
      [<_, c] = rw.view.extents
      key = MkProgramKey
              { target         = target
              , arithPolicy    = policy
              , precision      = prec
              , lhsRows        = r
              , contractDim    = k
              , rhsCols        = c
              , lhsOrientation = lhsOrient
              , rhsOrientation = rw.view.orientation
              , lhsDType       = lhsDt
              , rhsDType       = rw.view.dtype
              , weightPacking  = rw.view.packing
              }
      alreadyCompiled = hasProgramKey key sess.compiledKeys
      compiledNow : Nat
      compiledNow = if alreadyCompiled then 0 else 1
      keys' = if alreadyCompiled then sess.compiledKeys else key :: sess.compiledKeys
      pid   = sess.nextProgramId
      bLhs  = placeholderLhsBinding lhsExt lhsOrient lhsDt
      bRhs  = describeBinding "rhs" RoleRhsWeight rw.view
      bOut  = describeOutputBinding "out" 0 r c prec.outputDType
      bs    = [bLhs, bRhs, bOut]
      plan  = MkExecutionPlanDesc
                { planName    = name
                , opKind      = OpProject r k c 0.0
                , target      = target
                , arithPolicy = policy
                , precision   = prec
                , bindings    = bs
                , aliasGroups = computeAliasGroups bs
                }
      prog  = MkPreparedProgram
                { programId      = pid
                , programName    = name
                , key            = key
                , lhsExtents     = lhsExt
                , weight         = rw
                , plan           = plan
                , compiledOnPrep = compiledNow
                }
      sess' = { nextProgramId := S pid
              , compiledKeys  := keys'
              , totalCompiles := sess.totalCompiles + compiledNow
              } sess
  pure (sess', prog)

||| Execute a prepared projection with an explicit initial accumulator `seed`
||| on caller input `x` without reallocating or transferring resident weights.
||| Refuses with `MissingDriver` if a non-CPU target has no linked driver.
export
runPreparedWithSeed : Session
                   -> PreparedProgram m k n Double
                   -> (seed : Double)
                   -> MatrixView m k Double
                   -> Either Refusal (Session, RunReceipt m n Double)
runPreparedWithSeed sess prog seed x =
  if x.orientation /= prog.key.lhsOrientation
    then Left (MkRefusal
           ("input orientation " ++ orientationTag x.orientation ++
            " does not match prepared program orientation " ++
            orientationTag prog.key.lhsOrientation)
           "Array.ML.Session.runPreparedWithSeed"
           UnsupportedShape
           "Pass an input view matching the prepared program's LHS orientation or prepare a matching program.")
    else if x.dtype /= prog.key.lhsDType
      then Left (MkRefusal
             ("input DType " ++ dtypeTag x.dtype ++
              " does not match prepared program LHS DType " ++
              dtypeTag prog.key.lhsDType)
             "Array.ML.Session.runPreparedWithSeed"
             UnsupportedArithContract
             "Pass an input view matching the prepared program's LHS DType.")
      else do
        execKind <- resolveDriver sess.drivers prog.key.target "Array.ML.Session.runPreparedWithSeed"
        case execKind of
          NativeDeviceDriver drv =>
            Left (MkRefusal
              ("registered device driver '" ++ drv ++ "' has no native dispatch hook linked")
              "Array.ML.Session.runPreparedWithSeed"
              MissingDriver
              "Link the native runtime dispatch archive or request --target=cpu.")
          PureCpuReference => do
            rawOut <- projectWithSeed prog.key.arithPolicy prog.key.precision seed x prog.weight.view
            let outBid = sess.nextBackingId
                outView = withBackingId outBid rawOut
                (callIdx, counts') = bumpCallCount prog.programId sess.programCallCounts
                outAllocs : Nat
                outAllocs = if logicalByteSize outView == 0 then 0 else 1
                livePlan =
                  let [<r, k] = x.extents
                      [<_, c] = prog.weight.view.extents
                      bLhs = describeBinding "lhs" RoleLhsInput x
                      bRhs = describeBinding "rhs" RoleRhsWeight prog.weight.view
                      bOut = describeBinding "out" RoleOutput outView
                      bs   = [bLhs, bRhs, bOut]
                  in MkExecutionPlanDesc
                       { planName    = prog.programName
                       , opKind      = OpProject r k c seed
                       , target      = prog.key.target
                       , arithPolicy = prog.key.arithPolicy
                       , precision   = prog.key.precision
                       , bindings    = bs
                       , aliasGroups = computeAliasGroups bs
                       }
                stats = MkCallStats
                          { callIndex              = callIdx
                          , allocations            = outAllocs
                          , weightAllocations      = 0
                          , compilations           = 0
                          , weightBytesTransferred = 0
                          , inputBytesTransferred  = 0
                          , outputBytesTransferred = 0
                          , dispatches             = 1
                          , waits                  = 0
                          , executedDevice         = prog.key.target
                          , executionKind          = PureCpuReference
                          , arithPolicy            = prog.key.arithPolicy
                          , precision              = prog.key.precision
                          , weightBackingId        = prog.weight.view.backingId
                          , outputBackingId        = outBid
                          }
                sess' = { nextBackingId     := S outBid
                        , programCallCounts := counts'
                        } sess
            pure (sess', MkRunReceipt outView stats livePlan)

||| Execute a prepared projection with default `seed = 0.0`.
export
runPrepared : Session
           -> PreparedProgram m k n Double
           -> MatrixView m k Double
           -> Either Refusal (Session, RunReceipt m n Double)
runPrepared sess prog x = runPreparedWithSeed sess prog 0.0 x
