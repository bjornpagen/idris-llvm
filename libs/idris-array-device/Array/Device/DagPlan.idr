-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| One device executable. Each dispatch projects the exact binding and grid
||| checked for its kernel. Rebinding weights does not compile another program.
module Array.Device.DagPlan

import public Array.ML.Contract
import UOp.Schedule.Apply
import UOp.TargetProofs

%default total

public export
data DagBacking = BackZero | BackCaller | BackSafetensors String String | BackFile

public export
record DagAlloc where
  constructor MkDagAlloc
  id : String
  role : Placement
  bytes, align : Nat
  backing : DagBacking

public export
record DagView where
  constructor MkDagView
  id, allocId : String
  dtype : DType
  rows, cols, rowStride, colStride, byteOffset : Nat
  transposed : Bool

public export
contiguousView : String -> String -> DType -> Nat -> Nat -> DagView
contiguousView vid aid ty r c = MkDagView vid aid ty r c c 1 0 False

public export
data DagAccess = AccRead | AccWrite | AccReadWrite

||| Slot number is the position in the list. A buffer names exactly one
||| view. Physical storage, size and role come from that view's allocation.
public export
data DagBinding = BindBuf String DagAccess | BindI64 Integer

public export
record DagKernel where
  constructor MkDagKernel
  kernel : KernelSource
  arith : ArithPolicy
  bindings : List DagBinding

||| A dispatch owns its place in the dependency order. Repeating an
||| invocation cannot change the kernel, arguments, access or arithmetic.
public export
record Dispatch (a : Type) where
  constructor Run
  id : String
  deps : List String
  action : a

public export
data Later = Local DagKernel | RepeatFirst

public export
record Series where
  constructor Begin
  first : Dispatch DagKernel
  rest : List (Dispatch Later)

public export
record DagPlan where
  constructor MkDagPlan
  profile : GpuProfileId
  name : String
  allocs : List DagAlloc
  views : List DagView
  kernels : List Series

public export
record WeightSet where
  constructor MkWeightSet
  outDir, planName, safetensorsPath : String
