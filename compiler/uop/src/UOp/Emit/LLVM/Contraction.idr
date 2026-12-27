-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Ordered CPU kernels for the explicit array bridge. Buffer pointers
||| address the first element of each view, with no managed array header.
module UOp.Emit.LLVM.Contraction

import Data.List
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Schedule.Contraction
import UOp.Schedule.Legality
import UOp.Schedule.Physical
import UOp.Schedule.Search
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

arg : Nat -> String
arg i = "%arg" ++ show i

bound : AffineBound -> String
bound (BoundArg i) = arg i
bound (BoundNat n) = show n

-- Quoted LLVM identifiers preserve source names such as Signal.sum'.
-- Object symbols must not contain a NUL or a target control prefix.
dispatchName : String -> Either KernelError String
dispatchName name =
  let chars = unpack name in
  if isNil chars || any (\c => ord c < 32) chars then Left CpuSymbol
  else Right ("@\"" ++ concatMap escape chars ++ "_dispatch\"")
  where
    escape : Char -> String
    escape '"' = "\\22"
    escape '\\' = "\\5C"
    escape c = singleton c

-- Every partition sees the original argument table. A dynamic extent
-- can also be a stride or a reduction bound, so it keeps its full value.
abiAlignment : Nat
abiAlignment = 1

alignment : String
alignment = ", align " ++ show abiAlignment

abiParams : Nat -> List KernelParam -> List String
abiParams _ [] = []
abiParams i (role :: rest) =
  let x = arg i
      slot = "  " ++ x ++ ".slot = getelementptr ptr, ptr %args, i64 " ++ show i
      pointer = \name => "  " ++ name ++ " = load ptr, ptr " ++ x ++ ".slot" ++ alignment
      loadSlot = if isArrayTy role.ty then [pointer x]
                   else [pointer (x ++ ".ref"), "  " ++ x ++ " = load i64, ptr " ++ x ++ ".ref" ++ alignment]
  in slot :: (loadSlot ++ abiParams (S i) rest)

-- Each block starts at the first unprocessed index. Checking remaining
-- length before the step avoids both overflow and a padded memory access.
strip : String -> String -> String -> Nat -> (String -> String -> Nat -> List String) -> List String
strip tag lo hi width body =
  let v = "%" ++ tag
      w = show width in
  [ "  br label " ++ v ++ ".start"
  , tag ++ ".start:"
  , "  br label " ++ v ++ ".head"
  , tag ++ ".head:"
  , "  " ++ v ++ " = phi i64 [ " ++ lo ++ ", " ++ v ++ ".start ], [ " ++ v ++ ".next, " ++ v ++ ".step ]"
  , "  " ++ v ++ ".left = sub i64 " ++ hi ++ ", " ++ v
  , "  " ++ v ++ ".more = icmp sge i64 " ++ v ++ ".left, " ++ w
  , "  br i1 " ++ v ++ ".more, label " ++ v ++ ".body, label " ++ v ++ ".done"
  , tag ++ ".body:"
  ] ++ body tag v width ++
  [ "  br label " ++ v ++ ".step"
  , tag ++ ".step:"
  , "  " ++ v ++ ".next = add i64 " ++ v ++ ", " ++ w
  , "  br label " ++ v ++ ".head"
  , tag ++ ".done:" ]

-- A partition can begin or end inside any full-domain tile. Recover the
-- scalar cleanup origin from the terminating phi of this partition.
interval : String -> String -> String -> Nat -> (String -> String -> Nat -> List String) -> List String
interval tag lo hi 1 body = strip tag lo hi 1 body
interval tag lo hi width body =
  strip tag lo hi width body ++ strip (tag ++ ".tail") ("%" ++ tag) hi 1 body

-- Static column domains omit unreachable blocks and empty cleanup loops.
tiles : String -> AffineBound -> Nat -> (String -> String -> Nat -> List String) -> List String
tiles _ (BoundNat 0) _ _ = []
tiles tag (BoundNat n) width body =
  let rest = natMod n width
      stop = show (minus n rest)
      full = if n < width then [] else strip tag "0" stop width body
  in if rest == 0 then full else full ++ strip (tag ++ ".tail") stop (show n) 1 body
tiles tag hi width body = interval tag "0" (bound hi) width body

-- The latch advances K by one. Each output has its own phi and observes
-- its seed directly when the header has no work.
reduce : String -> String -> String -> String -> List String -> List String -> List String
reduce tag hi ty seed sums terms =
  let v = "%" ++ tag
      phi = \s => "  " ++ s ++ " = phi " ++ ty ++ " [ " ++ seed ++ ", " ++ v ++ ".start ], [ "
                    ++ s ++ ".next, " ++ v ++ ".body ]"
      add = \s => "  " ++ s ++ ".next = fadd " ++ ty ++ " " ++ s ++ ", " ++ s ++ ".term" in
  [ "  br label " ++ v ++ ".start"
  , tag ++ ".start:"
  , "  br label " ++ v ++ ".head"
  , tag ++ ".head:"
  , "  " ++ v ++ " = phi i64 [ 0, " ++ v ++ ".start ], [ " ++ v ++ ".next, " ++ v ++ ".body ]"
  ] ++ map phi sums ++
  [ "  " ++ v ++ ".more = icmp slt i64 " ++ v ++ ", " ++ hi
  , "  br i1 " ++ v ++ ".more, label " ++ v ++ ".body, label " ++ v ++ ".done"
  , tag ++ ".body:"
  ] ++ terms ++ map add sums ++
  [ "  " ++ v ++ ".next = add i64 " ++ v ++ ", 1"
  , "  br label " ++ v ++ ".head"
  , tag ++ ".done:" ]

-- Offset and all strides count elements. A subview need not preserve
-- vector alignment, so use only byte alignment at the raw buffer boundary.
atIndex : String -> String -> Nat -> String -> String
atIndex elemTy name slot index =
  "  " ++ name ++ ".ptr = getelementptr " ++ elemTy ++ ", ptr " ++ arg slot ++ ", i64 " ++ index

address : String -> String -> Nat -> String -> String -> String -> List String
address elemTy name slot row pitch col =
  [ "  " ++ name ++ ".base = mul i64 " ++ row ++ ", " ++ pitch
  , "  " ++ name ++ ".ix = add i64 " ++ name ++ ".base, " ++ col
  , atIndex elemTy name slot (name ++ ".ix") ]

load : String -> String -> String
load name ty = "  " ++ name ++ " = load " ++ ty ++ ", ptr " ++ name ++ ".ptr" ++ alignment

store : String -> String -> String -> String
store name ty value = "  store " ++ ty ++ " " ++ value ++ ", ptr " ++ name ++ ".ptr" ++ alignment

shortTy : ShortFloat -> String
shortTy Binary16 = "half"
shortTy BFloat16 = "bfloat"

vector : Nat -> String -> String
vector 1 ty = ty
vector n ty = "<" ++ show n ++ " x " ++ ty ++ ">"

-- Index storage at its physical element width. A cast on the way to the
-- product acts independently on every lane, including scalar cleanup.
readOperand : CpuInput -> Nat -> String -> Nat -> String -> String -> String -> List String
readOperand src lanes name slot row pitch col =
  let f32 = vector lanes "float"
      addr = \ty, reg => address ty reg slot row pitch col ++ [load reg (vector lanes ty)]
      widen = \ty, dst => addr ty (name ++ ".raw") ++
        ["  " ++ dst ++ " = fpext " ++ vector lanes ty ++ " " ++ name ++ ".raw to " ++ f32]
  in case src of
    ReadF32 => addr "float" name
    Widen fmt => widen (shortTy fmt) name
    RoundBF16ViaF16 =>
      let half = vector lanes "half" in
      widen "bfloat" (name ++ ".wide") ++
      [ "  " ++ name ++ ".rounded = fptrunc " ++ f32 ++ " " ++ name ++ ".wide to " ++ half
      , "  " ++ name ++ " = fpext " ++ half ++ " " ++ name ++ ".rounded to " ++ f32 ]

writeResult : CpuDot hw -> Nat -> RowPartition -> String -> String -> List String
writeResult op lanes part row col =
  let f32 = vector lanes "float"
      addr = \ty => address ty row op.desc.outBufSlot row (bound part.pitch) col
  in case op.result of
    WriteF32 => addr "float" ++ [store row f32 (row ++ ".acc")]
    Narrow fmt =>
      let ty = shortTy fmt
          dst = vector lanes ty in
      addr ty ++
      [ "  " ++ row ++ ".result = fptrunc " ++ f32 ++ " " ++ row ++ ".acc to " ++ dst
      , store row dst (row ++ ".result") ]

-- Lanes advance the free axis at a fixed reduction index. For a unit
-- stride the lane addresses are consecutive even if the rows overlap.
readLanes : CpuInput -> Nat -> String -> Nat -> String -> AffineBound -> String -> List String
readLanes src lanes b slot j pitch k =
  let read = \width, name, row => readOperand src width name slot row (bound pitch) k
      vec = vector lanes "float"
      partialVec : Nat -> String
      partialVec 0 = "poison"
      partialVec i = if i == lanes then b else b ++ ".v" ++ show i
      lane : Nat -> List String
      lane i =
        let x = b ++ ".lane" ++ show i
            r = x ++ ".row" in
        ["  " ++ r ++ " = add i64 " ++ j ++ ", " ++ show i] ++ read 1 x r ++
        ["  " ++ partialVec (S i) ++ " = insertelement " ++ vec ++ " " ++ partialVec i
           ++ ", float " ++ x ++ ", i32 " ++ show i]
  in case (pitch, lanes) of
       (BoundNat 1, _) => read lanes b j
       (_, 1) => read 1 b j
       _ => concatMap lane [0..minus lanes 1]

broadcast : Nat -> String -> (List String, String)
broadcast 1 x = ([], x)
broadcast lanes x =
  let ty = vector lanes "float" in
  ([ "  " ++ x ++ ".first = insertelement " ++ ty ++ " poison, float " ++ x ++ ", i32 0"
   , "  " ++ x ++ ".vec = shufflevector " ++ ty ++ " " ++ x ++ ".first, " ++ ty
       ++ " poison, <" ++ show lanes ++ " x i32> zeroinitializer" ], x ++ ".vec")

block : RowPartition -> CpuDot hw -> String -> Nat -> String -> String -> Nat -> List String
block part op i height tag j lanes =
  let v = "%" ++ tag
      k = v ++ ".k"
      b = v ++ ".rhs"
      ty = vector lanes "float"
      initial = "bitcast (i32 " ++ show op.seedBits ++ " to float)"
      seed = case lanes of 1 => initial; _ => "splat (float " ++ initial ++ ")"
      offsets = [0..minus height 1]
      rows = map (\r => v ++ ".r" ++ show r) offsets
      origins = zipWith (\r, off => "  " ++ r ++ " = add i64 " ++ i ++ ", " ++ show off) rows offsets
      rhs = if op.rhsTransposed
              then readLanes op.input lanes b op.desc.rhsSlot j op.rhsPitch k
              else readOperand op.input lanes b op.desc.rhsSlot k (bound op.rhsPitch) j
      term : String -> List String
      term = \r =>
        let a = r ++ ".lhs"
            (splat, x) = broadcast lanes a in
        readOperand op.input 1 a op.desc.lhsSlot r (bound op.lhsPitch) k ++ splat ++
        ["  " ++ r ++ ".acc.term = fmul " ++ ty ++ " " ++ x ++ ", " ++ b]
      write = \r => writeResult op lanes part r j
  in origins ++ reduce (tag ++ ".k") (bound op.inner) ty seed (map (++ ".acc") rows)
       (rhs ++ concatMap term rows) ++ concatMap write rows

dot : RowPartition -> CpuDot hw -> List String
dot part op =
  let s = op.decision in
  interval "m" "%begin" "%end" s.tileM $ \tag, i, h =>
    tiles (tag ++ ".n") part.cols s.tileN (block part op i h)

-- The literal's exact 64-bit payload survives the same explicit narrowing
-- on the host and in the UOp expression, including signed zero.
literal : String -> Bits64 -> String
literal name bits = "  " ++ name ++ " = fptrunc double bitcast (i64 " ++ show bits ++ " to double) to float"

-- Both results use the same completed fold. No input is reread and the
-- scale never crosses a rounding point in the reduction.
sumOutput : String -> Nat -> SumOutput -> List String
sumOutput row lanes result =
  let ty = vector lanes "float"
      acc = row ++ ".sum"
      write = \slot, name, value => [atIndex "float" name slot row, store name ty value]
      save = \slot => write slot (row ++ ".raw") acc
      scale = \bits, slot =>
        let factor = row ++ ".factor"
            out = row ++ ".scaled"
            (splat, x) = broadcast lanes factor in
        literal factor bits :: splat ++ ["  " ++ out ++ " = fmul " ++ ty ++ " " ++ acc ++ ", " ++ x]
          ++ write slot out out
  in case result of
    SumOnly dst => save dst
    ScaledOnly bits dst => scale bits dst
    SumAndScaled raw bits dst => save raw ++ scale bits dst

-- Advance output rows together while retaining the source's left fold.
rowFold : AffineRead -> String -> String -> Nat -> List String
rowFold view tag row lanes =
  let col = row ++ ".col"
      acc = row ++ ".sum"
      (splat, seed) = broadcast lanes "%seed"
      term = [ "  " ++ col ++ ".base = mul i64 " ++ col ++ ", " ++ show view.colStride
             , "  " ++ col ++ ".offset = add i64 " ++ col ++ ".base, " ++ show view.offset ] ++
             readLanes ReadF32 lanes (acc ++ ".term") view.inputSlot row (BoundNat view.rowStride) (col ++ ".offset")
  in splat ++ reduce (tag ++ ".col") (bound view.cols) (vector lanes "float") seed [acc] term

-- Offsets delimit a contiguous slice of entries, including repeats and
-- empty slices. Only the sample load follows the indirect index.
segment : Nat -> Nat -> Nat -> Nat -> List String
segment offsets indices weights samples =
  let fetch = \ty, name, slot, ix => [atIndex ty name slot ix, load name ty]
      term = ["  %position = add i64 %lo, %col"] ++
             fetch "i64" "%index" indices "%position" ++
             fetch "float" "%weight" weights "%position" ++
             fetch "float" "%sample" samples "%index" ++
             ["  %row.sum.term = fmul float %sample, %weight"]
  in fetch "i64" "%lo" offsets "%row" ++
     ["  %successor = add i64 %row, 1"] ++ fetch "i64" "%hi" offsets "%successor" ++
     ["  %count = sub i64 %hi, %lo"] ++ reduce "col" "%count" "float" "%seed" ["%row.sum"] term

arrayBody : CpuProfileId -> RowPartition -> ArrayAction -> List String
arrayBody hw part action =
  let rows = interval "row" "%begin" "%end"
  in case action of
    ScaleMap view bits dst =>
      literal "%factor" bits :: rows 1 (\_, _, _ =>
        [ "  %origin = mul i64 %row, " ++ show view.rowStride
        , "  %offset = add i64 %origin, " ++ show view.offset ] ++
        tiles "col" part.cols 1 (\_, _, _ =>
          readOperand ReadF32 1 "%item" view.inputSlot "%col" (show view.colStride) "%offset" ++
          ["  %scaled = fmul float %item, %factor"] ++
          address "float" "%out" dst "%row" (bound part.pitch) "%col" ++ [store "%out" "float" "%scaled"]))
    SumRows source seed _ result =>
      literal "%seed" seed :: case source of
        ReadRows view => rows (cpuLanes hw TF32) (\tag, row, lanes =>
          rowFold view tag row lanes ++ sumOutput row lanes result)
        SegmentedRows offsets indices weights samples => rows 1 (\_, row, _ =>
          segment offsets indices weights samples ++ sumOutput row 1 result)

-- A plan is internal to one binding. Neither the ABI nor the dispatch
-- symbol can be replaced between partitioning and emission.
export
data CpuArtifact : (0 v : VerifiedKernel) -> (0 args : List LaunchArg) -> (0 choice : CpuRequest) -> Type where
  LinkedRows : (v : VerifiedKernel) -> (args : List LaunchArg) -> (hw : CpuProfileId) ->
               (plan : CpuKernel hw) -> (name : String) ->
               (0 target : kernelOrder v = Rows hw choice) ->
               (0 exact : planCpuKernel hw v args choice target = Right plan) ->
               (0 symbol : dispatchName v.graph.fnName = Right name) -> CpuArtifact v args choice

export
emitArrayModule : (v : VerifiedKernel) -> (args : List LaunchArg) -> (choice : CpuRequest) ->
                  (hw : CpuProfileId) -> (0 target : kernelOrder v = Rows hw choice) ->
                  Either KernelError (CpuArtifact v args choice)
emitArrayModule v args choice hw target with (planCpuKernel hw v args choice target) proof exact
  _ | Left err = Left err
  _ | Right plan with (dispatchName v.graph.fnName) proof symbol
    _ | Left err = Left err
    _ | Right name = Right (LinkedRows v args hw plan name target exact symbol)

export cpuEntry : CpuArtifact v args choice -> String
cpuEntry (LinkedRows v _ _ _ _ _ _ _) = v.graph.fnName
export cpuArguments : CpuArtifact v args choice -> List LaunchArg
cpuArguments (LinkedRows _ args _ _ _ _ _ _) = args
export cpuAlignments : CpuArtifact v args choice -> List Nat
cpuAlignments (LinkedRows _ _ _ plan _ _ _ _) = map (const abiAlignment) plan.slots
export cpuPartition : CpuArtifact v args choice -> RowPartition
cpuPartition (LinkedRows _ _ _ plan _ _ _ _) = plan.partition
export cpuTarget : CpuArtifact v args choice -> HwTarget
cpuTarget (LinkedRows _ _ hw _ _ _ _ _) = cpuTargetOf hw

export
cpuIR : CpuArtifact v args choice -> String
cpuIR (LinkedRows v _ hw kernel name _ _ _) =
  -- A worker with no output rows has no views to borrow.
  let body = case (kernel.partition.rows, kernel.partition.cols) of
        (BoundNat 0, _) => []
        (_, BoundNat 0) => []
        _ => ["  %empty = icmp eq i64 %begin, %end",
              "  br i1 %empty, label %done, label %work", "work:"] ++
             abiParams 0 kernel.slots ++
             (case kernel.work of
                OrderedDot op => dot kernel.partition op
                OrderedArray op => arrayBody hw kernel.partition op) ++
             ["  br label %done", "done:"]
      entry = "define void " ++ name ++ "(ptr %args, i64 %begin, i64 %end) {"
  in unlines (["target triple = \"" ++ targetTriple (hwTargetId (kernelTarget v)) ++ "\"", "",
               entry, "entry:"] ++ body ++ ["  ret void", "}"])
