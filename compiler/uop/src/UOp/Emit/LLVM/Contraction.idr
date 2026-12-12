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
import UOp.Schedule.Spec
import UOp.Types

%default total

arg : Nat -> String
arg i = "%arg" ++ show i

bound : AffineBound -> String
bound (BoundArg i) = arg i
bound (BoundNat n) = show n

-- Quoted LLVM identifiers preserve source names such as Signal.sum'.
-- Object symbols must not contain a NUL or a target control prefix.
dispatchName : String -> Either String String
dispatchName name =
  let chars = unpack name in
  if any (\c => ord c < 32) chars then Left "CPU kernel name contains a control character"
  else Right ("@\"" ++ concatMap escape chars ++ "_dispatch\"")
  where
    escape : Char -> String
    escape '"' = "\\22"
    escape '\\' = "\\5C"
    escape c = singleton c

-- Every partition sees the original argument table. A dynamic extent
-- can also be a stride or a reduction bound, so it keeps its full value.
abiParams : Nat -> List CpuBinding -> List String
abiParams _ [] = []
abiParams i (role :: rest) =
  let x = arg i
      slot = "  " ++ x ++ ".slot = getelementptr ptr, ptr %args, i64 " ++ show i
      pointer = \name => "  " ++ name ++ " = load ptr, ptr " ++ x ++ ".slot, align 1"
      loadSlot = case role of
        SharedExtent => [pointer (x ++ ".ref"), "  " ++ x ++ " = load i64, ptr " ++ x ++ ".ref, align 1"]
        SharedInput _ => [pointer x]
        ExclusiveRows _ => [pointer x]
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
load name ty = "  " ++ name ++ " = load " ++ ty ++ ", ptr " ++ name ++ ".ptr, align 1"

store : String -> String -> String -> String
store name ty value = "  store " ++ ty ++ " " ++ value ++ ", ptr " ++ name ++ ".ptr, align 1"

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
      (br, bc) = if reprIsTransposed op.desc.rhs.repr then (j, k) else (k, j)
      rhs = readOperand op.input lanes b op.desc.rhs.bufSlot br (bound op.rhsPitch) bc
      term : String -> List String
      term = \r =>
        let a = r ++ ".lhs"
            splat = case lanes of
                      1 => []
                      _ => [ "  " ++ a ++ ".first = insertelement " ++ ty ++ " poison, float " ++ a ++ ", i32 0"
                           , "  " ++ a ++ ".vec = shufflevector " ++ ty ++ " " ++ a ++ ".first, " ++ ty
                               ++ " poison, <" ++ show lanes ++ " x i32> zeroinitializer" ]
            x = case lanes of 1 => a; _ => a ++ ".vec" in
        readOperand op.input 1 a op.desc.lhs.bufSlot r (bound op.lhsPitch) k ++ splat ++
        ["  " ++ r ++ ".acc.term = fmul " ++ ty ++ " " ++ x ++ ", " ++ b]
      write = \r => writeResult op lanes part r j
  in origins ++ reduce (tag ++ ".k") (bound op.inner) ty seed (map (++ ".acc") rows)
       (rhs ++ concatMap term rows) ++ concatMap write rows

dot : RowPartition -> CpuDot hw -> List String
dot part op =
  let s = op.decision.sched in
  interval "m" "%begin" "%end" s.tileM $ \tag, i, h =>
    tiles (tag ++ ".n") part.cols s.tileN (block part op i h)

-- The literal's exact 64-bit payload survives the same explicit narrowing
-- on the host and in the UOp expression, including signed zero.
literal : String -> Bits64 -> String
literal name bits = "  " ++ name ++ " = fptrunc double bitcast (i64 " ++ show bits ++ " to double) to float"

-- Both results use the same completed fold. No input is reread and the
-- scale never crosses a rounding point in the reduction.
sumOutput : SumOutput -> List String
sumOutput result =
  let save = \slot => address "float" "%raw" slot "%row" "1" "0" ++ [store "%raw" "float" "%sum"]
      scale = \bits, slot =>
        [literal "%factor" bits, "  %scaled = fmul float %sum, %factor"] ++
        address "float" "%out" slot "%row" "1" "0" ++ [store "%out" "float" "%scaled"]
  in case result of
    SumOnly dst => save dst
    ScaledOnly bits dst => scale bits dst
    SumAndScaled raw bits dst => save raw ++ scale bits dst

rowOrigin : AffineRead -> List String
rowOrigin view =
  [ "  %origin = mul i64 %row, " ++ show view.rowStride
  , "  %offset = add i64 %origin, " ++ show view.offset ]

readColumn : AffineRead -> String -> List String
readColumn view name =
  readOperand ReadF32 1 name view.inputSlot "%col" (show view.colStride) "%offset"

-- Offsets delimit a contiguous slice of entries, including repeats and
-- empty slices. Only the sample load follows the indirect index.
rowFold : RowSource -> List String
rowFold (ReadRows view) =
  rowOrigin view ++ reduce "col" (bound view.cols) "float" "%seed" ["%sum"] (readColumn view "%sum.term")
rowFold (SegmentedRows offsets indices weights samples) =
  let fetch = \ty, name, slot, ix => [atIndex ty name slot ix, load name ty]
      term = ["  %position = add i64 %lo, %col"] ++
             fetch "i64" "%index" indices "%position" ++
             fetch "float" "%weight" weights "%position" ++
             fetch "float" "%sample" samples "%index" ++
             ["  %sum.term = fmul float %sample, %weight"]
  in fetch "i64" "%lo" offsets "%row" ++
     ["  %successor = add i64 %row, 1"] ++ fetch "i64" "%hi" offsets "%successor" ++
     ["  %count = sub i64 %hi, %lo"] ++ reduce "col" "%count" "float" "%seed" ["%sum"] term

arrayBody : RowPartition -> ArrayAction -> List String
arrayBody part action =
  let rows = \body => interval "row" "%begin" "%end" 1 $ \_, _, _ => body
  in case action of
    ScaleMap view bits dst =>
      literal "%factor" bits :: rows (rowOrigin view ++ tiles "col" part.cols 1 (\_, _, _ =>
        readColumn view "%item" ++ ["  %scaled = fmul float %item, %factor"] ++
        address "float" "%out" dst "%row" (bound part.pitch) "%col" ++ [store "%out" "float" "%scaled"]))
    SumRows source seed _ result =>
      literal "%seed" seed :: rows (rowFold source ++ sumOutput result)

||| The caller supplies in-range views and fresh outputs. Disjoint calls
||| satisfy 0 <= begin <= end <= rows and share only immutable reads.
export
emitCpuContraction : HwProfile -> VerifiedKernel -> Either String String
emitCpuContraction hw verified = do
  let fg = verified.graph
  kernel <- planCpuKernel hw verified
  name <- dispatchName fg.fnName
  -- A worker with no output rows has no views to borrow.
  let body = case (kernel.partition.rows, kernel.partition.cols) of
        (BoundNat 0, _) => []
        (_, BoundNat 0) => []
        _ => ["  %empty = icmp eq i64 %begin, %end",
              "  br i1 %empty, label %done, label %work", "work:"] ++
             abiParams 0 kernel.slots ++
             (case kernel.work of
                OrderedDot op => dot kernel.partition op
                OrderedArray op => arrayBody kernel.partition op) ++
             ["  br label %done", "done:"]
      entry = "define void " ++ name ++ "(ptr %args, i64 %begin, i64 %end) {"
  pure (unlines ([entry, "entry:"] ++ body ++ ["  ret void", "}"]))
