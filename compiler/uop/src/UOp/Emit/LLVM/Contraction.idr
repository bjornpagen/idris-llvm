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

-- Derive both signatures and the pointer-vector unpacking from each source
-- parameter. Runtime dimensions are passed by address in the argument table.
record Parameter where
  constructor Param
  formal, actual : String
  bindings : List String

abiParams : Nat -> List (Ty, OwnershipMode) -> Either String (List Parameter)
abiParams _ [] = Right []
abiParams i ((ty, mode) :: rest) = do
  let x = arg i
      slot = [ "  " ++ x ++ ".slot = getelementptr ptr, ptr %args, i64 " ++ show i
             , "  " ++ x ++ " = load ptr, ptr " ++ x ++ ".slot, align 1" ]
      buffer = \attrs => Param ("ptr " ++ attrs ++ " " ++ x) ("ptr " ++ x) slot
  p <- case (ty, mode) of
    (TLArray 1 _, Borrow) => Right (buffer "readonly")
    (TArray 1 _, Borrow) => Right (buffer "readonly")
    (TLArray 1 _, Unique) => Right (buffer "writeonly")
    (TInt W64 Signed, Borrow) =>
      Right (Param ("i64 " ++ x) ("i64 " ++ x ++ ".value")
              (slot ++ ["  " ++ x ++ ".value = load i64, ptr " ++ x ++ ", align 1"]))
    _ => Left ("CPU kernel expects a flat view or signed i64 bound at " ++ arg i)
  pure (p :: !(abiParams (S i) rest))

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

tiles : String -> AffineBound -> Nat -> (String -> String -> Nat -> List String) -> List String
tiles _ (BoundNat 0) _ _ = []
tiles tag hi 1 body = strip tag "0" (bound hi) 1 body
-- Static domains omit unreachable full blocks and empty cleanup loops.
-- Dynamic domains recover the cleanup origin from the terminating phi.
tiles tag (BoundNat n) width body =
  let rest = natMod n width
      stop = show (minus n rest)
      full = if n < width then [] else strip tag "0" stop width body
  in if rest == 0 then full else full ++ strip (tag ++ ".tail") stop (show n) 1 body
tiles tag hi width body =
  strip tag "0" (bound hi) width body ++ strip (tag ++ ".tail") ("%" ++ tag) (bound hi) 1 body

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

writeResult : CpuResult -> Nat -> RowPartition -> String -> String -> List String
writeResult result lanes part row col =
  let f32 = vector lanes "float"
      addr = \ty => address ty row part.output row (bound part.pitch) col
  in case result of
    WriteF32 => addr "float" ++ [store row f32 (row ++ ".acc")]
    Narrow fmt =>
      let ty = shortTy fmt
          dst = vector lanes ty in
      addr ty ++
      [ "  " ++ row ++ ".result = fptrunc " ++ f32 ++ " " ++ row ++ ".acc to " ++ dst
      , store row dst (row ++ ".result") ]

block : CpuDot hw -> String -> Nat -> String -> String -> Nat -> List String
block op i height tag j lanes =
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
      write = \r => writeResult op.result lanes op.partition r j
  in origins ++ reduce (tag ++ ".k") (bound op.inner) ty seed (map (++ ".acc") rows)
       (rhs ++ concatMap term rows) ++ concatMap write rows

dot : CpuDot hw -> List String
dot op =
  let s = op.decision.sched in
  tiles "m" op.partition.rows s.tileM $ \tag, i, h =>
    tiles (tag ++ ".n") op.partition.cols s.tileN (block op i h)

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
     ["  %end = add i64 %row, 1"] ++ fetch "i64" "%hi" offsets "%end" ++
     ["  %count = sub i64 %hi, %lo"] ++ reduce "col" "%count" "float" "%seed" ["%sum"] term

arrayBody : ArrayKernel -> List String
arrayBody op =
  let rows = \body => tiles "row" op.rows 1 $ \_, _, _ => body
  in case op.action of
    ScaleMap view bits dst =>
      literal "%factor" bits :: rows (rowOrigin view ++ tiles "col" view.cols 1 (\_, _, _ =>
        readColumn view "%item" ++ ["  %scaled = fmul float %item, %factor"] ++
        address "float" "%out" dst "%row" (bound view.cols) "%col" ++ [store "%out" "float" "%scaled"]))
    SumRows source seed _ result =>
      literal "%seed" seed :: rows (rowFold source ++ sumOutput result)

||| The bridge verifies the graph and provides nonnegative dimensions,
||| in-range views, a fresh output, and a validated LLVM symbol.
export
emitCpuContraction : HwProfile -> VerifiedKernel -> Either String String
emitCpuContraction hw verified = do
  let fg = verified.graph
  kernel <- planCpuKernel hw verified
  ps <- abiParams 0 fg.params
  let body = case kernel of
               OrderedDot op => dot op
               OrderedArray op => arrayBody op
      name = "@" ++ fg.fnName
  pure (unlines (["define void " ++ name ++ "(" ++ joinBy ", " (map (.formal) ps) ++ ") {", "entry:"]
                 ++ body ++ ["  ret void", "}", "", "define void " ++ name ++ "_dispatch(ptr %args) {"]
                 ++ concatMap (.bindings) ps ++
                 ["  call void " ++ name ++ "(" ++ joinBy ", " (map (.actual) ps) ++ ")", "  ret void", "}"]))
