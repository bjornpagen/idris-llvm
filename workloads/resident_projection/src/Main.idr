-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Bind a strict dense Metal manifest entry to caller inputs, a persistent
||| weight and a caller output. The shader and plan share a directory.
module Main

import Array.ML
import Data.List
import Data.List1
import Data.String
import System
import System.File.ReadWrite
import System.File.Virtual

%default total

record Axis where
  constructor MkAxis
  groups : Nat
  block : Nat

record Projection where
  constructor MkProjection
  entry : String
  rows, cols, inner : Nat
  x, y : Axis

refuse : RefusalReason -> String -> Either Refusal a
refuse why what = Left (MkRefusal what "resident_projection" why
  "Pipe a dense_exact F32 element_2d row from the Metal emitter manifest.")

extent : String -> Either Refusal Nat
extent token =
  case the (Maybe Nat) (parsePositive token) of
    Just n => if n > 0 && show n == token
                 then Right n
                 else refuse InvalidBounds ("invalid positive extent " ++ token)
    Nothing => refuse InvalidBounds ("invalid extent " ++ token)

axis : Nat -> String -> String -> String -> Either Refusal Axis
axis size rule count threads = do
  g <- extent count
  b <- extent threads
  if rule == "const:" ++ count && (minus g 1) * b < size && size <= g * b
    then Right (MkAxis g b)
    else refuse UnsupportedShape "launch geometry does not cover exactly the required groups"

-- The operation identifies the layout and buffer ABI. A dense kernel that
-- allows reassociation, uses a tiled launch or transposes its RHS is distinct.
projection : List String -> Either Refusal Projection
projection [name, "dense_exact", "f32", "f32", m, n, k, "element_2d",
            gx, gy, "const:1", nx, ny, "1", bx, by, "1",
            "0", "0", "0", "0", "0", "0", file] = do
  r <- extent m
  c <- extent n
  d <- extent k
  x <- axis c gx nx bx
  y <- axis r gy ny by
  if file == name ++ ".metal" && not (null name) && all (\ch => isAlphaNum ch || ch == '_') (unpack name)
    then Right (MkProjection name r c d x y)
    else refuse CompileError "the entry name and Metal source disagree"
projection _ = refuse UnsupportedArithContract "unsupported Metal manifest entry"

row : List String -> String
row = joinBy "\t"

binding : TensorBindingDesc -> List String
binding b =
  let role = case b.placement of
               ResidentReadOnly => "readonly_weight"
               other => placementTag other
  in [ row ["alloc", b.slotName, role, show b.backingBytes, show (dtypeBytes b.dtype), "caller"]
     , row ["view", b.slotName, b.slotName, dtypeTag b.dtype, show b.rows, show b.cols,
            show b.rowStride, show b.colStride, show (b.offset * dtypeBytes b.dtype), "0"] ]

render : Projection -> String
render p =
  let lhs = { role := RoleLhsInput, placement := CallerInput }
              (describeOutputBinding "lhs" 1 p.rows p.inner F32)
      rhs = { role := RoleRhsWeight, placement := ResidentReadOnly }
              (describeOutputBinding "rhs" 2 p.inner p.cols F32)
      out = describeOutputBinding "out" 0 p.rows p.cols F32
      grid = "const:" ++ show p.x.groups ++ ";const:" ++ show p.y.groups ++ ";const:1"
      block = show p.x.block ++ "x" ++ show p.y.block ++ "x1"
      shape = joinBy "x" [show p.rows, show p.cols, show p.inner]
      kernel = row ["kernel", p.entry, p.entry ++ ".metal", p.entry, arithPolicyTag StrictOrder,
                    "element_2d", shape, grid, block, "0", "-",
                    "buf:0:lhs:r,buf:1:rhs:r,buf:2:out:w"]
  in unlines ([row ["plan", p.entry]] ++ concatMap binding [lhs, rhs, out] ++ [kernel])

report : Refusal -> IO ()
report err = do
  _ <- fPutStrLn stderr (formatRefusal err)
  exitFailure

main : IO ()
main = do
  _ :: args <- getArgs | [] => exitFailure
  if args == ["--help"]
    then putStrLn "resident_projection [--target=metal] [--plan=tsv] < dense-row.tsv > plan.tsv"
    else if all (\a => elem a ["--plan", "--plan=tsv", "--target=metal"]) args
      then do
        line <- getLine
        case projection (toList (split (== '\t') line)) of
          Left err => report err
          Right p => putStr (render p)
      else report (MkRefusal "unsupported option" "resident_projection" UnsupportedTarget
                   "Use --target=metal --plan=tsv with one dense_exact F32 row on stdin.")
