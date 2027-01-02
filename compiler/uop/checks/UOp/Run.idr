-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| What a function without a heap answers, worked out by value. A graph before
||| a pass and the graph after it must answer alike.
module UOp.Run

import Data.Bits
import Data.List
import Data.SortedMap as SM
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Literal
import UOp.Op
import UOp.Pass.Rewrite.Rules
import UOp.Switch
import UOp.Value

%default total

public export
data Val = Scalar ConstVal | Built Nat (List Val) | Slots (List ConstVal)

public export
data Stop = Crashed CrashCause Loc | Unanswered | OutOfFuel

known : Maybe a -> Either Stop a
known = maybe (Left Unanswered) Right

external : External -> UOpNode -> List ConstVal -> Maybe ConstVal
external (BuiltinCall s) n cs = foldBuiltinExtCallWithTy s n.ty cs
external (RustCall f) n cs = case (f, cs) of
  ("idris_rt_small_word", [CBits W64 Signed x]) => Just (CBig (toSigned W64 (2 * x) `div` 2))
  ("idris_rt_big_and", [CBig a, CBig b]) => Just (CBig (a .&. b))
  ("idris_rt_big_or",  [CBig a, CBig b]) => Just (CBig (a .|. b))
  ("idris_rt_big_xor", [CBig a, CBig b]) => Just (CBig (xor a b))
  ("idris_rt_big_div", [CBig a, CBig b]) => Just (CBig (a `div` b))
  ("idris_rt_big_mod", [CBig a, CBig b]) => Just (CBig (a `mod` b))
  _ => foldRuntimeExtCallWithTy f n.ty cs

nonZero : ConstVal -> Bool
nonZero (CBig x) = x /= 0
nonZero c = nonZeroLiteral c

compute : UOpNode -> List Val -> Either Stop Val
compute n vs = case (n.instr, vs) of
  (InstWhere, [Scalar (CBool c), a, b]) => Right (if c then a else b)
  (InstCon _ cid _, _) => Right (Built cid vs)
  (InstTag, [Built cid _]) => Right (Scalar (CBits W32 Unsigned (cast cid)))
  (InstField _ _ i, [Built _ fs]) => known (getAt i fs)
  (InstGuard GuardNonZero cause loc, [Scalar d]) => if nonZero d then Right (Scalar d) else Left (Crashed cause loc)
  (InstGuard GuardInBounds cause loc, [v@(Scalar (CBits W64 Signed i)), Scalar (CBits W64 Signed len)]) =>
    if 0 <= i && i < len then Right v else Left (Crashed cause loc)
  (InstLoad, [Slots xs]) => Right (Scalar (CBits W64 Signed (cast (length xs))))
  (InstLoad, [Slots xs, Scalar (CBits W64 Signed i)]) =>
    if i < 0 then Left Unanswered else Scalar <$> known (getAt (cast i) xs)
  _ => known $ do
    cs <- traverse (\case Scalar c => Just c; _ => Nothing) vs
    Scalar <$> case (n.instr, cs) of
      (InstConst c, [])  => Just c
      (InstAlu op, _)    => foldAlu op n.ty cs
      (InstCast op, [c]) => foldCast op n.ty c
      (InstExtCall f, _) => external f n cs
      _ => Nothing

Env : Type
Env = SM.SortedMap UOpId Val

-- An unscheduled value is worked out wherever it is read, so no round of a
-- loop can meet one of the round before.
value : Nat -> FnGraph -> Env -> UOpId -> Either Stop Val
value Z _ _ _ = Left OutOfFuel
value (S k) g env u = case SM.lookup u env of
  Just v  => Right v
  Nothing => do
    n <- known (lookupNode u g.nodes)
    if opRole n.op == RolePure then traverse (value k g env) n.src >>= compute n else Left Unanswered

operands : FnGraph -> Env -> UOpNode -> Either Stop (List Val)
operands g env n = traverse (value (length g.nodes) g env) n.src

-- A jump goes to a child of an enclosing region, which runs it with the
-- values that it had itself.
data Exit = Give Val | Goto RegionId (List Val)

mutual
  export
  run : (fuel : Nat) -> List FnGraph -> FnGraph -> List Val -> Either Stop Val
  run fuel fns g args = region fuel fns g g.root args SM.empty >>= \case
    Give v => Right v
    Goto _ _ => Left Unanswered

  call : Nat -> List FnGraph -> FnId -> List Val -> Either Stop Val
  call Z _ _ _ = Left OutOfFuel
  call (S k) fns f args = known (find ((== f) . (.fnId)) fns) >>= \g => run k fns g args

  region : Nat -> List FnGraph -> FnGraph -> RegionId -> List Val -> Env -> Either Stop Exit
  region Z _ _ _ _ _ = Left OutOfFuel
  region (S k) fns g here args outer = do
    r <- known (lookupRegion here g.regions)
    env <- foldlM (statement k fns g) (foldl (\e, (a, v) => SM.insert a.argId v e) outer (zip r.args args)) r.stmts
    t <- known (lookupNode r.term g.nodes)
    vs <- operands g env t
    case (t.instr, vs) of
      (InstReturn, [v]) => Right (Give v)
      (InstCrash cause loc, []) => Left (Crashed cause loc)
      (InstTailCall f _, _) => Give <$> call k fns f vs
      (InstJump to, _) => rounds k fns g here env (Goto to vs)
      (InstSwitch arms other, [Scalar c]) => do
        key <- known (switchKey c)
        region k fns g (dispatch key arms other) [] env >>= rounds k fns g here env
      _ => Left Unanswered

  statement : Nat -> List FnGraph -> FnGraph -> Env -> UOpId -> Either Stop Env
  statement fuel fns g env u = do
    n <- known (lookupNode u g.nodes)
    vs <- operands g env n
    v <- case n.instr of
      InstCall f _ => call fuel fns f vs
      _ => compute n vs
    Right (SM.insert u v env)

  rounds : Nat -> List FnGraph -> FnGraph -> RegionId -> Env -> Exit -> Either Stop Exit
  rounds _ _ _ _ _ (Give v) = Right (Give v)
  rounds fuel fns g here env (Goto to vs) =
    if (lookupRegion to g.regions >>= (.parent)) /= Just here then Right (Goto to vs) else case fuel of
      Z => Left OutOfFuel
      S k => region k fns g to vs env >>= rounds k fns g here env
