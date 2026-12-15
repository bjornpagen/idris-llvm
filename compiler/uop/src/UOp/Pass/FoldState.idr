-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Keep each constructor's actual observer DAG, including repeated operands.
module UOp.Pass.FoldState

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Pass.Tail
import UOp.Typed
import UOp.Types

%default total

-- A recursive observation names the consumer of that child. Its sum
-- can differ from the enclosing sum, even within one recursive family.
public export
record Child where
  constructor Inspect
  value : UOpId
  position : Nat
  observer : String
  domain : Nat

public export
record Equation where
  constructor Observe
  payloads : List (UOpId, Nat)
  children : List Child
  code : List UOpNode
  returned : UOpId

export
data FoldSpec = FoldBy Nat Ty (Slots Equation) (Maybe (AccumOp, ConstVal))

export
(.sid) : FoldSpec -> Nat
(.sid) (FoldBy s _ _ _) = s

export
(.result) : FoldSpec -> Ty
(.result) (FoldBy _ t _ _) = t

export
(.basis) : FoldSpec -> Maybe (AccumOp, ConstVal)
(.basis) (FoldBy _ _ _ b) = b

export
equation : FoldSpec -> Nat -> Maybe Equation
equation (FoldBy _ _ rules _) cid = slotAt cid rules

-- Only bound scalar values are ready. A recursive result replaces a
-- field at the observing call. The field itself is not a scalar.
record Cursor where
  constructor Reading
  ready : SM.SortedMap UOpId ()
  fields : List (UOpId, Nat)
  calls : List Child
  rev : List UOpNode

bindValue : UOpId -> Cursor -> Cursor
bindValue u st = {ready $= SM.insert u ()} st

-- Retain exact operand order and widths. A proof of definedness local
-- to the consumer (for example a divisor guard) would have to move too.
plain : Ty -> Bool
plain t = t == TBig || (isUnboxedScalar t && not (isStrictlyLinearTy t))

movable : UOpNode -> Bool
movable n = plain n.ty && case n.instr of
  InstConst _ => True
  InstAlu op => not (aluRequiresNonZero op)
  InstCast op => not (castNeedsFinite op) && floatingRecipe n
  InstWhere => floatingRecipe n
  _ => False

observeArm : FnGraph -> (UOpId -> Maybe UOpNode) -> Nat -> Nat -> Slots Ty ->
             UOpId -> RegionNode -> Maybe Equation
observeArm g fetch sid cid types arg arm = do
  guard (arm.kind == RgnSwitchArm && null arm.args && null arm.decls && arm.parent == Just g.root)
  state <- foldlM statement (Reading SM.empty [] [] []) arm.stmts
  end <- fetch arm.term
  [v] <- pure end.src | _ => Nothing
  (out, final) <- case end.instr of
    InstReturn => do
      paid <- need state [v]
      pure (v, paid)
    InstTailCall name => do
      paid <- recur state name end.nodeId v
      pure (end.nodeId, paid)
    _ => Nothing
  pure (Observe final.fields final.calls (reverse final.rev) out)
  where
    project : UOpNode -> Maybe (Nat, Ty)
    project n = do
      InstField s c i <- pure n.instr | _ => Nothing
      guard (s == sid && c == cid && n.src == [arg] && n.home == arm.rgnId)
      ty <- slotAt i types
      guard (ty == n.ty)
      pure (i, ty)

    recur : Cursor -> String -> UOpId -> UOpId -> Maybe Cursor
    recur state name u v = do
      (i, TSum t) <- fetch v >>= project | _ => Nothing
      pure (bindValue u ({calls $= (Inspect u i name t ::)} state))

    recordValue : UOpNode -> Cursor -> Either () Cursor
    recordValue n st =
      if movable n
        then Right (bindValue n.nodeId ({rev $= (n ::)} st))
        else Left ()

    need : Cursor -> List UOpId -> Maybe Cursor
    need st xs = case foldRecipes g.nodes fetch (\s, u => isJust (SM.lookup u s.ready))
                                  (const ()) recordValue xs st of
      Left _ => Nothing
      Right next => Just next

    statement : Cursor -> UOpId -> Maybe Cursor
    statement st u = do
      n <- fetch u
      case (n.instr, n.src) of
        (InstField {}, _) => do
          (i, t) <- project n
          pure (if plain t then bindValue u ({fields $= ((u,i) ::)} st) else st)
        (InstCall name, [v]) => do
          guard (n.ty == g.retTy)
          recur st name u v
        (InstExtCall _, _) => do
          guard (isJust (classifyAccumComb n g.retTy))
          before <- need st n.src
          pure (bindValue u ({rev $= (n ::)} before))
        _ => Nothing

-- The seed is only an invitation to close a loop. The loop construction
-- checks every actual terminal and recurrence against it.
export
recognizeFold : SM.SortedMap Nat SumMeta -> FnGraph -> Maybe FoldSpec
recognizeFold sums g = do
  root <- fastRootRegion g
  [MkBlockArg x (TSum sid) Owned] <- pure root.args | _ => Nothing
  [tag] <- pure root.stmts | _ => Nothing
  guard (plain g.retTy && null root.decls)
  t <- lookupNode tag g.nodes
  guard (t.instr == InstTag && t.src == [x])
  sw <- lookupNode root.term g.nodes
  InstSwitch arms fallback <- pure sw.instr | _ => Nothing
  guard (sw.src == [tag])
  meta <- SM.lookup sid sums
  let nodes = SM.fromList (map (\n => (n.nodeId, n)) g.nodes)
      regions = SM.fromList (map (\r => (r.rgnId, r)) g.regions)
      -- The first occurrence is the dispatch edge for each label.
      entries : SM.SortedMap Integer RegionId
      entries = foldl (\m, (k, r) => SM.insert k r m) SM.empty (reverse arms)
      fetch = \u => SM.lookup u nodes
      one : Nat -> List Ty -> Maybe Equation
      one = \cid, fields => do
        arm <- SM.lookup (fromMaybe fallback (SM.lookup (cast cid) entries)) regions
        observeArm g fetch sid cid (slotsOf fields) x arm
  rules <- enumerate one 0 meta.ctors
  let hint = do op <- head' (mapMaybe (\n => classifyAccumComb n g.retTy) g.nodes)
                seed <- head' (mapMaybe (\a => fetch a.returned >>= literal) rules)
                pure (op, seed)
  pure (FoldBy sid g.retTy (slotsOf rules) hint)
  where
    literal : UOpNode -> Maybe ConstVal
    literal n = case n.instr of InstConst k => Just k; _ => Nothing

    enumerate : (Nat -> a -> Maybe b) -> Nat -> List a -> Maybe (List b)
    enumerate _ _ [] = Just []
    enumerate f i (x :: xs) = [| f i x :: enumerate f (S i) xs |]
