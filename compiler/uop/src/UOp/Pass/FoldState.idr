-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Recover a constructor algebra from a checked unary recursive observer.
module UOp.Pass.FoldState

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineGraph
import UOp.Pass.Tail
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

||| A step observes one contribution and distinct recursive children.
||| Field indices are constructor slots, never SSA ids in the observer.
public export
data Contribution = Fixed ConstVal | Payload Nat

public export
record FoldSpec where
  constructor FoldBy
  sid : Nat
  baseCtor : Nat
  base : ConstVal
  stepCtor : Nat
  weight : Contribution
  slots : List Nat
  combine : AccumOp

export
(.result) : FoldSpec -> Ty
(.result) spec = accumTy spec.combine

-- Consume a closed expression tree. The node spine bounds expansion
-- even for a DAG with repeated subexpressions. Every evaluated statement
-- must belong to this tree, including the projected recursive arguments.
stepTerms : FnGraph -> RegionNode -> Nat -> Nat -> UOpId -> AccumOp ->
            UOpId -> Maybe (Contribution, List Nat)
stepTerms g arm sid cid arg op top = go g.nodes [top] [] [] []
  where
    go : List UOpNode -> List UOpId -> List UOpId -> List Nat -> List Contribution ->
         Maybe (Contribution, List Nat)
    go _ [] seen slots [weight] = do
      guard (not (null slots) && all (\u => elem u seen) arm.stmts)
      pure (weight, sort slots)
    go _ [] _ _ _ = Nothing
    go [] (_ :: _) _ _ _ = Nothing
    go (_ :: ns) (u :: us) seen slots lits = do
      n <- lookupNode u g.nodes
      guard (n.ty == g.retTy && n.flags == 0)
      case (n.instr, n.src) of
        (InstConst k, []) => go ns us seen slots (Fixed k :: lits)
        (InstField s c i, [v]) => do
          guard (s == sid && c == cid && v == arg && n.home == arm.rgnId)
          go ns us (u :: seen) slots (Payload i :: lits)
        (InstCall _ name, [v]) => do
          guard (name == g.fnName && n.home == arm.rgnId)
          fld <- lookupNode v g.nodes
          InstField s c i <- pure fld.instr | _ => Nothing
          guard (s == sid && c == cid && fld.src == [arg] && fld.flags == 0 &&
                 fld.home == arm.rgnId && not (elem i slots))
          go ns us (u :: v :: seen) (i :: slots) lits
        (_, [a,b]) => do
          guard (n.home == arm.rgnId && classifyAccumComb n g.retTy == Just op)
          go ns (a :: b :: us) (u :: seen) slots lits
        _ => Nothing

export
recognizeFold : FnGraph -> Maybe FoldSpec
recognizeFold g = do
  [(TSum sid, Owned)] <- pure g.params | _ => Nothing
  [_,_,_] <- pure g.regions | _ => Nothing
  root <- fastRootRegion g
  [x] <- pure root.params | _ => Nothing
  [tag] <- pure root.stmts | _ => Nothing
  t <- lookupNode tag g.nodes
  InstTag <- pure t.instr | _ => Nothing
  guard (t.src == [x] && t.flags == 0)
  sw <- lookupNode root.term g.nodes
  InstSwitch arms fallback <- pure sw.instr | _ => Nothing
  guard (sw.src == [tag] && sw.flags == 0)
  let arm : Nat -> Maybe RegionNode
      arm i = lookupRegion (dispatch (cast i) arms fallback) g.regions
  a <- arm 0
  b <- arm 1
  let (baseCtor, nil, stepCtor, step) = if null a.stmts
        then (the Nat 0, a, the Nat 1, b) else (1, b, 0, a)
  guard (null nil.stmts && nil.rgnId /= step.rgnId)
  z <- returned nil
  InstConst initial <- pure z.instr | _ => Nothing
  end <- returned step
  op <- classifyAccumComb end g.retTy
  (weight, slots) <- stepTerms g step sid stepCtor x op end.nodeId
  pure (FoldBy sid baseCtor initial stepCtor weight slots op)
  where
    returned : RegionNode -> Maybe UOpNode
    returned r = do
      guard (r.kind == RgnSwitchArm && null r.params && r.parent == Just g.root)
      t <- lookupNode r.term g.nodes
      InstReturn <- pure t.instr | _ => Nothing
      [v] <- pure t.src | _ => Nothing
      n <- lookupNode v g.nodes
      guard (n.ty == g.retTy && n.flags == 0 && t.flags == 0)
      pure n
