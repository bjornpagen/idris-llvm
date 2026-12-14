-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Lower one observed argument vector. A caller with a known constructor
||| and the exit of a constructor producer use exactly the same worker ABI.
module UOp.Pass.InlineFuse

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Linear.ST
import UOp.Arena
import UOp.ExtSym
import UOp.Op
import UOp.Pass.InlineEnv
import UOp.Pass.InlineFold
import UOp.Pass.InlineGraph
import UOp.Typed
import UOp.Types
import UOp.Wire

%hide Prelude.(>>)
%default total

public export
record ConstructorFields where
  constructor FieldsOf
  sumId  : Nat
  ctorId : Nat
  types  : List Ty

||| The operands belong to the current caller. Only their representation
||| participates in the shared worker key.
public export
data Argument = Pass UOpId | Open ConstructorFields (List UOpId)

public export
actuals : List Argument -> List UOpId
actuals = concatMap (\arg => case arg of Pass v => [v]; Open _ vs => vs)

public export
shape : Argument -> Maybe (Nat, Nat)
shape (Pass _) = Nothing
shape (Open c _) = Just (c.sumId, c.ctorId)

public export
record Worker where
  constructor AtWorker
  index : Nat
  name : String

public export
directCall : UOpNode -> Worker -> List Argument -> UOpNode
directCall n w args = retargetCall n w.index w.name (actuals args)

-- Keep each unchanged mode and slot attached to the corresponding formal.
-- Opening a borrowed shell does not transfer ownership of its fields.
record Formals where
  constructor Bindings
  formals : List BlockArg
  minted : List UOpNode
  expanded : List (UOpId, List UOpId)
  boxes : List UOpId

bindFormals : RegionId -> UOpId -> List BlockArg -> List Argument -> Maybe Formals
bindFormals _ _ [] [] = Just (Bindings [] [] [] [])
bindFormals r fresh (a :: ps) (Pass _ :: args) = do
  more <- bindFormals r fresh ps args
  pure ({ formals $= (a ::) } more)
bindFormals r fresh (a :: ps) (Open c _ :: args) = do
  more <- bindFormals r (fresh + length c.types) ps args
  let fields = freshArgs fresh (map (\t => (t, a.argMode)) c.types)
      ids = map argId fields
      p = a.argId
      ty = TSum c.sumId
      box = if null ids
               then (mkPureNode p 0 ty r [] (InstConst (CAtom c.sumId c.ctorId))).node
               else (mkStmtNode p 0 ty r ids (InstCon c.sumId c.ctorId 0)).node
  pure (Bindings (fields ++ more.formals) (box :: more.minted) ((p, ids) :: more.expanded)
                 (if null ids then more.boxes else p :: more.boxes))
bindFormals _ _ _ _ = Nothing

||| All the slot changes happen simultaneously, including on self edges.
||| Constructor nodes are local substitutions for the ordinary field and
||| switch folders. No payload computation is moved to the worker.
export
specializeST : TypeEnv -> STTable s (List (List Ty)) -> Worker -> FnGraph ->
               List Argument -> ST s (Maybe FnGraph)
specializeST tenv sums w f args = do
  Just root <- pure (fastRootRegion f) | Nothing => pure Nothing
  Just slots <- pure (bindFormals f.root (definitionCapacity f) root.args args)
    | Nothing => pure Nothing
  let expand = \u => fromMaybe [u] (lookupAssoc u slots.expanded)
      change = \n => case directCallee n of
        Just name => if name == f.fnName
                            then retargetCall n w.index w.name (concatMap expand n.src)
                            else n
        _ => n
      entry = { args := slots.formals } (insertBindings root (slots.boxes ++ root.stmts))
      g = MkFnGraph w.name f.retTy f.root (slots.minted ++ map change f.nodes)
                    (replaceRegion entry f.regions)
  (folded, _) <- foldLocalConFieldsST sums g
  (selected, _) <- foldConstSwitchesST folded
  pure (Just (conservativeDce tenv selected))

public export
record ConstructorExit where
  constructor Yields
  term   : UOpId
  result : Argument

||| Replace precisely each successful return with the specialized call.
||| The producer's own graph retains its root, all statement prefixes,
||| failures and control flow. The continuation receives the field values
||| in place of the newly constructed cell.
export
routeExits : TypeEnv -> Worker -> FnGraph -> Ty -> List (Ty, OwnershipMode) ->
             List (ConstructorExit, Worker) -> Nat -> Maybe FnGraph
routeExits tenv w f output rest exits slot = do
  root <- fastRootRegion f
  let extra = freshArgs (definitionCapacity f) rest
      ids = map argId extra
      entry = { args $= (++ extra) } root
      returns = SM.fromList (map (\(e, target) => (e.term, (e.result, target))) exits)
      change = \n => case SM.lookup n.nodeId returns of
        Nothing => n
        Just (result, target) =>
          let argv = take slot ids ++ actuals [result] ++ drop slot ids
          in (mkTermNode n.nodeId 0 TUnit n.home argv (InstTailCall target.index target.name)).node
      g = MkFnGraph w.name output f.root (map change f.nodes)
                    (replaceRegion entry f.regions)
  pure (conservativeDce tenv g)
