-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| A saved word transports the residual rights of the suspended call.
||| Link each receipt to the actual save, selected arm and restored binders.
module UOp.Pass.FrameCredits

import Data.List
import Data.Maybe
import Data.SortedMap as SM
import Data.SortedSet as SS
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Wire
import UOp.Pass.Borrow
import UOp.Pass.Destination
import UOp.Pass.ExpandReuse
import UOp.Pass.FrameCycles
import UOp.Pass.Layout

%default total

Check : Type -> Type
Check = Either OwnershipError

record View where
  constructor Indexed
  graph : FnGraph
  nodes : DenseIndex UOpNode
  blocks : DenseIndex RegionNode
  cases : SM.SortedMap Integer RegionId

index : FnGraph -> View
index g =
  let nodes = denseFromKeyed (.nodeId) g.nodes
      blocks = denseFromKeyed (.rgnId) g.regions
      root = denseLookup g.root blocks
      keys = case root >>= (\r => denseLookup r.term nodes) of
        Just (MkUOpNode _ _ _ _ _ (InstSwitch arms _)) => SM.fromList arms
        _ => SM.empty
  in Indexed g nodes blocks keys

node : View -> UOpId -> Maybe UOpNode
node g u = denseLookup u g.nodes

root : View -> Maybe RegionNode
root g = denseLookup g.graph.root g.blocks

frame : View -> UOpId -> FrameKind -> Nat -> Maybe (List UOpId)
frame g u kind off = do
  n <- node g u
  guard (n.instr == InstFrameOp kind off)
  pure n.src

literal : View -> UOpId -> Nat -> Maybe ()
literal g u i = do
  n <- node g u
  guard (n.instr == InstConst (CBits W64 Signed (maskBits W64 (cast i))))

relative : View -> UOpId -> Nat -> UOpId -> Maybe ()
relative g top amount p = do
  MkUOpNode _ _ _ _ [x, k] (InstAlu AluSub) <- node g p | _ => Nothing
  guard (x == top)
  literal g k amount

-- Only the packer can create a layout. Its proof covers bounds and
-- alignment. Here the actual machine operands must agree with that layout.
slots : View -> (UOpId -> Maybe ()) -> View -> (UOpId -> Maybe ()) -> Activation -> Maybe ()
slots writer writeBase reader readBase a = go a.fields a.stores a.actuals a.loads
  where
    go : List Capture -> List UOpId -> List UOpId -> List UOpId -> Maybe ()
    go [] [] [] [] = Just ()
    go (f :: fs) (s :: ss) (x :: xs) (v :: vs) = do
      [p, u] <- frame writer s FrameFieldStore f.offset | _ => Nothing
      [q] <- frame reader v FrameFieldLoad f.offset | _ => Nothing
      load <- node reader v
      guard (u == x && load.ty == f.ty)
      writeBase p
      readBase q
      go fs ss xs vs
    go _ _ _ _ = Nothing

-- A physical site can be copied along a shared join. The saving IDs
-- then change, while every copy resumes at the same dispatcher arm.
record Route where
  constructor Routed
  enter : List UOpId
  leave : List UOpId
  exitId : UOpId
  params : List UOpId

route : SM.SortedMap String View -> Activation -> Maybe Route
route gs a = do
  caller <- SM.lookup a.caller gs
  disp <- SM.lookup a.dispatch gs
  entry <- root disp
  [ret] <- pure entry.args | _ => Nothing
  [top, selector] <- pure entry.stmts | _ => Nothing
  [] <- frame disp top FrameTop 0 | _ => Nothing
  [ptr] <- frame disp selector FrameFieldLoad 0 | _ => Nothing
  relative disp top kWordBytes ptr
  sw <- node disp entry.term
  guard (ret.argMode == Owned && sw.src == [selector] && SM.lookup (cast a.tag) disp.cases == Just a.arm)
  arm <- denseLookup a.arm disp.blocks
  out <- node disp arm.term
  site <- node caller a.site
  home <- denseLookup site.home caller.blocks
  let readBase = relative disp top a.bytes
  let observed = [top,selector] ++ arm.stmts
  case a.continuation of
    Sentinel => do
      base :: mark :: call :: rest <- pure home.stmts | _ => Nothing
      pop :: loads <- pure (reverse rest) | _ => Nothing
      InstCall _ _ <- pure site.instr | _ => Nothing
      guard (a.tag == 0 && call == site.nodeId && reverse loads == a.loads &&
             a.stores == arm.stmts && a.actuals == map (const ret.argId) a.stores &&
             caller.graph.retTy == ret.argTy && out.op == OpReturn)
      push caller base mark
      [] <- frame caller pop FramePop a.bytes | _ => Nothing
      slots disp readBase caller (\p => guard (p == base)) a
      pure (Routed (base :: mark :: rest) observed arm.term [])
    action => do
      mark :: rest <- pure (reverse home.stmts) | _ => Nothing
      let (stores, earlier) = splitAt (length a.stores) rest
      base :: _ <- pure earlier | _ => Nothing
      pop :: loads <- pure (reverse arm.stmts) | _ => Nothing
      guard (a.tag /= 0 && site.op == OpTailCall && home.term == a.site &&
             reverse stores == a.stores && reverse loads == a.loads && out.op == OpTailCall)
      push caller base mark
      [] <- frame disp pop FramePop a.bytes | _ => Nothing
      slots caller (\p => guard (p == base)) disp readBase a
      names <- bind action out ret
      pure (Routed (base :: mark :: a.stores) observed arm.term names)
  where
    push : View -> UOpId -> UOpId -> Maybe ()
    push g base mark = do
      [] <- frame g base FramePush a.bytes | _ => Nothing
      [p, k] <- frame g mark FrameFieldStore (minus a.bytes kWordBytes) | _ => Nothing
      guard (p == base)
      literal g k a.tag

    bind : Continuation -> UOpNode -> BlockArg -> Maybe (List UOpId)
    bind (Continue target) out ret = do
      InstTailCall _ name <- pure out.instr | _ => Nothing
      fn <- SM.lookup target gs
      args <- root fn
      guard (target == name && out.src == a.loads ++ [ret.argId] &&
             map argSpec args.args == map (\f => (f.ty, slotMode f.role)) a.fields ++ [argSpec ret])
      pure (take (length a.fields) args.params)
    bind Inlined _ _ = Just []
    bind Sentinel _ _ = Nothing

record Coverage where
  constructor Covered
  checked : SS.SortedSet UOpId

empty : Coverage
empty = Covered SS.empty

Claims : Type
Claims = SM.SortedMap String Coverage

update : String -> (Coverage -> Coverage) -> Claims -> Claims
update name add all = SM.insert name (add (fromMaybe empty (SM.lookup name all))) all

seen : List UOpId -> Coverage -> Coverage
seen us c = {checked $= \set => foldl (flip SS.insert) set us} c

recordSite : SM.SortedMap String View -> Claims -> Activation -> Check Claims
recordSite graphs all a = do
  Just r <- pure (route graphs a)
    | Nothing => Left (ErrOwnershipInFunction a.caller (ErrUnverifiedCredit a.site "invalid frame save or restore"))
  Right (update a.dispatch (seen r.leave) (update a.caller (seen r.enter) all))

participating : Activation -> List String
participating a = a.caller :: a.dispatch :: case a.continuation of
  Continue fn => [fn]
  _ => []

export
verifyFrameCredits : (layouts : LayoutTable) -> (m : UIRModule) ->
                     (0 linked : LinkedProof PhPostFrames imports m.sums m.fns) ->
                     FrameLoans m layouts -> Either OwnershipError ()
verifyFrameCredits layouts m linked loans = do
  let rows = activations loans
      used = SS.fromList (concatMap participating rows)
      graphs = SM.fromList (mapMaybe (\g => if SS.contains g.fnName used
                                then Just (g.fnName, index g) else Nothing) m.fns)
  claims <- foldlM (recordSite graphs) SM.empty rows
  verifyFrameTransfersWith (audit claims) layouts m loans
  where
    audit : Claims -> FnGraph -> ReadCheck -> Check ()
    audit claims g reads =
      let rights = fromMaybe empty (SM.lookup g.fnName claims)
      in case find (\n => n.op == OpFrameOp && not (SS.contains n.nodeId rights.checked)) g.nodes of
        Just n => Left (ErrUnverifiedCredit n.nodeId "unmatched frame operation")
        Nothing => Right ()
