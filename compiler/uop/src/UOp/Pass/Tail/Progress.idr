-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Prove which recursive calls return and which reads can move across them.
module UOp.Pass.Tail.Progress

import Data.List
import Data.Maybe
import Linear.ST
import UOp.Arena
import UOp.Effects
import UOp.ExtSym
import UOp.Op
import UOp.Types
import UOp.Pass.Carrier
import UOp.Pass.Layout
import UOp.Pass.Inline.Graph
import UOp.Pass.Tail.Loop

%hide Prelude.(>>)
%default total

-- A discardable query of the world can still change across a call.
immutableValuesST : UIRModule -> ST s (Ty -> Bool)
immutableValuesST m = do
  let reuseDeps = \sm => inspectSum (FirstOrder SharedCall) (\sid, ids => Just (sid :: ids)) sm []
  good <- filterListST !(closedSumsST reuseDeps (moduleTypeEnvOf m) []) (map fst m.sums)
  let keys = ranks id good
  pure (\t => isJust (inspectTy (FirstOrder SharedCall) (\sid, _ => () <$ lookupKey sid keys) t ()))

safeBuiltin : BuiltinSym -> Bool
safeBuiltin b = elem b
  [ SymBigAdd, SymBigSub, SymBigMul, SymBigNeg, SymBigAnd, SymBigOr, SymBigXor, SymBigCmp
  , SymBigPred, SymNatFromBig, SymBigFromIntS, SymBigFromIntU, SymBigToInt, SymBigToDouble
  , SymBigFromStr, SymSmallWord, SymStrLength, SymStrBytesLength, SymStrScalarBytes, SymStrCmp
  , SymStrConcat, SymStrReverse, SymStrToInt, SymStrToDouble ]

data Mobility = StableRead | ReadsState | LocalCredits

combineReads : Mobility -> Mobility -> Mobility
combineReads StableRead x = x
combineReads ReadsState LocalCredits = LocalCredits
combineReads ReadsState _ = ReadsState
combineReads LocalCredits _ = LocalCredits

localRead : Instruction -> Maybe Mobility
localRead ins = case ins of
  InstConst _ => Just StableRead
  InstAlu op => if aluRequiresNonZero op then Nothing else Just StableRead
  InstCast c => if castNeedsFinite c then Nothing else Just StableRead
  InstWhere => Just StableRead
  InstTag => Just StableRead
  InstField _ _ _ => Just StableRead
  InstDup => Just LocalCredits
  InstDrop DropFull => Just LocalCredits
  InstCon _ _ FreshCell => Just StableRead
  InstCon _ _ StaticCell => Just StableRead
  InstSwitch _ _ => Just StableRead
  InstJump _ => Just StableRead
  InstReturn => Just StableRead
  InstExtCall (BuiltinCall bs) =>
    let sym = builtinExtSym bs
    in if not (canEliminate sym.effects) then Nothing else case sym.mem of
      MemWrite => Nothing
      MemRead => Just (if safeBuiltin bs then StableRead else ReadsState)
      _ => Just StableRead
  _ => Nothing

-- Track one column through an entire call component. A step either takes
-- a proper field or forwards the argument. Removing the strict steps must
-- leave a DAG, so every trip around the component consumes a constructor.
record Transfers (0 s : Type) where
  constructor Edges
  source : Nat
  params : List BlockArg
  nodes : STMap UOpId s UOpNode
  calls : List (Nat, List UOpId)

descending : List (Transfers s) -> ST s Bool
descending [] = pure True
descending rows@(first :: _) = anyListST column (indexFrom 0 first.params)
  where
    step : STIdTable Nat s (List Nat) -> Nat -> Transfers s -> UOpId -> Nat ->
           (Nat, List UOpId) -> ST s Bool
    step same k row p sid (dest, inputs) = do
      let u :: _ = drop k inputs | [] => pure False
      let False = u == p
            | True => ifST (row.source == dest) (pure False) (modifyIdTable same row.source (dest ::) >> pure True)
      Just nd <- lookupST row.nodes u | Nothing => pure False
      pure (case (nd.instr, nd.src) of
        (InstField from _ _, [x]) => from == sid && x == p
        _ => False)

    column : (Nat, BlockArg) -> ST s Bool
    column (k, a) = do
      let TSum _ = a.argTy | _ => pure False
      same <- newSTIdTable (length rows) (the (List Nat) [])
      True <- allListST (\row => do
        let b :: _ = drop k row.params | [] => pure False
        let TSum sid = b.argTy | _ => pure False
        allListST (step same k row b.argId sid) row.calls) rows | False => pure False
      ifST (null (drop 1 rows)) (pure True)
        (map (allList (\case [_] => True; _ => False)) (strongComponentsST same))

data Progress = Unproven | Inside Nat | Returns Mobility

returned : STIdTable FnId s Progress -> FnId -> ST s (Maybe Mobility)
returned facts fn = do
  Just (Returns reads) <- readIdTable facts fn | _ => pure Nothing
  pure (Just reads)

finiteTransfers : FnGraph -> Bool
finiteTransfers f = not (any (\r => r.kind == RgnLoop) f.regions) &&
                    (not (any (\n => n.op == OpJump) f.nodes) || acyclicTransfers f)
export
data Motion : Type -> Type where
  NoFolds : Motion s
  Summary : (Ty -> Bool) -> STIdTable FnId s Progress -> Motion s

-- Consume the existing sink-first order. No unresolved dependency counts
-- as a return, even when every call into it is a tail transfer.
export
computeMotionST : UIRModule -> STCallGraph s -> ST s (Motion s)
computeMotionST mod cg = do
  let True = any (\f => f.retTy == TBool && any (\n => n.instr == InstCall f.fnId) f.nodes) mod.fns
        | False => pure NoFolds
  facts <- newSTIdTable mod.nextFn Unproven
  bodies <- indexFnsST mod
  forEachST cg.sccs $ \ids => do
    Just fs <- mapStrictST (lookupST bodies) ids | Nothing => pure ()
    let group = indexFrom 0 fs
    forEachST group (\(k,f) => writeIdTable facts f.fnId (Inside k))
    answer <- solve facts StableRead [] group
    forEachST ids (\id => writeIdTable facts id answer)
  pure (Summary !(immutableValuesST mod) facts)
  where
    scan : STIdTable FnId s Progress -> Mobility -> List (Nat, List UOpId) ->
           List UOpNode -> ST s (Maybe (Mobility, List (Nat, List UOpId)))
    scan _ m calls [] = pure (Just (m, calls))
    scan facts m calls (n :: ns) = case directCall n of
      Just edge => do
        status <- readIdTable facts edge.callee
        case status of
          Just (Inside k) => scan facts m ((k, n.src) :: calls) ns
          Just (Returns r) => scan facts (combineReads m r) calls ns
          _ => pure Nothing
      Nothing => case localRead n.instr of
        Just r => scan facts (combineReads m r) calls ns
        Nothing => pure Nothing

    solve : STIdTable FnId s Progress -> Mobility -> List (Transfers s) -> List (Nat, FnGraph) -> ST s Progress
    solve _ m rows [] = do
      True <- descending rows | False => pure Unproven
      pure (Returns m)
    solve facts m rows ((k,f) :: fs) = do
      Just (reads, calls) <- scan facts m [] f.nodes | Nothing => pure Unproven
      let True = finiteTransfers f | False => pure Unproven
      let False = null calls | True => ifST (null rows && null fs) (pure (Returns reads)) (pure Unproven)
      let Just root = fastRootRegion f | Nothing => pure Unproven
      ns <- loadNodeTblST f.nodes
      solve facts reads (Edges k root.args ns calls :: rows) fs

export
moveAcrossCallST : Motion s -> FnGraph -> RegionNode ->
                   ST s (Maybe (Bool, STSet RegionId s -> UOpNode -> ST s Bool))
moveAcrossCallST NoFolds _ _ = pure Nothing
moveAcrossCallST (Summary plain totalFns) fg body = do
  -- The closed call group cannot mutate, allocate a mutable object or
  -- inspect reference counts. Borrowed roots pin their mutable descendants
  -- throughout the fold, including across a helper returning a projection.
  reads <- returned totalFns fg.fnId
  let safe = case reads of
        Nothing => False
        Just LocalCredits => allList (\a => a.argMode == Borrow || plain a.argTy) body.args
        _ => True
  let True = safe || finiteTransfers fg | False => pure Nothing
  let permit : Maybe Mobility -> Bool
      permit Nothing = False
      permit (Just StableRead) = True
      permit (Just _) = safe
      canMove : STSet RegionId s -> UOpNode -> ST s Bool
      canMove inside nd = case nd.instr of
        InstJump to => testBitST inside to
        InstCall fn => map permit (returned totalFns fn)
        _ => pure (permit (localRead nd.instr))
  pure (Just (safe, canMove))
