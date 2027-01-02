-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2027 Bjorn Pagen
module Main

import Boundary

import Data.List
import Data.List1
import Data.Maybe
import System
import UOp.Arena
import UOp.Codec
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Pass.Carrier
import UOp.Pass.ExpandReuse
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Perceus
import UOp.Refusal
import UOp.RustAbi
import UOp.Target
import UOp.TargetProofs
import UOp.Types

%default total

-- The stored result and the consumed one have distinct inputs. Reversing
-- the two same-typed fields in either route is observable.
fixture : Bool -> Bool -> UIRModule
fixture split swap =
  let sid : Nat = if split then 1 else 0
      pair = TSum sid
      args = [MkBlockArg 0 ti64 Owned, MkBlockArg 1 ti64 Owned]
      producer = MkFnGraph 1 "pair" pair 0
          [allocatedNode 2 pair 0 [0,1] (InstCon sid 0 FreshCell),
           (mkTermNode 3 0 [2] InstReturn).node]
          [MkRegionNode 0 Nothing RgnFnBody args [] [2] 3]
      consumer = MkFnGraph 2 "score" ti64 0
          [allocatedNode 1 ti64 0 [0] (InstField sid 0 0),
           allocatedNode 2 ti64 0 [0] (InstField sid 0 1),
           allocatedNode 3 ti64 0 [1,2] (InstAlu AluSub),
           (mkTermNode 4 0 [3] InstReturn).node]
          [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 pair Unique] [] [1,2] 4]
      store = MkFnGraph 3 "reference" (TIORef (TSum 0)) 0
          [allocatedNode 1 (TIORef (TSum 0)) 0 [0] (InstAlloc AllocIORef),
           (mkTermNode 2 0 [1] InstReturn).node]
          [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) Unique] [] [1] 2]
      site = Just (MkLoc "Input.idr" 19 17)
      old = if split then
            [allocatedNode 10 pair 0 [0,1] (InstCall 1 site),
             allocatedNode 11 ti64 0 [10] (InstField sid 0 0),
             allocatedNode 12 ti64 0 [10] (InstField sid 0 1),
             allocatedNode 2 (TSum 0) 0 (if swap then [12,11] else [11,12]) (InstCon 0 0 FreshCell)]
            else [allocatedNode 2 pair 0 [0,1] (InstCall 1 site)]
      caller = MkFnGraph 0 "both" ti64 0
          (old ++ [allocatedNode 3 (TIORef (TSum 0)) 0 [2] (InstCall 3 Nothing),
           allocatedNode 4 (TSum 0) 0 [3] InstLoad,
           allocatedNode 5 ti64 0 [4] (InstField 0 0 1),
           allocatedNode 6 pair 0 [1,0] (InstCall 1 Nothing),
           allocatedNode 7 ti64 0 [6] (InstCall 2 (Just (MkLoc "Input.idr" 21 9))),
           allocatedNode 8 ti64 0 [5,7] (InstAlu AluSub),
           (mkTermNode 9 0 [8] InstReturn).node])
          [MkRegionNode 0 Nothing RgnFnBody args [] (map nodeId old ++ [3,4,5,6,7]) 9]
      rows : SumRows = map (\i => (i, [[ti64,ti64]])) (the (List Nat) (if split then [0,1] else [0]))
  in MkUIRModule (0 ::: []) (boundAt 4) rows [] [caller,producer,consumer,store]

verify : HwTarget -> UIRModule -> Either String (LayoutTable, UIRModule)
verify target m = do
  _ <- mapFst show (checkLinked PhPostArrays noImports m)
  let uses = observeCalls m
      table = computeLayouts m target
  rows <- mapFst show (allocateRowsWithNotes noImports OptNotesOff (const False) table uses)
  let after = ownedGraph uses rows.outFns
  linked <- mapFst show (checkLinked PhPostMemory noImports after)
  _ <- mapFst formatDiag (checkUniquenessPromises table after linked)
  _ <- mapFst show (verifyModulePerceus table after linked)
  Right (table, after)

shape : Nat -> LayoutTable -> String
shape sid table = case map (.repr) (findSum sid table) of
  Just (HeapCell _ _) => "cell"
  Just (InlineUnion _ _ _) => "inline"
  Nothing => "absent"
  _ => "other"

covering
probe : String -> Bool -> UIRModule -> IO ()
probe label split m = do
  Right (table,out) <- pure (verify (targetHardware defaultHostTarget) m) | Left e => die (label ++ " failed " ++ e)
  let pair = [shape 0 table, shape 1 table]
  putStrLn (label ++ " " ++ show pair)
  putStrLn (printModuleAscii out)
  unless (pair == ["cell",if split then "inline" else "absent"]) (die "unexpected storage")

onBody : FnId -> (FnGraph -> FnGraph) -> UIRModule -> UIRModule
onBody k change m = {fns $= map (\f => if f.fnId == k then change f else f)} m

alter : FnId -> UOpNode -> UIRModule -> UIRModule
alter key n = onBody key (\f => {nodes $= map (\u => if u.nodeId == n.nodeId then n else u)} f)

-- A forwarding tail must stay a tail, with its input order and blame.
relay : UIRModule -> UIRModule
relay m = case find (\f => f.fnId == 1) m.fns of
  Nothing => m
  Just f =>
    let edge = (mkTermNode 2 0 [0,1] (InstTailCall 4 (Just (MkLoc "Input.idr" 38 9)))).node
        forward = {nodes := [edge], regions $= map (\r => {stmts := [], term := 2} r)} f
        last = {fnId := 4, fnName := "leaf"} f
    in {nextFn := boundAt 5, fns $= (++ [last])} (onBody 1 (const forward) m)

covering
corrupt : UIRModule -> String -> UIRModule -> IO ()
corrupt original name broken = do
  Right _ <- pure (verify (targetHardware defaultHostTarget) broken) | Left e => die (name ++ " not admitted " ++ e)
  unless (isNothing (bridges 0 1 original broken)) (die ("missed mutation " ++ name))
  putStrLn (name ++ " admitted and rejected by correspondence")

covering
exercise : UIRModule -> UIRModule -> IO ()
exercise original good = do
  let bad = corrupt original
  bad "producer-permutation" (alter 1 (allocatedNode 2 (TSum 1) 0 [1,0] (InstCon 1 0 FreshCell)) good)
  bad "wrong-projection" (alter 2 (allocatedNode 1 ti64 0 [0] (InstField 1 0 1)) good)
  bad "arithmetic" (alter 2 (allocatedNode 3 ti64 0 [1,2] (InstAlu AluAdd)) good)
  bad "old-call-site" (alter 0 (allocatedNode 7 ti64 0 [6] (InstCall 2 Nothing)) good)
  bad "wrong-actual" (alter 0 (allocatedNode 6 (TSum 1) 0 [0,1] (InstCall 1 Nothing)) good)
  bad "moved-call" (onBody 0 (\f => {regions $= map (\r => {stmts := [10,11,12,2,3,6,4,5,7]} r)} f) good)
  bad "extra-export" ({roots := 0 ::: [1]} good)
  bad "changed-horizon" ({nextFn := boundAt 6} good)
  let before = relay original
  Right g <- pure (verifyModule PhPostArrays noImports before) | Left e => die (show e)
  Right _ <- pure (verify (targetHardware defaultHostTarget) before) | Left e => die e
  Just after <- pure (trial (targetHardware defaultHostTarget) 0 g) | Nothing => die "no relay"
  Right _ <- pure (verify (targetHardware defaultHostTarget) after) | Left e => die e
  unless (after == relay good && bridges 0 1 before after == Just 1) (die "wrong relay")
  corrupt before "tail-blame" (alter 1 (mkTermNode 2 0 [0,1] (InstTailCall 4 Nothing)).node after)
  corrupt before "tail-input" (alter 1 (mkTermNode 2 0 [1,0] (InstTailCall 4 (Just (MkLoc "Input.idr" 38 9)))).node after)
  corrupt before "tail-target" (alter 1 (mkTermNode 2 0 [0,1] (InstTailCall 1 (Just (MkLoc "Input.idr" 38 9)))).node after)
  putStrLn "forwarding tail accepted"

covering
declined : String -> UIRModule -> IO ()
declined name m = do
  Right g <- pure (verifyModule PhPostArrays noImports m) | Left e => die (show e)
  unless (isNothing (trial (targetHardware defaultHostTarget) 0 g)) (die name)
  putStrLn (name ++ " declined")

covering
main : IO ()
main = do
  probe "original" False (fixture False False)
  probe "expected" True (fixture True False)
  probe "wrong-fields" True (fixture True True)
  Right g <- pure (verifyModule PhPostArrays noImports (fixture False False)) | Left e => die (show e)
  Just out <- pure (trial (targetHardware defaultHostTarget) 0 g) | Nothing => die "no mixed family"
  probe "trial" True out
  unless (bridges 0 1 g.mod out == Just 1) (die "bad bridge")
  unless (isNothing (bridges 0 1 g.mod (fixture True True))) (die "permuted bridge")
  let shift : UOpNode -> UOpNode
      shift n = if n.nodeId == 10 then allocatedNode 10 (TSum 1) 0 [0,1] (InstCall 1 Nothing) else n
      shifted = onBody 0 (\f => {nodes $= map shift} f) out
  unless (shifted == out && isNothing (bridges 0 1 g.mod shifted)) (die "missing source")
  unless (out == fixture True False) (die "wrong convention")
  exercise g.mod out
  unless (isNothing (trial (targetHardware TgtWasm64) 0 g)) (die "wasm")
  let alias : UOpNode -> UOpNode
      alias n = if n.nodeId == 7 then withNodeSrc n (remapSrc (const 4) n.src) else n
  declined "stored-source" (onBody 0 (\f => {nodes $= map alias} f) g.mod)
  declined "public-consumer" ({roots := 0 ::: [2]} g.mod)
  declined "public-producer" ({roots := 0 ::: [1]} g.mod)
  let relax : RegionNode -> RegionNode
      relax r = {args $= map (\a => {argMode := Owned} a)} r
  declined "representation changed at old boundary" (onBody 3 (\f => {regions $= map relax} f) g.mod)
  putStrLn "exactly one bridge, reordered fields and missing source both refused, wasm declined"
  putStrLn "trial matches the independently constructed graph"
