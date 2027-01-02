module Samples

import Data.List
import Data.List1
import UOp.Arena
import UOp.Bits
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Pass.Carrier
import UOp.RustAbi
import UOp.Types

%default total

public export
data Edit = Initial | MissingBlame | EndBlame | Tail | Swapped | Blame | ReceiverOrder | Held | NoInline | SecondConsumer | Recursive

wrap, pair : Ty
wrap = TSum 0
pair = TSum 1

export
input : Edit -> UIRModule
input change =
 let ix : Nat = case change of Swapped => 1; _ => 0
     pos : Nat = case change of Blame => 5; _ => 4
     location = case change of MissingBlame => Nothing; _ => Just (MkLoc "Read.idr" pos 2)
     endloc = case change of EndBlame => Just (MkLoc "Consume.idr" 9 6); _ => Nothing
     producer = MkFnGraph 1 "read" pair 0
       [ allocatedNode 1 ti64 0 [0] (InstField 0 0 ix)
       , allocatedNode 2 pair 0 [1,0] (InstCon 1 0 FreshCell)
       , (mkTermNode 3 0 [2] InstReturn).node ]
       [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 wrap Unique] [] [1,2] 3]
     order : List UOpId = case change of ReceiverOrder => [2,1]; _ => [1,2]
     receiver = MkFnGraph 2 "take" ti64 0
       [ allocatedNode 1 ti64 0 [0] (InstField 1 0 0)
       , allocatedNode 2 wrap 0 [0] (InstField 1 0 1)
       , allocatedNode 3 ti64 0 [2] (InstField 0 0 0)
       , allocatedNode 4 ti64 0 [1,3] (InstAlu AluAdd)
       , (mkTermNode 5 0 [4] InstReturn).node ]
       [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 pair Unique] [] (order ++ [3]) 5]
     nested = MkFnGraph 2 "take" ti64 0
       [ allocatedNode 1 ti64 0 [0] (InstField 1 0 0)
       , allocatedNode 2 wrap 0 [0] (InstField 1 0 1)
       , allocatedNode 3 pair 0 [2] (InstCall 1 location)
       , (mkTermNode 4 0 [3] (InstTailCall 2 Nothing)).node ]
       [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 pair Unique] [] [1,2,3] 4]
     selected = case change of Recursive => nested; _ => receiver
     first = allocatedNode 1 pair 0 [0] (InstCall 1 location)
     invoke = allocatedNode 2 ti64 0 [1] (InstCall 2 endloc)
     held = allocatedNode 3 ti64 0 [1] (InstField 1 0 0)
     cut = allocatedNode 3 ti64 0 [0] (InstField 0 0 0)
     extra = allocatedNode 3 ti64 0 [1] (InstCall 2 Nothing)
     term = (mkTermNode 4 0 [2] InstReturn).node
     rows = case change of
       Tail => [first,(mkTermNode 4 0 [1] (InstTailCall 2 Nothing)).node]
       Held => [first,invoke,held,term]
       NoInline => [first,cut,invoke,term]
       SecondConsumer => [first,invoke,extra,term]
       _ => [first,invoke,term]
     steps = map (.nodeId) (take (minus (length rows) 1) rows)
     entry = MkFnGraph 0 "start" ti64 0 rows
       [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 wrap Unique] [] steps 4]
 in MkUIRModule (0 ::: []) (boundAt 3) [(0,[[ti64,ti64]]),(1,[[ti64,wrap]])] [] [entry,producer,selected]

export
linked : Edit -> Bool
linked t = case checkLinked PhPostArrays noImports (input t) of
  Left _ => False
  Right _ => True
