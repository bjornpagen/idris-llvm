-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Whole-array escapes, effect barriers and invalid uses of borrowed views.
module UOp.Pass.Test.SoAUnbox.Escapes

import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Pass.Test.Pipeline

%default total

-- Dynamic dimensions whose products fit both inline and split storage.
export
sizeArg : UOpId -> BlockArg
sizeArg u = MkBlockArg u u32Ty Borrow

export
widenSize : UOpId -> UOpId -> UOpNode
widenSize id arg = bindNode id i64Ty 0 [arg] (InstCast CastZExt)

pairTy, arrTy : Ty
pairTy = TSum 1
arrTy = TArray 1 pairTy

sink : String -> FnGraph
sink name = MkFnGraph 0 name i64Ty 0
  [bindNode 1 i64Ty 0 [] (InstConst (CBits W64 Signed 7)), (mkTermNode 2 0 [1] InstReturn).node]
  [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 arrTy Borrow] [] [] 2]

-- Every pure fixture builds (i,i) and varies only its consumer. Keep the
-- original definition order, including the borrowed view's forward call.
pairs : (idx, con, done : UOpId) -> (List UOpNode, RegionNode)
pairs idx con done =
  ([bindNode con pairTy 1 [idx,idx] (InstCon 1 0 FreshCell), (mkTermNode done 1 [con] InstReturn).node],
   MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg idx i64Ty Borrow] [] [con] done)

build : UOpNode
build = bindNode 1 arrTy 0 [0] (InstArrayBuild 1 1)

program : FnId -> List FnGraph -> UIRModule
program entry = moduleOf entry [(1, [[i64Ty, i64Ty]])] []

byCall, byReturn, byElement, byImport, byView, impure : UIRModule
byCall =
  let (body, loop) = pairs 4 5 6
      f = MkFnGraph 1 "escape_call" i64Ty 0
        ([widenSize 0 7, build, bindNode 2 i64Ty 0 [1] (InstCall 0), (mkTermNode 3 0 [2] InstReturn).node] ++ body)
        [MkRegionNode 0 Nothing RgnFnBody [sizeArg 7] [] [1,2] 3, loop]
  in program 1 [sink "sink_arr", f]

byReturn =
  let (body, loop) = pairs 3 4 5
  in program 0 [MkFnGraph 0 "escape_ret" arrTy 0
       ([widenSize 0 6, build, (mkTermNode 2 0 [1] InstReturn).node] ++ body)
       [MkRegionNode 0 Nothing RgnFnBody [sizeArg 6] [] [1] 2, loop]]

byElement =
  let (body, loop) = pairs 5 6 7
  in program 0 [MkFnGraph 0 "escape_elem" pairTy 0
       ([widenSize 0 8, build, bindNode 2 i64Ty 0 [] (InstConst (CBits W64 Signed 0)),
         bindNode 3 pairTy 0 [1,2] InstArrayIndex, (mkTermNode 4 0 [3] InstReturn).node] ++ body)
       [MkRegionNode 0 Nothing RgnFnBody [sizeArg 8] [] [1,3] 4, loop]]

byImport =
  let (body, loop) = pairs 4 5 6
  in program 0 [MkFnGraph 0 "escape_ext" i64Ty 0
       ([build, bindNode 2 i64Ty 0 [1] (InstExtCall (RustCall "opaque_arr_sink")),
         (mkTermNode 3 0 [2] InstReturn).node] ++ body)
       [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [1,2] 3, loop]]

byView =
  let (body, loop) = pairs 7 8 9
      f = MkFnGraph 1 "escape_view" i64Ty 0
        ([build, bindNode 2 i64Ty 0 [] (InstConst (CBits W64 Signed 0)),
          bindNode 3 i64Ty 0 [] (InstConst (CBits W64 Signed 1)),
          bindNode 4 arrTy 0 [1,2,0,3] (InstArrayView 1), bindNode 5 i64Ty 0 [4] (InstCall 0),
          (mkTermNode 6 0 [5] InstReturn).node] ++ body)
        [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [1,4,5] 6, loop]
  in program 1 [f, sink "sink"]

impure = program 0 [MkFnGraph 0 "impure_build" i64Ty 0
  [ widenSize 0 10, build
  , bindNode 2 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
  , bindNode 3 pairTy 0 [1,2] InstArrayIndex
  , bindNode 4 i64Ty 0 [3] (InstField 1 0 0)
  , (mkTermNode 5 0 [4] InstReturn).node
  , bindNode 7 TUnit 1 [6] (InstExtCall (BuiltinCall SymIoPutS))
  , bindNode 8 pairTy 1 [6,6] (InstCon 1 0 FreshCell)
  , (mkTermNode 9 1 [8] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody [sizeArg 10] [] [1,3,4] 5
  , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 6 i64Ty Borrow] [] [7,8] 9 ]]

export
checkEscapes : (String -> UIRModule -> Tested String) -> (Maybe Width -> UIRModule) -> Tested (List String)
checkEscapes decline grid = do
  declines <- traverse (uncurry decline)
    [ ("escape_call", byCall), ("escape_ret", byReturn), ("escape_elem", byElement)
    , ("impure_build", impure), ("unbounded i64 axes", grid Nothing)
    , ("overflowing product of individually bounded axes", grid (Just W32)) ]
  ext <- refused "undeclared array import" OpExtCall byImport
  view <- refused "array view escaping through a call" OpCall byView
  Right (ext :: view :: declines)
  where
    refused : String -> Op -> UIRModule -> Tested String
    refused name op m = case verifyModule PhPostDefunc noImports m of
      Left (ErrInFunction fn (ErrTypeMismatch u _)) => do
        f <- findFn fn m
        Just n <- pure (find (\x => x.nodeId == u) f.nodes) | Nothing => Left (Broken ("unknown operand in " ++ name))
        assertEq ("rejected " ++ name) (m.entryName,op) (fn,n.op)
      Left e => Left (Refused ("unrelated refusal for " ++ name) e)
      Right _ => Left (Broken ("admitted " ++ name))
