-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Swarm-driven `%default total` choice-stream generators for whole-program
||| Idris 2 fuzzing (`genPrimProg`, `genAdtProg`, `genSTProg`) with structural
||| `ArraySpan` / `ElementSpan` annotations for shortlex shrinking.
module FuzzWhole.Gen

import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import FuzzWhole.IR
import Test.Search

%default total

------------------------------------------------------------------------------
-- 1. Swarm-Driven Primitive Semantics Generator (`genPrimProg`)
------------------------------------------------------------------------------

signedEdgePool : Vect 18 Integer
signedEdgePool =
  [ 0, 1, -1, 2, -2, 3, -3, 7, -7, 42, -100, 64, 1000000, -999999
  , -2147483648, 2147483647, -9223372036854775808, 9223372036854775807
  ]

genSignedOperand : Gen Integer
genSignedOperand = genFreq
  [ (3, map (\i => index i signedEdgePool) (genFin 18))
  , (2, map (\x => cast {to = Integer} x) (pickIntRange (-500) 500))
  ]

genSignedShift : Gen Integer
genSignedShift = genFreq
  [ (2, map (\i => index i [-65, -64, -2, -1, 0, 1, 2, 7, 63, 64, 65]) (genFin 11))
  , (1, map (\x => cast {to = Integer} x) (pickIntRange (-10) 70))
  ]

genSignedOp : Gen SignedOp
genSignedOp = map (\i => index i [SAdd, SSub, SMul, SDiv, SMod, SShl, SShr, SLt, SEq]) (genFin 9)

genUnsignedOp : Gen UnsignedOp
genUnsignedOp = map (\i => index i [UAdd, USub, UMul, UDiv, UMod, UAnd, UOr, UXor, UShl, UShr, ULt, UEq, UAsInteger]) (genFin 13)

genBigOp : Gen BigOp
genBigOp = map (\i => index i [BAdd, BSub, BMul, BDiv, BMod, BLt, BEq]) (genFin 7)

genNatOp : Gen NatOp
genNatOp = map (\i => index i [NAdd, NSub, NMul, NDiv, NMod, NCmp]) (genFin 6)

genDblOp : Gen DblOp
genDblOp = map (\i => index i [DAdd, DSub, DMul, DHalf, DFloor, DCeil, DTrunc, DLt, DEq]) (genFin 9)

bits8EdgePool : Vect 8 Integer
bits8EdgePool = [0, 1, 2, 7, 127, 128, 200, 255]

bits32EdgePool : Vect 8 Integer
bits32EdgePool = [0, 1, 7, 32, 65535, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF]

bits64EdgePool : Vect 8 Integer
bits64EdgePool = [0, 1, 7, 64, 0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF]

bigEdgePool : Vect 8 Integer
bigEdgePool =
  [ 0, 1, -1, -7, 100000000000000000000
  , -100000000000000000000, 123456789012345678901234567890, -98765432109876543210987654321
  ]

charEdgePool : Vect 12 Integer
charEdgePool =
  [ -5, 0, 48, 65, 97, 233, 955, 55295, 55296, 57343, 57344, 1114111 ]

genBitsOperand : (w : Nat) -> Vect 8 Integer -> Gen Integer
genBitsOperand w pool = genFreq
  [ (3, map (\i => index i pool) (genFin 8))
  , (2, map (\n => cast {to = Integer} n) (pickNatRange 0 (if w == 8 then 255 else 4096)))
  ]

genStrAtoms : Gen (List Utf8Atom)
genStrAtoms = genListRange 0 6 (genFinite {a = Utf8Atom})

genStrOp : Gen StrOp
genStrOp = genFreq
  [ (2, pure SLen)
  , (2, pure SByteLen)
  , (1, pure SAppend)
  , (1, pure SReverse)
  , (1, [| SSubstr (pickNatRange 0 7) (pickNatRange 0 7) |])
  , (1, map SIndex (pickNatRange 0 7))
  , (1, map SCons (genFinite {a = Utf8Atom}))
  , (1, pure SHeadTail)
  , (1, pure SCmp)
  ]

genPrimItemFor : PrimFeat -> Gen PrimItem
genPrimItemFor PFInt = do
  op <- genSignedOp
  a <- genSignedOperand
  b <- case op of SShl => genSignedShift; SShr => genSignedShift; _ => genSignedOperand
  pure (ItemInt op a b)
genPrimItemFor PFInt64 = do
  op <- genSignedOp
  a <- genSignedOperand
  b <- case op of SShl => genSignedShift; SShr => genSignedShift; _ => genSignedOperand
  pure (ItemInt64 op a b)
genPrimItemFor PFBits8 = do
  op <- genUnsignedOp
  a <- genBitsOperand 8 bits8EdgePool
  b <- genBitsOperand 8 bits8EdgePool
  pure (ItemBits8 op a b)
genPrimItemFor PFBits32 = do
  op <- genUnsignedOp
  a <- genBitsOperand 32 bits32EdgePool
  b <- genBitsOperand 32 bits32EdgePool
  pure (ItemBits32 op a b)
genPrimItemFor PFBits64 = do
  op <- genUnsignedOp
  a <- genBitsOperand 64 bits64EdgePool
  b <- genBitsOperand 64 bits64EdgePool
  pure (ItemBits64 op a b)
genPrimItemFor PFInteger = do
  op <- genBigOp
  a <- map (\i => index i bigEdgePool) (genFin 8)
  b <- map (\i => index i bigEdgePool) (genFin 8)
  pure (ItemInteger op a b)
genPrimItemFor PFNat = do
  op <- genNatOp
  a <- pickNatRange 0 500
  b <- pickNatRange 0 500
  pure (ItemNat op a b)
genPrimItemFor PFDouble = do
  op <- genDblOp
  a <- map (\x => cast {to = Integer} x) (pickIntRange (-80) 80)
  b <- map (\x => cast {to = Integer} x) (pickIntRange (-80) 80)
  pure (ItemDouble op a b)
genPrimItemFor PFChar = do
  a <- genFreq [(3, map (\i => index i charEdgePool) (genFin 12)), (1, pure 1114112)]
  b <- map (\i => index i charEdgePool) (genFin 12)
  pure (ItemChar a b)
genPrimItemFor PFString = do
  op <- genStrOp
  a <- genStrAtoms
  b <- genStrAtoms
  pure (ItemString op a b)

public export
genPrimProg : Gen PrimProg
genPrimProg = do
  sw <- genSwarm {f = PrimFeat}
  -- Generate 6..10 diverse primitive items per compiled program; shrinks to 1 item
  items <- genListRange 6 10 $ do
    f <- swarmChoice sw [PFInt, PFInt64, PFBits8, PFBits32, PFBits64, PFInteger, PFNat, PFDouble, PFChar, PFString]
    genPrimItemFor f
  pure (MkPrimProg items)

------------------------------------------------------------------------------
-- 2. Swarm-Driven ADT / Wide Record / Closure / TRMC / Reuse Generator
------------------------------------------------------------------------------

genTreeSpec : Nat -> Gen TreeSpec
genTreeSpec Z = [| TLeaf (pickIntRange (-20) 20) (pickNatRange 0 5) |]
genTreeSpec (S d) = genFreq
  [ (2, [| TLeaf (pickIntRange (-20) 20) (pickNatRange 0 5) |])
  , (2, [| TUnary (pickNatRange 0 5) (genTreeSpec d) |])
  , (3, [| TBranch (pickIntRange (-20) 20) (pickNatRange 0 5) (genTreeSpec d) (genTreeSpec d) |])
  ]

genAdtSceneFor : AdtFeat -> Gen AdtScene
genAdtSceneFor AFSumTree = do
  d <- pickNatRange 1 3
  t <- genTreeSpec d
  delta <- pickIntRange (-10) 10
  pure (SceneSumTree t delta)
genAdtSceneFor AFWideRec =
  [| SceneWideRec (pickIntRange (-20) 20) (pickIntRange (-20) 20) (pickIntRange (-20) 20) genBool |]
genAdtSceneFor AFClosure =
  [| SceneClosure (pickIntRange (-20) 20) (pickIntRange (-10) 10) (pickNatRange 1 4) |]
genAdtSceneFor AFClosureUnused =
  [| SceneClosure (pickIntRange (-20) 20) (pickIntRange (-10) 10) (pure 0) |]
genAdtSceneFor AFTRMCMap = do
  xs <- genListRange 0 8 (pickIntRange (-20) 20)
  d <- pickIntRange (-10) 10
  pure (SceneTRMCList xs d False)
genAdtSceneFor AFTRMCFilter = do
  xs <- genListRange 0 8 (pickIntRange (-20) 20)
  d <- pickIntRange (-10) 10
  pure (SceneTRMCList xs d True)
genAdtSceneFor AFSharedUpdate = do
  xs <- genListRange 1 8 (pickIntRange (-20) 20)
  a <- pickIntRange 1 15
  b <- pickIntRange (-10) 10
  pure (SceneSharedUnique xs a b)
genAdtSceneFor AFUniqueReuse = do
  xs <- genListRange 1 8 (pickIntRange (-20) 20)
  a <- pickIntRange (-15) 15
  b <- pickIntRange 1 15
  pure (SceneSharedUnique xs a b)

public export
genAdtProg : Gen AdtProg
genAdtProg = do
  sw <- genSwarm {f = AdtFeat}
  seed <- pickIntRange (-50) 50
  scenes <- genListRange 3 6 $ do
    f <- swarmChoice sw [AFSumTree, AFWideRec, AFClosure, AFClosureUnused, AFTRMCMap, AFTRMCFilter, AFSharedUpdate, AFUniqueReuse]
    genAdtSceneFor f
  pure (MkAdtProg seed scenes)

------------------------------------------------------------------------------
-- 3. Swarm-Driven `Linear.ST` Randomized Script Generator (`genSTProg`)
------------------------------------------------------------------------------

genSTCmdFor : (arrLen : Nat) -> (bsBits : Nat) -> STFeat -> Gen STCmd
genSTCmdFor arrLen bsBits feat = case feat of
  SFRef => genOneOf
    [ map CmdRefWrite (pickIntRange (-50) 50)
    , map CmdRefMod (pickIntRange (-20) 20)
    , pure CmdRefRead
    ]
  SFArray => genOneOf
    [ [| CmdArrWrite (pickNatRange 0 (S arrLen)) (pickIntRange (-50) 50) |]
    , [| CmdArrMod (pickNatRange 0 (S arrLen)) (pickIntRange (-20) 20) |]
    , [| CmdArrSwap (pickNatRange 0 (S arrLen)) (pickNatRange 0 (S arrLen)) |]
    , map CmdArrRead (pickNatRange 0 (S arrLen))
    ]
  SFArrayStr => genOneOf
    [ [| CmdArrStrWr (pickNatRange 0 (S arrLen)) (pickIntRange (-50) 50) |]
    , map CmdArrStrRd (pickNatRange 0 (S arrLen))
    ]
  SFVec => genOneOf
    [ map CmdVecPush (pickIntRange (-50) 50)
    , pure CmdVecPop
    , [| CmdVecWrite (pickNatRange 0 8) (pickIntRange (-50) 50) |]
    , map CmdVecRead (pickNatRange 0 8)
    , pure CmdVecClear
    , map CmdVecStrPush (pickIntRange (-50) 50)
    , pure CmdVecStrPop
    ]
  SFVecGrow => genOneOf
    [ map CmdVecPush (pickIntRange (-50) 50)
    , map CmdVecStrPush (pickIntRange (-50) 50)
    ]
  SFTable => genOneOf
    [ [| CmdTblInsert (pickNatRange 0 18) (pickIntRange (-50) 50) |]
    , map CmdTblDelete (pickNatRange 0 18)
    , map CmdTblLookup (pickNatRange 0 18)
    , [| CmdTblMod (pickNatRange 0 18) (genOneOf [pure Nothing, map Just (pickIntRange (-20) 20)]) |]
    , pure CmdTblClear
    , [| CmdTblStrIns (pickNatRange 0 18) (pickIntRange (-50) 50) |]
    , map CmdTblStrDel (pickNatRange 0 18)
    ]
  SFBitSet => genOneOf
    [ [| CmdBsSet genBool (pickNatRange 0 (S bsBits)) |]
    , [| CmdBsClear genBool (pickNatRange 0 (S bsBits)) |]
    , [| CmdBsTest genBool (pickNatRange 0 (S bsBits)) |]
    ]
  SFBitSetOps => genOneOf
    [ pure CmdBsUnion
    , pure CmdBsIntersect
    ]

public export
genSTProg : Gen STProg
genSTProg = do
  sw <- genSwarm {f = STFeat}
  seed <- pickIntRange (-50) 50
  arrLen <- pickNatRange 2 7
  bsBits <- map (+ 65) (pickNatRange 0 70)
  cmds <- genListRange 12 22 $ do
    f <- swarmChoice sw [SFRef, SFArray, SFArrayStr, SFVec, SFVecGrow, SFTable, SFBitSet, SFBitSetOps]
    genSTCmdFor arrLen bsBits f
  pure (MkSTProg seed arrLen bsBits cmds)
