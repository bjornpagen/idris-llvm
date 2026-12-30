-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Swarm-driven choice-stream generators for `PrimProg`, `AdtProg`, and `STProg`.
module FuzzWhole.Gen

import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Data.Vect
import FuzzWhole.IR
import Test.Search

%default total

pickV : {k : Nat} -> Vect (S k) a -> Gen a
pickV xs = map (\i => index i xs) (genFin (S k))

genSignedOperand : Gen Integer
genSignedOperand = genFreq
  [ (3, pickV [0, 1, -1, 2, -2, 3, -3, 7, -7, 42, -100, 64, 1000000, -999999, -2147483648, 2147483647, -9223372036854775808, 9223372036854775807])
  , (2, map cast (pickIntRange (-500) 500)) ]

genSignedShift : Gen Integer
genSignedShift = genFreq
  [ (2, pickV [-65, -64, -2, -1, 0, 1, 2, 7, 63, 64, 65])
  , (1, map cast (pickIntRange (-10) 70)) ]

genBitsOperand : (w : Nat) -> Vect 8 Integer -> Gen Integer
genBitsOperand w pool = genFreq
  [(3, pickV pool), (2, map cast (pickNatRange 0 (if w == 8 then 255 else 4096)))]

genStrAtoms : Gen (List Utf8Atom)
genStrAtoms = genListRange 0 6 (genFinite {a = Utf8Atom})

genStrOp : Gen StrOp
genStrOp = genFreq
  [ (2, pure SLen), (2, pure SByteLen), (1, pure SAppend), (1, pure SReverse)
  , (1, [| SSubstr (pickNatRange 0 7) (pickNatRange 0 7) |]), (1, map SIndex (pickNatRange 0 7))
  , (1, map SCons (genFinite {a = Utf8Atom})), (1, pure SHeadTail), (1, pure SCmp) ]

genPrimItemFor : PrimFeat -> Gen PrimItem
genPrimItemFor f =
  let signedOp = pickV [SAdd, SSub, SMul, SDiv, SMod, SShl, SShr, SLt, SEq]
      unsignedOp = pickV [UAdd, USub, UMul, UDiv, UMod, UAnd, UOr, UXor, UShl, UShr, ULt, UEq, UAsInteger]
      genSigned = \is64 => do
        op <- signedOp; a <- genSignedOperand
        b <- case op of SShl => genSignedShift; SShr => genSignedShift; _ => genSignedOperand
        pure (ItemSigned is64 op a b)
      genBits = \bw, pool => [| ItemUnsigned (pure bw) unsignedOp (genBitsOperand (bitsWidthNat bw) pool) (genBitsOperand (bitsWidthNat bw) pool) |]
      bigPool : Vect 8 Integer
      bigPool = [0, 1, -1, -7, 100000000000000000000, -100000000000000000000, 123456789012345678901234567890, -98765432109876543210987654321]
      charPool : Vect 12 Integer
      charPool = [-5, 0, 48, 65, 97, 233, 955, 55295, 55296, 57343, 57344, 1114111]
  in case finToNat f.idx of
       0 => genSigned False
       1 => genSigned True
       2 => genBits BW8  [0, 1, 2, 7, 127, 128, 200, 255]
       3 => genBits BW32 [0, 1, 7, 32, 65535, 0x7FFFFFFF, 0x80000000, 0xFFFFFFFF]
       4 => genBits BW64 [0, 1, 7, 64, 0xFFFFFFFF, 0x100000000, 0x7FFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF]
       5 => [| ItemInteger (pickV [BAdd, BSub, BMul, BDiv, BMod, BLt, BEq]) (pickV bigPool) (pickV bigPool) |]
       6 => [| ItemNat (pickV [NAdd, NSub, NMul, NDiv, NMod, NCmp]) (pickNatRange 0 500) (pickNatRange 0 500) |]
       7 => [| ItemDouble (pickV [DAdd, DSub, DMul, DHalf, DFloor, DCeil, DTrunc, DLt, DEq]) (map cast (pickIntRange (-80) 80)) (map cast (pickIntRange (-80) 80)) |]
       8 => [| ItemChar (genFreq [(3, pickV charPool), (1, pure 1114112)]) (pickV charPool) |]
       _ => [| ItemString genStrOp genStrAtoms genStrAtoms |]

public export
genPrimProg : Gen PrimProg
genPrimProg = do
  sw <- genSwarm {f = PrimFeat}
  map MkPrimProg (genListRange 6 10 (swarmChoice sw [pfInt, pfInt64, pfBits8, pfBits32, pfBits64, pfInteger, pfNat, pfDouble, pfChar, pfString] >>= genPrimItemFor))

genTreeSpec : Nat -> Gen TreeSpec
genTreeSpec Z     = [| TLeaf (pickIntRange (-20) 20) (pickNatRange 0 5) |]
genTreeSpec (S d) = genFreq
  [ (2, [| TLeaf (pickIntRange (-20) 20) (pickNatRange 0 5) |])
  , (2, [| TUnary (pickNatRange 0 5) (genTreeSpec d) |])
  , (3, [| TBranch (pickIntRange (-20) 20) (pickNatRange 0 5) (genTreeSpec d) (genTreeSpec d) |]) ]

genAdtSceneFor : AdtFeat -> Gen AdtScene
genAdtSceneFor f = case finToNat f.idx of
  0 => [| SceneSumTree (pickNatRange 1 3 >>= genTreeSpec) (pickIntRange (-10) 10) |]
  1 => [| SceneWideRec (pickIntRange (-20) 20) (pickIntRange (-20) 20) (pickIntRange (-20) 20) genBool |]
  2 => [| SceneClosure (pickIntRange (-20) 20) (pickIntRange (-10) 10) (pickNatRange 1 4) |]
  3 => [| SceneClosure (pickIntRange (-20) 20) (pickIntRange (-10) 10) (pure 0) |]
  4 => [| SceneTRMCList (genListRange 0 8 (pickIntRange (-20) 20)) (pickIntRange (-10) 10) (pure False) |]
  5 => [| SceneTRMCList (genListRange 0 8 (pickIntRange (-20) 20)) (pickIntRange (-10) 10) (pure True) |]
  6 => [| SceneSharedUnique (genListRange 1 8 (pickIntRange (-20) 20)) (pickIntRange 1 15) (pickIntRange (-10) 10) |]
  _ => [| SceneSharedUnique (genListRange 1 8 (pickIntRange (-20) 20)) (pickIntRange (-15) 15) (pickIntRange 1 15) |]

public export
genAdtProg : Gen AdtProg
genAdtProg = do
  sw <- genSwarm {f = AdtFeat}
  [| MkAdtProg (pickIntRange (-50) 50) (genListRange 3 6 (swarmChoice sw [afSumTree, afWideRec, afClosure, afClosureUnused, afTRMCMap, afTRMCFilter, afSharedUpdate, afUniqueReuse] >>= genAdtSceneFor)) |]

genSTCmdFor : (arrLen, bsBits : Nat) -> STFeat -> Gen STCmd
genSTCmdFor arrLen bsBits f = case finToNat f.idx of
  0 => genOneOf [map CmdRefWrite (pickIntRange (-50) 50), map CmdRefMod (pickIntRange (-20) 20), pure CmdRefRead]
  1 => genOneOf [[| CmdArrWrite (pickNatRange 0 (S arrLen)) (pickIntRange (-50) 50) |], [| CmdArrMod (pickNatRange 0 (S arrLen)) (pickIntRange (-20) 20) |], [| CmdArrSwap (pickNatRange 0 (S arrLen)) (pickNatRange 0 (S arrLen)) |], map CmdArrRead (pickNatRange 0 (S arrLen))]
  2 => genOneOf [[| CmdArrStrWr (pickNatRange 0 (S arrLen)) (pickIntRange (-50) 50) |], map CmdArrStrRd (pickNatRange 0 (S arrLen))]
  3 => genOneOf [map CmdVecPush (pickIntRange (-50) 50), pure CmdVecPop, [| CmdVecWrite (pickNatRange 0 8) (pickIntRange (-50) 50) |], map CmdVecRead (pickNatRange 0 8), pure CmdVecClear, map CmdVecStrPush (pickIntRange (-50) 50), pure CmdVecStrPop]
  4 => genOneOf [map CmdVecPush (pickIntRange (-50) 50), map CmdVecStrPush (pickIntRange (-50) 50)]
  5 => genOneOf [[| CmdTblInsert (pickNatRange 0 18) (pickIntRange (-50) 50) |], map CmdTblDelete (pickNatRange 0 18), map CmdTblLookup (pickNatRange 0 18), [| CmdTblMod (pickNatRange 0 18) (genOneOf [pure Nothing, map Just (pickIntRange (-20) 20)]) |], pure CmdTblClear, [| CmdTblStrIns (pickNatRange 0 18) (pickIntRange (-50) 50) |], map CmdTblStrDel (pickNatRange 0 18)]
  6 => genOneOf [[| CmdBsSet genBool (pickNatRange 0 (S bsBits)) |], [| CmdBsClear genBool (pickNatRange 0 (S bsBits)) |], [| CmdBsTest genBool (pickNatRange 0 (S bsBits)) |]]
  _ => genOneOf [pure CmdBsUnion, pure CmdBsIntersect]

public export
genSTProg : Gen STProg
genSTProg = do
  sw <- genSwarm {f = STFeat}
  seed <- pickIntRange (-50) 50
  arrLen <- pickNatRange 2 7
  bsBits <- map (+ 65) (pickNatRange 0 70)
  cmds <- genListRange 12 22 (swarmChoice sw [sfRef, sfArray, sfArrayStr, sfVec, sfVecGrow, sfTable, sfBitSet, sfBitSetOps] >>= genSTCmdFor arrLen bsBits)
  pure (MkSTProg seed arrLen bsBits cmds)
