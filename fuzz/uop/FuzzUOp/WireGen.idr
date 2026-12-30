-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Generate well-linked modules, then observe the decoded graph and executable entry.
module FuzzUOp.WireGen

import Data.Bits
import Data.Fin
import Data.List
import Data.String
import Data.Vect
import Test.Search
import UOp.Arena
import UOp.Bits
import UOp.Codec
import UOp.Eval
import UOp.ExtSym
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Types
import UOp.Value
import UOp.Wire
import FuzzUOp.Model

%default total

wireClosEnv : ClosEnv
wireClosEnv = [MkClosSig [(i64Ty, Borrow)] i64Ty]

pickV : {n : Nat} -> Vect (S n) a -> Gen a
pickV {n} xs = map (\i => index i xs) (genFin (S n))

pureB : Nat -> Ty -> Nat -> List UOpId -> (ins : Instruction) ->
        {auto 0 arity : Fits ins _} -> {auto 0 result : Concludes ins _} ->
        {auto 0 bindable : (opRole (instructionOp ins) == RoleTerm) = False} -> UOpNode
pureB u t h xs ins = bindNode (fromInteger (cast u)) t (fromInteger (cast h)) xs ins

nodeId : Nat -> UOpId
nodeId = fromInteger . cast

rgnId : Nat -> RegionId
rgnId = fromInteger . cast

retN : Nat -> Nat -> Nat -> UOpNode
retN u h src = (mkTermNode (nodeId u) (rgnId h) [nodeId src] InstReturn).node

valueFn : Bits8 -> Integer -> String -> Integer -> Bits64 -> FnGraph
valueFn imm sel msg big f =
  MkFnGraph 0 "wire_value" u32Ty 0
    [ pureB 1 TStr  0 [] (InstConst (CStr msg))
    , pureB 2 i64Ty 0 [nodeId 1] (InstExtCall (BuiltinCall SymStrBytesLength))
    , pureB 3 TBig  0 [] (InstConst (CBig big))
    , pureB 4 TChar 0 [] (InstConst (CChar 'λ'))
    , pureB 5 TF64  0 [] (InstConst (CF64 f))
    , pureB 6 u32Ty 0 [] (InstConst (CBits W32 Unsigned 0xDEADBEEF))
    , pureB 7 u32Ty 0 [] (InstConst (CBits W32 Unsigned 0x01020304))
    , pureB 8 u32Ty 0 [] (InstConst (CBits W32 Unsigned sel))
    , pureB 9  u32Ty 0 [nodeId 6, nodeId 7, nodeId 8] (InstAlu (AluLop3 imm))
    , pureB 10 u32Ty 0 [nodeId 8, nodeId 6, nodeId 7] (InstAlu AluPrmt)
    , pureB 11 u32Ty 0 [nodeId 10, nodeId 9] (InstAlu AluMulHi)
    , pureB 12 u32Ty 0 [nodeId 11] (InstAlu AluPopcnt)
    , pureB 13 u32Ty 0 [nodeId 12] (InstAlu AluClz)
    , pureB 14 u32Ty 0 [nodeId 13] (InstAlu AluCtz)
    , pureB 15 u32Ty 0 [nodeId 14, nodeId 10] (InstAlu AluLut4)
    , pureB 16 u32Ty 0 [nodeId 9] (InstAlu AluBswap)
    , pureB 17 u32Ty 0 [nodeId 16, nodeId 15] (InstAlu AluRotl)
    , retN 18 0 17 ]
    [ MkRegionNode 0 Nothing RgnFnBody [] [] [nodeId 2] (nodeId 18) ]

caller : FnId -> (target : FnId) -> FnGraph
caller fn target =
  MkFnGraph fn "wire_entry" u32Ty 0
    [ pureB 1 u32Ty 0 [] (InstCall target)
    , pureB 2 u32Ty 0 [] (InstConst (CBits W32 Unsigned 0x80000000))
    , pureB 3 TBool 0 [nodeId 1, nodeId 2] (InstAlu AluULt)
    , (mkTermNode (nodeId 4) (rgnId 0) [nodeId 3] (InstSwitch [(1, rgnId 1)] (rgnId 2))).node
    , (mkTermNode (nodeId 5) (rgnId 1) [] (InstTailCall target)).node
    , retN 6 2 1 ]
    [ MkRegionNode 0 Nothing RgnFnBody [] [] [nodeId 1] (nodeId 4)
    , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] (nodeId 5)
    , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] (nodeId 6) ]

device : ShuffleMode -> Sync -> Packed4Kind -> Ty -> FnGraph
device mode sync p small =
  MkFnGraph 0 "wire_device" TF32 0
    [ pureB 6  TF32           0 [nodeId 0, nodeId 1] (InstShuffle mode)
    , pureB 7  TUnit          0 [] (InstSync sync)
    , pureB 8  (TVec 16 TF32) 0 [nodeId 6] (InstAlu AluSplat)
    , pureB 9  TF32           0 [nodeId 8, nodeId 1] (InstAlu AluExtract)
    , pureB 10 (TVec 16 TF32) 0 [nodeId 8, nodeId 9, nodeId 1] (InstAlu AluInsert)
    , pureB 11 (TVec 16 TF32) 0 [nodeId 10, nodeId 8] (InstAlu AluZipLo)
    , pureB 12 (TVec 16 TF32) 0 [nodeId 11, nodeId 10] (InstAlu AluZipHi)
    , retN 13 0 9 ]
    [ MkRegionNode 0 Nothing RgnFnBody
        [ MkBlockArg 0 TF32 Borrow
        , MkBlockArg 1 u32Ty Borrow
        , MkBlockArg 2 (TVec 16 (TPacked4 p)) Borrow
        , MkBlockArg 3 (TVec 16 small) Borrow
        , MkBlockArg 4 TF16 Borrow
        , MkBlockArg 5 TBF16 Borrow ]
        [] [nodeId 6, nodeId 7] (nodeId 13) ]

intStep : AcOp -> ScalarStep
intStep AcAdd = MkScalarStep AcAdd i64Ty ReduceInt
intStep AcMul = MkScalarStep AcMul i64Ty ReduceInt
intStep AcMin = MkScalarStep AcMin i64Ty ReduceInt
intStep AcMax = MkScalarStep AcMax i64Ty ReduceInt
intStep AcAnd = MkScalarStep AcAnd i64Ty ReduceInt
intStep AcOr  = MkScalarStep AcOr  i64Ty ReduceInt
intStep AcXor = MkScalarStep AcXor i64Ty ReduceInt

foldFn : AxisKind -> AcOp -> FnGraph
foldFn axis op =
  MkFnGraph 0 "wire_fold" i64Ty 0
    [ pureB 1 TUnit 0 [nodeId 0] (InstRange axis (rgnId 1))
    , pureB 2 i64Ty 0 [] (InstConst (CBits W64 Signed 0))
    , pureB 3 i64Ty 0 [nodeId 0, nodeId 2] (InstReduce (intStep op) fpContractStrict (rgnId 2))
    , retN 4 0 3
    , pureB 11 TUnit 1 [] (InstConst CUnit)
    , retN 12 1 11
    , retN 22 2 21 ]
    [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [nodeId 1, nodeId 3] (nodeId 4)
    , MkRegionNode 1 (Just 0) RgnRangeBody [MkBlockArg 10 i64Ty Borrow] [] [] (nodeId 12)
    , MkRegionNode 2 (Just 0) RgnReduceBody [MkBlockArg 20 i64Ty Borrow, MkBlockArg 21 i64Ty Borrow] [] [] (nodeId 22) ]

sharing : FnGraph
sharing =
  MkFnGraph 0 "wire_sharing" u32Ty 0
    [ pureB 1 (TSum 1) 0 [nodeId 0] InstDup
    , pureB 2 TBool    0 [nodeId 0] InstIsUnique
    , pureB 3 TUnit    0 [nodeId 0] (InstDrop DropFull)
    , pureB 4 u32Ty    0 [nodeId 0] InstTag
    , pureB 5 u32Ty    0 [] (InstConst (CBits W32 Unsigned 0))
    , pureB 6 u32Ty    0 [nodeId 2, nodeId 4, nodeId 5] InstWhere
    , pureB 7 TUnit    0 [nodeId 0] (InstDrop DropUniqueDeep)
    , pureB 8 TUnit    0 [nodeId 0] (InstDrop DropUnshare)
    , (mkTermNode (nodeId 9) (rgnId 0) [nodeId 2] (InstSwitch [(1, rgnId 1)] (rgnId 2))).node
    , (mkTermNode (nodeId 10) (rgnId 1) [] (InstCrash CrashPremiseFalse locFuzz)).node
    , retN 11 2 6 ]
    [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 1) Borrow] []
        [nodeId 1, nodeId 2, nodeId 3, nodeId 4, nodeId 7, nodeId 8] (nodeId 9)
    , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] (nodeId 10)
    , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] (nodeId 11) ]

leftovers : FnGraph
leftovers =
  MkFnGraph 0 "wire_leftovers" i64Ty 0
    [ pureB 4  TReuseTok 0 [nodeId 0] (InstReset ReleaseFields)
    , pureB 5  TUnit     0 [nodeId 4] (InstDrop DropMaybeToken)
    , pureB 6  i64Ty     0 [nodeId 1] (InstCast CastNumNarrow)
    , pureB 7  i64Ty     0 [nodeId 2] (InstCast CastBitcast)
    , pureB 8  u32Ty     0 [nodeId 3] (InstCast CastBitcast)
    , pureB 9  i64Ty     0 [nodeId 8] (InstCast CastZExt)
    , pureB 10 i64Ty     0 [] (InstFrameOp FrameTop 0)
    , pureB 11 TStr      0 [] (InstConst (CStr "λ"))
    , pureB 12 i64Ty     0 [nodeId 11] (InstExtCall (BuiltinCall SymStrLength))
    , (mkTermNode (nodeId 13) (rgnId 0) [nodeId 11] (InstCrash CrashUserMessage locFuzz)).node ]
    [ MkRegionNode 0 Nothing RgnFnBody
        [ MkBlockArg 0 (TSum 1) Owned
        , MkBlockArg 1 TBig Borrow
        , MkBlockArg 2 TF64 Borrow
        , MkBlockArg 3 TChar Borrow ]
        [] [nodeId 4, nodeId 5, nodeId 10, nodeId 12] (nodeId 13) ]

wireClosMemo : FnGraph
wireClosMemo =
  MkFnGraph 0 "wire_clos_memo" i64Ty 0
    [ pureB 2 (TClosure 0) 0 [nodeId 0] (InstLambda 0 (rgnId 1))
    , pureB 3 i64Ty        0 [nodeId 2, nodeId 1] InstApply
    , pureB 4 (TMemo i64Ty) 0 [nodeId 3] (InstMemoDelay False (rgnId 2))
    , pureB 5 i64Ty        0 [nodeId 4] (InstMemoForce locFuzz)
    , pureB 6 listTy       0 [] (InstConst (CAtom 1 0))
    , pureB 7 listTy       0 [nodeId 5, nodeId 6] (InstCon 1 1 FreshCell)
    , retN 8 0 5
    , pureB 12 i64Ty 1 [nodeId 10, nodeId 11] (InstAlu AluAdd)
    , retN 13 1 12
    , retN 21 2 20 ]
    [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow, MkBlockArg 1 i64Ty Borrow] []
        [nodeId 2, nodeId 3, nodeId 4, nodeId 5, nodeId 7] (nodeId 8)
    , MkRegionNode 1 (Just 0) RgnLambda [MkBlockArg 10 i64Ty Borrow, MkBlockArg 11 i64Ty Borrow] [] [] (nodeId 13)
    , MkRegionNode 2 (Just 0) RgnMemo [MkBlockArg 20 i64Ty Borrow] [] [] (nodeId 21) ]

wireArray : FnGraph
wireArray =
  MkFnGraph 0 "wire_array" i64Ty 0
    [ pureB 1 (TArray 1 i64Ty) 0 [nodeId 0] (InstArrayBuild 1 (rgnId 1))
    , pureB 2 i64Ty            0 [] (InstConst (CBits W64 Signed 0))
    , pureB 3 i64Ty            0 [] (InstConst (CBits W64 Signed 1))
    , pureB 4 (TArray 1 i64Ty) 0 [nodeId 1, nodeId 2, nodeId 3, nodeId 3] (InstArrayView 1)
    , pureB 5 i64Ty            0 [nodeId 4, nodeId 2] InstArrayIndex
    , retN 6 0 5
    , retN 11 1 10 ]
    [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 i64Ty Borrow] [] [nodeId 1, nodeId 4, nodeId 5] (nodeId 6)
    , MkRegionNode 1 (Just 0) RgnArrayBody [MkBlockArg 10 i64Ty Borrow] [] [] (nodeId 11) ]

wireReuse : FnGraph
wireReuse =
  MkFnGraph 0 "wire_reuse" listTy 0
    [ pureB 2 TReuseTok 0 [nodeId 0] (InstReset ReleaseFields)
    , pureB 3 listTy    0 [] (InstConst (CAtom 1 0))
    , pureB 4 listTy    0 [nodeId 2, nodeId 1, nodeId 3] (InstReuse 1 1 (TryReuse 0))
    , retN 5 0 4 ]
    [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Owned, MkBlockArg 1 i64Ty Borrow] [] [nodeId 2, nodeId 4] (nodeId 5) ]

wireHole : FnGraph
wireHole =
  MkFnGraph 0 "wire_hole" listTy 0
    [ pureB 1 (THolePtr listTy) 0 [] (InstHole HoleRoot)
    , pureB 2 listTy            0 [] (InstConst (CAtom 1 0))
    , pureB 3 TUnit             0 [nodeId 1, nodeId 2] (InstHole HoleFill)
    , pureB 4 listTy            0 [nodeId 1] (InstHole HoleTake)
    , retN 5 0 4 ]
    [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 listTy Borrow] [] [nodeId 1, nodeId 3, nodeId 4] (nodeId 5) ]

wireLoadExchange : MemScope -> CacheHint -> FnGraph
wireLoadExchange sc hint = MkFnGraph 0 "wire_exchange" (TLArray 1 listTy) 0
  [ bindNode 3 listTy 0 [0, 1] InstLoad
  , bindNode 4 TUnit 0 [3] (InstDrop DropFull)
  , bindNode 5 listTy 0 [0, 1, 2] (InstExchange sc hint)
  , bindNode 6 TUnit 0 [5] (InstDrop DropFull)
  , (mkTermNode 7 0 [0] InstReturn).node ]
  [ MkRegionNode 0 Nothing RgnFnBody
      [MkBlockArg 0 (TLArray 1 listTy) Owned, MkBlockArg 1 i64Ty Borrow, MkBlockArg 2 listTy Owned] [] [3, 4, 5, 6] 7 ]

examples : Bool -> MemScope -> CacheHint -> List FnGraph
examples True _ _ = [wireClosMemo, wireArray]
examples False sc hint = [sharing, leftovers, wireReuse, wireHole, wireLoadExchange sc hint]

public export
genWireCase : Maybe (Pending WireFeat) -> Gen WireCase
genWireCase pending = withSpan (CustomSpan "wire-case") $ do
  early <- case pending of
    Just p => if p.names wfGroup5PerceusFrame then pure False
              else if p.names wfGroup3AdtClos then pure True else genBool
    Nothing => genBool
  forward <- genBool
  mode <- pickV [ShflXor, ShflDown, ShflUp, ShflIdx, ShflBroadcast]
  sync <- pickV [FenceThread, FenceDevice, FenceSystem, ArriveWarp, ArriveCta]
  packed <- pickV [P4E2M1, P4S4, P4U4]
  small <- pickV [TF8E4M3, TF8E5M2, TF16, TBF16, TF32, TF64]
  axis <- pickV [AxisLoop, AxisUnroll, AxisUpcast, AxisThread, AxisGlobal, AxisLocal, AxisWarp, AxisTensor]
  op <- pickV [AcAdd, AcMul, AcMin, AcMax, AcAnd, AcOr, AcXor]
  sc <- pickV [ScopeThread, ScopeWarp, ScopeCta, ScopeDevice, ScopeSystem]
  hint <- pickV [CacheDefault, CacheStreaming, CachePersist]
  imm <- pickRange (mkRange 0 255)
  sel <- pickRange (mkRange 0 65535)
  msg <- pickV ["", "hello", "user\nλ", "x=42"]
  big <- pickV [0, 1, -1, 100000000000000000000, -99999999999999999999]
  f <- pickBits64
  let val = valueFn (cast imm) (cast sel) msg big f
      extra = device mode sync packed small :: foldFn axis op :: examples early sc hint
      m = kernelModule val extra
      (fn, end) = allot m.nextFn
      entry = caller fn m.entry
      rows = if forward then entry :: m.fns else m.fns ++ [entry]
      whole = { roots := fn ::: [], nextFn := end, fns := rows, sums := fuzzSums,
                closures := if early then wireClosEnv else [] } m
  pure (MkWireCase ("wire early=" ++ show early ++ " forward=" ++ show forward ++
                    " lop3=" ++ show imm ++ " prmt=" ++ show sel) whole)

public export
wireCaseSpace : Steered WireFeat WireCase
wireCaseSpace = steered genWireCase

observations : UIRModule -> List (Situation WireFeat)
observations m =
  let ns = concatMap (.nodes) m.fns
      ops = map (.op) ns
      ts = concatMap (map (.argTy) . (.args)) (concatMap (.regions) m.fns)
      has = \op => elem op ops
      core = [ (wfGroup1Scalar, has OpConst && has OpAlu), (wfGroup2Control, has OpSwitch && has OpCall && has OpTailCall)
             , (wfGroup3AdtClos, has OpCon && has OpLambda && has OpApply && has OpMemoForce)
             , (wfGroup4ArraysMem, has OpArrayBuild || (has OpLoad && has OpExchange))
             , (wfGroup5PerceusFrame, all has (the (List Op) [OpDup, OpIsUnique, OpDrop, OpReset, OpReuse, OpHole, OpFrameOp]))
             , (wfGroup6ExtCall, has OpExtCall) ]
      special = [ (wfReduceNode, has OpReduce), (wfShuffleNode, has OpShuffle), (wfSyncNode, has OpSync)
                , (wfLop3Prmt, any (\n => case n.instr of InstAlu (AluLop3 _) => True; _ => False) ns &&
                                any (\n => case n.instr of InstAlu AluPrmt => True; _ => False) ns)
                , (wfVecPacked4F8, any (\case TVec _ (TPacked4 _) => True; _ => False) ts &&
                                    any (\case TVec _ TF8E4M3 => True; TVec _ TF8E5M2 => True; _ => False) ts) ]
      seen = map fst . filter snd
  in map Single (wfWireEvalParity :: seen (core ++ special)) ++ map (\f => Pair f wfWireEvalParity) (seen special)

execute : UIRModule -> Either String (Integer, List Event)
execute m = do
  Just fg <- pure (find (\f => f.fnId == m.entry) m.fns) | Nothing => Left "missing wire entry"
  case runFnChecked 6000 m.fns fg [] emptyHeap of
    OutReturned (TInt W32 Unsigned ** word) h => Right (number word, heapTrace h)
    OutFault err _ => Left (show err)
    _ => Left "wire entry failed to return a word"

checkBytes : UIRModule -> List Bits8 -> Either String (List (Situation WireFeat))
checkBytes m bytes = do
  let phase = if null m.closures then PhPostFrames else PhPreDefunc
  _ <- mapFst show (verifyModule phase noImports m)
  (canonical, _) <- mapFst show (numbered m)
  raw <- mapFst show (decodeModule bytes)
  decoded <- mapFst show (verifyModule phase noImports raw)
  unless (decoded.mod == canonical && encodeModule decoded.mod == bytes) (Left "noncanonical module roundtrip")
  for_ canonical.fns $ \fg => do
    (dec, rest) <- mapFst show (decodeFnBody (encodeFnBody fg ++ [0xaa, 0x55]))
    unless (dec == fg && rest == [0xaa, 0x55]) (Left ("body roundtrip failed for " ++ fg.fnName))
    unless (isInfixOf ("@" ++ fg.fnName) (printFn dec)) (Left ("missing printed name " ++ fg.fnName))
  before <- execute m; after <- execute decoded.mod
  mapFst show (agree exactShow (MkSides ("pre-wire", before) ("post-wire", after) []))
  pure (observations decoded.mod)

public export
checkWireCase : WireCase -> Either String (List (Situation WireFeat))
checkWireCase wc = do
  let bytes = encodeModule wc.wMod
  result <- checkBytes wc.wMod bytes
  unless (decodeModule (bytes ++ [0]) == Left (ErrTrailingBytes ContainerModule) &&
          decodeModule (take (pred (length bytes)) bytes) == Left ErrEOF)
    (Left "wrong trailing or truncated module result")
  unless (decodeConst (encodeConst (CFin 256 0)) == Left (ErrNonCanonicalFin 256 0) &&
          decodeConst (encodeConst (CFin 5 255)) == Left (ErrNonCanonicalFin 5 255))
    (Left "non-canonical Fin accepted or misclassified")
  unless (all (\t => decodeNode [0, t] == Left (ErrInvalidTag TagOp t)) (the (List Bits8) [1, 5, 6, 14, 15, 28, 33, 36, 255]) &&
          decodeFields OpSync [5] == Left (ErrInvalidTag TagSync 5) &&
          decodeFields OpExtCall [2] == Left (ErrInvalidTag TagExtTarget 2))
    (Left "invalid opcode, sync, or external reference misclassified")
  pure result

public export
killCorruptedWireByte : Kill WireCase
killCorruptedWireByte = MkKill "corrupted-wire-byte" "Corrupt the entry reference in the module payload" $ \wc =>
  let bytes = encodeModule wc.wMod
      start = S (length uirModMagic)
  in case drop start bytes of
       b :: rest => map (const ()) (checkBytes wc.wMod (take start bytes ++ (xor b 1 :: rest)))
       [] => Right ()
