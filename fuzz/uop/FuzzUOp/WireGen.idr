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
import UOp.Module
import UOp.Op
import UOp.Typed
import UOp.Types
import UOp.Value
import UOp.Wire
import FuzzUOp.Model

%default total

wireTypeEnv : TypeEnv
wireTypeEnv = MkTypeEnv [MkSumMeta 1 [[], [i64Ty, listTy]] False] []

wireClosEnv : ClosEnv
wireClosEnv = [MkClosSig [(i64Ty, Borrow)] i64Ty]

pickV : {n : Nat} -> Vect (S n) a -> Gen a
pickV {n} xs = map (\i => index i xs) (genFin (S n))

valueFn : Bits8 -> Integer -> String -> Integer -> Bits64 ->
          TypedFn FuzzUOp.WireGen.wireTypeEnv [] [] PhPostFrames
valueFn imm sel msg big f = MkTypedFn (fst (allot emptyBound)) "wire_value" [] u32Ty $
  SLet (EConst (CStr msg)) $
  SExtCall SymIoPutStr (ConsV Here NilV) $
  SLet (EConst (CBig big)) $
  SLet (EConst (CChar 'λ')) $
  SLet (EConst (CF64 f)) $
  SLet (EConst (CBits W32 Unsigned 0xDEADBEEF)) $
  SLet (EConst (CBits W32 Unsigned 0x01020304)) $
  SLet (EConst (CBits W32 Unsigned sel)) $
  SLet (EAluTernary (AluLop3 imm) (There (There Here)) (There Here) Here u32Ty) $
  SLet (EAluTernary AluPrmt Here (There (There Here)) (There Here) u32Ty) $
  SLet (EAluBin AluMulHi Here (There Here) u32Ty) $
  SLet (EAluUnary AluPopcnt Here u32Ty) $
  SLet (EAluUnary AluClz Here u32Ty) $
  SLet (EAluUnary AluCtz Here u32Ty) $
  SLet (EAluBin AluLut4 Here (There (There (There Here))) u32Ty) $
  SLet (EAluUnary AluBswap (There (There (There (There (There Here))))) u32Ty) $
  SLet (EAluBin AluRotl Here (There Here) u32Ty) $
  TReturn Here

caller : FnId -> (target : FnId) ->
         TypedFn FuzzUOp.WireGen.wireTypeEnv [MkFnSig target [] FuzzUOp.Model.u32Ty] [] PhPostFrames
caller fn target = MkTypedFn fn "wire_entry" [] u32Ty $
  SCall FHere NilV $
  SLet (EConst (CBits W32 Unsigned 0x80000000)) $
  SLet (EAluBin AluULt (There Here) Here TBool) $
  TSwitch Here [(1, TTailCall FHere NilV)] (TReturn (There (There Here)))

device : ShuffleMode -> Sync -> Packed4Kind -> Ty ->
         TypedFn FuzzUOp.WireGen.wireTypeEnv [] [] PhPostDefunc
device mode sync p small = MkTypedFn (fst (allot emptyBound)) "wire_device"
  [(TF32, Borrow), (u32Ty, Borrow), (TVec 16 (TPacked4 p), Borrow),
   (TVec 16 small, Borrow), (TF16, Borrow), (TBF16, Borrow)] TF32 $
  SShuffle mode TF32 Here (There Here) $
  SSync sync $
  SLet (EAluUnary AluSplat Here (TVec 16 TF32)) $
  SLet (EAluBin AluExtract Here (There (There (There Here))) TF32) $
  SLet (EAluTernary AluInsert (There Here) Here (There (There (There (There Here)))) (TVec 16 TF32)) $
  SLet (EAluBin AluZipLo Here (There (There Here)) (TVec 16 TF32)) $
  SLet (EAluBin AluZipHi Here (There Here) (TVec 16 TF32)) $
  TReturn (There (There (There Here)))

foldFn : AxisKind -> AcOp -> TypedFn FuzzUOp.WireGen.wireTypeEnv [] [] PhPostArrays
foldFn axis op = MkTypedFn (fst (allot emptyBound)) "wire_fold" [(i64Ty, Borrow)] i64Ty $
  SRange axis Here (SLet (EConst CUnit) $ TReturn Here) $
  SLet (EConst (CBits W64 Signed 0)) $
  SReduce (MkScalarStep op i64Ty ReduceInt) fpContractStrict (There Here) Here (TReturn Here) $
  TReturn Here

sharing : TypedFn FuzzUOp.WireGen.wireTypeEnv [] [] PhPostMemory
sharing = MkTypedFn (fst (allot emptyBound)) "wire_sharing" [(TSum 1, Borrow)] u32Ty $
  SDup Here $
  SIsUnique Here $
  SDrop DropFull (There Here) $
  SLet (ETag (There Here)) $
  SLet (EConst (CBits W32 Unsigned 0)) $
  SLet (EWhere u32Ty (There (There Here)) Here (There Here)) $
  SDrop DropUniqueDeep (There (There (There (There Here)))) $
  SDrop DropUnshare (There (There (There (There Here)))) $
  TSwitch (There (There (There Here))) [(1, TCrash CrashPremiseFalse locFuzz NilV)] (TReturn Here)

leftovers : TypedFn FuzzUOp.WireGen.wireTypeEnv [] [] PhPostFrames
leftovers = MkTypedFn (fst (allot emptyBound)) "wire_leftovers"
  [(TSum 1, Owned), (TBig, Borrow), (TF64, Borrow), (TChar, Borrow)] i64Ty $
  SReset Here $
  SDrop DropMaybeToken Here $
  SLet (ECast CastNumNarrow (There (There Here)) i64Ty) $
  SLet (ECast CastBitcast (There (There (There (There Here)))) i64Ty) $
  SLet (ECast CastBitcast (There (There (There (There (There (There Here)))))) u32Ty) $
  SLet (ECast CastZExt Here i64Ty) $
  SFrameOp FrameTop 0 i64Ty NilV $
  SExtCall SymIoPutS (ConsV Here NilV) $
  SLet (EConst (CStr "λ")) $
  SExtCall SymStrLength (ConsV Here NilV) $
  TCrash CrashUserMessage locFuzz (ConsV (There Here) NilV)

-- Minimal inlined early-phase (closure + memo + con + array) and late-phase (reuse + hole + load/exchange) examples.
wireClosMemo : TypedFn FuzzUOp.WireGen.wireTypeEnv [] FuzzUOp.WireGen.wireClosEnv PhPreDefunc
wireClosMemo = MkTypedFn (fst (allot emptyBound)) "wire_clos_memo" [(i64Ty, Borrow), (i64Ty, Borrow)] i64Ty $
  SLambda 0 [i64Ty] [(i64Ty, Borrow)] i64Ty (ConsV Here NilV)
    (SLet (EAluBin AluAdd Here (There Here) i64Ty) $ TReturn Here) $
  SApply Here [(i64Ty, Borrow)] i64Ty (ConsV (There (There Here)) NilV) $
  SMemoDelay i64Ty False [i64Ty] (ConsV Here NilV) (TReturn Here) $
  SMemoForce locFuzz i64Ty Here $
  SLet (EConst (CAtom 1 0)) $
  SCon 1 1 [i64Ty, listTy] (FIVal (There Here) (FIVal Here FINil)) $
  TReturn (There (There Here))

wireArray : TypedFn FuzzUOp.WireGen.wireTypeEnv [] [] PhPostDefunc
wireArray = MkTypedFn (fst (allot emptyBound)) "wire_array" [(i64Ty, Borrow)] i64Ty $
  SArrayBuild (TArray 1 i64Ty) [Here] (TReturn Here) $
  SLet (EConst (CBits W64 Signed 0)) $
  SLet (EConst (CBits W64 Signed 1)) $
  SLet (EArrayView i64Ty (There (There Here)) 1 (There Here) [There Here] [Here]) $
  SLet (EArrayIndex i64Ty Here [There (There Here)]) $
  TReturn Here

wireReuse : TypedFn FuzzUOp.WireGen.wireTypeEnv [] [] PhPostMemory
wireReuse = MkTypedFn (fst (allot emptyBound)) "wire_reuse" [(listTy, Owned), (i64Ty, Borrow)] listTy $
  SReset Here $
  SLet (EConst (CAtom 1 0)) $
  SReuse (There Here) 1 1 [i64Ty, listTy] (RIWrite (There (There (There Here))) (RIWrite Here RINil)) $
  TReturn Here

wireHole : TypedFn FuzzUOp.WireGen.wireTypeEnv [] [] PhPostTRMC
wireHole = MkTypedFn (fst (allot emptyBound)) "wire_hole" [(listTy, Borrow)] listTy $
  SHoleRoot listTy $
  SLet (EConst (CAtom 1 0)) $
  SHoleFill (There Here) Here $
  SHoleTake listTy (There Here) $
  TReturn Here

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
examples True _ _ = [lowerToArena wireClosMemo, lowerToArena wireArray]
examples False sc hint = [lowerToArena sharing, lowerToArena leftovers, lowerToArena wireReuse, lowerToArena wireHole, wireLoadExchange sc hint]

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
  let val = lowerToArena (valueFn (cast imm) (cast sel) msg big f)
      extra = lowerToArena (device mode sync packed small) :: lowerToArena (foldFn axis op) :: examples early sc hint
      m = kernelModule val extra
      (fn, end) = allot m.nextFn
      entry = lowerToArena (caller fn m.entry)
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
