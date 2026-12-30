-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Independent pure CPU reference oracles, O(|gpu| + |oracle|) canonical merge
||| comparator, and crossover accounting for `UOp.Emit.GpuBatch`.
||| Lives strictly in `idris-llvm-uop.ipkg` (test/verification package only) so
||| production `idris-llvm-device` and `idris-array-device` cannot depend on it.
module UOp.Emit.GpuBatch.Oracle

import Array as Arr
import Array.Core as AC
import Data.List
import Data.Maybe
import UOp.Arena
import UOp.Bits
import UOp.Check
import UOp.Emit.GpuBatch
import UOp.Eval
import UOp.ExtSym
import UOp.Id
import UOp.Module
import UOp.Op
import UOp.TargetProofs
import UOp.Typed
import UOp.Types

%default total
%hide UOp.SumIndex.ImmWork.rev
%hide UOp.TargetProofs.MmaGeom.m
%hide UOp.TargetProofs.Tcgen05DenseInstr.m

||| Independent pure mathematical CPU reference oracle over the sealed
||| `ColumnBatch rev m` read-only accessors. Checks BOTH operands' packed
||| width+signedness codes match the add node's code (`lw == w && rw == w`,
||| `w > 0`), rejecting floats, sentinel rows, width mismatches, and signedness
||| mismatches.
export
referenceAddZeroBatch : ColumnBatch rev m -> List AddZeroProposal
referenceAddZeroBatch batch =
  go (batchDefCount batch) (batchRevision batch)
     (batchRowMeta batch) (batchOpTag batch) (batchIntWidth batch)
     (batchLhsRow batch) (batchRhsRow batch) (batchIsZeroInt batch)
     0 (batchDefCount batch) []
  where
    inSpan : FnSpan -> Nat -> Bool
    inSpan sp i = i >= sp.startRow && i < sp.endRow

    go : (bLen : Nat) -> Bits64 -> AC.Vector bLen RowEntry ->
         AC.Vector (S bLen) Int32 -> AC.Vector (S bLen) Int32 ->
         AC.Vector (S bLen) Int32 -> AC.Vector (S bLen) Int32 ->
         AC.Vector (S bLen) Int32 ->
         Nat -> Nat -> List AddZeroProposal -> List AddZeroProposal
    go _ _ _ _ _ _ _ _ _ Z acc = reverse acc
    go bLen bRev meta opC wC lhsC rhsC zC r (S left) acc =
      let next = fromMaybe acc $ do
            MkRowEntry rmFn rmDef sp <- vecAt r meta
            guard (r >= sp.startRow && r < sp.nodeEnd && rmFn == sp.fnId)
            op <- vecAt r opC
            w  <- vecAt r wC
            guard (op == 1 && w > 0)
            lRaw <- vecAt r lhsC
            rRaw <- vecAt r rhsC
            guard (lRaw >= 0 && rRaw >= 0)
            let lr : Nat = cast lRaw
                rr : Nat = cast rRaw
            guard (inSpan sp lr && inSpan sp rr)
            lw <- vecAt lr wC
            rw <- vecAt rr wC
            guard (lw == w && rw == w)
            let trySide = \cand, surv, code => do
                  cz <- vecAt cand zC
                  guard (cz == 1)
                  MkRowEntry sFn sDef _ <- vecAt surv meta
                  guard (sFn == sp.fnId)
                  pure (MkAddZeroProposal bRev sp.fnId r rmDef sDef code :: acc)
            trySide rr lr 1 <|> trySide lr rr 2
      in go bLen bRev meta opC wC lhsC rhsC zC (S r) left next

||| Independent graph-level oracle walking `LinkedProof`'s `CheckedBody`s
||| directly (NEVER reading `ColumnBatch` columns!) so tests catch bugs shared
||| between column projection and the GPU kernel.
export
referenceModuleAddZero :
  {0 imports : RustRegistry} -> {0 m : UIRModule} ->
  LinkedProof PhPostArrays imports m -> List (FnId, UOpId, UOpId, Bits32)
referenceModuleAddZero lp = concatMap checkFn (linkedBodies lp)
  where
    checkFn : CheckedBody PhPostArrays (linkedDeclarations lp) -> List (FnId, UOpId, UOpId, Bits32)
    checkFn cb =
      let fg = checkedGraph cb
      in mapMaybe (checkNode cb fg.fnId) fg.nodes
      where
        isZero : CheckedBody PhPostArrays (linkedDeclarations lp) -> Width -> Signedness -> UOpId -> Bool
        isZero c w s u = case bodyNode c u of
          Just z => case (z.ty, z.instr) of
            (TInt zw zs, InstConst (CBits cw cs raw)) =>
              zw == w && zs == s && cw == w && cs == s && maskBits w raw == 0
            _ => False
          Nothing => False

        hasSameIntTy : CheckedBody PhPostArrays (linkedDeclarations lp) -> Width -> Signedness -> UOpId -> Bool
        hasSameIntTy c w s u = case bodyDef c u of
          Just d  => defTy d == TInt w s
          Nothing => False

        checkNode : CheckedBody PhPostArrays (linkedDeclarations lp) -> FnId -> UOpNode ->
                    Maybe (FnId, UOpId, UOpId, Bits32)
        checkNode c fid nd = do
          guard (not (bodyHasPosition c nd.nodeId))
          case (nd.instr, nd.ty, nd.src) of
            (InstAlu AluAdd, TInt w s, [a, b]) =>
              if hasSameIntTy c w s a && hasSameIntTy c w s b
                then if isZero c w s b then Just (fid, nd.nodeId, a, 1)
                     else if isZero c w s a then Just (fid, nd.nodeId, b, 2)
                     else Nothing
                else Nothing
            _ => Nothing

public export
record ProposalDiff where
  constructor MkProposalDiff
  falsePositives : List AddZeroProposal
  omissions      : List AddZeroProposal

checkCanon : Maybe Nat -> Nat -> Either BatchError ()
checkCanon Nothing _ = Right ()
checkCanon (Just prev) cur =
  if cur == prev then Left (BatchDuplicateRow cur)
  else if cur < prev then Left (BatchNonCanonicalRow prev cur)
  else Right ()

mergeValidated : (gpu, oracle : List AddZeroProposal) ->
                 (lastG, lastO : Maybe Nat) ->
                 List AddZeroProposal -> List AddZeroProposal -> Either BatchError ProposalDiff
mergeValidated [] [] _ _ fp om = Right (MkProposalDiff (reverse fp) (reverse om))
mergeValidated (g :: gs) [] pg po fp om = do
  checkCanon pg g.row
  mergeValidated gs [] (Just g.row) po (g :: fp) om
mergeValidated [] (o :: os) pg po fp om = do
  checkCanon po o.row
  mergeValidated [] os pg (Just o.row) fp (o :: om)
mergeValidated gpu@(g :: gs) oracle@(o :: os) pg po fp om = do
  checkCanon pg g.row
  checkCanon po o.row
  case compare g.row o.row of
    LT => mergeValidated gs oracle (Just g.row) po (g :: fp) om
    GT => mergeValidated gpu os pg (Just o.row) fp (o :: om)
    EQ => if g == o then mergeValidated gs os (Just g.row) (Just o.row) fp om
                    else mergeValidated gs os (Just g.row) (Just o.row) (g :: fp) (o :: om)

||| Single-pass O(|gpu| + |oracle|) canonical merge comparator.
||| Rejects duplicate rows (`BatchDuplicateRow`) and non-increasing rows
||| (`BatchNonCanonicalRow`) on either stream.
export
compareProposals : (gpu, oracle : List AddZeroProposal) -> Either BatchError ProposalDiff
compareProposals gpu oracle = mergeValidated gpu oracle Nothing Nothing [] []

||| Verify GPU proposals match the independent CPU reference oracle exactly
||| in a single O(|gpu| + |oracle|) canonical merge.
export
verifyCanonicalProposals : (gpu, oracle : List AddZeroProposal) -> Either BatchError ()
verifyCanonicalProposals gpu oracle = do
  diff <- compareProposals gpu oracle
  case (diff.falsePositives, diff.omissions) of
    ([], []) => Right ()
    (fp :: _, _) => Left (BatchProposalMismatch fp.row (length diff.falsePositives) (length diff.omissions))
    ([], om :: _) => Left (BatchProposalMismatch om.row 0 (length diff.omissions))

||| End-to-end M2 Max crossover accounting separating cold compile from resident
||| amortized dispatch across N / 2N / 4N scaled batches.
public export
record CrossoverSample where
  constructor MkCrossoverSample
  rowCount         : Nat
  coldCompile      : Bool
  extractUs        : Double
  h2dUs            : Double
  compileOrCacheUs : Double
  dispatchUs       : Double
  gpuUs            : Double
  d2hUs            : Double
  decodeValidateUs : Double
  cpuOracleUs      : Double

export
totalGpuWallUs : CrossoverSample -> Double
totalGpuWallUs s =
  s.extractUs + s.h2dUs + s.compileOrCacheUs + s.dispatchUs + s.gpuUs + s.d2hUs + s.decodeValidateUs

export
gpuBeatsCpu : CrossoverSample -> Bool
gpuBeatsCpu s = totalGpuWallUs s < s.cpuOracleUs

-- ---------------------------------------------------------------------------
-- Executable `UOp.Eval.runFn` semantic oracles (test-only package)
-- ---------------------------------------------------------------------------

vecToList : {n : Nat} -> AC.Vector n a -> List a
vecToList = reverse . AC.foldlArray (\acc, x => x :: acc) []

readTypedSlots : {e : Ty} -> Addr (Arrays e) -> Heap -> Tested (List (Value e))
readTypedSlots a h = case stateAt a h of
  Right (Live _ (Slots slots)) => go slots []
  _ => Left (Broken ("missing or non-live array @" ++ show a))
  where
    go : List (ArraySlot e) -> List (Value e) -> Tested (List (Value e))
    go [] acc = Right (reverse acc)
    go (SlotVal v :: ss) acc = go ss (v :: acc)
    go (SlotVacated :: _) _ = Left (Broken ("vacated slot in array @" ++ show a))

runArrayKernel : String -> Nat -> FnGraph -> List Val -> Heap -> Tested Heap
runArrayKernel lbl fuel fg args h0 = do
  _ <- assertOk (lbl ++ " verify") (verifyFn PhPostArrays emptyTypeEnv [] [] fg)
  case runFn fuel [fg] fg args h0 of
    OutReturned _ h1 => Right h1
    OutFault f _     => Left (Refused (lbl ++ " eval fault") f)
    OutCrashed c _ _ => Left (Refused (lbl ++ " eval crash") c)
    OutExited code _ => Left (Refused (lbl ++ " eval exit") code)

||| Execute the reusable `ArgumentRows` `addZeroBatchGraph` through
||| `UOp.Eval.runFn` over raw aligned `Int32` input column lists (pre-filling
||| output with `noWriteSentinel = -1`).
export
evalAddZeroKernelCols :
  (rowCount : Nat) ->
  (opTag, intW, lhsR, rhsR, isZ : List Int32) ->
  Tested (List Int32)
evalAddZeroKernelCols rowCount opTag intW lhsR rhsR isZ =
  let (aOp,  h1) = mkArr opTag emptyHeap
      (aW,   h2) = mkArr intW  h1
      (aL,   h3) = mkArr lhsR  h2
      (aR,   h4) = mkArr rhsR  h3
      (aZ,   h5) = mkArr isZ   h4
      (aOut, h6) = mkArr (Data.List.replicate rowCount noWriteSentinel) h5
      args       = map (\a => the Val (TLArray 1 (TInt W32 Signed) ** VArray OfArray a)) [aOp, aW, aL, aR, aZ, aOut]
                   ++ [mkVBits W64 Signed (cast rowCount)]
      fuel       = 10000 + rowCount * 300
  in do
    hEnd <- runArrayKernel "addZeroBatchGraph" fuel addZeroBatchGraph args h6
    vals <- readTypedSlots aOut hEnd
    Right (map (\v => cast {to = Int32} (UOp.Value.number v)) vals)
  where
    mkArr : List Int32 -> Heap -> (Addr (Arrays (TInt W32 Signed)), Heap)
    mkArr xs = allocArray (map (\v => word W32 Signed (cast v)) xs)

||| Execute `addZeroBatchGraph` directly over a sealed `ColumnBatch rev m`.
export
evalAddZeroKernel : ColumnBatch rev m -> Tested (List Int32)
evalAddZeroKernel b =
  evalAddZeroKernelCols (batchDefCount b)
    (vecToList (batchOpTag b))
    (vecToList (batchIntWidth b))
    (vecToList (batchLhsRow b))
    (vecToList (batchRhsRow b))
    (vecToList (batchIsZeroInt b))

||| Execute a 1-input/1-output signed `I32` array kernel via `UOp.Eval.runFn`.
export
evalI32ArrayKernel : FnGraph -> List Integer -> Tested (List Integer)
evalI32ArrayKernel fg xs =
  let (aIn,  h1) = allocArray (map (word W32 Signed) xs) emptyHeap
      (aOut, h2) = allocArray (Data.List.replicate (length xs) (word W32 Signed (-1))) h1
      args       = map (\a => the Val (TLArray 1 (TInt W32 Signed) ** VArray OfArray a)) [aIn, aOut]
  in do
    hEnd <- runArrayKernel fg.fnName 25000 fg args h2
    vals <- readTypedSlots aOut hEnd
    Right (map UOp.Value.number vals)

||| Execute a 1-input/1-output unsigned `U32` array kernel via `UOp.Eval.runFn`.
export
evalU32ArrayKernel : FnGraph -> List Integer -> Tested (List Integer)
evalU32ArrayKernel fg xs =
  let (aIn,  h1) = allocArray (map (word W32 Unsigned) xs) emptyHeap
      (aOut, h2) = allocArray (Data.List.replicate (length xs) (word W32 Unsigned 0)) h1
      args       = map (\a => the Val (TLArray 1 (TInt W32 Unsigned) ** VArray OfArray a)) [aIn, aOut]
  in do
    hEnd <- runArrayKernel fg.fnName 25000 fg args h2
    vals <- readTypedSlots aOut hEnd
    Right (map UOp.Value.number vals)

||| Execute a 1-input/1-output `TF64` array kernel via `UOp.Eval.runFn`,
||| returning raw IEEE-754 bit patterns (distinguishing `-0.0` from `+0.0`).
export
evalF64ArrayKernel : FnGraph -> List Bits64 -> Tested (List Bits64)
evalF64ArrayKernel fg xs =
  let (aIn,  h1) = allocArray (map VF64 xs) emptyHeap
      (aOut, h2) = allocArray (Data.List.replicate (length xs) (VF64 f64PosZeroBits)) h1
      args       = map (\a => the Val (TLArray 1 TF64 ** VArray OfArray a)) [aIn, aOut]
  in do
    hEnd <- runArrayKernel fg.fnName 25000 fg args h2
    vals <- readTypedSlots aOut hEnd
    Right (map (\(VF64 b) => b) vals)
