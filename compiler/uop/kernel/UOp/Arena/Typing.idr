-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contextual instruction checks and the signature demands left for linkage.
module UOp.Arena.Typing

import Data.Bits
import Data.List
import Data.Maybe
import Data.SortedSet as SS
import UOp.Arena.Declare
import UOp.Arena.Error
import UOp.Arena.Graph
import UOp.Arena.Index
import UOp.Arena.Scope
import UOp.Bits
import UOp.ExtSym
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Types

%default total

-- Dispatch compares mathematical values. Each key must have that same
-- meaning after the emitter encodes it at the scrutinee's physical width.
checkSwitchKeys : UOpId -> Ty -> SS.SortedSet Integer -> List (Integer, RegionId) ->
                  Either VerifyError ()
checkSwitchKeys _ _ _ [] = Right ()
checkSwitchKeys u ty seen ((k, _) :: ks) =
  if not (represents ty k) then Left (ErrTypeMismatch u (TCRSwitchKeyOutOfRange k ty))
  else if SS.contains k seen then Left (ErrDuplicateSwitchKey u k)
  else checkSwitchKeys u ty (SS.insert k seen) ks
  where
    represents : Ty -> Integer -> Bool
    represents TBool x = x == 0 || x == 1
    represents (TInt w s) x = interpBits w s x == x
    represents TChar x = isUnicodeScalar x
    represents (TFin b) x = x >= 0 && x < cast b
    represents _ _ = False

-- A TRMC destination omits exactly its masked operands. Once the mask
-- runs out, the untouched suffix is already the expected signature.
initializedTys : Bits64 -> List Ty -> Maybe (List Ty)
initializedTys 0 fields = Just fields
initializedTys _ [] = Nothing
initializedTys mask (t :: ts) =
  let rest = initializedTys (shiftR mask 1) ts in
  if (mask .&. 1) == 0 then map (t ::) rest else rest

||| A call asks the table of functions for a signature that takes these
||| arguments and gives this result.
export
record CallDemand where
  constructor Demanded
  site : UOpId
  target : CallTarget
  args : List Ty
  result : Ty

export
checkCall : Callees -> CallDemand -> Either VerifyError ()
checkCall callees (Demanded uid ct tys ret) = case lookupCallee ct.callee callees of
  Just sig => checkSignature uid sig tys ret ct.kind
  Nothing => Left (ErrTypeMismatch uid (TCRUnknownCallee ct.callee))

checkChild : Schedule g -> RegionId -> RegionKind -> RegionId -> Either VerifyError ()
checkChild env parentR expectedKind childR =
  case scheduleRegion env childR of
    Nothing => Left (ErrMissingRegion childR)
    Just rn =>
      if rn.parent == Just parentR && rn.kind == expectedKind
        then Right ()
        else Left (ErrBadChildRegion parentR childR)

checkAccess : UOpNode -> List Ty -> Either VerifyError ()
checkAccess nd tys = case viewBufferAccess nd.instr nd.ty (zip tys nd.src) of
  Just _ => Right ()
  Nothing => Left (ErrTypeMismatch nd.nodeId (TCRInvalidOp nd.op tys nd.ty))

-- The length must name the immutable extent of this buffer, or a guard
-- result proved within it. A successful range check returns the offset.
-- Its count is nonnegative, so the offset itself is a legal prefix size.
export
bufferPrefix : (UOpId -> Maybe UOpNode) -> UOpId -> UOpId -> Bool
bufferPrefix fetch buf n = case fetch n of
  Just r => case r.instr of
    InstGuard kind _ _ => case guardCondition kind r.src of
      Just (Guarded _ (SignedSliceWithin _ size) _) => maybe False extent (fetch size)
      Just (Guarded _ (SignedIndexBelow size) _) => maybe False extent (fetch size)
      _ => False
    _ => extent r
  Nothing => False
  where
    extent : UOpNode -> Bool
    extent r = r.instr == InstLoad && r.src == [buf]

-- checkExternal has already established the exact import signature.
-- checkDemands ensures that every named statement executed before this use.
checkPrefixes : UOpId -> (UOpId -> Maybe UOpNode) -> List ((Ty, RustExtension), UOpId) -> Either VerifyError ()
checkPrefixes call fetch (((TBuffer, RustRawSlice), buf) :: (_, n) :: rest) = do
  unless (bufferPrefix fetch buf n) $
    Left (ErrTypeMismatch call (TCRUnprovedRustPrefix n buf))
  checkPrefixes call fetch rest
checkPrefixes call _ [((TBuffer, RustRawSlice), _)] = Left (ErrTypeMismatch call TCRMissingRustBufferLen)
checkPrefixes call fetch (_ :: rest) = checkPrefixes call fetch rest
checkPrefixes _ _ [] = Right ()

-- A closed suspension has one mutable slot per nullary initializer.
-- The tag is stable across cloning and across all functions in the module.
export
cafIdentity : (UOpId -> Maybe UOpNode) -> UOpNode -> Maybe (Nat, Nat)
cafIdentity fetch nd = do
  InstAlloc AllocCaf <- pure nd.instr | _ => Nothing
  [u] <- pure nd.src | _ => Nothing
  seed <- fetch u
  InstConst (CAtom sid cid) <- pure seed.instr | _ => Nothing
  guard (seed.ty == TSum sid && nd.ty == TIORef seed.ty)
  Just (sid, cid)

-- A node already fixes the intrinsic result. Lexical resolution supplies
-- exactly one type per operand before this contextual decision.
checkInstructionBody : Declarations -> Schedule g -> Ty -> UOpNode -> List Ty -> Either VerifyError ()
checkInstructionBody ix env returns nd tys = do
  let err : {0 a : Type} -> TypeCheckReason -> Either VerifyError a
      err r = Left (ErrTypeMismatch nd.nodeId r)
      bad : Either VerifyError ()
      bad = err (TCRInvalidOp nd.op tys nd.ty)
  case nd.instr of
    InstConst (CAtom sid cid) => case map rankCount (ctorFieldsAt ix sid cid) of
      Just Z => Right ()
      _ => err (TCRNonNullaryAtom (TSum sid) (cast cid))
    InstConst (CFin b v) => unless (isValidFinBound b && v < b) bad
    InstConst _ => Right ()
    InstAlu aop => unless (aluTypesOk aop tys nd.ty) bad
    InstCast cop => case tys of [tIn] => unless (castTypesOk cop tIn nd.ty) bad; _ => bad
    InstWhere => case tys of
      [TBool, t1, t2] => unless (t1 == t2 && nd.ty == t1 && not (isStrictlyLinearTy t1)) bad
      _ => bad
    InstGuard gk cause _ => unless (guardTypesOk gk cause tys nd.ty) bad
    InstSwitch arms defR => do
      case tys of
        [st] => if isScrutTyBool st then checkSwitchKeys nd.nodeId st SS.empty arms else bad
        _ => bad
      traverse_ (\(_, ar) => checkChild env nd.home RgnSwitchArm ar) arms
      checkChild env nd.home RgnSwitchArm defR
    InstCon sid cid kind => do
      let hmask = holeMask kind
      if kind /= StaticCell then Right ()
        else traverse_ (\u => case scheduleNode env u of
          Just src => if isImmortalVal src then Right ()
            else err (TCRStaticConDynamicInput u)
          Nothing => Left (ErrMissingNode u)) nd.src
      Just allRs <- pure (ctorFieldsAt ix sid cid)
        | Nothing => err (TCRUnknownCtor (TSum sid) (cast cid))
      let allF = rankedToList allRs
      Just expectedSrc <- pure (initializedTys hmask allF)
        | Nothing => err (TCRHoleMaskOverflow (TSum sid) (cast cid))
      unless (tys == expectedSrc) $ err (TCRConFieldMismatch (TSum sid) (cast cid) expectedSrc tys)
    InstField sid cid fidx =>
      case (tys, ctorFieldsAt ix sid cid >>= atRank fidx) of
        ([TSum s'], Just fty) => unless (s' == sid && nd.ty == fty) bad
        _ => bad
    InstTag => case tys of [TSum _] => Right (); _ => err (TCRInvalidTag tys)
    InstLambda _ lamR => do
      checkChild env nd.home RgnLambda lamR
      unless (slotElementOkList RetainSlot tys) bad
    InstApply =>
      case tys of
        (TClosure cid :: args) => case atRank cid (closureTable ix) of
          Nothing => Left (ErrClosureSigMismatch nd.nodeId cid ClosUndeclaredApply)
          Just sig => unless (args == map fst sig.argParams && nd.ty == sig.resTy)
                         (Left (ErrClosureSigMismatch nd.nodeId cid ClosApplyMismatch))
        _ => err (TCRInvalidApplyTarget tys)
    InstMemoDelay caf memoR => do
      checkChild env nd.home RgnMemo memoR
      unless (memoCapturesOk caf tys) (err TCRSharedMemoHasCaptures)
      unless (caf || slotElementOkList RetainSlot tys) bad
      case nd.ty of
        TMemo resTy =>
          if caf then unless (immutableResultTy ix resTy) bad
          else unless (slotElementOk RetainSlot resTy) bad
        _ => bad
    InstMemoForce _ => case tys of [TMemo a] => unless (nd.ty == a) bad; _ => bad
    InstArrayBuild rk bR => do
      checkChild env nd.home RgnArrayBody bR
      Just (rank, _) <- pure (arrayBuildOutput nd.ty) | Nothing => err TCRInvalidArrayBuild
      unless (rk == rank && all (== TInt W64 Signed) tys) (err TCRInvalidArrayBuild)
    InstArrayIndex =>
      case tys of
        (TArray rk elemT :: idxs) =>
          unless (length idxs == rk && all (== TInt W64 Signed) idxs && nd.ty == elemT && slotElementOk MoveSlot elemT) bad
        _ => bad
    InstArrayView outRk =>
      case (tys, nd.ty) of
        (TArray _ elemT :: rest, TArray outRk' elemT') =>
          unless (outRk == outRk' && elemT == elemT' && slotElementOk MoveSlot elemT && all (== TInt W64 Signed) rest) bad
        _ => bad
    InstRange _ bR => do
      checkChild env nd.home RgnRangeBody bR
      unless (tys == [TInt W64 Signed]) bad
    InstReduce _ _ _ => do
      Just red <- pure (viewReduction nd) | Nothing => bad
      checkChild env nd.home RgnReduceBody red.bodyId
      unless (tys == [TInt W64 Signed, red.accTy]) bad
    InstSync _ => Right ()
    InstAlloc kind => do
      unless (allocTypesOk kind tys nd.ty) bad
      when (kind == AllocCaf) $ do
        Just (sid, cid) <- pure (cafIdentity (scheduleNode env) nd) | Nothing => err TCRInvalidCafInit
        unless (map rankCount (ctorFieldsAt ix sid cid) == Just Z) (err TCRInvalidCafInit)
    InstLoad => checkAccess nd tys
    InstStore => checkAccess nd tys
    InstExchange _ _ => checkAccess nd tys
    InstArrayUpdate uR => do
      checkChild env nd.home RgnUpdateBody uR
      case tys of
        [TLArray 1 t, TInt W64 Signed] => unless (slotElementOk MoveSlot t) (err TCRInvalidArrayUpdate)
        _ => err TCRInvalidArrayUpdate
    InstShuffle _ => case tys of
      [valT, TInt W32 _] => unless (nd.ty == valT && isPrimScalarTy valT) bad
      _ => bad
    InstDup => case tys of [t] => when (isStrictlyLinearTy t) (err (TCRDupStrictlyLinear t)); _ => bad
    InstDrop dk => unless (isJust (decideDropTyping dk tys)) bad
    InstIsUnique =>
      case tys of
        [t] => unless (isManagedTy t && not (isStrictlyLinearTy t)) bad
        _ => bad
    InstReset mode =>
      case (mode, tys, nd.src) of
        (ReleaseFields, [TSum _], [_]) => Right ()
        (TakeFields sid cid, TSum s :: _, cell :: fields) =>
          case ctorFieldsAt ix sid cid of
            Just rs =>
              let ok = fst (foldl (\(good, prev), u =>
                    if not good then (False, prev)
                    else case scheduleNode env u of
                      Just fn => case fn.instr of
                        InstField s' c' fidx =>
                          (s' == sid && c' == cid && fn.src == [cell]
                            && maybe True (< fidx) prev
                            && atRank fidx rs == Just fn.ty, Just fidx)
                        _ => (False, prev)
                      Nothing => (False, prev)) (True, Nothing) fields)
              in unless (sid == s && ok) bad
            Nothing => bad
        _ => bad
    InstReuse sid cid plan =>
      case (tys, ctorFieldsAt ix sid cid) of
        (TReuseTok :: fTys, Just rs) =>
          let expF = rankedToList rs
              keep = reuseMask plan
              holes = reuseHoleMask plan
              openZero = case plan of
                OpenReuse _ _ 0 => True
                _ => False
          in if openZero || prim__and_Bits64 keep holes /= 0 || not (isJust (initializedTys keep expF))
               then err (TCRReuseMaskOverflow (TSum sid) (cast cid))
               else case initializedTys holes expF of
                 Nothing => err (TCRReuseMaskOverflow (TSum sid) (cast cid))
                 Just expPresent => unless (fTys == expPresent) bad
        _ => bad
    InstHole HoleRoot =>
      case (tys, nd.ty) of
        ([], THolePtr holeTy) => unless (slotElementOk MoveSlot holeTy) bad
        _ => bad
    InstHole (HoleField fidx) =>
      case (tys, nd.ty) of
        ([TSum sid], THolePtr holeTy) =>
          if fidx < 64 && slotElementOk MoveSlot holeTy
            then case constructorsAt ix sid of
              Just ctors => unless (any (\fields => atRank fidx fields == Just holeTy) (rankedToList ctors)) bad
              Nothing => Left (ErrOpenType (TSum sid))
            else bad
        _ => bad
    InstHole HoleFill => case tys of [THolePtr a, v] => unless (a == v) bad; _ => bad
    InstHole HoleTake => case tys of [THolePtr a] => unless (nd.ty == a) bad; _ => bad
    InstFrameOp fk n => unless (frameSignature fk n nd.ty tys) bad
    InstCall _ _ => Right ()
    InstTailCall _ _ => Right ()
    InstExtCall target => case checkExternal (externalRegistry ix) target tys nd.ty of
      Left e => err (TCRExternal e)
      Right () => case target of
        RustCall name => case resolveImport (externalRegistry ix) name of
          Just leaf => checkPrefixes nd.nodeId (scheduleNode env) (zip (rustParams leaf) nd.src)
          Nothing   => Right ()
        BuiltinCall _ => Right ()
    InstReturn => case (tys, returns) of
      ([], TUnit) => Right ()
      ([t], result) => unless (t == result) (err (TCRReturnMismatch t result))
      _ => bad
    InstJump toR => do
      Just target <- pure ((scheduleRegion env) toR) | Nothing => Left (ErrMissingRegion toR)
      unless (tys == map argTy target.args) (Left (ErrJumpArgMismatch nd.home toR))
    InstCrash cause _ => unless (crashTypesOk cause tys) bad

export
nodeDemand : Declarations -> Schedule g -> Ty -> UOpNode -> List Ty -> Either VerifyError (Maybe CallDemand)
nodeDemand ix env rets nd tys = case checkInstructionBody ix env rets nd tys of
        Left err => Left err
        Right () => Right (map (\ct => Demanded nd.nodeId ct tys (case ct.kind of DirectCall => nd.ty; TailCall => rets)) (directCall nd))
