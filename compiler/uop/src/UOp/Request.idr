-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Only source graphs cross the process boundary. The recipient derives
||| its own plan, so a serialized flag cannot stand in for verification.
module UOp.Request

import Data.List
import Decidable.Equality
import UOp.Arena
import UOp.Contract
import UOp.HashName
import UOp.Module
import UOp.TargetProofs
import UOp.Types
import UOp.Wire
import UOp.WireProofs

%default total

||| Closed error sum for UIRQ compilation requests and UIRL library envelopes.
public export
data RequestError
  = ErrRequestWire WireError
  | ErrTargetMismatch ConcreteTarget (Maybe ConcreteTarget) Bits8
  | ErrProfileMismatch GpuProfileId Bits8
  | ErrLibraryContract ContractError
  | ErrUnboundPlacement String

public export
Eq RequestError where
  ErrRequestWire a           == ErrRequestWire b           = a == b
  ErrTargetMismatch e1 g1 b1 == ErrTargetMismatch e2 g2 b2 = e1 == e2 && g1 == g2 && b1 == b2
  ErrProfileMismatch a i     == ErrProfileMismatch b j     = a == b && i == j
  ErrLibraryContract a       == ErrLibraryContract b       = a == b
  ErrUnboundPlacement a      == ErrUnboundPlacement b      = a == b
  _                          == _                          = False

public export
Show RequestError where
  show (ErrRequestWire e) = show e
  show (ErrProfileMismatch p code) = "expected GPU profile " ++ show p ++ ", got code " ++ show code
  show (ErrTargetMismatch expected got raw) =
    "frontend and emitter disagree on target " ++ targetName expected
    ++ " (got " ++ maybe ("code " ++ show raw) targetName got ++ ")"
  show (ErrLibraryContract e) = show e
  show (ErrUnboundPlacement f) =
    "obsolete placement symbol @" ++ f ++ " has no checked domain; rebuild the request from source"

-- A family byte alone cannot select a GPU configuration. Only GPU requests
-- carry the mandatory second byte. No host or tuning properties are inferred.
export
targetKey : HwTarget -> List Bits8
targetKey hw = let t = hwTargetId hw in
  concreteTargetCode t :: maybe [] (\p => [gpuProfileCode p]) (executionProfile t)

-- UIRQ contains a pre-defunctionalization module. Inspection codecs for
-- arbitrary functions and intermediate graphs are never entry points.
requestMagic : List Bits8
requestMagic = [0x55, 0x49, 0x52, 0x51, wireVersion]

export
encodeRequestHeader : HwTarget -> String -> UIRModule -> List Bits8
encodeRequestHeader hw source m =
  requestMagic ++ targetKey hw ++ encodeString source ++ encodeModuleHeader m []

-- The magic, the target and its GPU profile are checked before the payload.
openRequest : HwTarget -> List Bits8 -> Either RequestError (List Bits8)
openRequest hw bytes = do
  payload <- mapFst ErrRequestWire (readWirePrefix (ErrBadMagic ContainerRequest) requestMagic bytes)
  (got, rest) <- mapFst ErrRequestWire (decodeByte payload)
  case decEq got (concreteTargetCode (hwTargetId hw)) of
    No _  => Left (ErrTargetMismatch (hwTargetId hw) (concreteTargetFromCode got) got)
    Yes _ => case executionProfile (hwTargetId hw) of
      Nothing => Right rest
      Just p  => do
        (code, tail) <- mapFst ErrRequestWire (decodeByte rest)
        case decEq code (gpuProfileCode p) of
          Yes _ => Right tail
          No _  => Left (ErrProfileMismatch p code)

-- These reserved wire namespaces once selected replacement bodies.
-- Replaying one as ordinary code would silently lose the request.
obsolete : UIRModule -> Maybe FnGraph
obsolete m = find (\f => fastHasPrefix "idris_batch_" f.fnName || fastHasPrefix "idris_at_home_" f.fnName) m.fns

export
decodeRequest : HwTarget -> List Bits8 -> Either RequestError (String, UIRModule)
decodeRequest hw bytes = do
  payload <- openRequest hw bytes
  (source, body) <- mapFst ErrRequestWire (decodeString payload)
  m <- mapFst ErrRequestWire (decodeModule body)
  case obsolete m of
    Nothing => Right (source, m)
    Just f  => Left (ErrUnboundPlacement f.fnName)

0 opened : (hw : HwTarget) -> (payload : List Bits8) ->
           openRequest hw (Request.requestMagic ++ targetKey hw ++ payload) = Right payload
opened hw payload with (decEq (concreteTargetCode (hwTargetId hw)) (concreteTargetCode (hwTargetId hw)))
  _ | No neq = void (neq Refl)
  _ | Yes _ with (executionProfile (hwTargetId hw))
    _ | Nothing = Refl
    _ | Just p with (decEq (gpuProfileCode p) (gpuProfileCode p))
      _ | No neq = void (neq Refl)
      _ | Yes _  = Refl

0 pushed : (as : List Bits8) -> {0 bs, tail, all : List Bits8} -> bs ++ tail = all -> (as ++ bs) ++ tail = as ++ all
pushed as {bs} {tail} same = trans (sym (appendAssociative as bs tail)) (cong (as ++) same)

0 replayed : openRequest hw bytes = Right payload -> decodeString payload = Right (source, body) ->
             decodeModule body = Right m -> obsolete m = Nothing -> decodeRequest hw bytes = Right (source, m)
replayed frame name body ok = rewrite frame in rewrite name in rewrite body in rewrite ok in Refl

-- A writer emits the header, then one function at a time.
0 streamed : (hw : HwTarget) -> (source : String) -> (m : UIRModule) ->
             encodeRequestHeader hw source m ++ encodeListElems (encodeFnBody (moduleBodies m)) m.fns =
             Request.requestMagic ++ targetKey hw ++ encodeString source ++ encodeModule m
streamed hw source m =
  cong (\key => requestMagic ++ concreteTargetCode (hwTargetId hw) :: key) $
  pushed (maybe [] (\p => [gpuProfileCode p]) (executionProfile (hwTargetId hw))) {bs = encodeString source ++ encodeModuleHeader m []} $
  pushed (encodeString source) {bs = encodeModuleHeader m []} $
  cong (uirModMagic ++) $
  pushed (encodeFnRef (moduleBodies m) m.entry) $ pushed (encodeList encodeSumDecl m.sums) $
  pushed (encodeList encodeClosSig m.closures) $ pushed (encodeNat (length m.fns)) Refl

||| A request written for this module is replayed as this module.
public export
Replays : HwTarget -> String -> UIRModule -> Type
Replays hw source m =
  decodeRequest hw (encodeRequestHeader hw source m ++ encodeListElems (encodeFnBody (moduleBodies m)) m.fns) = Right (source, m)

export
requestReads : (hw : HwTarget) -> (source : String) -> (m : UIRModule) -> Either RequestError (Proven (Replays hw source m))
requestReads hw source m with (obsolete m) proof ok
  _ | Just f = Left (ErrUnboundPlacement f.fnName)
  _ | Nothing = do
    name <- mapFst ErrRequestWire (wireStringRoundtrip source)
    Because body <- mapFst ErrRequestWire (wireModuleRoundtrip m)
    Right (Because (trans (cong (decodeRequest hw) (streamed hw source m))
      (replayed (opened hw (encodeString source ++ encodeModule m)) (back name (encodeModule m)) body ok)))
