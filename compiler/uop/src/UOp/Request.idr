-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Only source graphs cross the process boundary. The recipient derives
||| its own plan, so a serialized flag cannot stand in for verification.
module UOp.Request

import Data.List
import UOp.Arena
import UOp.Contract
import UOp.HashName
import UOp.TargetProofs
import UOp.Wire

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

mapWire : Either WireError a -> Either RequestError a
mapWire (Left e)  = Left (ErrRequestWire e)
mapWire (Right x) = Right x

export
decodeRequest : HwTarget -> List Bits8 -> Either RequestError (String, UIRModule)
decodeRequest hw bytes = do
  payload <- mapWire (readWirePrefix ContainerRequest requestMagic bytes)
  (gotByte, rest) <- mapWire (decodeByte payload)
  let expected = hwTargetId hw
  if gotByte == concreteTargetCode expected
    then do
      payload <- case executionProfile expected of
        Nothing => Right rest
        Just p => do
          (code, tail) <- mapWire (decodeByte rest)
          if code == gpuProfileCode p then Right tail else Left (ErrProfileMismatch p code)
      (source, body) <- mapWire (decodeString payload)
      m <- mapWire (decodeModule body)
      -- These reserved wire namespaces once selected replacement bodies.
      -- Replaying one as ordinary code would silently lose the request.
      Nothing <- pure (find (\f => fastHasPrefix "idris_batch_" f.fnName ||
                                   fastHasPrefix "idris_at_home_" f.fnName) m.fns)
        | Just f => Left (ErrUnboundPlacement f.fnName)
      Right (source, m)
    else Left (ErrTargetMismatch expected (concreteTargetFromCode gotByte) gotByte)
