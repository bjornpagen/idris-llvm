-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Only source graphs cross the process boundary. The recipient derives
||| its own plan, so a serialized flag cannot stand in for verification.
module UOp.Request

import UOp.TargetProofs
import UOp.Arena
import UOp.Wire

%default total

-- Include every target input, including distinctions that share a triple.
-- Source names belong to diagnostics, outside the computational identity.
export
targetKey : HwTarget -> List Bits8
targetKey (MkHwTarget name backend triple cpu page line vec warp shared m n k dmp bmi fma unified async) =
  encodeString name ++ encodeString triple ++ encodeString cpu ++ [kind backend] ++
  concatMap encodeNat [page, line, vec, warp, shared, m, n, k] ++
  concatMap encodeBool [dmp, bmi, fma, unified, async]
  where
    kind : BackendKind -> Bits8
    kind BackendLLVM = 0
    kind BackendMetal = 1
    kind BackendPTX = 2

-- UIRQ contains a pre-defunctionalization module. Inspection codecs for
-- arbitrary functions and intermediate graphs are never entry points.
requestMagic : List Bits8
requestMagic = [0x55, 0x49, 0x52, 0x51, wireVersion]

export
encodeRequestHeader : HwTarget -> String -> UIRModule -> List Bits8
encodeRequestHeader hw source m =
  requestMagic ++ targetKey hw ++ encodeString source ++ encodeModuleHeader m []

export
decodeRequest : HwTarget -> List Bits8 -> Either String (String, UIRModule)
decodeRequest hw bytes = do
  payload <- readWirePrefix "invalid UIRQ magic or version from idris-llvm-front" requestMagic bytes
  rest <- readWirePrefix ("frontend and emitter disagree on target " ++ hw.name) (targetKey hw) payload
  (source, body) <- decodeString rest
  m <- decodeModule body
  Right (source, m)
