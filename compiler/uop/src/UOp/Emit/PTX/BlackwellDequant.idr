-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Single-source re-export of verified E2M1 FP16 LUT constants for PTX tests.
||| Unused dequantization emitters deleted; canonical proofs live in UOp.Proof.Quant.
module UOp.Emit.PTX.BlackwellDequant

import UOp.Proof.Quant

%default total

public export e2m1Lut0 : Bits32; e2m1Lut0 = e2m1Fp16Lut0
public export e2m1Lut1 : Bits32; e2m1Lut1 = e2m1Fp16Lut1
