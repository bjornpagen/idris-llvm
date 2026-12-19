-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Sealed native transport bindings for the separately verified Patchflight
||| Tokio Host Component (`patchflight/host-abi/v1`).
|||
||| Do not import this module directly from application code; import
||| `Patchflight.Host` and `Patchflight.Host.DbPlan`.
module Patchflight.Host.Internal.Native

import Data.Buffer

%default total

export
%extern prim__contractDigestPrefix : PrimIO Bits64

export
%extern prim__hostInit : Bits64 -> Bits64 -> Buffer -> Int64 -> PrimIO Int64

export
%extern prim__hostAdmit : Bits64 -> Buffer -> Int64 -> Buffer -> Int64 -> Buffer -> Int64 -> PrimIO Int64

export
%extern prim__hostCancel : Bits64 -> Bits64 -> Bits64 -> PrimIO Int64

export
%extern prim__hostPoll : Bits64 -> Bits64 -> Bits64 -> Buffer -> Int64 -> Buffer -> Int64 -> PrimIO Int64

export
%extern prim__hostStats : Bits64 -> Buffer -> Int64 -> PrimIO Int64

export
%extern prim__hostShutdown : Bits64 -> Bits64 -> PrimIO Int64
