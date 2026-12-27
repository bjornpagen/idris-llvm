-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Standalone erased slot-ordinal injectivity laws separated from `UOp.Pass.STTables`.
module UOp.Proofs.Pass.STTables

import UOp.Id.Numbered
import UOp.Pass.STTables

%default total

export
0 slotOrdInjective : (sp : SlotSpace k) -> {a, b : k} -> slotOrd sp a = slotOrd sp b -> a = b
slotOrdInjective NatSpace eq = eq
slotOrdInjective IdSpaceK eq = ordinalInjective eq

export
0 slotKeyOrd : (sp : SlotSpace k) -> (x : k) -> slotKey sp (slotOrd sp x) = x
slotKeyOrd NatSpace _ = Refl
slotKeyOrd IdSpaceK _ = ordinalInjective Refl
