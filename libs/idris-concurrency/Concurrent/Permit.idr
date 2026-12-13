-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Concurrent.Permit

%default total

||| Supply and outstanding units are complementary. No other window has
||| this epoch, so a peer's spare capacity cannot discharge our debt.
export
data Window : (0 epoch : Type) -> (0 available : Nat) -> Type where
  Free : Window epoch n

export
data Permit : (0 epoch : Type) -> Type where
  UnitTaken : Permit epoch

export
take : (1 window : Window epoch (S n)) -> LPair (Permit epoch) (Window epoch n)
take Free = UnitTaken # Free

export
putBack : (1 permit : Permit epoch) -> (1 window : Window epoch n) -> Window epoch (S n)
putBack UnitTaken Free = Free

export
withPermits : (0 capacity : Nat) ->
              (1 use : (0 epoch : Type) -> (1 window : Window epoch capacity) ->
                       Res a (\_ => Window epoch capacity)) -> a
withPermits capacity use = let answer # Free = use () Free in answer
