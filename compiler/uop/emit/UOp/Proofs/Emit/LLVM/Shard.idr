-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Erased termination measure lemmas for `UOp.Emit.LLVM.Shard.callOrder`.
module UOp.Proofs.Emit.LLVM.Shard

import Data.Nat

%default total

public export
0 twice : Nat -> Nat
twice Z     = Z
twice (S k) = S (S (twice k))

public export
0 stkW : List (a, Bool) -> Nat
stkW []                 = Z
stkW ((_, False) :: xs) = S (S (stkW xs))
stkW ((_, True)  :: xs) = S (stkW xs)

public export
0 eqMarkOne : (r, w : Nat) -> twice r + S (S w) = twice (S r) + w
eqMarkOne r w =
  rewrite sym (plusSuccRightSucc (twice r) (S w)) in
  rewrite sym (plusSuccRightSucc (twice r) w) in Refl
