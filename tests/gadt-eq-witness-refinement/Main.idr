module Main

-- Transitive GADT equality-witness refinement: matching `SemiOut` unifies two
-- erased indices (`l_djoin = l_outer`), then matching `MkLetIx Z Refl` reduces
-- `headAt (l :: renv) Z = Just hd` to refine `l_outer` and transitively `l_djoin`
-- to the runtime `Heading` stored in `AtomLet`, allowing as-pattern reconstruction.

import Prelude

%default total

data Heading = MkH Int

headAt : List Heading -> Nat -> Maybe Heading
headAt [] _ = Nothing
headAt (x :: _) Z = Just x
headAt (_ :: xs) (S k) = headAt xs k

data LetIx : List Heading -> Heading -> Type where
  MkLetIx : (pos : Nat) -> (0 prf : headAt renv pos = Just h) -> LetIx renv h

data Atom : List Heading -> Heading -> Type where
  AtomLet : (hd : Heading) -> LetIx renv hd -> Atom renv hd

data DKind = DSemi | DAnti

data DOut : DKind -> Heading -> Heading -> Heading -> Type where
  SemiOut : DOut DSemi l rh l
  AntiOut : DOut DAnti l rh l

data Rel : List Heading -> Heading -> Type where
  Base : (hd : Heading) -> Rel renv hd
  DJoin : (k : DKind) -> Rel renv l -> Rel renv rh -> DOut k l rh h -> Rel renv h
  Join : (hd : Heading) -> Atom renv out -> Rel renv hd

useRel : Rel renv h -> Int
useRel (Base (MkH n)) = n
useRel (Join (MkH n) _) = n
useRel (DJoin _ l _ _) = useRel l

fuse : Rel renv l -> Rel (l :: renv) h -> Int
fuse (DJoin DSemi left right SemiOut) body@(Join h (AtomLet _ (MkLetIx Z Refl))) =
  useRel body + (case h of MkH n => n)
fuse _ _ = 0

main : IO ()
main = do
  let h0 = MkH 5
  let r1 : Rel [h0] h0 = Join h0 (AtomLet h0 (MkLetIx 0 Refl))
  let r2 : Rel [] h0 = DJoin DSemi (Base h0) (Base h0) SemiOut
  printLn (fuse r2 r1)
