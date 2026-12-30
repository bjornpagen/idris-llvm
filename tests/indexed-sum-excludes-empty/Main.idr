-- expect-stdout: 42\n
module Main

import Data.Fin
import Data.Vect

%default total

data Fewer : (Nat -> Type) -> Nat -> Type where
  OneFewer : {0 room : Nat} -> p room -> Fewer p (S room)

Row : Nat -> Type
Row len = Vect len Int

data Met : (cap, len, m, room : Nat) -> Type where
  None : Met cap len Z Z
  At : {0 cap, len, here, room : Nat} -> (gs : List (Row len)) -> (0 fits : length gs + here = S cap) ->
       Met cap len m room -> Met cap len (S m) (here + room)

-- The rewrite changes the room count. The captured row length stays fixed.
meet : (cap : Nat) -> {len : Nat} -> Fin m -> Row len -> Met cap len m room ->
       Maybe (Fewer (Met cap len m) room)
meet cap FZ g (At {here} [] fits met) =
  Just (rewrite fits in OneFewer (At {here = cap} [g] Refl met))
meet _ _ _ _ = Nothing

readMet : Met cap len m room -> Int
readMet (At ((g :: _) :: _) _ _) = g
readMet _ = -1

answer : Maybe (Fewer (Met cap len m) room) -> Int
answer (Just (OneFewer met)) = readMet met
answer Nothing = -2

start : Met 1 1 1 2
start = At {here = 2} [] Refl None

main : IO ()
main = printLn (answer (meet 1 FZ [42] start))
