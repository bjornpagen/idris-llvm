-- SPDX-License-Identifier: 0BSD
module Sequence

%default total

privateTag : Nat
privateTag = 17

secretOffset : Nat
secretOffset = 3

export
privateEquationTag : Nat
privateEquationTag = privateTag + secretOffset

public export
data Packet : Type -> Nat -> Type where
  Empty : Packet a Z
  Cons : {0 k : Nat} -> a -> Packet a k -> Packet a (S k)

public export
casePacket : (0 p : {0 k : Nat} -> Packet a k -> Type) ->
             p Empty ->
             ({0 k : Nat} -> (x : a) -> (xs : Packet a k) -> p (Cons x xs)) ->
             (xs : Packet a n) -> p xs
casePacket p z s Empty = z
casePacket p z s (Cons x xs) = s x xs

public export
forget : Packet a n -> List a
forget Empty = []
forget (Cons x xs) = x :: forget xs

public export
remember : (xs : List a) -> Packet a (length xs)
remember [] = Empty
remember (x :: xs) = Cons x (remember xs)

0 forgetLen : (xs : Packet a n) -> length (forget xs) = n
forgetLen Empty = Refl
forgetLen (Cons _ xs) = cong S (forgetLen xs)

0 consReplace : (0 p : m = n) -> (x : a) -> (xs : Packet a m) ->
                replace {p = Packet a} (cong S p) (Cons x xs) = Cons x (replace {p = Packet a} p xs)
consReplace Refl _ _ = Refl

0 rememberForget : (xs : Packet a n) ->
                   replace {p = Packet a} (forgetLen xs) (remember (forget xs)) = xs
rememberForget Empty = Refl
rememberForget (Cons x xs) =
  trans (consReplace (forgetLen xs) x (remember (forget xs)))
        (cong (Cons x) (rememberForget xs))

0 forgetRemember : (ys : List a) -> (0 len : length ys = n) ->
                   forget (replace {p = Packet a} len (remember ys)) = ys
forgetRemember [] Refl = Refl
forgetRemember (x :: xs) Refl = cong (x ::) (forgetRemember xs Refl)

public export
record PacketRep (a : Type) (n : Nat) where
  constructor MkPacketRep
  toRep    : Packet a n -> List a
  fromRep  : (xs : List a) -> Packet a (length xs)
  0 fromTo : (xs : Packet a n) -> length (toRep xs) = n
  0 toFrom : (ys : List a) -> (0 len : length ys = n) ->
             toRep (replace {p = Packet a} len (fromRep ys)) = ys

export
packetRep : (0 a : Type) -> (0 n : Nat) -> PacketRep a n
packetRep _ _ = MkPacketRep forget remember forgetLen forgetRemember
