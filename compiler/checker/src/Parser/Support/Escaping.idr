-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Zero-`List Char` string & character escape decoder over UTF-8 bytes.
|||
||| Fast-paths strings containing no `'\\'` byte by returning `Just x` directly
||| with zero allocations; otherwise decodes into a single linear byte vector
||| and materializes one UTF-8 `String` via `bytesToString`.
module Parser.Support.Escaping

import Array
import Control.WellFounded
import Data.Bits
import Data.Nat
import Data.Nat.Order.Properties
import Data.Singleton
import Data.So
import Linear.Bytes
import Linear.Notation
import Linear.Vec
import Parser.Lexer.Tables

%default total

0 shrinkRem : (n, p, q : Nat) -> LT p q -> LTE q n -> LT (minus n q) (minus n p)
shrinkRem Z _ _ (LTESucc _) fits = absurd fits
shrinkRem (S k) Z (S q) (LTESucc _) (LTESucc _) = LTESucc (minusLTE q k)
shrinkRem (S k) (S p) (S q) (LTESucc lt) (LTESucc fits) = shrinkRem k p q lt fits

data ByteBuf : Type where
  MkBB : {0 k : Nat} -> (1 vec : Vec k Bits8) -> ByteBuf

pushB : Bits8 -> (1 _ : ByteBuf) -> ByteBuf
pushB b (MkBB v) = MkBB (push v b)

freezeBB : (1 _ : ByteBuf) -> !* String
freezeBB (MkBB v) =
  case Linear.Vec.size v of
    Val _ # v' => case Linear.Vec.freeze v' of
      MkBang arr => MkBang (bytesToString arr)

||| Encode a code point `Int` with the exact same validity rule as `cast {from=Int} {to=Char}`
||| (surrogates and out-of-range values map to `'\0'`).
pushCodePoint : Int -> (1 _ : ByteBuf) -> ByteBuf
pushCodePoint cp bb =
  if cp < 0 || (cp >= 0xD800 && cp <= 0xDFFF) || cp > 0x10FFFF then
    pushB 0 bb
  else if cp <= 0x7F then
    pushB (cast cp) bb
  else if cp <= 0x7FF then
    let b0 : Bits8 = 0xC0 .|. cast (shiftR cp 6)
        b1 : Bits8 = 0x80 .|. cast (cp .&. 0x3F)
    in pushB b1 (pushB b0 bb)
  else if cp <= 0xFFFF then
    let b0 : Bits8 = 0xE0 .|. cast (shiftR cp 12)
        b1 : Bits8 = 0x80 .|. cast ((shiftR cp 6) .&. 0x3F)
        b2 : Bits8 = 0x80 .|. cast (cp .&. 0x3F)
    in pushB b2 (pushB b1 (pushB b0 bb))
  else
    let b0 : Bits8 = 0xF0 .|. cast (shiftR cp 18)
        b1 : Bits8 = 0x80 .|. cast ((shiftR cp 12) .&. 0x3F)
        b2 : Bits8 = 0x80 .|. cast ((shiftR cp 6) .&. 0x3F)
        b3 : Bits8 = 0x80 .|. cast (cp .&. 0x3F)
    in pushB b3 (pushB b2 (pushB b1 (pushB b0 bb)))

||| True iff `src` contains any `'\\'` (0x5C) byte.
hasBackslash : {n : Nat} -> Vector n Bits8 -> (p, rem : Nat) -> Bool
hasBackslash _ _ Z = False
hasBackslash src p (S r) = peekByte src p == 92 || hasBackslash src (S p) r

matchHashes : {n : Nat} -> Vector n Bits8 -> (p, k : Nat) -> Bool
matchHashes _ _ Z = True
matchHashes {n} src p (S k) = p < n && peekByte src p == 35 && matchHashes src (S p) k

scanHex : {n : Nat} -> Vector n Bits8 -> (p, rem : Nat) -> Int -> (Nat, Int)
scanHex _ p Z acc = (p, acc)
scanHex src p (S r) acc =
  let b = peekByte src p in
  if isAsciiHex b
    then scanHex src (S p) r (acc * 16 + cast (hexVal b))
    else (p, acc)

scanOct : {n : Nat} -> Vector n Bits8 -> (p, rem : Nat) -> Int -> (Nat, Int)
scanOct _ p Z acc = (p, acc)
scanOct src p (S r) acc =
  let b = peekByte src p in
  if isAsciiOct b
    then scanOct src (S p) r (acc * 8 + cast (hexVal b))
    else (p, acc)

scanDec : {n : Nat} -> Vector n Bits8 -> (p, rem : Nat) -> Int -> (Nat, Int)
scanDec _ p Z acc = (p, acc)
scanDec src p (S r) acc =
  let b = peekByte src p in
  if isAsciiDigit b
    then scanDec src (S p) r (acc * 10 + cast (b - 48))
    else (p, acc)

||| Match 3-character ASCII control escape name at `p`, returning its ASCII byte.
matchCtrl3 : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Maybe Bits8
matchCtrl3 {n} src p =
  if p + 3 > n then Nothing
  else case (peekByte src p, peekByte src (S p), peekByte src (S (S p))) of
    (78, 85, 76) => Just 0   -- NUL
    (83, 79, 72) => Just 1   -- SOH
    (83, 84, 88) => Just 2   -- STX
    (69, 84, 88) => Just 3   -- ETX
    (69, 79, 84) => Just 4   -- EOT
    (69, 78, 81) => Just 5   -- ENQ
    (65, 67, 75) => Just 6   -- ACK
    (66, 69, 76) => Just 7   -- BEL
    (68, 76, 69) => Just 16  -- DLE
    (68, 67, 49) => Just 17  -- DC1
    (68, 67, 50) => Just 18  -- DC2
    (68, 67, 51) => Just 19  -- DC3
    (68, 67, 52) => Just 20  -- DC4
    (78, 65, 75) => Just 21  -- NAK
    (83, 89, 78) => Just 22  -- SYN
    (69, 84, 66) => Just 23  -- ETB
    (67, 65, 78) => Just 24  -- CAN
    (83, 85, 66) => Just 26  -- SUB
    (69, 83, 67) => Just 27  -- ESC
    (68, 69, 76) => Just 127 -- DEL
    _            => Nothing

||| Match 2-character ASCII control escape name at `p`, returning its ASCII byte.
matchCtrl2 : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Maybe Bits8
matchCtrl2 {n} src p =
  if p + 2 > n then Nothing
  else case (peekByte src p, peekByte src (S p)) of
    (66, 83) => Just 8  -- BS
    (72, 84) => Just 9  -- HT
    (76, 70) => Just 10 -- LF
    (86, 84) => Just 11 -- VT
    (70, 70) => Just 12 -- FF
    (67, 82) => Just 13 -- CR
    (83, 79) => Just 14 -- SO
    (83, 73) => Just 15 -- SI
    (69, 77) => Just 25 -- EM
    (70, 83) => Just 28 -- FS
    (71, 83) => Just 29 -- GS
    (82, 83) => Just 30 -- RS
    (85, 83) => Just 31 -- US
    (83, 80) => Just 32 -- SP
    _        => Nothing

export
unescape : Nat -> String -> Maybe String
unescape hashtag x =
  let sb@(MkSourceBytes n src _) = utf8Bytes x in
  if not (hasBackslash src 0 n)
    then Just x
    else
      let MkBang out =
            withCapacity n (the Bits8 0) (\v =>
              loop sb src 0 (MkBB v) (wellFounded (minus n 0)))
      in Just out
  where
    loop : {n : Nat} -> SourceBytes -> Vector n Bits8 -> (p : Nat) -> (1 _ : ByteBuf) ->
           (0 _ : Accessible LT (minus n p)) -> !* String
    loop {n} sb src p bb (Access rec) =
      if p >= n then freezeBB bb
      else
        let stepTo : (nxt : Nat) -> (1 _ : ByteBuf) -> !* String
            stepTo nxt bb' =
              case choose (p < nxt) of
                Left moved => case choose (nxt < S n) of
                  Left nxtLe =>
                    loop sb src nxt bb'
                      (rec (minus n nxt) (shrinkRem n p nxt (ltOpReflectsLT p nxt moved)
                                                    (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
                  Right _ => freezeBB bb'
                Right _ => freezeBB bb'
            b = peekByte src p
        in if b /= 92 then
             stepTo (S p) (pushB b bb)
           else if not (matchHashes src (S p) hashtag) then
             stepTo (S p) (pushB 92 bb)
           else
             let body = p + S hashtag in
             if body >= n then freezeBB bb
             else
               let b1 = peekByte src body in
               case b1 of
                 92  => stepTo (S body) (pushB 92 bb) -- '\\'
                 10  => stepTo (S body) bb            -- '\n'
                 38  => stepTo (S body) bb            -- '&'
                 97  => stepTo (S body) (pushB 7 bb)  -- 'a'
                 98  => stepTo (S body) (pushB 8 bb)  -- 'b'
                 102 => stepTo (S body) (pushB 12 bb) -- 'f'
                 110 => stepTo (S body) (pushB 10 bb) -- 'n'
                 114 => stepTo (S body) (pushB 13 bb) -- 'r'
                 116 => stepTo (S body) (pushB 9 bb)  -- 't'
                 118 => stepTo (S body) (pushB 11 bb) -- 'v'
                 39  => stepTo (S body) (pushB 39 bb) -- '\''
                 34  => stepTo (S body) (pushB 34 bb) -- '"'
                 120 => -- 'x'
                   let (endH, val) = scanHex src (S body) (minus n (S body)) 0 in
                   if endH == S body
                     then stepTo (S body) bb
                     else stepTo endH (pushCodePoint val bb)
                 111 => -- 'o'
                   let (endO, val) = scanOct src (S body) (minus n (S body)) 0 in
                   if endO == S body
                     then stepTo (S body) bb
                     else stepTo endO (pushCodePoint val bb)
                 _ =>
                   if isAsciiDigit b1 then
                     let (endD, valFast) = scanDec src body (minus n body) 0
                         dLen = minus endD body
                         val = if dLen <= 9 then valFast
                               else cast {to = Int} (sliceUtf8 sb (cast body) (cast dLen))
                     in stepTo endD (pushCodePoint val bb)
                   else
                     case matchCtrl3 src body of
                       Just c3 => stepTo (body + 3) (pushB c3 bb)
                       Nothing =>
                         case matchCtrl2 src body of
                           Just c2 => stepTo (body + 2) (pushB c2 bb)
                           Nothing => stepTo body bb
