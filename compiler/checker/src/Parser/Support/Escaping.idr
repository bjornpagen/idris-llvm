-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Zero-`List Char` string & character escape decoder over UTF-8 bytes.
|||
||| Fast-paths strings containing no `'\\'` byte by returning `x` directly
||| with zero allocations; otherwise decodes into a single linear byte vector
||| and materializes one UTF-8 `String` via `bytesToString`.
module Parser.Support.Escaping

import Array
import Control.WellFounded
import Data.Bits
import Data.Nat
import Data.Nat.Order.Properties
import Data.Singleton
import Linear.Bytes
import Linear.Notation
import Linear.Vec
import Parser.Lexer.Tables

%default total

||| Bytes being written, whatever their number.
public export
data ByteBuf : Type where
  MkBB : {0 k : Nat} -> (1 vec : Vec k Bits8) -> ByteBuf

export
pushB : Bits8 -> (1 _ : ByteBuf) -> ByteBuf
pushB b (MkBB v) = MkBB (push v b)

export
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

||| Total escape decoder returning the decoded `String` directly (no dead `Nothing`).
export
unescapeString : Nat -> String -> String
unescapeString hashtag x =
  let MkSourceBytes n src _ = utf8Bytes x in
  if not (hasBackslash src 0 n)
    then x
    else
      let MkBang out =
            withCapacity n (the Bits8 0) (\v =>
              loop src 0 n (MkBB v) (wellFounded n))
      in out
  where
    loop : {n : Nat} -> Vector n Bits8 -> (p, rem : Nat) -> (1 _ : ByteBuf) ->
           (0 _ : Accessible LT rem) -> !* String
    loop _ _ Z bb _ = freezeBB bb
    loop {n} src p (S r) bb (Access rec) =
      let jumpTo : (nxt : Nat) -> (1 _ : ByteBuf) -> !* String
          jumpTo nxt bb' =
            let delta = minus nxt (S p)
            in loop src nxt (minus r delta) bb'
                 (rec (minus r delta) (LTESucc (minusLTE delta r)))
          b = peekByte src p
      in if b /= 92 then
           loop src (S p) r (pushB b bb) (rec r reflexive)
         else if not (matchRepeat src (S p) 35 hashtag) then
           loop src (S p) r (pushB 92 bb) (rec r reflexive)
         else
           let body = p + S hashtag in
           if body >= n then freezeBB bb
           else
             let b1 = peekByte src body in
             case b1 of
               92  => jumpTo (S body) (pushB 92 bb) -- '\\'
               10  => jumpTo (S body) bb            -- '\n'
               38  => jumpTo (S body) bb            -- '&'
               97  => jumpTo (S body) (pushB 7 bb)  -- 'a'
               98  => jumpTo (S body) (pushB 8 bb)  -- 'b'
               102 => jumpTo (S body) (pushB 12 bb) -- 'f'
               110 => jumpTo (S body) (pushB 10 bb) -- 'n'
               114 => jumpTo (S body) (pushB 13 bb) -- 'r'
               116 => jumpTo (S body) (pushB 9 bb)  -- 't'
               118 => jumpTo (S body) (pushB 11 bb) -- 'v'
               39  => jumpTo (S body) (pushB 39 bb) -- '\''
               34  => jumpTo (S body) (pushB 34 bb) -- '"'
               120 => -- 'x'
                 let (endH, val) = scanHex src (S body) (minus n (S body)) 0 in
                 if endH == S body
                   then jumpTo (S body) bb
                   else jumpTo endH (pushCodePoint val bb)
               111 => -- 'o'
                 let (endO, val) = scanOct src (S body) (minus n (S body)) 0 in
                 if endO == S body
                   then jumpTo (S body) bb
                   else jumpTo endO (pushCodePoint val bb)
               _ =>
                 if isAsciiDigit b1 then
                   let (endD, val) = scanDec src body (minus n body) 0 in
                   jumpTo endD (pushCodePoint val bb)
                 else
                   case controlEscape b1 (peekByte src (S body)) (peekByte src (body + 2)) of
                     Just (len, c) => jumpTo (body + len) (pushB c bb)
                     Nothing       => jumpTo body bb

||| Retained for read-only callers (`Idris.Desugar`, `Parser.Rule.Source`).
export %inline
unescape : Nat -> String -> Maybe String
unescape hashtag x = Just (unescapeString hashtag x)
