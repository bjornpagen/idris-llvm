-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| A simple module to process 'literate' documents.
|||
||| Strips non-code text from literate documents directly over UTF-8 bytes
||| (`SourceBytes`) into a single linear output byte vector, preserving the
||| original document's line count without intermediate `List Char` or regex
||| combinator allocations.
module Libraries.Text.Literate

import Array
import Control.WellFounded
import Data.Nat
import Data.Nat.Order.Properties
import Data.Singleton
import Data.So
import Linear.Bytes
import Linear.Notation
import Linear.Vec
import Parser.Lexer.Tables

%default total

public export
data LitToken
  = CodeBlock String String String
  | Any String
  | CodeLine String String

export
Show LitToken where
  showPrec d (CodeBlock l r x) = showCon d "CodeBlock" $ showArg l ++ showArg r ++ showArg x
  showPrec d (Any x)           = showCon d "Any" $ showArg x
  showPrec d (CodeLine m x)    = showCon d "CodeLine" $ showArg m ++ showArg x

public export
record LiterateError where
  constructor MkLitErr
  line   : Int
  column : Int
  input  : String

export
Show LiterateError where
  show (MkLitErr line col input) = "\{input}:\{show line}:\{show col}"

||| Description of literate styles.
public export
record LiterateStyle where
  constructor MkLitStyle
  ||| The pairs of start and end tags for code blocks.
  deliminators : List (String, String)

  ||| Line markers that indicate a line contains code.
  line_markers : List String

  ||| Recognised file extensions.
  file_extensions : List String

------------------------------------------------------------------------------
-- Byte-level scanning & linear output accumulation (zero `List Char`)
------------------------------------------------------------------------------

0 shrinkRem : (n, p, q : Nat) -> LT p q -> LTE q n -> LT (minus n q) (minus n p)
shrinkRem Z _ _ (LTESucc _) fits = absurd fits
shrinkRem (S k) Z (S q) (LTESucc _) (LTESucc _) = LTESucc (minusLTE q k)
shrinkRem (S k) (S p) (S q) (LTESucc lt) (LTESucc fits) = shrinkRem k p q lt fits

data ByteBuf : Type where
  MkBB : {0 k : Nat} -> (1 vec : Vec k Bits8) -> ByteBuf

pushB : Bits8 -> (1 _ : ByteBuf) -> ByteBuf
pushB b (MkBB v) = MkBB (push v b)

appendSlice : {n : Nat} -> Vector n Bits8 -> (start, len : Nat) -> (1 _ : ByteBuf) -> ByteBuf
appendSlice _ _ Z bb = bb
appendSlice src cur (S r) bb = appendSlice src (S cur) r (pushB (peekByte src cur) bb)

freezeBB : (1 _ : ByteBuf) -> !* String
freezeBB (MkBB v) =
  case Linear.Vec.size v of
    Val _ # v' => case Linear.Vec.freeze v' of
      MkBang arr => MkBang (bytesToString arr)

matchVecAt : {n, m : Nat} -> Vector n Bits8 -> (p : Nat) -> Vector m Bits8 -> Bool
matchVecAt {n} {m} src p pat =
  if m == 0 || p + m > n then False else go 0 m
  where
    go : (i, rem : Nat) -> Bool
    go _ Z = True
    go i (S r) = peekByte src (p + i) == peekByte pat i && go (S i) r

||| Advance past non-newline bytes (`manyUntil newline any`), stopping before `\r` or `\n`.
scanUntilNL : {n : Nat} -> Vector n Bits8 -> (p, rem : Nat) -> Nat
scanUntilNL _ p Z = p
scanUntilNL src p (S r) =
  let b = peekByte src p in
  if b == 10 || b == 13 then p else scanUntilNL src (S p) r

||| Find first occurrence of non-empty `pat` at or after `p`.
findPattern : {n, m : Nat} -> Vector n Bits8 -> (p : Nat) -> Vector m Bits8 -> (rem : Nat) -> Maybe Nat
findPattern _ _ _ Z = Nothing
findPattern {n} {m} src p pat (S r) =
  if matchVecAt src p pat then Just p
  else findPattern src (S p) pat r

||| Find first and last `'\n'` inside `[lo .. hi)`.
findFirstLastNL : {n : Nat} -> Vector n Bits8 -> (lo, hi : Nat) -> Maybe (Nat, Nat)
findFirstLastNL src lo hi = go lo (minus hi lo) Nothing
  where
    go : (cur, rem : Nat) -> Maybe (Nat, Nat) -> Maybe (Nat, Nat)
    go _ Z acc = acc
    go cur (S r) acc =
      if peekByte src cur == 10 then
        case acc of
          Nothing      => go (S cur) r (Just (cur, cur))
          Just (f, _)  => go (S cur) r (Just (f, cur))
      else go (S cur) r acc

||| Trim leading and trailing `isSpace` (ASCII whitespace + UTF-8 NBSP) from `[lo .. hi)`.
trimSliceBounds : {n : Nat} -> Vector n Bits8 -> (lo, hi : Nat) -> (Nat, Nat)
trimSliceBounds src lo hi =
  let lo' = trimL lo (minus hi lo)
      hi' = trimR lo' hi (minus hi lo')
  in (lo', hi')
  where
    trimL : (p, rem : Nat) -> Nat
    trimL p Z = p
    trimL p (S r) =
      let b = peekByte src p in
      if isAsciiSpace b then trimL (S p) r
      else if b == 0xC2 && isUtf8Nbsp src p b then
        case r of
          Z    => p
          S r' => trimL (S (S p)) r'
      else p

    trimR : (loBound, hiCur, rem : Nat) -> Nat
    trimR _ hiCur Z = hiCur
    trimR loBound hiCur (S r) =
      let p1 = minus hiCur 1
          b1 = peekByte src p1
      in if isAsciiSpace b1 then trimR loBound p1 r
         else if b1 == 0xA0 && p1 > loBound && peekByte src (minus p1 1) == 0xC2 then
           case r of
             Z    => hiCur
             S r' => trimR loBound (minus p1 1) r'
         else hiCur

||| Check byte-for-byte equality of `src[a..a+len)` and `pat[b..b+len)`.
slicesEq : {n, m : Nat} -> Vector n Bits8 -> (a : Nat) -> Vector m Bits8 -> (b, len : Nat) -> Bool
slicesEq _ _ _ _ Z = True
slicesEq src a pat b (S r) = peekByte src a == peekByte pat b && slicesEq src (S a) pat (S b) r

||| Count Unicode scalars in `bytes[lo..hi)`.
countScalars : {n : Nat} -> Vector n Bits8 -> (lo, hi : Nat) -> Nat
countScalars {n} src lo hi = go lo (minus hi lo) 0
  where
    go : (p, rem, acc : Nat) -> Nat
    go _ Z acc = acc
    go p (S r) acc =
      let b = peekByte src p in
      if b < 0x80 then go (S p) r (S acc)
      else if b < 0xE0 then
        case r of
          S r1 => go (p + 2) r1 (S acc)
          _    => S acc
      else if b < 0xF0 then
        case r of
          S (S r2) => go (p + 3) r2 (S acc)
          _        => S acc
      else
        case r of
          S (S (S r3)) => go (p + 4) r3 (S acc)
          _            => S acc

||| Skip `k` Unicode scalars forward from `p` (bounded by `hi`).
skipScalars : {n : Nat} -> Vector n Bits8 -> (p, hi, k : Nat) -> Nat
skipScalars _ p _ Z = p
skipScalars {n} src p hi (S k) =
  if p >= hi then hi
  else let w = scalarStep n p (peekByte src p)
           nxt = p + w
       in if nxt >= hi then hi else skipScalars src nxt hi k

record CompiledMarker where
  constructor MkCompiledMarker
  raw        : SourceBytes
  trimStart  : Nat
  trimLen    : Nat
  trimChars  : Nat

compileMarker : String -> CompiledMarker
compileMarker s =
  let sb@(MkSourceBytes len bytes _) = utf8Bytes s
      (t0, t1) = trimSliceBounds bytes 0 len
      tLen = minus t1 t0
      tChars = countScalars bytes t0 t1
  in MkCompiledMarker sb t0 tLen tChars

||| Match one newline (`\r\n`, `\r`, or `\n`) at `p`, returning end offset.
matchNLBytes : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Maybe Nat
matchNLBytes {n} src p =
  if p >= n then Nothing
  else let b = peekByte src p in
       if b == 10 then Just (S p)
       else if b == 13 then
         if S p < n && peekByte src (S p) == 10 then Just (S (S p)) else Just (S p)
       else Nothing

||| Match one `isSpace` character at `p`, returning end offset.
matchSpaceBytes : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Maybe Nat
matchSpaceBytes {n} src p =
  if p >= n then Nothing
  else let b = peekByte src p in
       if isAsciiSpace b then Just (S p)
       else if b == 0xC2 && isUtf8Nbsp src p b then Just (S (S p))
       else Nothing

||| Given a 'literate specification' extract the code from the
||| literate source file (`litStr`) that follows the presented style.
extractCode : (specification : LiterateStyle)
           -> (litStr        : String)
           -> Either LiterateError String
extractCode (MkLitStyle delims markers _) str =
  let sb@(MkSourceBytes n src _) = utf8Bytes str
      cdelims = map (\(l, r) => (utf8Bytes l, utf8Bytes r)) delims
      cmarkers = map compileMarker markers
      MkBang out =
        withCapacity (max 16 n) (the Bits8 0) (\v =>
          loop src cdelims cmarkers 0 (MkBB v) (wellFounded (minus n 0)))
  in Right out
  where
    tryDelims : {n : Nat} -> Vector n Bits8 -> List (SourceBytes, SourceBytes) -> (p : Nat) ->
                Maybe (Nat, Maybe (Nat, Nat))
    tryDelims _ [] _ = Nothing
    tryDelims {n} src ((MkSourceBytes lo ob _, MkSourceBytes lc cb _) :: rest) p =
      if lo > 0 && lc > 0 && matchVecAt src p ob then
        let afterOpen = scanUntilNL src (p + lo) (minus n (p + lo)) in
        case findPattern src afterOpen cb (minus n afterOpen) of
          Nothing => tryDelims src rest p
          Just closePos =>
            let afterClose = scanUntilNL src (closePos + lc) (minus n (closePos + lc))
                -- Match `Data.String.lines` trimming a single trailing '\n' if closer itself ended in '\n'
                effEnd = if afterClose > p && peekByte src (minus afterClose 1) == 10
                           then minus afterClose 1
                           else afterClose
            in Just (afterClose, findFirstLastNL src p effEnd)
      else tryDelims src rest p

    tryMarkers : {n : Nat} -> Vector n Bits8 -> List CompiledMarker -> (p : Nat) ->
                 Maybe (Nat, Nat, Bool) -- (endPos, codeStart, emitOnlyNewline)
    tryMarkers _ [] _ = Nothing
    tryMarkers {n} src (m :: rest) p =
      let MkSourceBytes ml mb _ = m.raw in
      if ml > 0 && matchVecAt src p mb then
        let afterM = p + ml in
        case matchNLBytes src afterM of
          Just endP => Just (endP, endP, True)
          Nothing =>
            case matchSpaceBytes src afterM of
              Nothing => tryMarkers src rest p
              Just afterSp =>
                let endP = scanUntilNL src afterSp (minus n afterSp)
                    (t0, t1) = trimSliceBounds src p endP
                in if minus t1 t0 == m.trimLen && slicesEq src t0 mb m.trimStart m.trimLen
                     then Just (endP, endP, True)
                     else let codeStart = skipScalars src p endP (S m.trimChars) in
                          Just (endP, codeStart, False)
      else tryMarkers src rest p

    loop : {n : Nat} -> Vector n Bits8 -> List (SourceBytes, SourceBytes) ->
           List CompiledMarker -> (p : Nat) -> (1 _ : ByteBuf) ->
           (0 _ : Accessible LT (minus n p)) -> !* String
    loop {n} src cdelims cmarkers p bb (Access rec) =
      if p >= n then freezeBB bb
      else
        let stepNext : (nxt : Nat) -> (1 _ : ByteBuf) -> !* String
            stepNext nxt bb' =
              case choose (p < nxt) of
                Left moved => case choose (nxt < S n) of
                  Left nxtLe =>
                    loop src cdelims cmarkers nxt bb'
                      (rec (minus n nxt) (shrinkRem n p nxt (ltOpReflectsLT p nxt moved)
                                                    (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
                  Right _ => freezeBB bb'
                Right _ => freezeBB bb'
        in case tryDelims src cdelims p of
             Just (endP, Nothing) => stepNext endP bb
             Just (endP, Just (firstNL, lastNL)) =>
               let bb' = appendSlice src firstNL (S (minus lastNL firstNL)) bb in
               stepNext endP bb'
             Nothing =>
               case tryMarkers src cmarkers p of
                 Just (endP, _, True) => stepNext endP (pushB 10 bb)
                 Just (endP, codeStart, False) =>
                   stepNext endP (appendSlice src codeStart (minus endP codeStart) bb)
                 Nothing =>
                   let b = peekByte src p in
                   if b == 10 then stepNext (S p) (pushB 10 bb)
                   else if b == 13 then
                     let nxt = if S p < n && peekByte src (S p) == 10 then S (S p) else S p in
                     stepNext nxt bb
                   else
                     let p1 = p + scalarStep n p b
                         endP = scanUntilNL src p1 (minus n p1)
                     in stepNext endP bb

||| Synonym for `extractCode`.
export
unlit : (specification : LiterateStyle)
     -> (litStr        : String)
     -> Either LiterateError String
unlit = extractCode
