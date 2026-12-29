-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Literate source styles and zero-`List Char` byte-level code extraction.
module Parser.Unlit

import Array
import Control.WellFounded
import Data.Maybe
import Data.Nat
import Data.Nat.Order.Properties
import Data.Singleton
import Data.So
import Data.String
import Linear.Bytes
import Linear.Notation
import Linear.Vec
import Parser.Lexer.Tables
import Parser.Support.Escaping

%default total

||| Literate classification derived strictly from the source extension.
public export
data LitClass
  = LitPlain
  | LitBird
  | LitMarkdown
  | LitOrg
  | LitLatex
  | LitTypst

public export
litClassTag : LitClass -> Bits8
litClassTag LitPlain    = 0
litClassTag LitBird     = 1
litClassTag LitMarkdown = 2
litClassTag LitOrg      = 3
litClassTag LitLatex    = 4
litClassTag LitTypst    = 5

||| Description of literate styles.
public export
record LiterateStyle where
  constructor MkLitStyle
  litClass        : LitClass
  ||| The pairs of start and end tags for code blocks.
  deliminators    : List (String, String)
  ||| Line markers that indicate a line contains code, none with a space at
  ||| either end.
  line_markers    : List String
  ||| Recognised file extensions.
  file_extensions : List String

supportedStyles : List LiterateStyle
supportedStyles =
  [ MkLitStyle LitBird Nil [">", "<"] [".lidr"]
  , MkLitStyle LitOrg
      [ ("#+BEGIN_SRC idris","#+END_SRC")
      , ("#+begin_src idris","#+end_src")
      , ("#+BEGIN_COMMENT idris","#+END_COMMENT")
      , ("#+begin_comment idris","#+end_comment") ]
      ["#+IDRIS:"] [".org"]
  , MkLitStyle LitMarkdown
      [("```idris", "```"), ("~~~idris", "~~~"), ("<!-- idris", "-->")]
      Nil [".md", ".markdown", ".dj"]
  , MkLitStyle LitLatex
      [("\\begin{code}", "\\end{code}"), ("\\begin{hidden}", "\\end{hidden}")]
      Nil [".tex", ".ltx"]
  , MkLitStyle LitTypst
      [("```idris", "```"), ("/* idris", "*/")]
      Nil [".typ"]
  ]

||| Return the list of extensions used for literate files.
export
listOfExtensionsLiterate : List String
listOfExtensionsLiterate = do
  let exts = concatMap file_extensions supportedStyles
  pfx <- ["", ".idr", ".lidr"]
  ext <- exts
  pure (pfx ++ ext)

||| Are we dealing with a valid literate file name, if so return the identified style.
export
isLitFile : String -> Maybe LiterateStyle
isLitFile fname = choiceMap isStyle supportedStyles
  where
    isStyle : LiterateStyle -> Maybe LiterateStyle
    isStyle style =
      if any (`isSuffixOf` fname) (file_extensions style) then Just style else Nothing

------------------------------------------------------------------------------
-- Byte-level scanning & linear output accumulation (zero `List Char`)
------------------------------------------------------------------------------

0 shrinkRem : (n, p, q : Nat) -> LT p q -> LTE q n -> LT (minus n q) (minus n p)
shrinkRem Z _ _ (LTESucc _) fits = absurd fits
shrinkRem (S k) Z (S q) (LTESucc _) (LTESucc _) = LTESucc (minusLTE q k)
shrinkRem (S k) (S p) (S q) (LTESucc lt) (LTESucc fits) = shrinkRem k p q lt fits

appendSlice : {n : Nat} -> Vector n Bits8 -> (start, len : Nat) -> (1 _ : ByteBuf) -> ByteBuf
appendSlice _ _ Z bb = bb
appendSlice src cur (S r) bb = appendSlice src (S cur) r (pushB (peekByte src cur) bb)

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

findPattern : {n, m : Nat} -> Vector n Bits8 -> (p : Nat) -> Vector m Bits8 -> (rem : Nat) -> Maybe Nat
findPattern _ _ _ Z = Nothing
findPattern src p pat (S r) =
  if matchVecAt src p pat then Just p else findPattern src (S p) pat r

findFirstLastNL : {n : Nat} -> Vector n Bits8 -> (lo, hi : Nat) -> Maybe (Nat, Nat)
findFirstLastNL src lo hi = go lo (minus hi lo) Nothing
  where
    go : (cur, rem : Nat) -> Maybe (Nat, Nat) -> Maybe (Nat, Nat)
    go _ Z acc = acc
    go cur (S r) acc =
      if peekByte src cur == 10 then
        case acc of
          Nothing     => go (S cur) r (Just (cur, cur))
          Just (f, _) => go (S cur) r (Just (f, cur))
      else go (S cur) r acc

||| Match one newline (`\r\n`, `\r`, or `\n`) at `p`, returning end offset.
matchNLBytes : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> Maybe Nat
matchNLBytes {n} src p =
  if p >= n then Nothing
  else let b = peekByte src p in
       if b == 10 then Just (S p)
       else if b == 13 then
         if S p < n && peekByte src (S p) == 10 then Just (S (S p)) else Just (S p)
       else Nothing

||| The end of the `isSpace` characters from `p`, looking at no more than `rem`.
skipSpaces : {n : Nat} -> Vector n Bits8 -> (p, rem : Nat) -> Nat
skipSpaces _ p Z = p
skipSpaces src p (S r) =
  let b = peekByte src p in
  if isAsciiSpace b then skipSpaces src (S p) r
  else if isUtf8Nbsp src p b then skipSpaces src (S (S p)) r
  else p

||| Given a 'literate specification' extract the code from the
||| literate source file (`litStr`) that follows the presented style.
export
extractCode : (specification : LiterateStyle)
           -> (litStr        : String)
           -> String
extractCode (MkLitStyle _ delims markers _) str =
  let MkSourceBytes n src _ = utf8Bytes str
      cdelims = map (\(l, r) => (utf8Bytes l, utf8Bytes r)) delims
      cmarkers = map utf8Bytes markers
      MkBang out =
        withCapacity (max 16 n) (the Bits8 0) (\v =>
          loop src cdelims cmarkers 0 (MkBB v) (wellFounded (minus n 0)))
  in out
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
                effEnd = if afterClose > p && peekByte src (minus afterClose 1) == 10
                           then minus afterClose 1 else afterClose
            in Just (afterClose, findFirstLastNL src p effEnd)
      else tryDelims src rest p

    tryMarkers : {n : Nat} -> Vector n Bits8 -> List SourceBytes -> (p : Nat) ->
                 Maybe (Nat, Maybe Nat)
    tryMarkers _ [] _ = Nothing
    tryMarkers {n} src (MkSourceBytes ml mb _ :: rest) p =
      if ml > 0 && matchVecAt src p mb then
        let afterM = p + ml in
        case matchNLBytes src afterM of
          Just endP => Just (endP, Nothing)
          Nothing =>
            let b = peekByte src afterM
                codeStart = if isAsciiSpace b then Just (S afterM)
                            else if isUtf8Nbsp src afterM b then Just (S (S afterM))
                            else Nothing
            in case codeStart of
                 Nothing => tryMarkers src rest p
                 Just cs =>
                   let endP = scanUntilNL src cs (minus n cs)
                       blank = skipSpaces src cs (minus endP cs) >= endP
                   in Just (endP, if blank then Nothing else Just cs)
      else tryMarkers src rest p

    loop : {n : Nat} -> Vector n Bits8 -> List (SourceBytes, SourceBytes) ->
           List SourceBytes -> (p : Nat) -> (1 _ : ByteBuf) ->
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
               stepNext endP (appendSlice src firstNL (S (minus lastNL firstNL)) bb)
             Nothing =>
               case tryMarkers src cmarkers p of
                 Just (endP, Nothing) => stepNext endP (pushB 10 bb)
                 Just (endP, Just codeStart) =>
                   stepNext endP (appendSlice src codeStart (minus endP codeStart) bb)
                 Nothing =>
                   case matchNLBytes src p of
                     Just nxt => stepNext nxt (if peekByte src p == 10 then pushB 10 bb else bb)
                     Nothing  => stepNext (scanUntilNL src p (minus n p)) bb
