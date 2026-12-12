-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady
-- Copyright (c) 2026 Bjorn Pagen
||| Zero-`List Char` byte-table DFA lexer for Idris 2 `.ipkg` package files.
module Parser.Lexer.Package

import public Parser.Lexer.Property
import public Parser.Lexer.Tape
import public Libraries.Text.Bounded
import Libraries.Text.PrettyPrint.Prettyprinter

import Array
import Control.WellFounded
import Data.Nat
import Data.Nat.Order.Properties
import Data.So
import Data.String
import Linear.Bytes
import Parser.Lexer.DFA
import Parser.Lexer.Tables

%default total

public export
data Token
  = EndOfInput
  | Equals
  -- A dotted identifier's parts as written, the namespace's outermost first:
  -- a package's name is text, and a module's identifier is interned where
  -- the package description is read.
  | DotSepIdent (List String) String
  -- A word of one part that spells a property, which is that property where
  -- the grammar reads one, and the text it spells where the grammar reads a
  -- name: which it is depends on where it is written.
  | PropertyWord Property
  | Separator
  | Dot
  | LTE
  | GTE
  | LT
  | GT
  | EqOp
  | AndOp
  | StringLit String
  | IntegerLit Integer

public export
Show Token where
  show EndOfInput = "EndOfInput"
  show Equals = "Equals"
  show (DotSepIdent ns n) = "DotSepIdentifier: " ++ joinBy "." (ns ++ [n])
  show (PropertyWord p) = "Property: " ++ propertySpelling p
  show Separator = "Separator"
  show Dot = "Dot"
  show LTE = "LTE"
  show GTE = "GTE"
  show LT = "LT"
  show GT = "GT"
  show EqOp = "EqOp"
  show AndOp = "AndOp"
  show (StringLit s) = "StringLit: " ++ s
  show (IntegerLit i) = "IntegerLit: " ++ show i

public export
Pretty Void Token where
  pretty EndOfInput = "EndOfInput"
  pretty Equals = "Equals"
  pretty (DotSepIdent ns n) = "DotSepIdentifier:" <++> foldr (\ p, d => pretty p <+> dot <+> d) (pretty n) ns
  pretty (PropertyWord p) = "Property:" <++> pretty (propertySpelling p)
  pretty Separator = "Separator"
  pretty Dot = "Dot"
  pretty LTE = "LTE"
  pretty GTE = "GTE"
  pretty LT = "LT"
  pretty GT = "GT"
  pretty EqOp = "EqOp"
  pretty AndOp = "AndOp"
  pretty (StringLit s) = "StringLit:" <++> pretty s
  pretty (IntegerLit i) = "IntegerLit:" <++> byShow i

------------------------------------------------------------------------------
-- Byte-level package DFA (zero `List Char`, zero `Recognise`, skips spaces/comments)
------------------------------------------------------------------------------

||| Split a dotted identifier slice (`"A.B.c"`) directly on raw bytes without `List Char`.
splitDotBytes : SourceBytes -> (off, len : Nat) -> (List String, String)
splitDotBytes sb off len = go [<] off off len
  where
    go : SnocList String -> (segStart, cur, rem : Nat) -> (List String, String)
    go acc segStart cur Z =
      (acc <>> [], sliceUtf8 sb (cast segStart) (cast (minus cur segStart)))
    go acc segStart cur (S r) =
      if peekByte sb.bytes cur == 46 -- '.'
        then let seg = sliceUtf8 sb (cast segStart) (cast (minus cur segStart)) in
             go (acc :< seg) (S cur) (S cur) r
        else go acc segStart (S cur) r

scanIdentTailDash : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (col : Int) -> (rem : Nat) -> (Nat, Int)
scanIdentTailDash _ p col Z = (p, col)
scanIdentTailDash {n} src p col (S r) =
  let b = peekByte src p in
  if b < 0x80 then
    if isAsciiIdentTrailDash b
      then scanIdentTailDash src (S p) (col + 1) r
      else (p, col)
  else if isUtf8Above160 src p b then
    case utf8ScalarWidth src p b of
      W1 => (p, col)
      W2 => case r of S r1 => scanIdentTailDash src (p + 2) (col + 1) r1; _ => (n, col + 1)
      W3 => case r of S (S r2) => scanIdentTailDash src (p + 3) (col + 1) r2; _ => (n, col + 1)
      W4 => case r of S (S (S r3)) => scanIdentTailDash src (p + 4) (col + 1) r3; _ => (n, col + 1)
  else (p, col)

scanIdentDashFrom : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (col : Int) -> (Nat, Int)
scanIdentDashFrom {n} src p col =
  let b = peekByte src p
      w = if b < 0x80 then 1 else scalarWidthNat (utf8ScalarWidth src p b)
      p1 = p + w
  in scanIdentTailDash src p1 (col + 1) (minus n p1)

||| The package description's tokens, or why and where tokenizing stopped
||| short of its end.
export
lex : String -> Either StopReason (List (Located Token))
lex str =
  let sb@(MkSourceBytes n src _) = utf8Bytes str in
  loop sb src [<] 0 0 0 (wellFounded (minus n 0))
  where
    loop : {n : Nat} -> SourceBytes -> Vector n Bits8 -> SnocList (Located Token) ->
           (p : Nat) -> (line, col : Int) ->
           (0 _ : Accessible LT (minus n p)) ->
           Either StopReason (List (Located Token))
    loop {n} sb src acc p line col (Access rec) =
      if p >= n then
        Right (acc <>> [MkLocated EndOfInput (MkBounds line col line col)])
      else
        let nextAt : SnocList (Located Token) -> (nxt : Nat) -> (l, c : Int) ->
                     Either StopReason (List (Located Token))
            nextAt acc' nxt l c =
              case choose (p < nxt) of
                Left moved => case choose (nxt < S n) of
                  Left nxtLe =>
                    loop sb src acc' nxt l c
                      (rec (minus n nxt) (shrinkRemLT n p nxt (ltOpReflectsLT p nxt moved)
                                                    (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
                  Right _ => Right (acc' <>> [MkLocated EndOfInput (MkBounds l c l c)])
                Right _ => Left (NoRuleApply l c)

            emit : Token -> (nxt : Nat) -> (l, c : Int) ->
                   Either StopReason (List (Located Token))
            emit tok nxt l c =
              nextAt (acc :< MkLocated tok (MkBounds line col l c)) nxt l c

            b = peekByte src p
        in if isAsciiSpace b || (b == 0xC2 && isUtf8Nbsp src p b) then
             let MkScanPos nxt l' c' = skipSpaces src p line col (minus n p) in
             nextAt acc nxt l' c'
           else if b == 45 then -- '-': `--` comment or negative intLit
             if S p < n && peekByte src (S p) == 45 then
               let dashEnd = p + 2 + countByte src (p + 2) 45 (minus n (p + 2)) in
               if dashEnd < n && peekByte src dashEnd == 125 then
                 Left (NoRuleApply line col)
               else
                 let (eolP, eolC) = scanToEOL src dashEnd (col + cast (minus dashEnd p)) (minus n dashEnd) in
                 nextAt acc eolP line eolC
             else if S p < n && isAsciiDigit (peekByte src (S p)) then
               let endP = scanDigits src (S p) (minus n (S p))
                   endC = col + cast (minus endP p)
                   val = negate (parseRadixInt src (S p) endP 10)
               in emit (IntegerLit val) endP line endC
             else Left (NoRuleApply line col)
           else if b == 123 then -- '{': blockComment
             if S p < n && peekByte src (S p) == 45 then
               case scanBlockComment src p line col of
                 Just (MkScanPos endP endL endC) => nextAt acc endP endL endC
                 Nothing => Left (NoRuleApply line col)
             else Left (NoRuleApply line col)
           else if isIdentStartAt src p then
             let (endD, colD) = scanIdentDashFrom src p col in
             if endD >= n || peekByte src endD /= 46 then
               let tok = case matchSlice propertyOfBytes src p endD of
                           Just pr => PropertyWord pr
                           Nothing => DotSepIdent [] (sliceUtf8 sb (cast p) (cast (minus endD p)))
               in emit tok endD line colD
             else if isCapStartAt src p then
               let (endN, colN, hasDot) = scanNamespacedIdent src p col
                   tok = if hasDot
                           then uncurry DotSepIdent (splitDotBytes sb p (minus endN p))
                           else DotSepIdent [] (sliceUtf8 sb (cast p) (cast (minus endN p)))
               in emit tok endN line colN
             else Left (NoRuleApply line col)
           else if b == 44 then emit Separator (S p) line (col + 1) -- ','
           else if b == 46 then emit Dot (S p) line (col + 1)       -- '.'
           else if b == 60 then                                      -- '<' or '<='
             if S p < n && peekByte src (S p) == 61
               then emit LTE (p + 2) line (col + 2)
               else emit LT (S p) line (col + 1)
           else if b == 62 then                                      -- '>' or '>='
             if S p < n && peekByte src (S p) == 61
               then emit GTE (p + 2) line (col + 2)
               else emit GT (S p) line (col + 1)
           else if b == 61 then                                      -- '=' or '=='
             if S p < n && peekByte src (S p) == 61
               then emit EqOp (p + 2) line (col + 2)
               else emit Equals (S p) line (col + 1)
           else if b == 38 then                                      -- '&&'
             if S p < n && peekByte src (S p) == 38
               then emit AndOp (p + 2) line (col + 2)
               else Left (NoRuleApply line col)
           else if b == 34 then                                      -- '"' stringLit
             case scanPlainStringLit src p line col of
               Just (MkScanPos endP endL endC) =>
                 let body = sliceUtf8 sb (cast (S p)) (cast (minus endP (S (S p)))) in
                 emit (StringLit body) endP endL endC
               Nothing => Left (NoRuleApply line col)
           else if isAsciiDigit b then                               -- intLit
             let endP = scanDigits src p (minus n p)
                 endC = col + cast (minus endP p)
                 val = parseRadixInt src p endP 10
             in emit (IntegerLit val) endP line endC
           else Left (NoRuleApply line col)
