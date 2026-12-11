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
  = Comment String
  | EndOfInput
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
  | Space
  | StringLit String
  | IntegerLit Integer

public export
Show Token where
  show (Comment str) = "Comment: " ++ str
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
  show Space = "Space"
  show (StringLit s) = "StringLit: " ++ s
  show (IntegerLit i) = "IntegerLit: " ++ show i

public export
Pretty Void Token where
  pretty (Comment str) = "Comment:" <++> pretty str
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
  pretty Space = "Space"
  pretty (StringLit s) = "StringLit:" <++> pretty s
  pretty (IntegerLit i) = "IntegerLit:" <++> byShow i

------------------------------------------------------------------------------
-- Byte-level package DFA (zero `List Char`, zero `Recognise`, skips spaces/comments)
------------------------------------------------------------------------------

0 shrinkRem : (n, p, q : Nat) -> LT p q -> LTE q n -> LT (minus n q) (minus n p)
shrinkRem Z _ _ (LTESucc _) fits = absurd fits
shrinkRem (S k) Z (S q) (LTESucc _) (LTESucc _) = LTESucc (minusLTE q k)
shrinkRem (S k) (S p) (S q) (LTESucc lt) (LTESucc fits) = shrinkRem k p q lt fits

0 addMinusEq : (p, q : Nat) -> LTE p q -> p + minus q p = q
addMinusEq p q le = trans (plusCommutative p (minus q p)) (plusMinusLte p q le)

0 sliceFits : (p, q, n : Nat) -> LTE p q -> LTE q n -> LTE (p + minus q p) n
sliceFits p q n le qle = replace {p = \m => LTE m n} (sym (addMinusEq p q le)) qle

propertySlice : {n : Nat} -> Vector n Bits8 -> (p, q : Nat) -> Maybe Property
propertySlice {n} src p q =
  case choose (p < S q) of
    Left pq => case choose (q < S n) of
      Left qn => propertyOfBytes src p (minus q p)
                   (sliceFits p q n (fromLteSucc (ltOpReflectsLT p (S q) pq))
                                    (fromLteSucc (ltOpReflectsLT q (S n) qn)))
      Right _ => Nothing
    Right _ => Nothing

scanIdentTailDash : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (col : Int) -> (rem : Nat) -> (Nat, Int)
scanIdentTailDash _ p col Z = (p, col)
scanIdentTailDash {n} src p col (S r) =
  let b = peekByte src p in
  if b < 0x80 then
    if isAsciiIdentTrailDash b
      then scanIdentTailDash src (S p) (col + 1) r
      else (p, col)
  else if isUtf8Above160 src p b then
    if b < 0xE0 then
      case r of
        S r1 => scanIdentTailDash src (p + 2) (col + 1) r1
        _    => (n, col + 1)
    else if b < 0xF0 then
      case r of
        S (S r2) => scanIdentTailDash src (p + 3) (col + 1) r2
        _        => (n, col + 1)
    else
      case r of
        S (S (S r3)) => scanIdentTailDash src (p + 4) (col + 1) r3
        _            => (n, col + 1)
  else (p, col)

scanIdentDashFrom : {n : Nat} -> Vector n Bits8 -> (p : Nat) -> (col : Int) -> (Nat, Int)
scanIdentDashFrom {n} src p col =
  let b = peekByte src p
      w = scalarStep n p b
      p1 = p + w
  in scanIdentTailDash src p1 (col + 1) (minus n p1)

||| True iff `str` is a valid non-empty single-part identifier allowing `-`
||| Package identifier validation allowing hyphens in tail characters.
export
isPkgIdentAllowDashes : String -> Bool
isPkgIdentAllowDashes str =
  let MkSourceBytes n src _ = utf8Bytes str in
  case n of
    Z => False
    S _ =>
      isIdentStartAt src 0 && fst (scanIdentDashFrom src 0 0) == n

||| The package description's tokens, or why and where tokenizing stopped
||| short of its end.
export
lex : String -> Either (StopReason, Int, Int, String) (List (Located Token))
lex str =
  let sb@(MkSourceBytes n src _) = utf8Bytes str in
  loop sb src [<] 0 0 0 (wellFounded (minus n 0))
  where
    failAt : SourceBytes -> (p : Nat) -> (l, c : Int) ->
             Either (StopReason, Int, Int, String) (List (Located Token))
    failAt sb p l c = Left (NoRuleApply, l, c, sliceUtf8 sb (cast p) (cast (minus sb.len p)))

    loop : {n : Nat} -> SourceBytes -> Vector n Bits8 -> SnocList (Located Token) ->
           (p : Nat) -> (line, col : Int) ->
           (0 _ : Accessible LT (minus n p)) ->
           Either (StopReason, Int, Int, String) (List (Located Token))
    loop {n} sb src acc p line col (Access rec) =
      if p >= n then
        Right (acc <>> [MkLocated EndOfInput (MkBounds line col line col)])
      else
        let nextAt : SnocList (Located Token) -> (nxt : Nat) -> (l, c : Int) ->
                     Either (StopReason, Int, Int, String) (List (Located Token))
            nextAt acc' nxt l c =
              case choose (p < nxt) of
                Left moved => case choose (nxt < S n) of
                  Left nxtLe =>
                    loop sb src acc' nxt l c
                      (rec (minus n nxt) (shrinkRem n p nxt (ltOpReflectsLT p nxt moved)
                                                    (fromLteSucc (ltOpReflectsLT nxt (S n) nxtLe))))
                  Right _ => Right (acc' <>> [MkLocated EndOfInput (MkBounds l c l c)])
                Right _ => failAt sb p l c

            emit : Token -> (nxt : Nat) -> (l, c : Int) ->
                   Either (StopReason, Int, Int, String) (List (Located Token))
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
                 failAt sb p line col
               else
                 let (eolP, eolC) = scanToEOL src dashEnd (col + cast (minus dashEnd p)) (minus n dashEnd) in
                 nextAt acc eolP line eolC
             else if S p < n && isAsciiDigit (peekByte src (S p)) then
               let endP = scanDigits src (S p) (minus n (S p))
                   endC = col + cast (minus endP p)
                   val = negate (parseRadixInt src (S p) endP 10)
               in emit (IntegerLit val) endP line endC
             else failAt sb p line col
           else if b == 123 then -- '{': blockComment
             if S p < n && peekByte src (S p) == 45 then
               case scanBlockComment src p line col of
                 Just (MkScanPos endP endL endC) => nextAt acc endP endL endC
                 Nothing => failAt sb p line col
             else failAt sb p line col
           else if isIdentStartAt src p then
             let (endD, colD) = scanIdentDashFrom src p col in
             if endD >= n || peekByte src endD /= 46 then
               let tok = case propertySlice src p endD of
                           Just pr => PropertyWord pr
                           Nothing => DotSepIdent [] (sliceUtf8 sb (cast p) (cast (minus endD p)))
               in emit tok endD line colD
             else if isCapStartAt src p then
               let (endN, colN, hasDot) = scanNamespacedIdent src p col
                   tok = if hasDot
                           then uncurry DotSepIdent (splitDotBytes sb p (minus endN p))
                           else DotSepIdent [] (sliceUtf8 sb (cast p) (cast (minus endN p)))
               in emit tok endN line colN
             else failAt sb p line col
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
               else failAt sb p line col
           else if b == 34 then                                      -- '"' stringLit
             case scanPlainStringLit src p line col of
               Just (MkScanPos endP endL endC) =>
                 let body = sliceUtf8 sb (cast (S p)) (cast (minus endP (S (S p)))) in
                 emit (StringLit body) endP endL endC
               Nothing => failAt sb p line col
           else if isAsciiDigit b then                               -- intLit
             let endP = scanDigits src p (minus n p)
                 endC = col + cast (minus endP p)
                 val = parseRadixInt src p endP 10
             in emit (IntegerLit val) endP line endC
           else failAt sb p line col
