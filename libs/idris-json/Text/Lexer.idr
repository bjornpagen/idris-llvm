-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady, University of St Andrews
-- Copyright (c) 2026 Bjorn Pagen

module Text.Lexer

import Data.Bool
import Data.List
import Data.Nat

import public Text.Lexer.Core
import public Text.Quantity
import public Text.Token

%default total

export
toTokenMap : List (Lexer, k) -> TokenMap (Token k)
toTokenMap = map $ \(l, kind) => (l, Tok kind)

export
any : Lexer
any = pred (const True)

export
opt : (l : Lexer) -> Recognise False
opt l = l <|> empty

export
non : (l : Lexer) -> Lexer
non l = reject l <+> any

export
choiceMap : {c : Bool} ->
            Foldable t => (a -> Recognise c) -> t a -> Recognise c
choiceMap {c} f xs = foldr (\x, acc => rewrite sym (andSameNeutral c) in
                                               f x <|> acc)
                           fail xs

export
choice : {c : _} ->
         Foldable t => t (Recognise c) -> Recognise c
choice = choiceMap id

export
concat : {c : _} ->
         (xs : List (Recognise c)) -> Recognise (isCons xs && c)
concat = Lexer.Core.concatMap id

export
is : (x : Char) -> Lexer
is x = pred (==x)

export
isNot : (x : Char) -> Lexer
isNot x = pred (/=x)

export
like : (x : Char) -> Lexer
like x = pred (\y => toUpper x == toUpper y)

export
notLike : (x : Char) -> Lexer
notLike x = pred (\y => toUpper x /= toUpper y)

export
exact : (str : String) -> Lexer
exact str = case unpack str of
                 [] => fail
                 (x :: xs) => concatMap is (x :: xs)

export
approx : (str : String) -> Lexer
approx str = case unpack str of
                  [] => fail
                  (x :: xs) => concatMap like (x :: xs)

export
oneOf : (chars : String) -> Lexer
oneOf chars = pred (\x => x `elem` unpack chars)

export
range : (start : Char) -> (end : Char) -> Lexer
range start end = pred (\x => (x >= min start end)
                           && (x <= max start end))

export
many : Lexer -> Recognise False
many = repeatLexer

export
some : Lexer -> Lexer
some l = l <+> many l

export
someUntil : (stopBefore : Recognise c) -> (l : Lexer) -> Lexer
someUntil stopBefore l = some (reject stopBefore <+> l)

export
manyUntil : (stopBefore : Recognise c) -> (l : Lexer) -> Recognise False
manyUntil stopBefore l = many (reject stopBefore <+> l)

export
manyThen : (stopAfter : Recognise c) -> (l : Lexer) -> Recognise c
manyThen stopAfter l = manyUntil stopAfter l <+> stopAfter

optionalCopies : Nat -> Lexer -> Recognise False
optionalCopies Z _ = empty
optionalCopies (S n) l = opt (l <+> optionalCopies n l)

copies : (lower : Nat) -> Maybe Nat -> Lexer -> Recognise (isSucc lower)
copies Z Nothing l = many l
copies Z (Just n) l = optionalCopies n l
copies (S n) Nothing l = l <+> copies n Nothing l
copies (S n) (Just Z) _ = fail
copies (S n) (Just (S m)) l = l <+> copies n (Just m) l

export
count : (q : Quantity) -> Lexer -> Recognise (isSucc (min q))
count (Qty n m) = copies n m

export
digit : Lexer
digit = pred isDigit

export
digits : Lexer
digits = some digit

export
hexDigit : Lexer
hexDigit = pred isHexDigit

export
space : Lexer
space = pred isSpace

export
spaces : Lexer
spaces = some space

export
control : Lexer
control = pred isControl

export
escape : (esc : Lexer) -> Lexer -> Lexer
escape esc l = esc <+> l
