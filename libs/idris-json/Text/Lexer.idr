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
is : (x : Char) -> Lexer
is x = pred (==x)

export
like : (x : Char) -> Lexer
like x = pred (\y => toUpper x == toUpper y)

export
exact : (str : String) -> Lexer
exact str = case unpack str of
                 [] => fail
                 (x :: xs) => concatMap is (x :: xs)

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
manyUntil : (stopBefore : Recognise c) -> (l : Lexer) -> Recognise False
manyUntil stopBefore l = many (reject stopBefore <+> l)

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
hexDigit : Lexer
hexDigit = pred isHexDigit

export
escape : (esc : Lexer) -> Lexer -> Lexer
escape esc l = esc <+> l
