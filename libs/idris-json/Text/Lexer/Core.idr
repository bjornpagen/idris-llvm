-- SPDX-License-Identifier: BSD-3-Clause
-- Copyright (c) 2020 Edwin Brady, University of St Andrews
-- Copyright (c) 2026 Bjorn Pagen
module Text.Lexer.Core

import Control.Relation
import Control.WellFounded
import Data.Bool
import Data.List
import Data.Nat
import public Text.Bounded

%default total

-- A rule can leave the input alone only if it permits an empty match.
-- The witness is erased, so repeating a rule never measures the input.
data Progress : Bool -> List Char -> List Char -> Type where
  Same : Progress False xs xs
  Took : Smaller ys xs -> Progress c xs ys

0 shorter : Progress True xs ys -> Smaller ys xs
shorter (Took step) = step

0 join : Progress a xs ys -> Progress b ys zs -> Progress (a || b) xs zs
join Same q = q
join (Took p) Same = Took p
join (Took p) (Took q) = Took (transitive q (lteSuccLeft p))

0 first : Progress a xs ys -> Progress (a && b) xs ys
first Same = Same
first (Took p) = Took p

0 second : (a : Bool) -> Progress b xs ys -> Progress (a && b) xs ys
second False Same = Same
second True Same = Same
second _ (Took p) = Took p

record Match (c : Bool) (xs : List Char) where
  constructor Found
  rev : List Char
  rest : List Char
  0 progress : Progress c xs rest

export
record Recognise (c : Bool) where
  constructor Rule
  run : List Char -> (xs : List Char) -> Maybe (Match c xs)

public export
Lexer : Type
Lexer = Recognise True

export
(<+>) : Recognise a -> Recognise b -> Recognise (a || b)
Rule l <+> Rule r = Rule $ \acc, xs => do
  Found before ys p <- l acc xs
  Found after zs q <- r before ys
  pure (Found after zs (join p q))

export
(<|>) : Recognise a -> Recognise b -> Recognise (a && b)
Rule l <|> Rule r = Rule $ \acc, xs =>
  case l acc xs of
    Just (Found tok ys p) => Just (Found tok ys (first p))
    Nothing => do Found tok ys q <- r acc xs
                  pure (Found tok ys (second a q))

export
fail : Recognise c
fail = Rule $ \_, _ => Nothing

export
empty : Recognise False
empty = Rule $ \acc, _ => Just (Found acc _ Same)

export
pred : (Char -> Bool) -> Lexer
pred f = Rule $ \acc, xs => case xs of
  c :: cs => if f c then Just (Found (c :: acc) cs (Took (LTESucc reflexive))) else Nothing
  [] => Nothing

export
expect : Recognise c -> Recognise False
expect (Rule r) = Rule $ \acc, xs => case r [] xs of
  Just _ => Just (Found acc xs Same)
  Nothing => Nothing

export
reject : Recognise c -> Recognise False
reject (Rule r) = Rule $ \acc, xs => case r [] xs of
  Nothing => Just (Found acc xs Same)
  Just _ => Nothing

export
repeatLexer : Lexer -> Recognise False
repeatLexer (Rule r) = Rule $ \acc, xs => Just (loop acc xs (sizeAccessible xs) Same)
  where
    loop : List Char -> (xs : List Char) -> (0 smaller : SizeAccessible xs) ->
           (0 done : Progress False input xs) -> Match False input
    loop acc xs (Access below) done =
      case r acc xs of
        Nothing => Found acc xs done
        Just (Found tok ys p) =>
          loop tok ys (below ys (shorter p)) (join done (Took (shorter p)))

export
scan : Recognise c -> List Char -> List Char -> Maybe (List Char, List Char)
scan (Rule r) tok xs = do
  Found chars rest _ <- r tok xs
  pure (chars, rest)

public export
TokenMap : (tokenType : Type) -> Type
TokenMap t = List (Lexer, String -> t)

pick : TokenMap t -> (xs : List Char) -> Maybe (String -> t, Match True xs)
pick [] _ = Nothing
pick ((Rule r, token) :: more) xs = case r [] xs of
  Just result => Just (token, result)
  Nothing => pick more xs

position : (Int, Int) -> Char -> (Int, Int)
position (line, col) '\n' = (line + 1, 0)
position (line, col) _ = (line, col + 1)

-- A consumer chooses whether to retain the spelling and source location.
-- Once the consumer stops, no further tokens are matched.
walk : TokenMap a -> (s -> a -> List Char -> Either r s) ->
       (s -> List Char -> r) -> s -> String -> r
walk rules consume finish initial input =
  let xs = unpack input in go initial xs (sizeAccessible xs)
  where
    go : s -> (xs : List Char) -> (0 smaller : SizeAccessible xs) -> r
    go state xs (Access below) = case pick rules xs of
      Nothing => finish state xs
      Just (make, Found rev rest step) =>
        let chars = reverse rev in
        case consume state (make (pack chars)) chars of
          Left result => result
          Right next => go next rest (below rest (shorter step))

export
foldTokens : TokenMap a -> (s -> a -> Maybe s) -> s -> String -> Maybe s
foldTokens rules consume = walk rules
  (\state, tok, _ => maybe (Left Nothing) Right (consume state tok))
  (\state, rest => if isNil rest then Just state else Nothing)

export
lexTo : (a -> Bool) -> TokenMap a -> String -> (List (WithBounds a), (Int, Int, String))
lexTo stop rules = walk rules next finish ([], 0, 0)
  where
    finish : (List (WithBounds a), Int, Int) -> List Char -> (List (WithBounds a), Int, Int, String)
    finish (acc, line, col) rest = (reverse acc, line, col, pack rest)
    next : (List (WithBounds a), Int, Int) -> a -> List Char ->
           Either (List (WithBounds a), Int, Int, String) (List (WithBounds a), Int, Int)
    next (acc, line, col) token chars =
      if stop token then Left (reverse acc, line, col, "")
      else let (l, c) = foldl position (line, col) chars
               item = MkBounded token False (MkBounds line col l c)
            in Right (item :: acc, l, c)

export
lex : TokenMap a -> String -> (List (WithBounds a), (Int, Int, String))
lex = lexTo (const False)

export
concatMap : (a -> Recognise c) -> (xs : List a) -> Recognise (isCons xs && c)
concatMap _ [] = empty
concatMap f [x] = f x
concatMap {c} f (x :: xs@(_ :: _)) =
  replace {p = Recognise} (orSameNeutral c) (f x <+> concatMap f xs)
