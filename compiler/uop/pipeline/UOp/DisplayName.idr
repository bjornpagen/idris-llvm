-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Source-facing names shared by diagnostics and native stack traces.
module UOp.DisplayName

import Data.List
import Data.List1
import Data.String
import UOp.Arena
import UOp.Bits
import UOp.HashName
import UOp.Literal

%default total

hex : Char -> Maybe Int
hex c = if c >= '0' && c <= '9' then Just (ord c - ord '0')
   else if c >= 'a' && c <= 'f' then Just (ord c - ord 'a' + 10)
   else Nothing

octets : List Char -> Maybe (List Int)
octets [] = Just []
octets (x :: y :: rest) = do
  b <- hex x
  c <- hex y
  ((16 * b + c) ::) <$> octets rest
octets _ = Nothing

-- One escape encodes exactly one scalar. A malformed byte sequence
-- must never be rendered as another worker's name or a control byte.
scalar : List Int -> Maybe Char
scalar (b :: bs) = do
  (lo, first) <- the (Maybe (Int, Int)) $ case bs of
    [] => if b >= 32 && b <= 126 then Just (0, b) else Nothing
    [_] => if b >= 0xc2 && b <= 0xdf then Just (128, b - 0xc0) else Nothing
    [_, _] => if b >= 0xe0 && b <= 0xef then Just (2048, b - 0xe0) else Nothing
    [_, _, _] => if b >= 0xf0 && b <= 0xf4 then Just (65536, b - 0xf0) else Nothing
    _ => Nothing
  let n = foldl (\acc, v => acc * 64 + (v - 128)) first bs
  if all (\v => v >= 128 && v < 192) bs && n >= lo && isUnicodeScalar (cast n)
    then Just (chr n) else Nothing
scalar [] = Nothing

-- The worker encoder doubles literal underscores and wraps each escaped
-- UTF-8 scalar in _x…_. Interpret separators only after the suffix is gone.
decode : List Char -> Maybe (List Char)
decode [] = Just []
decode ('_' :: '_' :: xs) = ('_' ::) <$> decode xs
decode ('_' :: 'x' :: a :: b :: '_' :: xs) = [| (octets [a,b] >>= scalar) :: decode xs |]
decode ('_' :: 'x' :: a :: b :: c :: d :: '_' :: xs) = [| (octets [a,b,c,d] >>= scalar) :: decode xs |]
decode ('_' :: 'x' :: a :: b :: c :: d :: e :: f :: '_' :: xs) = [| (octets [a,b,c,d,e,f] >>= scalar) :: decode xs |]
decode ('_' :: 'x' :: a :: b :: c :: d :: e :: f :: g :: h :: '_' :: xs) = [| (octets [a,b,c,d,e,f,g,h] >>= scalar) :: decode xs |]
decode ('_' :: _) = Nothing
decode (x :: xs) = (x ::) <$> decode xs

public export
displayFnName : String -> String
displayFnName name =
  if fastHasPrefix "idr_" name then
    case span isDigit (reverse (unpack name)) of
      (_ :: _, 'f' :: '_' :: '_' :: rest) =>
        maybe name pack (decode (drop 4 (reverse rest)))
      _ => name
  else name

public export
suspensionPrefix : String
suspensionPrefix = "__idris_suspend_"

||| A captured parameter belongs to the generated suspension, not a named call.
public export
ownershipSubject : String -> String
ownershipSubject fn =
  if fastHasPrefix suspensionPrefix fn || fastHasPrefix "__idris_resume_" fn || fastHasPrefix "__idris_force_" fn
    then "a value captured into a suspension (" ++ fn ++ ")"
    else displayFnName fn

||| Where a body stands in the source: its first instruction with a place, or
||| the file its module's name spells. A body no source wrote has neither.
export
functionPlace : FnGraph -> Maybe Loc
functionPlace fg = firstPlace fg.nodes <|> spelled (takeWhile capital (init (split (== '.') (displayFnName fg.fnName))))
  where
    firstPlace : List UOpNode -> Maybe Loc
    firstPlace [] = Nothing
    firstPlace (nd :: rest) = (case nd.instr of
      InstGuard _ _ l => knownLoc l
      InstCrash _ l => knownLoc l
      InstMemoForce l => knownLoc l
      InstCall _ l => l
      InstTailCall _ l => l
      _ => Nothing) <|> firstPlace rest

    capital : String -> Bool
    capital s = case unpack s of c :: _ => isUpper c; [] => False

    spelled : List String -> Maybe Loc
    spelled [] = Nothing
    spelled ms = Just (MkLoc (joinBy "/" ms ++ ".idr") 1 1)
