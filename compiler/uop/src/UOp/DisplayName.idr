-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Source-facing names shared by diagnostics and native stack traces.
module UOp.DisplayName

import Data.SnocList
import Data.String
import Linear.String.Iterator as StrIter
import UOp.HashName

%hide StrIter.unpack
%hide StrIter.foldl
%default total

isAsciiDigitC : Char -> Bool
isAsciiDigitC c = c >= '0' && c <= '9'

isAsciiUpperC : Char -> Bool
isAsciiUpperC c = c >= 'A' && c <= 'Z'

matchLiteralAt : String -> Nat -> String -> Nat -> Nat -> Bool
matchLiteralAt _ _ _ _ Z = True
matchLiteralAt hay hi pat pi (S rem) =
  StrIter.strCharAt hay (cast hi) == StrIter.strCharAt pat (cast pi)
  && matchLiteralAt hay (S hi) pat (S pi) rem

-- Trim trailing `__f<digits>` from the half-open slice `[lo, hi)`.
stripLastFnSuffixEnd : String -> Nat -> Nat -> Nat
stripLastFnSuffixEnd s lo hi = scanDigits (minus hi lo) hi False
  where
    scanDigits : Nat -> Nat -> Bool -> Nat
    scanDigits Z _ _ = hi
    scanDigits (S k) pos seen =
      let prev = minus pos 1
      in if isAsciiDigitC (StrIter.strCharAt s (cast prev))
           then scanDigits k prev True
           else if seen && pos >= lo + 3
                   && StrIter.strCharAt s (cast (minus pos 1)) == 'f'
                   && StrIter.strCharAt s (cast (minus pos 2)) == '_'
                   && StrIter.strCharAt s (cast (minus pos 3)) == '_'
                  then minus pos 3
                  else hi

findUnderscore : String -> Nat -> Nat -> Maybe Nat
findUnderscore s i hi = go (minus hi i) i
  where
    go : Nat -> Nat -> Maybe Nat
    go Z _ = Nothing
    go (S k) j = if StrIter.strCharAt s (cast j) == '_' then Just j else go k (S j)

collectModPrefixes : String -> Nat -> Nat -> SnocList String -> (SnocList String, Nat)
collectModPrefixes s lo hi acc = go (minus hi lo) lo acc
  where
    go : Nat -> Nat -> SnocList String -> (SnocList String, Nat)
    go Z i out = (out, i)
    go (S k) i out =
      if i >= hi || not (isAsciiUpperC (StrIter.strCharAt s (cast i)))
        then (out, i)
        else case findUnderscore s (S i) hi of
          Nothing => (out, i)
          Just u  => go k (S u) (out :< substr i (minus u i) s :< ".")

collectBlockPrefixes : String -> Nat -> Nat -> SnocList String -> (SnocList String, Nat)
collectBlockPrefixes s lo hi acc = go (minus hi lo) lo acc
  where
    go : Nat -> Nat -> SnocList String -> (SnocList String, Nat)
    go Z i out = (out, i)
    go (S k) i out =
      if i + 14 <= hi && matchLiteralAt s i "case_block_in_" 0 14
        then go k (i + 14) (out :< "case block in ")
      else if i + 14 <= hi && matchLiteralAt s i "with_block_in_" 0 14
        then go k (i + 14) (out :< "with block in ")
      else (out, i)

public export
displayFnName : String -> String
displayFnName fnName =
  let n = length fnName
  in if n >= 4 && matchLiteralAt fnName 0 "idr_" 0 4
       then let hi1 = stripLastFnSuffixEnd fnName 4 n
                (modAcc, lo2) = collectModPrefixes fnName 4 hi1 [<]
                (allAcc, lo3) = collectBlockPrefixes fnName lo2 hi1 modAcc
                tail = substr lo3 (minus hi1 lo3) fnName
            in case allAcc of
                 [<] => tail
                 _   => fastConcat ((allAcc :< tail) <>> [])
       else fnName

public export
suspensionPrefix : String
suspensionPrefix = "__idris_suspend_"

||| A captured parameter belongs to the generated suspension, not a named call.
public export
ownershipSubject : String -> String
ownershipSubject fn =
  if fastHasPrefix suspensionPrefix fn
    then "a value captured into a suspension (" ++ fn ++ ")"
    else displayFnName fn
