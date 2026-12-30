-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Structure-preserving choice-stream tape mutation.
module Test.Search.Mutate

import Array
import Data.Bits
import Data.List
import Data.Nat
import Test.Search.Tape

%default total

public export Mutant : Type
Mutant = List Bits64

addClamped : Bits64 -> Bits64 -> Bits64 -> Bits64
addClamped hi v delta = if v >= hi || hi - v <= delta then hi else v + delta

subClamped : Bits64 -> Bits64 -> Bits64 -> Bits64
subClamped lo v delta = if v <= lo || v - lo <= delta then lo else v - delta

updateAt : Nat -> (Bits64 -> Bits64) -> List Bits64 -> List Bits64
updateAt _     _ []        = []
updateAt Z     f (x :: xs) = f x :: xs
updateAt (S k) f (x :: xs) = x :: updateAt k f xs

pointEditCount : Nat -> Nat -> Words -> (Nat, Words)
pointEditCount Z acc w = (acc, w)
pointEditCount (S left) acc w =
  let (coin, w1) = betweenRange w (mkRange 0 1)
  in if coin == 1 then pointEditCount left (S acc) w1 else (acc, w1)

pointEditsLoop : Tape -> Nat -> List Bits64 -> Words -> (List Bits64, Words)
pointEditsLoop _ Z vals w = (vals, w)
pointEditsLoop t (S left) vals w = case t.len of
  Z => (vals, w)
  S m =>
    let (atW, w1) = betweenRange w (rangeZeroTo (cast m))
        at = cast {to = Nat} atW
    in case checkIndex t.len at of
         Nothing => pointEditsLoop t left vals w1
         Just fi =>
           let dec = index1 t.decisions fi
               (lo, hi) = (dec.range.lo, dec.range.hi)
               (nudge, w2) = betweenRange w1 (mkRange 1 16)
               (op, w3)    = betweenRange w2 (mkRange 0 4)
               (randV, w4) = if op >= 4 then betweenRange w3 dec.range else (lo, w3)
               upd : Bits64 -> Bits64
               upd cur = case op of 0 => lo; 1 => hi; 2 => addClamped hi cur nudge; 3 => subClamped lo cur nudge; _ => randV
           in pointEditsLoop t left (updateAt at upd vals) w4

sliceList : Nat -> Nat -> List a -> List a
sliceList start end xs = take (minus end start) (drop start xs)

replaceRun : List Bits64 -> Nat -> Nat -> List Bits64 -> List Bits64
replaceRun xs start end ins = take start xs ++ ins ++ drop end xs

donorSpan : Tape -> SpanLabel -> Words -> (Maybe (List Bits64), Words)
donorSpan donor lbl w = case filter (\sp => sp.label == lbl) (toList donor.spans) of
  [] => (Nothing, w)
  (sp0 :: rest) =>
    let (idxW, w1) = betweenRange w (rangeZeroTo (cast (length rest)))
        chosen = fromMaybe sp0 (head' (drop (cast {to = Nat} idxW) (sp0 :: rest)))
    in (Just (sliceList chosen.start chosen.end (tapeValuesList donor)), w1)

structuralEdit : Tape -> List Bits64 -> Maybe Tape -> Words -> (Mutant, Words)
structuralEdit t vals donor w = case t.spanCount of
  Z => let (cut, w1) = betweenRange w (rangeZeroTo (cast t.len)) in (take (cast {to = Nat} cut) vals, w1)
  S sm =>
    let (op, w1) = betweenRange w (mkRange 0 4)
    in if op == 0 then let (cut, w2) = betweenRange w1 (rangeZeroTo (cast t.len)) in (take (cast {to = Nat} cut) vals, w2)
       else let (spW, w2) = betweenRange w1 (rangeZeroTo (cast sm)) in
         case checkIndex t.spanCount (cast {to = Nat} spW) of
           Nothing => (vals, w2)
           Just fsp =>
             let sp = index1 t.spans fsp
             in case op of
                1 => (replaceRun vals sp.start sp.end [], w2)
                2 => (replaceRun vals sp.end sp.end (sliceList sp.start sp.end vals), w2)
                3 => (replaceRun vals sp.start sp.end (map decisionLo (sliceList sp.start sp.end (toList t.decisions))), w2)
                _ => case donor >>= \d => Just (donorSpan d sp.label w2) of
                       Just (Just ins, w3) => (replaceRun vals sp.start sp.end ins, w3)
                       Just (Nothing, w3)  => (vals, w3)
                       Nothing             => (vals, w2)

public export
mutateTape : Tape -> Maybe Tape -> Words -> (Mutant, Words)
mutateTape t donor w =
  let (vals, w1) = case t.len of
        Z   => (tapeValuesList t, w)
        S _ => let (edits, w0) = pointEditCount 3 1 w in pointEditsLoop t edits (tapeValuesList t) w0
      (doStruct, w2) = if t.len == 0 then (True, w1)
                       else let (r, w') = betweenRange w1 (mkRange 0 2) in (r == 0, w')
  in if doStruct then structuralEdit t vals donor w2 else (vals, w2)
