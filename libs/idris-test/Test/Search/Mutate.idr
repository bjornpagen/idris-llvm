-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Structure-preserving choice-stream tape mutation over `Linear.ST`.
|||
||| Applies 1-4 geometric point edits (clamped to each decision's recorded
||| `[lo, hi]` bounds) plus a 1-in-3 structural edit (truncate, delete span,
||| repeat span, simplify span to `lo`, or splice a same-label donor span).
module Test.Search.Mutate

import Array
import Data.Bits
import Data.List
import Data.Nat
import Linear.ST
import Test.Search.Tape

%default total

pointEditsMax : Nat
pointEditsMax = 4

nudgeMax : Bits64
nudgeMax = 16

||| Candidate decision prefix produced by mutating a recorded `Tape`.
public export
Mutant : Type
Mutant = List Bits64

pointEditCount : Nat -> Nat -> Words -> (Nat, Words)
pointEditCount Z acc w = (acc, w)
pointEditCount (S left) acc w =
  let (coin, w1) = betweenRange w (mkRange 0 1)
  in if coin == 1 then pointEditCount left (S acc) w1 else (acc, w1)

addClamped : Bits64 -> Bits64 -> Bits64 -> Bits64
addClamped hi v delta = if v >= hi || hi - v <= delta then hi else v + delta

subClamped : Bits64 -> Bits64 -> Bits64 -> Bits64
subClamped lo v delta = if v <= lo || v - lo <= delta then lo else v - delta

applyPointEdit : (t : Tape) -> STArray s t.len Bits64 -> Words -> ST s Words
applyPointEdit t arr w = case t.len of
  Z => pure w
  S m =>
    let (atW, w1) = betweenRange w (rangeZeroTo (cast m))
        at = cast {to = Nat} atW
    in case checkIndex t.len at of
         Nothing => pure w1
         Just fi => do
           let dec = index1 t.decisions fi
               lo = dec.range.lo
               hi = dec.range.hi
           curM <- readSTArrayNat arr at
           let cur = fromMaybe lo curM
               (nudge, w2) = betweenRange w1 (mkRange 1 nudgeMax)
               (op, w3) = betweenRange w2 (mkRange 0 4)
               (newVal, w4) = case op of
                 0 => (lo, w3)
                 1 => (hi, w3)
                 2 => (addClamped hi cur nudge, w3)
                 3 => (subClamped lo cur nudge, w3)
                 _ => betweenRange w3 dec.range
           writeSTArrayNat arr at newVal
           pure w4

pointEditsLoop : (t : Tape) -> STArray s t.len Bits64 -> Nat -> Words -> ST s Words
pointEditsLoop _ _ Z w = pure w
pointEditsLoop t arr (S left) w = do
  w1 <- applyPointEdit t arr w
  pointEditsLoop t arr left w1

sliceList : Nat -> Nat -> List a -> List a
sliceList start end xs = take (minus end start) (drop start xs)

replaceRun : List Bits64 -> Nat -> Nat -> List Bits64 -> List Bits64
replaceRun xs start end ins = take start xs ++ ins ++ drop end xs

donorSpan : Tape -> SpanLabel -> Words -> (Maybe (List Bits64), Words)
donorSpan donor lbl w =
  let matching = filter (\sp => sp.label == lbl) (toList donor.spans)
  in case matching of
       [] => (Nothing, w)
       (sp0 :: rest) =>
         let (idxW, w1) = betweenRange w (rangeZeroTo (cast (length rest)))
             chosen = fromMaybe sp0 (go (cast {to = Nat} idxW) (sp0 :: rest))
         in (Just (sliceList chosen.start chosen.end (tapeValuesList donor)), w1)
  where
    go : Nat -> List Span -> Maybe Span
    go _     []        = Nothing
    go Z     (x :: _)  = Just x
    go (S k) (_ :: xs) = go k xs

simplifyRun : Tape -> List Bits64 -> Nat -> Nat -> List Bits64
simplifyRun t vals start end =
  let los = map decisionLo (sliceList start end (toList t.decisions))
  in replaceRun vals start end los

structuralEdit : Tape -> List Bits64 -> Maybe Tape -> Words -> (Mutant, Words)
structuralEdit t vals donor w = case t.spanCount of
  Z =>
    let (cut, w1) = betweenRange w (rangeZeroTo (cast t.len))
    in (take (cast {to = Nat} cut) vals, w1)
  S sm =>
    let (op, w1) = betweenRange w (mkRange 0 4)
    in if op == 0
         then
           let (cut, w2) = betweenRange w1 (rangeZeroTo (cast t.len))
           in (take (cast {to = Nat} cut) vals, w2)
         else
           let (spW, w2) = betweenRange w1 (rangeZeroTo (cast sm))
           in case checkIndex t.spanCount (cast {to = Nat} spW) of
                Nothing => (vals, w2)
                Just fsp =>
                  let sp = index1 t.spans fsp
                  in case op of
                       1 => (replaceRun vals sp.start sp.end [], w2)
                       2 => (replaceRun vals sp.end sp.end (sliceList sp.start sp.end vals), w2)
                       3 => (simplifyRun t vals sp.start sp.end, w2)
                       _ => case donor of
                              Nothing => (vals, w2)
                              Just d  => case donorSpan d sp.label w2 of
                                (Nothing, w3) => (vals, w3)
                                (Just ins, w3) => (replaceRun vals sp.start sp.end ins, w3)

||| Mutate a recorded `Tape` using 1-4 geometric point edits in `Linear.ST`
||| followed 1-in-3 times (or whenever `t.len == 0`) by a structural span edit.
public export
mutateTape : Tape -> Maybe Tape -> Words -> (Mutant, Words)
mutateTape t donor w =
  let (vals, wAfterPoint) = runST (\s => do
        arr <- newSTArray t.len (the Bits64 0)
        forRangeST 0 t.len (\i =>
          case checkIndex t.len i of
            Nothing => pure ()
            Just fi => writeSTArrayNat arr i (index1 t.decisions fi).val)
        wNext <- case t.len of
          Z   => pure w
          S _ =>
            let (edits, w1) = pointEditCount (minus pointEditsMax 1) 1 w
            in pointEditsLoop t arr edits w1
        frozen <- freezeSTArray arr
        pure (toList frozen, wNext))
      (doStruct, w2) = if t.len == 0
                         then (True, wAfterPoint)
                         else let (r, w') = betweenRange wAfterPoint (mkRange 0 2)
                              in (r == 0, w')
  in if doStruct
       then structuralEdit t vals donor w2
       else (vals, w2)
