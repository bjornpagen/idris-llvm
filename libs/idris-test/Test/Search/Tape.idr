-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Choice-stream tape, typed spans, `Linear.ST` dense freezing, shortlex
||| ordering, 64-bit digests, and compact base-36 replay tokens.
module Test.Search.Tape

import Array
import Data.Bits
import Data.Fin
import Data.List
import Data.List1
import Data.Nat
import Data.So
import Data.String
import Data.Vect
import Decidable.Equality
import Linear.ST
import public Test.Search.Random

%default total

public export
data Status = Complete | Overrun
public export
Eq Status where
  Complete == Complete = True
  Overrun == Overrun = True
  _ == _ = False
public export
Show Status where
  show Complete = "complete"
  show Overrun = "overrun"

public export
data Observed = AsRecorded | Diverged
public export
Eq Observed where
  AsRecorded == AsRecorded = True
  Diverged == Diverged = True
  _ == _ = False

public export
data SpanLabel = ArraySpan | ElementSpan | SwarmSpan | ChoiceSpan | CustomSpan String

public export
Show SpanLabel where
  show ArraySpan = "array"; show ElementSpan = "element"; show SwarmSpan = "swarm"
  show ChoiceSpan = "choice"; show (CustomSpan s) = s

public export
Eq SpanLabel where
  ArraySpan == ArraySpan = True; ElementSpan == ElementSpan = True
  SwarmSpan == SwarmSpan = True; ChoiceSpan == ChoiceSpan = True
  (CustomSpan a) == (CustomSpan b) = a == b; _ == _ = False

public export
record Decision where
  constructor MkDecision
  val : Bits64
  range : Range

public export decisionLo : Decision -> Bits64; decisionLo d = d.range.lo
public export decisionHi : Decision -> Bits64; decisionHi d = d.range.hi

public export
record Span where
  constructor MkSpan
  start, end, depth : Nat
  label : SpanLabel

public export
Eq Span where a == b = a.start == b.start && a.end == b.end && a.depth == b.depth && a.label == b.label

public export
record Tape where
  constructor MkTape
  len       : Nat
  decisions : Array [<len] Decision
  spanCount : Nat
  spans     : Array [<spanCount] Span
  status    : Status

public export emptyTape : Tape
emptyTape = MkTape 0 (fromList []) 0 (fromList []) Complete

public export tapeValues : (t : Tape) -> Array [<t.len] Bits64
tapeValues t = map val t.decisions

public export tapeValuesList : Tape -> List Bits64
tapeValuesList t = toList (tapeValues t)

public export
data Spread : Type where
  Leaning  : Spread
  Uniform  : Spread
  Weighted : (ws : Vect (S n) Nat) -> (0 nz : NonZero (sumWeights ws)) -> Spread
  Recalled : Spread

public export
data Chooser : Type where
  RandomChooser   : Words -> Chooser
  SimplestChooser : Chooser
  ForcedChooser   : (len : Nat) -> Array [<len] Bits64 -> Chooser
  PrefixChooser   : (len : Nat) -> Array [<len] Bits64 -> Chooser -> Chooser

public export forcedList : List Bits64 -> Chooser
forcedList xs = ForcedChooser (length xs) (fromList xs)

public export prefixList : List Bits64 -> Chooser -> Chooser
prefixList xs next = PrefixChooser (length xs) (fromList xs) next

drawWeighted : (ws : Vect (S n) Nat) -> (0 nz : NonZero (sumWeights ws)) -> Words -> Bits64 -> (Maybe Bits64, Chooser)
drawWeighted ws nz w lo with (sumWeights ws) proof eq
  drawWeighted ws nz w lo | Z   = void (uninhabited nz)
  drawWeighted ws nz w lo | S m =
    let (u, w1) = betweenRange w (rangeZeroTo (cast m))
        idx = maybe FZ (\i => weighted ws (replace {p = Fin} (sym eq) i)) (checkIndex (S m) (cast {to = Nat} u))
    in (Just (lo + cast (finToNat idx)), RandomChooser w1)

public export
drawChoice : Chooser -> Range -> Nat -> Spread -> (Maybe Bits64, Chooser)
drawChoice SimplestChooser r _ _ = (Just r.lo, SimplestChooser)
drawChoice (RandomChooser w) r _ spread = case spread of
  Leaning        => let (v, w1) = biasedRange w r in (Just v, RandomChooser w1)
  Uniform        => let (v, w1) = betweenRange w r in (Just v, RandomChooser w1)
  Recalled       => (Just r.lo, RandomChooser w)
  Weighted ws nz => drawWeighted ws nz w r.lo
drawChoice c@(ForcedChooser len arr) _ at _ =
  (map (index1 arr) (checkIndex len at), c)
drawChoice (PrefixChooser len arr next) r at spread = case checkIndex len at of
  Just fi => (Just (index1 arr fi), PrefixChooser len arr next)
  Nothing => let (mv, next1) = drawChoice next r at spread in (mv, PrefixChooser len arr next1)

public export
record TapeBuilder where
  constructor MkTapeBuilder
  decCount    : Nat
  decsRev     : SnocList Decision
  spanCount   : Nat
  closedSpans : SnocList (Nat, Span)
  openSpans   : List (Nat, Nat, Nat, SpanLabel)
  status      : Status

public export emptyBuilder : TapeBuilder
emptyBuilder = MkTapeBuilder 0 [<] 0 [<] [] Complete

public export
builderDecide : Chooser -> TapeBuilder -> Range -> Spread -> (Bits64, Chooser, TapeBuilder)
builderDecide ch tb r spread =
  if r.lo == r.hi then (r.lo, ch, tb)
  else let (moff, ch1) = drawChoice ch r tb.decCount spread
           (val, overrun) = case moff of
             Just v  => if v >= r.lo && v <= r.hi then (v, False) else (r.lo, True)
             Nothing => (r.lo, True)
           rRec = case spread of Recalled => fromMaybe r (parseRange r.lo val); _ => r
           tb1 = { decCount := S tb.decCount, decsRev := tb.decsRev :< MkDecision val rRec
                 , status := if overrun then Overrun else tb.status } tb
       in (val, ch1, tb1)

public export
builderObserve : Chooser -> TapeBuilder -> Bits64 -> (Observed, Chooser, TapeBuilder)
builderObserve ch tb val =
  let r = fromMaybe (MkRange 0 0 Oh) (parseRange val val)
      (moff, ch1) = drawChoice ch r tb.decCount Uniform
      obs = maybe AsRecorded (\v => if v == val then AsRecorded else Diverged) moff
  in (obs, ch1, { decCount := S tb.decCount, decsRev := tb.decsRev :< MkDecision val r } tb)

public export
builderOpenSpan : TapeBuilder -> SpanLabel -> TapeBuilder
builderOpenSpan tb lbl =
  { spanCount := S tb.spanCount
  , openSpans := (tb.spanCount, tb.decCount, length tb.openSpans, lbl) :: tb.openSpans } tb

public export
builderCloseSpan : TapeBuilder -> TapeBuilder
builderCloseSpan tb = case tb.openSpans of
  [] => tb
  ((sid, st, dp, lbl) :: rest) =>
    { openSpans := rest, closedSpans := tb.closedSpans :< (sid, MkSpan st tb.decCount dp lbl) } tb

public export
freezeBuilder : TapeBuilder -> Tape
freezeBuilder tb = runST (\s => do
  let decsList = tb.decsRev <>> []
      n = length decsList
      m = tb.spanCount
  sArr <- newSTArray m (MkSpan 0 0 0 ArraySpan)
  goClosed sArr tb.closedSpans
  forEachST tb.openSpans (\(i, st, dp, lbl) => writeSTArrayNat sArr i (MkSpan st tb.decCount dp lbl))
  sps <- freezeSTArray sArr
  pure (MkTape (length decsList) (fromList decsList) m sps tb.status))
  where
    goClosed : STArray s m Span -> SnocList (Nat, Span) -> ST s ()
    goClosed _   [<]            = pure ()
    goClosed arr (xs :< (i, sp)) = writeSTArrayNat arr i sp >> goClosed arr xs

cmpDecsAt : (n : Nat) -> Array [<n] Decision -> Array [<n] Decision -> Nat -> Nat -> Ordering
cmpDecsAt _ _ _ _ Z = EQ
cmpDecsAt n a b i (S left) = case checkIndex n i of
  Nothing => EQ
  Just fi => case compare (index1 a fi).val (index1 b fi).val of
    EQ  => cmpDecsAt n a b (S i) left
    ord => ord

public export
shortlex : Tape -> Tape -> Ordering
shortlex (MkTape la da _ _ _) (MkTape lb db _ _ _) = case decEq la lb of
  Yes Refl => cmpDecsAt la da db 0 la
  No _     => compare la lb

public export
shortlexVals : List Bits64 -> List Bits64 -> Ordering
shortlexVals xs ys = case compare (length xs) (length ys) of
  EQ  => compare xs ys
  ord => ord

public export
digestValues : List Bits64 -> Bits64
digestValues xs = mix64 (foldl (\h, v => xor h v * 0x100000001B3) (xor 0xCBF29CE484222325 (cast (length xs))) xs)

public export
digestTape : Tape -> Bits64
digestTape t =
  mix64 (foldl (\h, d => xor h d.val * 0x100000001B3) (xor 0xCBF29CE484222325 (cast t.len)) t.decisions)

public export
record ReplayToken where
  constructor MkReplayToken
  raw : String
public export
Eq ReplayToken where a == b = a.raw == b.raw
public export
Show ReplayToken where show t = t.raw

encodeB36 : Bits64 -> String
encodeB36 0 = "0"
encodeB36 n = go 16 n []
  where
    digit : Bits64 -> Char
    digit d = chr ((if d < 10 then 48 else 87) + cast d)
    go : Nat -> Bits64 -> List Char -> String
    go Z _ acc = pack acc
    go (S k) v acc =
      let acc1 = digit (v `mod` 36) :: acc
          q = v `div` 36
      in if q == 0 then pack acc1 else go k q acc1

decodeB36 : String -> Maybe Bits64
decodeB36 s = case unpack s of [] => Nothing; cs => go 0 cs
  where
    maxMul : Bits64
    maxMul = 0xFFFFFFFFFFFFFFFF `div` 36
    digit : Char -> Maybe Bits64
    digit c = let o = ord c in
      if o >= 48 && o <= 57 then Just (cast (o - 48))
      else if o >= 97 && o <= 122 then Just (cast (o - 87))
      else if o >= 65 && o <= 90 then Just (cast (o - 55))
      else Nothing
    go : Bits64 -> List Char -> Maybe Bits64
    go acc [] = Just acc
    go acc (c :: cs) = do
      d <- digit c
      if acc > maxMul then Nothing else let sc = acc * 36 in
        if 0xFFFFFFFFFFFFFFFF - sc < d then Nothing else go (sc + d) cs

public export encodeValues : List Bits64 -> ReplayToken
encodeValues xs = MkReplayToken (fastConcat (intersperse "." (map encodeB36 xs)))

public export encodeToken : Tape -> ReplayToken
encodeToken = encodeValues . tapeValuesList

public export decodeToken : ReplayToken -> Maybe (List Bits64)
decodeToken (MkReplayToken "") = Just []
decodeToken (MkReplayToken s)  = traverse decodeB36 (forget (split (== '.') s))
