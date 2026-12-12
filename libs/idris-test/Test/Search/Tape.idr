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

------------------------------------------------------------------------------
-- Tape, Decisions, Spans, and Choosers
------------------------------------------------------------------------------

public export
data Status = Complete | Overrun

public export
Eq Status where
  Complete == Complete = True
  Overrun  == Overrun  = True
  _        == _        = False

public export
Show Status where
  show Complete = "complete"
  show Overrun  = "overrun"

public export
data Observed = AsRecorded | Diverged

public export
Eq Observed where
  AsRecorded == AsRecorded = True
  Diverged   == Diverged   = True
  _          == _          = False

||| Typed span labels: shrinking matches `ArraySpan`/`ElementSpan` directly.
public export
data SpanLabel = ArraySpan | ElementSpan | SwarmSpan | ChoiceSpan | CustomSpan String

public export
Eq SpanLabel where
  ArraySpan      == ArraySpan      = True
  ElementSpan    == ElementSpan    = True
  SwarmSpan      == SwarmSpan      = True
  ChoiceSpan     == ChoiceSpan     = True
  (CustomSpan a) == (CustomSpan b) = a == b
  _              == _              = False

public export
Show SpanLabel where
  show ArraySpan      = "array"
  show ElementSpan    = "element"
  show SwarmSpan      = "swarm"
  show ChoiceSpan     = "choice"
  show (CustomSpan s) = s

public export
record Decision where
  constructor MkDecision
  val   : Bits64
  range : Range

public export
decisionLo : Decision -> Bits64
decisionLo d = d.range.lo

public export
decisionHi : Decision -> Bits64
decisionHi d = d.range.hi

public export
record Span where
  constructor MkSpan
  start : Nat
  end   : Nat
  depth : Nat
  label : SpanLabel

public export
Eq Span where
  a == b = a.start == b.start && a.end == b.end && a.depth == b.depth && a.label == b.label

||| Immutable frozen tape holding flat dense arrays of decisions and spans.
public export
record Tape where
  constructor MkTape
  len       : Nat
  decisions : Array [<len] Decision
  spanCount : Nat
  spans     : Array [<spanCount] Span
  status    : Status

public export
emptyTape : Tape
emptyTape = MkTape 0 (fromList []) 0 (fromList []) Complete

public export
tapeValues : (t : Tape) -> Array [<t.len] Bits64
tapeValues t = map val t.decisions

public export
tapeValuesList : Tape -> List Bits64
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

public export
forcedList : List Bits64 -> Chooser
forcedList xs = ForcedChooser (length xs) (fromList xs)

public export
prefixList : List Bits64 -> Chooser -> Chooser
prefixList xs next = PrefixChooser (length xs) (fromList xs) next

drawWeighted : (ws : Vect (S n) Nat) -> (0 nz : NonZero (sumWeights ws)) -> Words -> Bits64 -> (Maybe Bits64, Chooser)
drawWeighted ws nz w lo with (sumWeights ws) proof eq
  drawWeighted ws nz w lo | Z   = void (uninhabited nz)
  drawWeighted ws nz w lo | S m =
    let (u, w1) = betweenRange w (rangeZeroTo (cast m))
        idx = case checkIndex (S m) (cast {to = Nat} u) of
                Just fi => weighted ws (replace {p = Fin} (sym eq) fi)
                Nothing => FZ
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
  case checkIndex len at of
    Just fi => (Just (index1 arr fi), c)
    Nothing => (Nothing, c)
drawChoice (PrefixChooser len arr next) r at spread =
  case checkIndex len at of
    Just fi => (Just (index1 arr fi), PrefixChooser len arr next)
    Nothing => let (mv, next1) = drawChoice next r at spread in (mv, PrefixChooser len arr next1)

------------------------------------------------------------------------------
-- TapeBuilder and Linear.ST Dense Freeze
------------------------------------------------------------------------------

||| Incremental tape builder frozen in one O(N) `Linear.ST` pass into `Array`.
public export
record TapeBuilder where
  constructor MkTapeBuilder
  decCount    : Nat
  decsRev     : SnocList Decision
  spanCount   : Nat
  closedSpans : SnocList (Nat, Span)
  openSpans   : List (Nat, Nat, Nat, SpanLabel)
  status      : Status

public export
emptyBuilder : TapeBuilder
emptyBuilder = MkTapeBuilder 0 [<] 0 [<] [] Complete

public export
builderDecide : Chooser -> TapeBuilder -> Range -> Spread -> (Bits64, Chooser, TapeBuilder)
builderDecide ch tb r spread =
  if r.lo == r.hi then (r.lo, ch, tb)
  else
    let (moff, ch1) = drawChoice ch r tb.decCount spread
        (val, overrun) = case moff of
          Just v  => if v >= r.lo && v <= r.hi then (v, False) else (r.lo, True)
          Nothing => (r.lo, True)
        st1 = if overrun then Overrun else tb.status
        rRec = case spread of Recalled => fromMaybe r (parseRange r.lo val); _ => r
        tb1 = { decCount := S tb.decCount
              , decsRev  := tb.decsRev :< MkDecision val rRec
              , status   := st1 } tb
    in (val, ch1, tb1)

public export
builderObserve : Chooser -> TapeBuilder -> Bits64 -> (Observed, Chooser, TapeBuilder)
builderObserve ch tb val =
  let r = fromMaybe (MkRange 0 0 Oh) (parseRange val val)
      (moff, ch1) = drawChoice ch r tb.decCount Uniform
      obs = case moff of Nothing => AsRecorded; Just v => if v == val then AsRecorded else Diverged
      tb1 = { decCount := S tb.decCount, decsRev := tb.decsRev :< MkDecision val r } tb
  in (obs, ch1, tb1)

public export
builderOpenSpan : TapeBuilder -> SpanLabel -> TapeBuilder
builderOpenSpan tb lbl =
  let sid = tb.spanCount
  in { spanCount := S sid
     , openSpans := (sid, tb.decCount, length tb.openSpans, lbl) :: tb.openSpans } tb

public export
builderCloseSpan : TapeBuilder -> TapeBuilder
builderCloseSpan tb = case tb.openSpans of
  [] => tb
  ((sid, st, dp, lbl) :: rest) =>
    { openSpans := rest, closedSpans := tb.closedSpans :< (sid, MkSpan st tb.decCount dp lbl) } tb

writeDecsBack : STArray s n Decision -> Nat -> SnocList Decision -> ST s ()
writeDecsBack _   _   [<]       = pure ()
writeDecsBack arr idx (ds :< d) = do
  writeSTArrayNat arr idx d
  case idx of Z => pure (); S k => writeDecsBack arr k ds

writeClosedSpans : STArray s m Span -> SnocList (Nat, Span) -> ST s ()
writeClosedSpans _   [<]            = pure ()
writeClosedSpans arr (xs :< (i, s)) = writeSTArrayNat arr i s >> writeClosedSpans arr xs

writeOpenSpans : STArray s m Span -> Nat -> List (Nat, Nat, Nat, SpanLabel) -> ST s ()
writeOpenSpans _   _   [] = pure ()
writeOpenSpans arr end ((i, st, dp, lbl) :: xs) =
  writeSTArrayNat arr i (MkSpan st end dp lbl) >> writeOpenSpans arr end xs

||| Freeze a `TapeBuilder` into immutable dense `Array`s using `Linear.ST`.
public export
freezeBuilder : TapeBuilder -> Tape
freezeBuilder tb = runST (\s => do
  let n = tb.decCount
      m = tb.spanCount
  dArr <- newSTArray n (MkDecision 0 (MkRange 0 0 Oh))
  case n of Z => pure (); S k => writeDecsBack dArr k tb.decsRev
  sArr <- newSTArray m (MkSpan 0 0 0 ArraySpan)
  writeClosedSpans sArr tb.closedSpans
  writeOpenSpans sArr n tb.openSpans
  decs <- freezeSTArray dArr
  sps <- freezeSTArray sArr
  pure (MkTape n decs m sps tb.status))

------------------------------------------------------------------------------
-- Shortlex Ordering, 64-bit Digest, and Compact Base-36 Replay Tokens
------------------------------------------------------------------------------

cmpDecsAt : (n : Nat) -> Array [<n] Decision -> Array [<n] Decision -> Nat -> Nat -> Ordering
cmpDecsAt _ _ _ _ Z = EQ
cmpDecsAt n a b i (S left) = case checkIndex n i of
  Nothing => EQ
  Just fi => case compare (index1 a fi).val (index1 b fi).val of
    EQ  => cmpDecsAt n a b (S i) left
    ord => ord

||| Shortlex order on tapes: shorter length first, then lexicographic.
public export
shortlex : Tape -> Tape -> Ordering
shortlex (MkTape la da _ _ _) (MkTape lb db _ _ _) = case decEq la lb of
  Yes Refl => cmpDecsAt la da db 0 la
  No _     => compare la lb

public export
shortlexVals : List Bits64 -> List Bits64 -> Ordering
shortlexVals xs ys = case compare (length xs) (length ys) of
  EQ  => lex xs ys
  ord => ord
  where
    lex : List Bits64 -> List Bits64 -> Ordering
    lex [] [] = EQ
    lex [] (_ :: _) = LT
    lex (_ :: _) [] = GT
    lex (x :: xs') (y :: ys') = case compare x y of EQ => lex xs' ys'; ord => ord

public export
digestValues : List Bits64 -> Bits64
digestValues xs = mix64 (go (xor 0xCBF29CE484222325 (cast (length xs))) xs)
  where
    go : Bits64 -> List Bits64 -> Bits64
    go h [] = h
    go h (v :: vs) = go (xor h v * 0x100000001B3) vs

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

digit36 : Bits64 -> Char
digit36 d = if d < 10 then chr (48 + cast d) else chr (87 + cast d)

base36Go : Nat -> Bits64 -> List Char -> String
base36Go Z _ acc = pack acc
base36Go (S k) n acc =
  let q = n `div` 36
      acc1 = digit36 (n `mod` 36) :: acc
  in if q == 0 then pack acc1 else base36Go k q acc1

encodeB36 : Bits64 -> String
encodeB36 0 = "0"
encodeB36 n = base36Go 16 n []

parseDigit36 : Char -> Maybe Bits64
parseDigit36 c =
  let o = ord c
  in if o >= 48 && o <= 57 then Just (cast (o - 48))
     else if o >= 97 && o <= 122 then Just (cast (o - 87))
     else if o >= 65 && o <= 90 then Just (cast (o - 55))
     else Nothing

decodeB36 : String -> Maybe Bits64
decodeB36 s = case unpack s of
  [] => Nothing
  cs => go 0 cs
  where
    maxBeforeMul : Bits64
    maxBeforeMul = 0xFFFFFFFFFFFFFFFF `div` 36
    go : Bits64 -> List Char -> Maybe Bits64
    go acc [] = Just acc
    go acc (c :: cs) = do
      d <- parseDigit36 c
      if acc > maxBeforeMul then Nothing else do
        let scaled = acc * 36
        if 0xFFFFFFFFFFFFFFFF - scaled < d then Nothing else go (scaled + d) cs

public export
encodeValues : List Bits64 -> ReplayToken
encodeValues xs = MkReplayToken (fastConcat (intersperse "." (map encodeB36 xs)))

public export
encodeToken : Tape -> ReplayToken
encodeToken = encodeValues . tapeValuesList

public export
decodeToken : ReplayToken -> Maybe (List Bits64)
decodeToken (MkReplayToken "") = Just []
decodeToken (MkReplayToken s)  = traverse decodeB36 (forget (split (== '.') s))
