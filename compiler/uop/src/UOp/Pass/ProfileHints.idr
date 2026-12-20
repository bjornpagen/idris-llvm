-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Untrusted-hint profile loader (`--profile=<path>`) for UOp inlining
||| priority and LLVM hot/cold + CGU co-location hints.
|||
||| Profile data is strictly untrusted optimization advice: missing, stale, or
||| unrecognized entries are ignored and can never affect soundness or types.
||| Default builds with `emptyProfileHints` are 100% deterministic and identical.
module UOp.Pass.ProfileHints

import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import UOp.Pass.Layout

%default total

public export
data Hotness = ColdHint | WarmHint | HotHint

public export
Eq Hotness where
  ColdHint == ColdHint = True
  WarmHint == WarmHint = True
  HotHint  == HotHint  = True
  _        == _        = False

public export
Show Hotness where
  show ColdHint = "cold"
  show WarmHint = "warm"
  show HotHint  = "hot"

public export
record ProfileHints where
  constructor MkProfileHints
  totalSamples : Nat
  fnExact      : StrMap Nat
  fnBase       : StrMap Nat
  edgeExact    : StrMap Nat
  edgeBase     : StrMap Nat

public export
emptyProfileHints : ProfileHints
emptyProfileHints = MkProfileHints 0 smEmpty smEmpty smEmpty smEmpty

public export
hasProfileHints : ProfileHints -> Bool
hasProfileHints ph = ph.totalSamples > 0

isDigitC : Char -> Bool
isDigitC c = c >= '0' && c <= '9'

parseNatStr : String -> Maybe Nat
parseNatStr s = case unpack (trim s) of
  [] => Nothing
  cs => go 0 cs
  where
    go : Nat -> List Char -> Maybe Nat
    go acc [] = Just acc
    go acc (c :: rest) =
      if isDigitC c then go (acc * 10 + cast (ord c - ord '0')) rest else Nothing

stripSuffix : String -> String -> Maybe String
stripSuffix suf s =
  let sl = length suf
      l  = length s
  in if l >= sl && substr (minus l sl) sl s == suf
       then Just (substr 0 (minus l sl) s)
       else Nothing

stripTrailingFnGen : String -> String
stripTrailingFnGen s =
  case findGen (reverse (unpack s)) [] of
    Just prefixRev => pack (reverse prefixRev)
    Nothing        => s
  where
    findGen : List Char -> List Char -> Maybe (List Char)
    findGen [] _ = Nothing
    findGen ('f' :: '_' :: '_' :: rest) digits =
      if not (isNil digits) && all isDigitC digits then Just rest else Nothing
    findGen (c :: rest) digits =
      if isDigitC c then findGen rest (c :: digits) else Nothing

||| Strip volatile compiler suffixes (`__fast`, `__slow`, `__fr`, `__f<N>`) so
||| profile hints remain useful across compiler rebuilds that renumber functions.
public export
normalizeSymbolBase : String -> String
normalizeSymbolBase raw =
  let s0 = fromMaybe raw (stripSuffix "__fast" raw)
      s1 = fromMaybe s0  (stripSuffix "__slow" s0)
      s2 = fromMaybe s1  (stripSuffix "__fr" s1)
  in stripTrailingFnGen s2

insertMax : String -> Nat -> StrMap Nat -> StrMap Nat
insertMax k v m = case smLookup k m of
  Just old => smInsert k (maxOf old v) m
  Nothing  => smInsert k v m

addFnSample : String -> Nat -> ProfileHints -> ProfileHints
addFnSample sym w ph =
  let base = normalizeSymbolBase sym
      e1   = insertMax sym w ph.fnExact
      b1   = if base == "" then ph.fnBase else insertMax base w ph.fnBase
  in { fnExact := e1, fnBase := b1 } ph

addEdgeSample : String -> String -> Nat -> ProfileHints -> ProfileHints
addEdgeSample caller callee w ph =
  let ek = caller ++ "->" ++ callee
      bk = normalizeSymbolBase caller ++ "->" ++ normalizeSymbolBase callee
  in { edgeExact := insertMax ek w ph.edgeExact
     , edgeBase  := insertMax bk w ph.edgeBase } ph

||| Look up sample weight for a function (exact symbol match preferred over
||| generation-stripped base match).
public export
fnSampleWeight : ProfileHints -> String -> Nat
fnSampleWeight ph nm =
  if ph.totalSamples == 0 then 0
  else case smLookup nm ph.fnExact of
    Just w  => w
    Nothing => fromMaybe 0 (smLookup (normalizeSymbolBase nm) ph.fnBase)

||| Look up sample weight for a caller -> callee edge.
public export
edgeSampleWeight : ProfileHints -> String -> String -> Nat
edgeSampleWeight ph caller callee =
  if ph.totalSamples == 0 then 0
  else case smLookup (caller ++ "->" ++ callee) ph.edgeExact of
    Just w  => w
    Nothing => fromMaybe 0 (smLookup (normalizeSymbolBase caller ++ "->" ++ normalizeSymbolBase callee) ph.edgeBase)

||| Classify function hotness against total profile samples.
||| Returns `WarmHint` when no profile is loaded so default behavior is unchanged.
public export
fnHotness : ProfileHints -> String -> Hotness
fnHotness ph nm =
  if ph.totalSamples == 0 then WarmHint
  else
    let w = fnSampleWeight ph nm
    in if w * 1000 >= ph.totalSamples then HotHint
       else if w > 0 then WarmHint
       else ColdHint

||| Whether a call edge `(caller -> callee)` is hot under the loaded profile
||| (>= 0.05% of total samples on the edge, or callee >= 0.15% of total samples).
public export
isHotCallEdge : ProfileHints -> String -> String -> Bool
isHotCallEdge ph caller callee =
  if ph.totalSamples == 0 then False
  else
    let ew = edgeSampleWeight ph caller callee
        cw = fnSampleWeight ph callee
    in (ew * 2000 >= ph.totalSamples) || (cw * 667 >= ph.totalSamples)

||| Entry-count hint for LLVM `!prof` metadata when a profile is loaded.
public export
fnEntryCountHint : ProfileHints -> String -> Maybe Nat
fnEntryCountHint ph nm =
  if ph.totalSamples == 0 then Nothing
  else case fnSampleWeight ph nm of
    Z => Nothing
    w => Just w

-- Parse `analyze-prof.py` text reports (`Total samples: N`, `[cat] fn`,
-- `caller -> callee`) as well as simple `total N` / `fn <sym> <w>` /
-- `edge <caller> <callee> <w>` hint files. Malformed lines are safely ignored.

extractParensNat : List Char -> Maybe (Nat, List Char)
extractParensNat [] = Nothing
extractParensNat ('(' :: rest) =
  let (inside, after) = break (== ')') rest
  in case after of
       (')' :: tailCs) => map (\n => (n, tailCs)) (parseNatStr (pack inside))
       _               => Nothing
extractParensNat (_ :: rest) = extractParensNat rest

dropBracketTag : List Char -> List Char
dropBracketTag cs =
  let trimmed = dropWhile (\c => c == ' ' || c == '\t') cs
  in case trimmed of
       ('[' :: rest) => case break (== ']') rest of
                          (_, ']' :: after) => after
                          _                 => trimmed
       _ => trimmed

parseProfLine : ProfileHints -> String -> ProfileHints
parseProfLine ph raw =
  let t = trim raw
  in if t == "" || isPrefixOf "#" t || isPrefixOf "===" t then ph
     else case words t of
       ["total", nStr] => maybe ph (\n => { totalSamples := maxOf n ph.totalSamples } ph) (parseNatStr nStr)
       ["Total", "samples:", nStr] => maybe ph (\n => { totalSamples := maxOf n ph.totalSamples } ph) (parseNatStr nStr)
       ["fn", sym, wStr] => maybe ph (\w => addFnSample sym w ph) (parseNatStr wStr)
       ["edge", caller, callee, wStr] => maybe ph (\w => addEdgeSample caller callee w ph) (parseNatStr wStr)
       _ => case extractParensNat (unpack t) of
              Nothing => ph
              Just (cnt, afterParen) =>
                let restStr = trim (pack (dropBracketTag afterParen))
                in case words restStr of
                     [caller, "->", callee] => addEdgeSample caller callee cnt ph
                     [sym] =>
                       if isPrefixOf "[" sym || elem '+' (unpack sym) then ph
                       else addFnSample sym cnt ph
                     _ => ph

public export
parseProfileHints : String -> ProfileHints
parseProfileHints txt =
  let parsed = foldl parseProfLine emptyProfileHints (lines txt)
  in if parsed.totalSamples > 0 then parsed
     else
       -- Fallback if `total` line was omitted in a hand-written hint file: sum exact fn weights.
       let inferred = sumMap parsed.fnExact
       in { totalSamples := inferred } parsed
  where
    sumMap : StrMap Nat -> Nat
    sumMap SME = 0
    sumMap (SMT _ l _ _ v r) = v + sumMap l + sumMap r
