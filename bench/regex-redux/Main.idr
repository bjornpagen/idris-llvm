-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Main

-- regex-redux (the Benchmarks Game): strip FASTA headers and newlines,
-- count matches of nine patterns, and apply five sequential replacements.
-- Each regex string is parsed into an AST, compiled into a Thompson NFA
-- (represented as 64-bit state bitmasks), and determinized by subset
-- construction into a flat 256-column Buffer transition table so matching
-- runs in O(N) time with zero heap allocation per byte.

import Prelude
import Data.Bits
import Data.Buffer
import Data.List
import System.File

data Re = Lit Bits8 | AnyC | Cls Bool (List Bits8) | Star Re | Seq (List Re) | Alt (List Re)

mutual
  parseAlts : List Char -> List Re -> List (List Re) -> Re
  parseAlts [] cur alts = Alt (reverse (map (Seq . reverse) (cur :: alts)))
  parseAlts ('|' :: cs) cur alts = parseAlts cs [] (cur :: alts)
  parseAlts ('*' :: cs) (r :: cur) alts = parseAlts cs (Star r :: cur) alts
  parseAlts cs cur alts = let (atom, rest) = parseAtom cs in parseAlts rest (atom :: cur) alts

  parseAtom : List Char -> (Re, List Char)
  parseAtom ('\\' :: c :: cs) = (Lit (cast (ord c)), cs)
  parseAtom ('.' :: cs) = (AnyC, cs)
  parseAtom ('[' :: '^' :: cs) = let (set, rest) = parseSet cs [] in (Cls True set, rest)
  parseAtom ('[' :: cs) = let (set, rest) = parseSet cs [] in (Cls False set, rest)
  parseAtom (c :: cs) = (Lit (cast (ord c)), cs)
  parseAtom [] = (Seq [], [])

  parseSet : List Char -> List Bits8 -> (List Bits8, List Char)
  parseSet (']' :: cs) acc = (acc, cs)
  parseSet (c :: cs) acc = parseSet cs (cast (ord c) :: acc)
  parseSet [] acc = (acc, [])

data NState = NEps Int Int | NByte (Bits8 -> Bool) Int | NAccept

elemByte : Bits8 -> List Bits8 -> Bool
elemByte _ [] = False
elemByte b (x :: xs) = b == x || elemByte b xs

compileRe : Re -> Int -> Int -> List (Int, NState) -> (Int, Int, List (Int, NState))
compileRe (Lit c) cont nxt st = (nxt, nxt + 1, (nxt, NByte (== c) cont) :: st)
compileRe AnyC cont nxt st = (nxt, nxt + 1, (nxt, NByte (/= 10) cont) :: st)
compileRe (Cls neg set) cont nxt st = (nxt, nxt + 1, (nxt, NByte (\b => elemByte b set /= neg) cont) :: st)
compileRe (Seq []) cont nxt st = (cont, nxt, st)
compileRe (Seq (r :: rs)) cont nxt st =
  let (sRest, nxt1, st1) = compileRe (Seq rs) cont nxt st
  in compileRe r sRest nxt1 st1
compileRe (Alt []) _ nxt st = (nxt, nxt + 1, (nxt, NEps (-1) (-1)) :: st)
compileRe (Alt [r]) cont nxt st = compileRe r cont nxt st
compileRe (Alt (r :: rs)) cont nxt st =
  let (s1, nxt1, st1) = compileRe r cont nxt st
      (s2, nxt2, st2) = compileRe (Alt rs) cont nxt1 st1
  in (nxt2, nxt2 + 1, (nxt2, NEps s1 s2) :: st2)
compileRe (Star r) cont nxt st =
  let splitId = nxt
      (sBody, nxt1, st1) = compileRe r splitId (nxt + 1) st
  in (splitId, nxt1, (splitId, NEps sBody cont) :: st1)

bitOf : Int -> Bits64
bitOf s = prim__shl_Bits64 1 (cast s)

hasBit : Bits64 -> Int -> Bool
hasBit mask s = (mask .&. bitOf s) /= 0

epsStep : List (Int, NState) -> Bits64 -> Bits64
epsStep [] mask = mask
epsStep ((sid, NEps a b) :: rest) mask =
  if hasBit mask sid
    then let m1 = if a >= 0 then mask .|. bitOf a else mask
         in epsStep rest (if b >= 0 then m1 .|. bitOf b else m1)
    else epsStep rest mask
epsStep (_ :: rest) mask = epsStep rest mask

epsClose : List (Int, NState) -> Bits64 -> Bits64
epsClose st mask =
  let mask' = epsStep st mask in if mask' == mask then mask else epsClose st mask'

stepByte : List (Int, NState) -> Bits64 -> Bits8 -> Bits64 -> Bits64
stepByte [] _ _ acc = acc
stepByte ((sid, NByte pred dst) :: rest) mask b acc =
  stepByte rest mask b (if hasBit mask sid && pred b then acc .|. bitOf dst else acc)
stepByte (_ :: rest) mask b acc = stepByte rest mask b acc

findState : List (Bits64, Int) -> Bits64 -> Int
findState [] _ = -1
findState ((m, idx) :: rest) target = if m == target then idx else findState rest target

alloc : Int -> IO Buffer
alloc n = do
  Just buf <- newBuffer n | Nothing => emptyBuffer
  pure buf

growBuf : Buffer -> Int -> Int -> IO Buffer
growBuf buf used cap' = do
  buf' <- alloc cap'
  copyData buf 0 used buf' 0
  pure buf'

record DFA where
  constructor MkDFA
  trans : Buffer
  accept : Buffer

buildDFA : String -> IO DFA
buildDFA pat = do
  let re = parseAlts (unpack pat) [] []
      (startId, _, rawStates) = compileRe re 0 1 [(0, NAccept)]
      startMask = epsClose rawStates (bitOf startId)
  trans0 <- alloc (32 * 256 * 2)
  acc0 <- alloc 32
  setBits8 acc0 0 (if hasBit startMask 0 then 1 else 0)
  (transF, accF) <- bfs rawStates trans0 acc0 32 [(startMask, 0)] [(startMask, 0)] 1
  pure (MkDFA transF accF)
  where
    fillRow : List (Int, NState) -> Buffer -> Buffer -> Int -> Int ->
              Bits64 -> Int -> List (Bits64, Int) -> List (Bits64, Int) -> Int ->
              IO (Buffer, Buffer, Int, List (Bits64, Int), List (Bits64, Int), Int)
    fillRow nfa trans acc cap stateId dMask b seen queue nextId =
      if b >= 256 then pure (trans, acc, cap, seen, queue, nextId)
      else do
        let rawNext = stepByte nfa dMask (cast b) 0
            off = ((stateId `shiftL` 8) + b) `shiftL` 1
        if rawNext == 0
          then do
            setInt16 trans off (-1)
            fillRow nfa trans acc cap stateId dMask (b + 1) seen queue nextId
          else do
            let closed = epsClose nfa rawNext
                existing = findState seen closed
            if existing >= 0
              then do
                setInt16 trans off (cast existing)
                fillRow nfa trans acc cap stateId dMask (b + 1) seen queue nextId
              else do
                (trans', acc', cap') <- if nextId < cap then pure (trans, acc, cap) else do
                  let c' = cap * 2
                  t' <- growBuf trans (cap * 256 * 2) (c' * 256 * 2)
                  a' <- growBuf acc cap c'
                  pure (t', a', c')
                setBits8 acc' nextId (if hasBit closed 0 then 1 else 0)
                setInt16 trans' off (cast nextId)
                fillRow nfa trans' acc' cap' stateId dMask (b + 1)
                  ((closed, nextId) :: seen) (queue ++ [(closed, nextId)]) (nextId + 1)

    bfs : List (Int, NState) -> Buffer -> Buffer -> Int ->
          List (Bits64, Int) -> List (Bits64, Int) -> Int -> IO (Buffer, Buffer)
    bfs _ trans acc _ _ [] _ = pure (trans, acc)
    bfs nfa trans acc cap seen ((dMask, sid) :: qRest) nextId = do
      (trans', acc', cap', seen', q', nextId') <-
        fillRow nfa trans acc cap sid dMask 0 seen qRest nextId
      bfs nfa trans' acc' cap' seen' q' nextId'

runAnchored : Buffer -> Buffer -> Buffer -> Int -> Int -> Int -> Int -> IO Int
runAnchored trans acc buf len state pos best =
  if pos >= len then pure best
  else do
    b <- getBits8 buf pos
    nxt16 <- getInt16 trans (((state `shiftL` 8) + cast b) `shiftL` 1)
    let nxt : Int = cast nxt16
    if nxt < 0 then pure best
    else do
      isAcc <- getBits8 acc nxt
      runAnchored trans acc buf len nxt (pos + 1) (if isAcc /= 0 then pos + 1 else best)

matchAt : DFA -> Buffer -> Int -> Int -> IO Int
matchAt d buf len i = do
  b <- getBits8 buf i
  s1_16 <- getInt16 d.trans (cast b `shiftL` 1)
  let s1 : Int = cast s1_16
  if s1 < 0 then pure (-1)
  else do
    a1 <- getBits8 d.accept s1
    runAnchored d.trans d.accept buf len s1 (i + 1) (if a1 /= 0 then i + 1 else -1)

countMatches : String -> Buffer -> Int -> IO Int
countMatches pat buf len = go !(buildDFA pat) 0 0
  where
    go : DFA -> Int -> Int -> IO Int
    go d i cnt =
      if i >= len then pure cnt
      else do
        endPos <- matchAt d buf len i
        if endPos >= 0
          then go d (if endPos > i then endPos else i + 1) (cnt + 1)
          else go d (i + 1) cnt

strToBuf : String -> IO (Buffer, Int)
strToBuf s = do
  let cs = unpack s
      n : Int = cast (length cs)
  b <- alloc n
  fill b cs 0
  pure (b, n)
  where
    fill : Buffer -> List Char -> Int -> IO ()
    fill _ [] _ = pure ()
    fill b (c :: cs) i = setBits8 b i (cast (ord c)) *> fill b cs (i + 1)

ensureCap : Buffer -> Int -> Int -> Int -> IO (Buffer, Int)
ensureCap buf cap used need =
  if need <= cap then pure (buf, cap)
  else do
    let cap' = max (cap * 2) need
    buf' <- growBuf buf used cap'
    pure (buf', cap')

replaceAll : String -> String -> Buffer -> Int -> IO (Buffer, Int)
replaceAll pat repStr buf len = do
  dfa <- buildDFA pat
  (repBuf, repLen) <- strToBuf repStr
  let initCap = max 64 (len + (len `shiftR` 2))
  out0 <- alloc initCap
  go dfa repBuf repLen out0 initCap 0 0 0
  where
    go : DFA -> Buffer -> Int -> Buffer -> Int -> Int -> Int -> Int -> IO (Buffer, Int)
    go d repBuf repLen out cap outPos copyFrom i =
      if i >= len then do
        let rem = len - copyFrom
        (out', _) <- ensureCap out cap outPos (outPos + rem)
        when (rem > 0) (copyData buf copyFrom rem out' outPos)
        pure (out', outPos + rem)
      else do
        endPos <- matchAt d buf len i
        if endPos >= 0 then do
          let before = i - copyFrom
          (out', cap') <- ensureCap out cap outPos (outPos + before + repLen)
          when (before > 0) (copyData buf copyFrom before out' outPos)
          when (repLen > 0) (copyData repBuf 0 repLen out' (outPos + before))
          let nextI = if endPos > i then endPos else i + 1
          go d repBuf repLen out' cap' (outPos + before + repLen) nextI nextI
        else go d repBuf repLen out cap outPos copyFrom (i + 1)

readAll : IO (Buffer, Int)
readAll = go !(alloc 1048576) 1048576 0
  where
    go : Buffer -> Int -> Int -> IO (Buffer, Int)
    go buf cap len = do
      Right got <- readBufferData stdin buf len (cap - len)
        | Left _ => pure (buf, len)
      let len' = len + got
      if got == 0 || len' < cap then pure (buf, len')
      else do
        let cap' = cap * 2
        bigger <- growBuf buf len' cap'
        go bigger cap' len'

runReplacements : Buffer -> Int -> List (String, String) -> IO Int
runReplacements _ curLen [] = pure curLen
runReplacements cur curLen ((p, r) :: rest) = do
  (nxt, nxtLen) <- replaceAll p r cur curLen
  runReplacements nxt nxtLen rest

main : IO ()
main = do
  (input, ilen) <- readAll
  (seq, slen) <- replaceAll ">.*\n|\n" "" input ilen
  for_ [ "agggtaaa|tttaccct", "[cgt]gggtaaa|tttaccc[acg]", "a[act]ggtaaa|tttacc[agt]t"
       , "ag[act]gtaaa|tttac[agt]ct", "agg[act]taaa|ttta[agt]cct", "aggg[acg]aaa|ttt[cgt]ccct"
       , "agggt[cgt]aa|tt[acg]accct", "agggta[cgt]a|t[acg]taccct", "agggtaa[cgt]|[acg]ttaccct" ] $ \v =>
    putStrLn (v ++ " " ++ show !(countMatches v seq slen))
  flen <- runReplacements seq slen
    [ ("tHa[Nt]", "<4>"), ("aND|caN|Ha[DS]|WaS", "<3>"), ("a[NSt]|BY", "<2>")
    , ("<[^>]*>", "|"), ("\\|[^|][^|]*\\|", "-") ]
  putStrLn ("\n" ++ show ilen ++ "\n" ++ show slen ++ "\n" ++ show flen)
