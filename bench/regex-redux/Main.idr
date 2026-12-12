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

parse : String -> Re
parse s = parseAlts (unpack s) [] []

data NState
  = NEps Int Int
  | NByte (Bits8 -> Bool) Int
  | NAccept

elemByte : Bits8 -> List Bits8 -> Bool
elemByte _ [] = False
elemByte b (x :: xs) = if b == x then True else elemByte b xs

compileRe : Re -> Int -> Int -> List (Int, NState) -> (Int, Int, List (Int, NState))
compileRe (Lit c) cont nxt st =
  (nxt, nxt + 1, (nxt, NByte (\b => b == c) cont) :: st)
compileRe AnyC cont nxt st =
  (nxt, nxt + 1, (nxt, NByte (\b => b /= 10) cont) :: st)
compileRe (Cls neg set) cont nxt st =
  (nxt, nxt + 1, (nxt, NByte (\b => elemByte b set /= neg) cont) :: st)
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
             m2 = if b >= 0 then m1 .|. bitOf b else m1
         in epsStep rest m2
    else epsStep rest mask
epsStep (_ :: rest) mask = epsStep rest mask

epsClose : List (Int, NState) -> Bits64 -> Bits64
epsClose st mask =
  let mask' = epsStep st mask
  in if mask' == mask then mask else epsClose st mask'

stepByte : List (Int, NState) -> Bits64 -> Bits8 -> Bits64 -> Bits64
stepByte [] _ _ acc = acc
stepByte ((sid, NByte pred dst) :: rest) mask b acc =
  if hasBit mask sid && pred b
    then stepByte rest mask b (acc .|. bitOf dst)
    else stepByte rest mask b acc
stepByte (_ :: rest) mask b acc = stepByte rest mask b acc

findState : List (Bits64, Int) -> Bits64 -> Int
findState [] _ = -1
findState ((m, idx) :: rest) target = if m == target then idx else findState rest target

alloc : Int -> IO Buffer
alloc n = do
  Just buf <- newBuffer n | Nothing => emptyBuffer
  pure buf

record DFA where
  constructor MkDFA
  trans : Buffer
  accept : Buffer

ensureStates : Buffer -> Buffer -> Int -> Int -> IO (Buffer, Buffer, Int)
ensureStates trans acc cap need =
  if need <= cap then pure (trans, acc, cap)
  else do
    let cap' = cap * 2
    t' <- alloc (cap' * 256 * 2)
    a' <- alloc cap'
    copyData trans 0 (cap * 256 * 2) t' 0
    copyData acc 0 cap a' 0
    pure (t', a', cap')

buildDFA : String -> IO DFA
buildDFA pat = do
  let re = parse pat
  let acceptId = 0
  let (startId, _, rawStates) = compileRe re acceptId 1 [(acceptId, NAccept)]
  let startMask = epsClose rawStates (bitOf startId)
  trans0 <- alloc (32 * 256 * 2)
  acc0 <- alloc 32
  setBits8 acc0 0 (if hasBit startMask acceptId then 1 else 0)
  (transF, accF) <- bfs rawStates acceptId trans0 acc0 32 [(startMask, 0)] [(startMask, 0)] 1
  pure (MkDFA transF accF)
  where
    fillRow : List (Int, NState) -> Int -> Buffer -> Buffer -> Int -> Int ->
              Bits64 -> Int -> List (Bits64, Int) -> List (Bits64, Int) -> Int ->
              IO (Buffer, Buffer, Int, List (Bits64, Int), List (Bits64, Int), Int)
    fillRow nfa accId trans acc cap stateId dMask b seen queue nextId =
      if b >= 256 then pure (trans, acc, cap, seen, queue, nextId)
      else do
        let rawNext = stepByte nfa dMask (cast b) 0
        if rawNext == 0
          then do
            setInt16 trans (((stateId `shiftL` 8) + b) `shiftL` 1) (-1)
            fillRow nfa accId trans acc cap stateId dMask (b + 1) seen queue nextId
          else do
            let closed = epsClose nfa rawNext
            let existing = findState seen closed
            if existing >= 0
              then do
                setInt16 trans (((stateId `shiftL` 8) + b) `shiftL` 1) (cast existing)
                fillRow nfa accId trans acc cap stateId dMask (b + 1) seen queue nextId
              else do
                (trans', acc', cap') <- ensureStates trans acc cap (nextId + 1)
                setBits8 acc' nextId (if hasBit closed accId then 1 else 0)
                setInt16 trans' (((stateId `shiftL` 8) + b) `shiftL` 1) (cast nextId)
                fillRow nfa accId trans' acc' cap' stateId dMask (b + 1)
                  ((closed, nextId) :: seen) (queue ++ [(closed, nextId)]) (nextId + 1)

    bfs : List (Int, NState) -> Int -> Buffer -> Buffer -> Int ->
          List (Bits64, Int) -> List (Bits64, Int) -> Int -> IO (Buffer, Buffer)
    bfs _ _ trans acc _ _ [] _ = pure (trans, acc)
    bfs nfa accId trans acc cap seen ((dMask, sid) :: qRest) nextId = do
      (trans', acc', cap', seen', q', nextId') <-
        fillRow nfa accId trans acc cap sid dMask 0 seen qRest nextId
      bfs nfa accId trans' acc' cap' seen' q' nextId'

runAnchored : Buffer -> Buffer -> Buffer -> Int -> Int -> Int -> Int -> IO Int
runAnchored trans acc buf len state pos best =
  if pos >= len then pure best
  else do
    b <- getBits8 buf pos
    let nxtOff = ((state `shiftL` 8) + cast b) `shiftL` 1
    nxt16 <- getInt16 trans nxtOff
    let nxt : Int = cast nxt16
    if nxt < 0
      then pure best
      else do
        isAcc <- getBits8 acc nxt
        let best' = if isAcc /= 0 then pos + 1 else best
        runAnchored trans acc buf len nxt (pos + 1) best'

countMatches : String -> Buffer -> Int -> IO Int
countMatches pat buf len = do
  dfa <- buildDFA pat
  go dfa.trans dfa.accept 0 0
  where
    go : Buffer -> Buffer -> Int -> Int -> IO Int
    go trans acc i cnt =
      if i >= len then pure cnt
      else do
        b <- getBits8 buf i
        s1_16 <- getInt16 trans ((cast b) `shiftL` 1)
        let s1 : Int = cast s1_16
        if s1 < 0
          then go trans acc (i + 1) cnt
          else do
            a1 <- getBits8 acc s1
            let best0 = if a1 /= 0 then i + 1 else -1
            endPos <- runAnchored trans acc buf len s1 (i + 1) best0
            if endPos >= 0
              then go trans acc (if endPos > i then endPos else i + 1) (cnt + 1)
              else go trans acc (i + 1) cnt

strToBuf : String -> IO (Buffer, Int)
strToBuf s = do
  let cs = unpack s
  let n : Int = cast (length cs)
  b <- alloc n
  fill b cs 0
  pure (b, n)
  where
    fill : Buffer -> List Char -> Int -> IO ()
    fill _ [] _ = pure ()
    fill b (c :: cs) i = do
      setBits8 b i (cast (ord c))
      fill b cs (i + 1)

ensureCap : Buffer -> Int -> Int -> Int -> IO (Buffer, Int)
ensureCap buf cap used need =
  if need <= cap then pure (buf, cap)
  else do
    let cap' = max (cap * 2) need
    buf' <- alloc cap'
    copyData buf 0 used buf' 0
    pure (buf', cap')

replaceAll : String -> String -> Buffer -> Int -> IO (Buffer, Int)
replaceAll pat repStr buf len = do
  dfa <- buildDFA pat
  (repBuf, repLen) <- strToBuf repStr
  let initCap = max 64 (len + (len `shiftR` 2))
  out0 <- alloc initCap
  go dfa.trans dfa.accept repBuf repLen out0 initCap 0 0 0
  where
    go : Buffer -> Buffer -> Buffer -> Int -> Buffer -> Int -> Int -> Int -> Int -> IO (Buffer, Int)
    go trans acc repBuf repLen out cap outPos copyFrom i =
      if i >= len
        then do
          let rem = len - copyFrom
          (out', _) <- ensureCap out cap outPos (outPos + rem)
          if rem > 0 then copyData buf copyFrom rem out' outPos else pure ()
          pure (out', outPos + rem)
        else do
          b <- getBits8 buf i
          s1_16 <- getInt16 trans ((cast b) `shiftL` 1)
          let s1 : Int = cast s1_16
          if s1 < 0
            then go trans acc repBuf repLen out cap outPos copyFrom (i + 1)
            else do
              a1 <- getBits8 acc s1
              let best0 = if a1 /= 0 then i + 1 else -1
              endPos <- runAnchored trans acc buf len s1 (i + 1) best0
              if endPos >= 0
                then do
                  let before = i - copyFrom
                  (out', cap') <- ensureCap out cap outPos (outPos + before + repLen)
                  if before > 0 then copyData buf copyFrom before out' outPos else pure ()
                  if repLen > 0 then copyData repBuf 0 repLen out' (outPos + before) else pure ()
                  let nextI = if endPos > i then endPos else i + 1
                  go trans acc repBuf repLen out' cap' (outPos + before + repLen) nextI nextI
                else go trans acc repBuf repLen out cap outPos copyFrom (i + 1)

readAll : IO (Buffer, Int)
readAll = do
  buf <- alloc 1048576
  go buf 1048576 0
  where
    go : Buffer -> Int -> Int -> IO (Buffer, Int)
    go buf cap len = do
      Right got <- readBufferData stdin buf len (cap - len)
        | Left _ => pure (buf, len)
      let len' = len + got
      if got == 0 || len' < cap
        then pure (buf, len')
        else do
          let cap' = cap * 2
          bigger <- alloc cap'
          copyData buf 0 len' bigger 0
          go bigger cap' len'

runVariants : Buffer -> Int -> List String -> IO ()
runVariants _ _ [] = pure ()
runVariants seq slen (v :: vs) = do
  c <- countMatches v seq slen
  putStrLn (v ++ " " ++ show c)
  runVariants seq slen vs

runReplacements : Buffer -> Int -> List (String, String) -> IO Int
runReplacements _ curLen [] = pure curLen
runReplacements cur curLen ((p, r) :: rest) = do
  (nxt, nxtLen) <- replaceAll p r cur curLen
  runReplacements nxt nxtLen rest

main : IO ()
main = do
  (input, ilen) <- readAll
  (seq, slen) <- replaceAll ">.*\n|\n" "" input ilen
  runVariants seq slen
    [ "agggtaaa|tttaccct"
    , "[cgt]gggtaaa|tttaccc[acg]"
    , "a[act]ggtaaa|tttacc[agt]t"
    , "ag[act]gtaaa|tttac[agt]ct"
    , "agg[act]taaa|ttta[agt]cct"
    , "aggg[acg]aaa|ttt[cgt]ccct"
    , "agggt[cgt]aa|tt[acg]accct"
    , "agggta[cgt]a|t[acg]taccct"
    , "agggtaa[cgt]|[acg]ttaccct" ]
  flen <- runReplacements seq slen
    [ ("tHa[Nt]", "<4>")
    , ("aND|caN|Ha[DS]|WaS", "<3>")
    , ("a[NSt]|BY", "<2>")
    , ("<[^>]*>", "|")
    , ("\\|[^|][^|]*\\|", "-") ]
  putStrLn ""
  printLn ilen
  printLn slen
  printLn flen
