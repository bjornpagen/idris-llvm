-- expect-stdout: rfc9861-kat: 15 vectors pass\nwire-fixtures: 9 raw+ttc pairs pass\nle-wire: pass\nranges-and-padding: pass\nchunking-search: pass\ninterleaved-and-dropped: pass\nsegmented-sourcebuf: pass\nALL KT128 CHECKS PASSED\n
-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Verification suite for native RFC 9861 KT128 (stage 1 Chez and native --checked).
module Main

import Control.Monad.Either
import Data.Bits
import Data.Buffer
import Data.List
import Data.Maybe
import Data.String
import Hash.KT128
import Hash.KT128.Raw
import System
import Typecomb.Core.Cursor

%default covering

maxI : Int
maxI = 9223372036854775807

minI : Int
minI = -9223372036854775807 - 1

must : String -> Bool -> IO ()
must _     True  = pure ()
must label False = die ("FAIL: " ++ label)

mustJust : String -> Maybe a -> IO a
mustJust _     (Just x) = pure x
mustJust label Nothing  = die ("FAIL (Nothing): " ++ label)

mustEq : (Eq a, Show a) => String -> a -> a -> IO ()
mustEq label expected actual =
  if expected == actual then pure ()
  else die ("FAIL: " ++ label ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

allocBuf : Int -> IO Buffer
allocBuf n = mustJust ("newBuffer " ++ show n) !(newBuffer n)

growCopy : Buffer -> Int -> Int -> Int -> IO ()
growCopy buf off n done =
  if done >= n then pure ()
  else do
    let step = min done (n - done)
    copyData buf off step buf (off + done)
    growCopy buf off n (done + step)

fillPtn : Buffer -> Int -> Int -> IO ()
fillPtn buf off n =
  when (n > 0) $ do
    let first = min n 251
    for_ [0 .. first - 1] $ \i => setBits8 buf (off + i) (cast i)
    growCopy buf off n first

fillConst : Buffer -> Int -> Int -> Bits8 -> IO ()
fillConst buf off n b =
  when (n > 0) $ do
    setBits8 buf off b
    growCopy buf off n 1

mkPtnBuf : Int -> IO Buffer
mkPtnBuf n = do b <- allocBuf n; fillPtn b 0 n; pure b

mkBytesBuf : List Bits8 -> IO Buffer
mkBytesBuf xs = do
  let n : Int = cast (length xs)
  b <- allocBuf n
  for_ (zip [0 .. n - 1] xs) $ \(i, v) => setBits8 b i v
  pure b

mkTtcCust : IO ByteSlice
mkTtcCust = wholeBuffer !(mkBytesBuf (map (cast . ord) (unpack ttcInputCustomization)))

-- 1. Official RFC 9861 Section 5 KT128 known-answer vectors
checkRfcVectors : IO ()
checkRfcVectors = do
  let rawCases : List (String, Int, String)
      rawCases =
        [ ("rfc-raw-0",     0,       "1ac2d450fc3b4205d19da7bfca1b37513c0803577ac7167f06fe2ce1f0ef39e5")
        , ("rfc-raw-1",     1,       "2bda92450e8b147f8a7cb629e784a058efca7cf7d8218e02d345dfaa65244a1f")
        , ("rfc-raw-17",    17,      "6bf75fa2239198db4772e36478f8e19b0f371205f6a9a93a273f51df37122888")
        , ("rfc-raw-17^2",  289,     "0c315ebcdedbf61426de7dcf8fb725d1e74675d7f5327a5067f367b108ecb67c")
        , ("rfc-raw-17^3",  4913,    "cb552e2ec77d9910701d578b457ddf772c12e322e4ee7fe417f92c758f0d59d0")
        , ("rfc-raw-17^4",  83521,   "8701045e22205345ff4dda05555cbb5c3af1a771c2b89baef37db43d9998b9fe")
        , ("rfc-raw-17^5",  1419857, "844d610933b1b9963cbdeb5ae3b6b05cc7cbd67ceedf883eb678a0a8e0371682")
        , ("rfc-raw-8191",  8191,    "1b577636f723643e990cc7d6a659837436fd6a103626600eb8301cd1dbe553d6")
        , ("rfc-raw-8192",  8192,    "48f256f6772f9edfb6a8b661ec92dc93b95ebd05a08a17b39ae3490870c926c3")
        ]
  emptySl <- wholeBuffer !(allocBuf 0)
  for_ rawCases $ \(label, n, expected) => do
    sl <- wholeBuffer !(mkPtnBuf n)
    mustEq (label ++ "/stream")  expected (toHex !(hashRawSlices [sl]))
    mustEq (label ++ "/oneshot") expected (toHex !(hashCustomSlice emptySl sl))

  let custCases : List (String, Bool, Int, Int, String)
      custCases =
        [ ("rfc-cust-0-1",       True,  0,    1,     "fab658db63e94a246188bf7af69a133045f46ee984c56e3c3328caaf1aa1a583")
        , ("rfc-cust-1-41",      True,  1,    41,    "d848c5068ced736f4462159b9867fd4c20b808acc3d5bc48e0b06ba0a3762ec4")
        , ("rfc-cust-3-41^2",    True,  3,    1681,  "c389e5009ae57120854c2e8c64670ac01358cf4c1baf89447a724234dc7ced74")
        , ("rfc-cust-7-41^3",    True,  7,    68921, "75d2f86a2e644566726b4fbcfc5657b9dbcf070c7b0dca06450ab291d7443bcf")
        , ("rfc-cust-8192-8189", False, 8192, 8189,  "3ed12f70fb05ddb58689510ab3e4d23c6c6033849aa01e1d8c220a297fedcd0b")
        , ("rfc-cust-8192-8190", False, 8192, 8190,  "6a7c1b6a5cd0d8c9ca943a4a216cc64604559a2ea45f78570a15253d67ba00ae")
        ]
  for_ custCases $ \(label, isFF, mLen, cLen, expected) => do
    mb <- if isFF then do b <- allocBuf mLen; fillConst b 0 mLen 0xFF; pure b else mkPtnBuf mLen
    cs <- wholeBuffer !(mkPtnBuf cLen)
    ms <- wholeBuffer mb
    mustEq label expected (toHex !(hashCustomSlice cs ms))
  putStrLn "rfc9861-kat: 15 vectors pass"

-- 2. Fixed wire fixtures (raw + idris-llvm/ttc-input/v1)
checkWireFixtures : ByteSlice -> IO ()
checkWireFixtures ttcCustSl = do
  mustEq "ttc-cust-len" 23 (sliceLength ttcCustSl)
  let checkOne : String -> Buffer -> String -> String -> IO ()
      checkOne label buf expRaw expTtc = do
        sl <- wholeBuffer buf
        dRaw <- hashRawSlices [sl]
        dTtc <- hashTtcSlices [sl]
        dTtcOne <- hashCustomSlice ttcCustSl sl
        mustEq (label ++ "/raw") expRaw (toHex dRaw)
        mustEq (label ++ "/ttc") expTtc (toHex dTtc)
        mustEq (label ++ "/ttc-vs-custom-oneshot") (toHex dTtc) (toHex dTtcOne)
        must (label ++ "/domain-separation") (dRaw /= dTtc)
      fixtures : List (String, IO Buffer, String, String)
      fixtures =
        [ ("empty",           allocBuf 0,                             "1ac2d450fc3b4205d19da7bfca1b37513c0803577ac7167f06fe2ce1f0ef39e5", "1a9432d1d48a559d36b138a3ea99365217335caa23ffd4071d1d1ae73f77fd22")
        , ("bin-00ff0080",    mkBytesBuf [0x00, 0xFF, 0x00, 0x80],    "78373c64a8125e71aed7f5e80cf7fa06788cce0023ab5a21849db633c20011d4", "db2572595925c44fd938c63785180da00c425e66a6e22c48456e5823f22b749e")
        , ("framed-ttc-8191", mkPtnBuf 8166,                          "99a759349cf4d77e4e47d5659166f3ebdaca21d5afe52735d10e735119788af9", "8cb37e2b1d93d15dc59fc45c198bf197f57d68867d53c8008de4d68330ce9f80")
        , ("framed-ttc-8192", mkPtnBuf 8167,                          "2164b390b558999898e77ef2c25bc0a03e52940a838b998d43c69d958644c8d8", "98b00034c512cea925e6bad0241b457397d3bc4fd5872f4a0dae78d541e17675")
        , ("framed-ttc-8193", mkPtnBuf 8168,                          "f7e6d1abb5c29c177dace1c5f3f28204dffebbd32751c26c13959f70b309644b", "382eaedbb84a295efe64ec8d1ec77d38d6d23af9fd73342ab3af52b88041fd4c")
        , ("framed-raw-8191", mkPtnBuf 8190,                          "7ac81b5496133d564d35c6b5e66e2f95ea2ae8d775f60420abb0a15024d3d4f8", "5c5fb193230e6ac1b02bee003820413b0613da3984c958a5037ac5daf8988fcf")
        , ("framed-raw-8192", mkPtnBuf 8191,                          "1b577636f723643e990cc7d6a659837436fd6a103626600eb8301cd1dbe553d6", "f21461260e9d0f96d562e1897a1aa5f9ff640932bb978f8d231bf088cbb42388")
        , ("framed-raw-8193", mkPtnBuf 8192,                          "48f256f6772f9edfb6a8b661ec92dc93b95ebd05a08a17b39ae3490870c926c3", "a50964cfabf5632f4677e318ec98f33acaefeb9da4170c6271be3a16e22f283e")
        , ("ptn-20000",       mkPtnBuf 20000,                         "aaceb6bef2500ce3e21cb7521a9d0fca8e315fc6490785cead7eefb99aefb912", "22323503cebde509795e0096c33472f73c13cbbaa4273fe00c8d358ae946da3f")
        ]
  for_ fixtures $ \(label, mk, er, et) => do b <- mk; checkOne label b er et
  putStrLn "wire-fixtures: 9 raw+ttc pairs pass"

-- 3. Little-endian word and byte serialization
checkWireSerialization : IO ()
checkWireSerialization = do
  d <- hashRawSlices []
  let (w0, w1, w2, w3) = toWordsLE d
  mustEq "le-word0" (the Bits64 0x05423bfc50d4c21a) w0
  mustEq "le-word3" (the Bits64 0xe539eff0e12cfe06) w3
  must "fromWordsLE-roundtrip" (fromWordsLE w0 w1 w2 w3 == d)

  wire <- allocBuf 64
  fillConst wire 0 64 0xEE
  must "writeDigest-unaligned" !(writeDigest wire 7 d)
  mustEq "wire-before" (the Bits8 0xEE) !(getBits8 wire 6)
  mustEq "wire-after"  (the Bits8 0xEE) !(getBits8 wire 39)
  mustEq "wire-b0"  (the Bits8 0x1A) !(getBits8 wire 7)
  mustEq "wire-b1"  (the Bits8 0xC2) !(getBits8 wire 8)
  mustEq "wire-b31" (the Bits8 0xE5) !(getBits8 wire 38)
  dBack <- mustJust "readDigest-unaligned" !(readDigest wire 7)
  must "readDigest-roundtrip" (dBack == d)

  for_ [-1, minI, 33, 64, 65, maxI] $ \badOff => do
    must ("writeDigest-reject-" ++ show badOff) (not !(writeDigest wire badOff d))
    must ("readDigest-reject-" ++ show badOff) (isNothing !(readDigest wire badOff))
  putStrLn "le-wire: pass"

-- 4. Range validation, poisoned padding, alignment, split search & lifecycle
checkRangesAndPadding : ByteSlice -> IO ()
checkRangesAndPadding ttcCust = do
  b16 <- allocBuf 16
  b0  <- allocBuf 0
  sEnd16 <- mustJust "end-of-buf-16" !(slice b16 16 0)
  sEnd0  <- mustJust "end-of-buf-0"  !(slice b0 0 0)
  mustEq "end-of-buf-16-len" 0 (sliceLength sEnd16)
  mustEq "end-of-buf-0-len"  0 (sliceLength sEnd0)
  must "empty-end-slice-hash" (!(hashTtcSlices [sEnd16, sEnd0]) == !(hashTtcSlices []))

  let badRanges : List (Int, Int)
      badRanges =
        [ (-1, 0), (0, -1), (-1, -1), (minI, 0), (0, minI), (minI, maxI)
        , (17, 0), (16, 1), (0, 17), (10, 7), (1, maxI), (maxI, 1), (maxI, maxI)
        ]
  for_ badRanges $ \(o, l) => must ("reject-16-" ++ show o ++ "-" ++ show l) (isNothing !(slice b16 o l))
  must "reject-0-0-1" (isNothing !(slice b0 0 1))
  must "reject-0-1-0" (isNothing !(slice b0 1 0))

  for_ [0, 1, 4, 167, 168, 169, 8166, 8167, 8168, 8190, 8191, 8192, 8193, 16385] $ \len => do
    clean <- mkPtnBuf len
    when (len >= 4) $ do
      setBits8 clean 0 0x00; setBits8 clean 1 0xFF
      setBits8 clean (len - 2) 0x00; setBits8 clean (len - 1) 0x80
    cleanSl <- wholeBuffer clean
    refTtc <- hashCustomSlice ttcCust cleanSl
    refRaw <- hashRawSlices [cleanSl]
    for_ [0, 1, 2, 3, 5, 7, 8, 13, 15, 16, 17] $ \off => do
      padded <- allocBuf (off + len + 23)
      fillConst padded 0 off 0xA5
      when (len > 0) (copyData clean 0 len padded off)
      fillConst padded (off + len) 23 0x5A
      sl <- mustJust ("padded-" ++ show off ++ "-" ++ show len) !(slice padded off len)
      must ("padded-ttc-" ++ show off ++ "-" ++ show len) (!(hashTtcSlices [sl]) == refTtc)
      must ("padded-raw-" ++ show off ++ "-" ++ show len) (!(hashRawSlices [sl]) == refRaw)
  putStrLn "ranges-and-padding: pass"

splitBy : Buffer -> Int -> Int -> List Int -> IO (List ByteSlice)
splitBy buf base totalLen [] =
  if totalLen <= 0 then pure []
  else do
    sl <- mustJust "tail-slice" !(slice buf base totalLen)
    pure [sl]
splitBy buf base totalLen strides@(_ :: _) = next 0 strides []
  where
    next : Int -> List Int -> List ByteSlice -> IO (List ByteSlice)
    next pos [] acc = next pos strides acc
    next pos (k :: ks) acc =
      if pos >= totalLen then pure (reverse acc)
      else do
        let takeLen = min k (totalLen - pos)
        sl <- mustJust "chunk-slice" !(slice buf (base + pos) takeLen)
        next (pos + takeLen) ks (sl :: acc)

checkChunkingSearch : ByteSlice -> IO ()
checkChunkingSearch ttcCust = do
  emptySl <- wholeBuffer !(allocBuf 0)
  let patterns : List (List Int)
      patterns =
        [ [1, 0, 2, 0, 3, 7, 13, 168, 169, 4095, 4097]
        , [8166, 1, 1, 8191, 1, 1]
        , [8191, 1, 1, 8191, 1, 1]
        , [0, 0, 4096, 0, 4096, 0, 8192, 0]
        , [167, 1, 1, 167, 1, 1, 8000]
        ]
  for_ [0, 1, 4, 167, 168, 169, 8166, 8167, 8168, 8190, 8191, 8192, 8193, 16383, 16384, 16385, 24577] $ \len => do
    let base : Int = 7
    buf <- allocBuf (base + len + 19)
    fillConst buf 0 base 0xCC
    fillPtn buf base len
    fillConst buf (base + len) 19 0x33
    wholeSl <- mustJust "whole-crit" !(slice buf base len)
    refTtc <- hashCustomSlice ttcCust wholeSl
    refRaw <- hashCustomSlice emptySl wholeSl

    for_ (filter (\c => c >= 0 && c <= len)
            [0, 1, 7, 167, 168, 169, 8166, 8167, 8168, 8190, 8191, 8192, 8193, 16384, len - 1, len]) $ \cut => do
      s1 <- mustJust "cut-1" !(slice buf base cut)
      s2 <- mustJust "cut-2" !(slice buf (base + cut) (len - cut))
      must ("split-ttc-" ++ show len ++ "@" ++ show cut) (!(hashTtcSlices [emptySl, s1, emptySl, s2, emptySl]) == refTtc)
      must ("split-raw-" ++ show len ++ "@" ++ show cut) (!(hashRawSlices [emptySl, s1, emptySl, s2, emptySl]) == refRaw)

    for_ patterns $ \pat => do
      chunks <- splitBy buf base len pat
      must ("pat-ttc-" ++ show len) (!(hashTtcSlices chunks) == refTtc)
      must ("pat-raw-" ++ show len) (!(hashRawSlices chunks) == refRaw)

  expectedScalar <- mkBytesBuf [0x42, 0x78, 0x56, 0x34, 0x12, 0xEF, 0xCD, 0xAB, 0x89, 0x67, 0x45, 0x23, 0x01]
  scalarRef <- hashTtcSlices [!(wholeBuffer expectedScalar)]
  (_, scalarGot) <- withTtcInput $ \_, h => do
    updateU8 h 0x42; updateU32LE h 0x12345678; updateU64LE h 0x0123456789ABCDEF
  must "scalar-le-helpers" (scalarGot == scalarRef)
  putStrLn "chunking-search: pass"

checkInterleavedAndDropped : IO ()
checkInterleavedAndDropped = do
  bA <- mkPtnBuf 17000
  bB <- mkBytesBuf [0x00, 0xFF, 0x00, 0x80, 0x7F, 0x01]
  bC <- mkPtnBuf 8168
  sA1 <- mustJust "A1" !(slice bA 0 5000)
  sA2 <- mustJust "A2" !(slice bA 5000 12000)
  sB1 <- mustJust "B1" !(slice bB 0 2)
  sB2 <- mustJust "B2" !(slice bB 2 4)
  sC1 <- mustJust "C1" !(slice bC 0 8167)
  sC2 <- mustJust "C2" !(slice bC 8167 1)
  refA <- hashTtcSlices [!(wholeBuffer bA)]
  refB <- hashRawSlices [!(wholeBuffer bB)]
  refC <- hashTtcSlices [!(wholeBuffer bC)]

  ((((), dC), dB), dA) <- withTtcInput $ \_, hA => do
    update hA sA1
    withRaw $ \_, hB => do
      updateRaw hB sB1
      withTtcInput $ \_, hC => do
        update hC sC1; update hA sA2; updateRaw hB sB2; update hC sC2
  must "interleaved-A" (dA == refA)
  must "interleaved-B" (dB == refB)
  must "interleaved-C" (dC == refC)

  for_ (the (List Int) [1 .. 50]) $ \_ => do
    res <- runEitherT {e = String} $ withTtcInput $ \_, h => do
      update h sA1; update h sC1; throwE {a = ()} "intentional-abort"
    case res of
      Left "intentional-abort" => pure ()
      _ => die "FAIL: expected aborted EitherT"
  for_ (the (List Int) [1 .. 100]) $ \_ => must "repeated-call" (!(hashTtcSlices [sC1, sC2]) == refC)
  putStrLn "interleaved-and-dropped: pass"

-- 5. Segmented compiler input (Typecomb SourceBuf + canonical header)
checkSegmentedSourceBuf : ByteSlice -> IO ()
checkSegmentedSourceBuf ttcCust = do
  let srcText = fastConcat (replicate 200 "module Demo.Input\n-- αβγδε\npublic export\nval : Int\nval = 42\n")
  src <- sourceFromString srcText
  let logicalLen = sourceLen src
      srcBuf = sourceBuffer src
  must "sourcebuf-has-sentinels" (!(rawSize srcBuf) >= logicalLen + 16)
  srcSl <- mustJust "sourcebuf-slice" !(slice srcBuf 0 logicalLen)

  hdrBuf <- allocBuf 24
  setBits8 hdrBuf 0 0x54; setBits8 hdrBuf 1 0x54; setBits8 hdrBuf 2 0x43; setBits8 hdrBuf 3 0x01
  fillPtn hdrBuf 4 20
  hdrSl <- mustJust "hdr-slice" !(slice hdrBuf 0 20)
  dSeg <- hashTtcSlices [hdrSl, srcSl]

  contig <- allocBuf (20 + logicalLen)
  copyData hdrBuf 0 20 contig 0
  copyData srcBuf 0 logicalLen contig 20
  must "sourcebuf-segmented-matches-contiguous" (dSeg == !(hashCustomSlice ttcCust !(wholeBuffer contig)))

  fillConst srcBuf logicalLen 16 0xFF
  fillConst hdrBuf 20 4 0xFF
  must "sourcebuf-ignores-sentinels" (!(hashTtcSlices [hdrSl, srcSl]) == dSeg)

  orig <- getBits8 srcBuf (logicalLen - 1)
  setBits8 srcBuf (logicalLen - 1) (orig `xor` 0x01)
  must "sourcebuf-detects-logical-change" (!(hashTtcSlices [hdrSl, srcSl]) /= dSeg)
  putStrLn "segmented-sourcebuf: pass"

main : IO ()
main = do
  ttcCust <- mkTtcCust
  checkRfcVectors
  checkWireFixtures ttcCust
  checkWireSerialization
  checkRangesAndPadding ttcCust
  checkChunkingSearch ttcCust
  checkInterleavedAndDropped
  checkSegmentedSourceBuf ttcCust
  putStrLn "ALL KT128 CHECKS PASSED"
