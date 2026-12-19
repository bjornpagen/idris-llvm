-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Contract and search-based verification suite for native RFC 9861 KT128.
|||
||| Runs identically under stock Chez (stage 1) and self-hosted native
||| idris-llvm (--checked), checking official RFC 9861 KATs, independently
||| fixed wire fixtures, exact little-endian word/byte serialization, range
||| validation and overflow rejection, poisoned padding, framed 8191/8192/8193
||| boundaries, arbitrary chunking invariance, interleaved owners, aborted
||| states (leak-free), and zero-copy segmented SourceBuf hashing.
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

must : String -> Bool -> IO ()
must label True  = pure ()
must label False = die ("FAIL: " ++ label)

mustJust : String -> Maybe a -> IO a
mustJust _     (Just x) = pure x
mustJust label Nothing  = die ("FAIL (Nothing): " ++ label)

mustEq : (Eq a, Show a) => String -> a -> a -> IO ()
mustEq label expected actual =
  if expected == actual
    then pure ()
    else die ("FAIL: " ++ label ++ "\n  expected: " ++ show expected ++ "\n  actual:   " ++ show actual)

allocBuf : Int -> IO Buffer
allocBuf n = mustJust ("newBuffer " ++ show n) !(newBuffer n)

||| Fill `[off, off + n)` with the RFC 9861 pattern `ptn(n)` (`i mod 251`)
||| in O(log n) buffer copies so multi-megabyte inputs stay fast on both hosts.
fillPtn : Buffer -> Int -> Int -> IO ()
fillPtn buf off n =
  if n <= 0 then pure ()
  else do
    let first = min n 251
    fillSeed 0 first
    grow first
  where
    fillSeed : Int -> Int -> IO ()
    fillSeed i limit =
      if i >= limit then pure ()
      else do
        setBits8 buf (off + i) (cast i)
        fillSeed (i + 1) limit

    grow : Int -> IO ()
    grow done =
      if done >= n then pure ()
      else do
        let step = min done (n - done)
        copyData buf off step buf (off + done)
        grow (done + step)

fillConst : Buffer -> Int -> Int -> Bits8 -> IO ()
fillConst buf off n b =
  if n <= 0 then pure ()
  else do
    setBits8 buf off b
    grow 1
  where
    grow : Int -> IO ()
    grow done =
      if done >= n then pure ()
      else do
        let step = min done (n - done)
        copyData buf off step buf (off + done)
        grow (done + step)

mkPtnBuf : Int -> IO Buffer
mkPtnBuf n = do
  b <- allocBuf n
  fillPtn b 0 n
  pure b

mkBytesBuf : List Bits8 -> IO Buffer
mkBytesBuf xs = do
  let n : Int = cast (length xs)
  b <- allocBuf n
  writeAll b 0 xs
  pure b
  where
    writeAll : Buffer -> Int -> List Bits8 -> IO ()
    writeAll _ _ [] = pure ()
    writeAll b i (v :: vs) = do setBits8 b i v; writeAll b (i + 1) vs

mkAsciiBuf : String -> IO Buffer
mkAsciiBuf s = mkBytesBuf (map (cast . ord) (unpack s))

------------------------------------------------------------------------------
-- 1. Official RFC 9861 Section 5 KT128 Known-Answer Vectors
------------------------------------------------------------------------------

checkRfcVectors : IO ()
checkRfcVectors = do
  -- Raw (C = "") vectors: empty, 1, 17, 17^2, 17^3, 17^4, 17^5, 8191, 8192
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
  emptyBuf <- allocBuf 0
  emptySl <- wholeBuffer emptyBuf
  for_ rawCases $ \(label, n, expected) => do
    b <- mkPtnBuf n
    sl <- wholeBuffer b
    dStream <- hashRawSlices [sl]
    dOne <- hashCustomSlice emptySl sl
    mustEq (label ++ "/stream") expected (toHex dStream)
    mustEq (label ++ "/oneshot") expected (toHex dOne)

  -- Customized vectors from RFC 9861 Section 5
  let custFFCases : List (String, Int, Int, String)
      custFFCases =
        [ ("rfc-cust-0-1",     0, 1,     "fab658db63e94a246188bf7af69a133045f46ee984c56e3c3328caaf1aa1a583")
        , ("rfc-cust-1-41",    1, 41,    "d848c5068ced736f4462159b9867fd4c20b808acc3d5bc48e0b06ba0a3762ec4")
        , ("rfc-cust-3-41^2",  3, 1681,  "c389e5009ae57120854c2e8c64670ac01358cf4c1baf89447a724234dc7ced74")
        , ("rfc-cust-7-41^3",  7, 68921, "75d2f86a2e644566726b4fbcfc5657b9dbcf070c7b0dca06450ab291d7443bcf")
        ]
  for_ custFFCases $ \(label, mLen, cLen, expected) => do
    mb <- allocBuf mLen
    fillConst mb 0 mLen 0xFF
    cb <- mkPtnBuf cLen
    ms <- wholeBuffer mb
    cs <- wholeBuffer cb
    d <- hashCustomSlice cs ms
    mustEq label expected (toHex d)

  -- Exact 8192 + customization chunk boundary vectors from RFC 9861 Section 5
  m8192 <- mkPtnBuf 8192
  ms8192 <- wholeBuffer m8192
  c8189 <- mkPtnBuf 8189
  cs8189 <- wholeBuffer c8189
  mustEq "rfc-cust-8192-8189"
    "3ed12f70fb05ddb58689510ab3e4d23c6c6033849aa01e1d8c220a297fedcd0b"
    (toHex !(hashCustomSlice cs8189 ms8192))
  c8190 <- mkPtnBuf 8190
  cs8190 <- wholeBuffer c8190
  mustEq "rfc-cust-8192-8190"
    "6a7c1b6a5cd0d8c9ca943a4a216cc64604559a2ea45f78570a15253d67ba00ae"
    (toHex !(hashCustomSlice cs8190 ms8192))

  putStrLn "rfc9861-kat: 15 vectors pass"

------------------------------------------------------------------------------
-- 2. Fixed Wire Fixtures (Raw + idris-llvm/ttc-input/v1)
------------------------------------------------------------------------------

checkWireFixtures : IO ()
checkWireFixtures = do
  ttcCustBuf <- mkAsciiBuf ttcInputCustomization
  ttcCustSl <- wholeBuffer ttcCustBuf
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

  checkOne "empty" !(allocBuf 0)
    "1ac2d450fc3b4205d19da7bfca1b37513c0803577ac7167f06fe2ce1f0ef39e5"
    "1a9432d1d48a559d36b138a3ea99365217335caa23ffd4071d1d1ae73f77fd22"

  checkOne "bin-00ff0080" !(mkBytesBuf [0x00, 0xFF, 0x00, 0x80])
    "78373c64a8125e71aed7f5e80cf7fa06788cce0023ab5a21849db633c20011d4"
    "db2572595925c44fd938c63785180da00c425e66a6e22c48456e5823f22b749e"

  -- 8191, 8192, 8193 FRAMED bytes for idris-llvm/ttc-input/v1 (23 + 2 = 25 framing bytes)
  checkOne "framed-ttc-8191" !(mkPtnBuf 8166)
    "99a759349cf4d77e4e47d5659166f3ebdaca21d5afe52735d10e735119788af9"
    "8cb37e2b1d93d15dc59fc45c198bf197f57d68867d53c8008de4d68330ce9f80"

  checkOne "framed-ttc-8192" !(mkPtnBuf 8167)
    "2164b390b558999898e77ef2c25bc0a03e52940a838b998d43c69d958644c8d8"
    "98b00034c512cea925e6bad0241b457397d3bc4fd5872f4a0dae78d541e17675"

  checkOne "framed-ttc-8193" !(mkPtnBuf 8168)
    "f7e6d1abb5c29c177dace1c5f3f28204dffebbd32751c26c13959f70b309644b"
    "382eaedbb84a295efe64ec8d1ec77d38d6d23af9fd73342ab3af52b88041fd4c"

  -- 8191, 8192, 8193 FRAMED bytes for raw (0 + 1 = 1 framing byte)
  checkOne "framed-raw-8191" !(mkPtnBuf 8190)
    "7ac81b5496133d564d35c6b5e66e2f95ea2ae8d775f60420abb0a15024d3d4f8"
    "5c5fb193230e6ac1b02bee003820413b0613da3984c958a5037ac5daf8988fcf"

  checkOne "framed-raw-8192" !(mkPtnBuf 8191)
    "1b577636f723643e990cc7d6a659837436fd6a103626600eb8301cd1dbe553d6"
    "f21461260e9d0f96d562e1897a1aa5f9ff640932bb978f8d231bf088cbb42388"

  checkOne "framed-raw-8193" !(mkPtnBuf 8192)
    "48f256f6772f9edfb6a8b661ec92dc93b95ebd05a08a17b39ae3490870c926c3"
    "a50964cfabf5632f4677e318ec98f33acaefeb9da4170c6271be3a16e22f283e"

  -- Deterministic multi-chunk fixture (20000 bytes: crosses 8192 and 16384)
  checkOne "ptn-20000" !(mkPtnBuf 20000)
    "aaceb6bef2500ce3e21cb7521a9d0fca8e315fc6490785cead7eefb99aefb912"
    "22323503cebde509795e0096c33472f73c13cbbaa4273fe00c8d358ae946da3f"

  putStrLn "wire-fixtures: 9 raw+ttc pairs pass"

------------------------------------------------------------------------------
-- 3. Exact Little-Endian Word & Byte Serialization
------------------------------------------------------------------------------

checkWireSerialization : IO ()
checkWireSerialization = do
  d <- hashRawSlices []
  let (w0, w1, w2, w3) = toWordsLE d
  -- First 8 octets of empty raw KT128: 1a c2 d4 50 fc 3b 42 05
  mustEq "le-word0" (the Bits64 0x05423bfc50d4c21a) w0
  -- Last 8 octets: 06 fe 2c e1 f0 ef 39 e5
  mustEq "le-word3" (the Bits64 0xe539eff0e12cfe06) w3
  must "fromWordsLE-roundtrip" (fromWordsLE w0 w1 w2 w3 == d)

  -- Unaligned writeDigest / readDigest inside poisoned buffer
  wire <- allocBuf 64
  fillConst wire 0 64 0xEE
  ok <- writeDigest wire 7 d
  must "writeDigest-unaligned" ok
  -- Verify sentinel bytes untouched
  mustEq "wire-before" (the Bits8 0xEE) !(getBits8 wire 6)
  mustEq "wire-after"  (the Bits8 0xEE) !(getBits8 wire 39)
  -- Verify exact first/last XOF octets on wire
  mustEq "wire-b0"  (the Bits8 0x1A) !(getBits8 wire 7)
  mustEq "wire-b1"  (the Bits8 0xC2) !(getBits8 wire 8)
  mustEq "wire-b31" (the Bits8 0xE5) !(getBits8 wire 38)
  dBack <- mustJust "readDigest-unaligned" !(readDigest wire 7)
  must "readDigest-roundtrip" (dBack == d)

  -- Out-of-bounds & overflow writeDigest / readDigest rejection
  let maxI : Int = 9223372036854775807
      minI : Int = -9223372036854775807 - 1
  for_ [-1, minI, 33, 64, 65, maxI] $ \badOff => do
    must ("writeDigest-reject-" ++ show badOff) (not !(writeDigest wire badOff d))
    must ("readDigest-reject-" ++ show badOff) (isNothing !(readDigest wire badOff))

  putStrLn "le-wire: pass"

------------------------------------------------------------------------------
-- 4. Range Validation, Poisoned Padding, Alignment, Split Search & Lifecycle
------------------------------------------------------------------------------

checkRangesAndPadding : IO ()
checkRangesAndPadding = do
  let maxI : Int = 9223372036854775807
      minI : Int = -9223372036854775807 - 1
  b16 <- allocBuf 16
  b0  <- allocBuf 0

  -- Exact end-of-buffer empty range MUST be accepted
  sEnd16 <- mustJust "end-of-buf-16" !(slice b16 16 0)
  mustEq "end-of-buf-16-len" 0 (sliceLength sEnd16)
  sEnd0 <- mustJust "end-of-buf-0" !(slice b0 0 0)
  mustEq "end-of-buf-0-len" 0 (sliceLength sEnd0)
  dEmpty <- hashTtcSlices []
  must "empty-end-slice-hash" (!(hashTtcSlices [sEnd16, sEnd0]) == dEmpty)

  -- Invalid ranges and signed 64-bit overflows MUST be rejected
  let badRanges : List (Int, Int)
      badRanges =
        [ (-1, 0), (0, -1), (-1, -1), (minI, 0), (0, minI), (minI, maxI)
        , (17, 0), (16, 1), (0, 17), (10, 7), (1, maxI), (maxI, 1), (maxI, maxI)
        ]
  for_ badRanges $ \(o, l) =>
    must ("reject-16-" ++ show o ++ "-" ++ show l) (isNothing !(slice b16 o l))
  must "reject-0-0-1" (isNothing !(slice b0 0 1))
  must "reject-0-1-0" (isNothing !(slice b0 1 0))

  -- Unaligned offsets + poisoned leading/trailing padding (with NUL & high bytes)
  ttcCust <- wholeBuffer !(mkAsciiBuf ttcInputCustomization)
  let offsets : List Int = [0, 1, 2, 3, 5, 7, 8, 13, 15, 16, 17]
      lengths : List Int = [0, 1, 4, 167, 168, 169, 8166, 8167, 8168, 8190, 8191, 8192, 8193, 16385]
  for_ lengths $ \len => do
    clean <- mkPtnBuf len
    -- Inject NUL and high bytes when len >= 4
    when (len >= 4) $ do
      setBits8 clean 0 0x00
      setBits8 clean 1 0xFF
      setBits8 clean (len - 2) 0x00
      setBits8 clean (len - 1) 0x80
    cleanSl <- wholeBuffer clean
    refTtc <- hashCustomSlice ttcCust cleanSl
    refRaw <- hashRawSlices [cleanSl]
    for_ offsets $ \off => do
      let padAfter : Int = 23
      padded <- allocBuf (off + len + padAfter)
      fillConst padded 0 off 0xA5
      when (len > 0) (copyData clean 0 len padded off)
      fillConst padded (off + len) padAfter 0x5A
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

checkChunkingSearch : IO ()
checkChunkingSearch = do
  ttcCust <- wholeBuffer !(mkAsciiBuf ttcInputCustomization)
  emptyBuf <- allocBuf 0
  emptySl <- wholeBuffer emptyBuf
  let criticalLens : List Int
      criticalLens = [0, 1, 4, 167, 168, 169, 8166, 8167, 8168, 8190, 8191, 8192, 8193, 16383, 16384, 16385, 24577]
      patterns : List (List Int)
      patterns =
        [ [1, 0, 2, 0, 3, 7, 13, 168, 169, 4095, 4097]
        , [8166, 1, 1, 8191, 1, 1]
        , [8191, 1, 1, 8191, 1, 1]
        , [0, 0, 4096, 0, 4096, 0, 8192, 0]
        , [167, 1, 1, 167, 1, 1, 8000]
        ]
  for_ criticalLens $ \len => do
    -- Embed at unaligned offset 7 with poisoned prefix/suffix
    let base : Int = 7
    buf <- allocBuf (base + len + 19)
    fillConst buf 0 base 0xCC
    fillPtn buf base len
    fillConst buf (base + len) 19 0x33
    wholeSl <- mustJust "whole-crit" !(slice buf base len)
    refTtc <- hashCustomSlice ttcCust wholeSl
    refRaw <- hashCustomSlice emptySl wholeSl

    -- Single split points around start, rate=168, 8166..8168, 8190..8193, end
    let cuts = filter (\c => c >= 0 && c <= len)
                 [0, 1, 7, 167, 168, 169, 8166, 8167, 8168, 8190, 8191, 8192, 8193, 16384, len - 1, len]
    for_ cuts $ \cut => do
      s1 <- mustJust "cut-1" !(slice buf base cut)
      s2 <- mustJust "cut-2" !(slice buf (base + cut) (len - cut))
      must ("split-ttc-" ++ show len ++ "@" ++ show cut)
        (!(hashTtcSlices [emptySl, s1, emptySl, s2, emptySl]) == refTtc)
      must ("split-raw-" ++ show len ++ "@" ++ show cut)
        (!(hashRawSlices [emptySl, s1, emptySl, s2, emptySl]) == refRaw)

    -- Multi-chunk irregular stride partitions
    for_ patterns $ \pat => do
      chunks <- splitBy buf base len pat
      must ("pat-ttc-" ++ show len) (!(hashTtcSlices chunks) == refTtc)
      must ("pat-raw-" ++ show len) (!(hashRawSlices chunks) == refRaw)

  -- Incremental scalar helpers (updateU8 / updateU32LE / updateU64LE) vs raw wire bytes
  expectedScalar <- mkBytesBuf
    [ 0x42
    , 0x78, 0x56, 0x34, 0x12
    , 0xEF, 0xCD, 0xAB, 0x89, 0x67, 0x45, 0x23, 0x01
    ]
  scalarRef <- hashTtcSlices [!(wholeBuffer expectedScalar)]
  (_, scalarGot) <- withTtcInput $ \_, h => do
    updateU8 h 0x42
    updateU32LE h 0x12345678
    updateU64LE h 0x0123456789ABCDEF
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

  -- Interleave 3 independent owners simultaneously
  ((((), dC), dB), dA) <- withTtcInput $ \_, hA => do
    update hA sA1
    withRaw $ \_, hB => do
      updateRaw hB sB1
      withTtcInput $ \_, hC => do
        update hC sC1
        update hA sA2
        updateRaw hB sB2
        update hC sC2
  must "interleaved-A" (dA == refA)
  must "interleaved-B" (dB == refB)
  must "interleaved-C" (dC == refC)

  -- Exercise 50 aborted (dropped unfinalized) states via EitherT; checked runtime
  -- asserts zero leaked cells at process exit.
  let runAbort : Nat -> IO ()
      runAbort Z = pure ()
      runAbort (S k) = do
        res <- runEitherT {e = String} $ withTtcInput $ \_, h => do
          update h sA1
          update h sC1
          throwE {a = ()} "intentional-abort"
        case res of
          Left "intentional-abort" => runAbort k
          _ => die "FAIL: expected aborted EitherT"
  runAbort 50

  -- Repeated consecutive calls
  let repeatCheck : Nat -> IO ()
      repeatCheck Z = pure ()
      repeatCheck (S k) = do
        d <- hashTtcSlices [sC1, sC2]
        must "repeated-call" (d == refC)
        repeatCheck k
  repeatCheck 100

  putStrLn "interleaved-and-dropped: pass"

------------------------------------------------------------------------------
-- 5. Segmented Compiler Input (Typecomb SourceBuf + Canonical Header)
------------------------------------------------------------------------------

checkSegmentedSourceBuf : IO ()
checkSegmentedSourceBuf = do
  -- Build a >10 KiB synthetic Idris source with UTF-8 scalars, NUL-free text,
  -- wrapped in a real Typecomb SourceBuf (which allocates 16 trailing sentinels).
  let unit = "module Demo.Input\n-- αβγδε\npublic export\nval : Int\nval = 42\n"
      srcText = fastConcat (replicate 200 unit)
  src <- sourceFromString srcText
  let logicalLen = sourceLen src
      srcBuf = sourceBuffer src
  bufCap <- rawSize srcBuf
  must "sourcebuf-has-sentinels" (bufCap >= logicalLen + 16)
  srcSl <- mustJust "sourcebuf-slice" !(slice srcBuf 0 logicalLen)

  -- Canonical header buffer (simulating TTC header metadata)
  hdrBuf <- allocBuf 24
  setBits8 hdrBuf 0 0x54 -- 'T'
  setBits8 hdrBuf 1 0x54 -- 'T'
  setBits8 hdrBuf 2 0x43 -- 'C'
  setBits8 hdrBuf 3 0x01
  fillPtn hdrBuf 4 20
  hdrSl <- mustJust "hdr-slice" !(slice hdrBuf 0 20) -- exclude trailing 4 bytes of hdrBuf

  -- Segmented zero-copy hash
  dSeg <- hashTtcSlices [hdrSl, srcSl]

  -- Independent contiguous logical bytes (excluding all padding & SourceBuf sentinels)
  contig <- allocBuf (20 + logicalLen)
  copyData hdrBuf 0 20 contig 0
  copyData srcBuf 0 logicalLen contig 20
  ttcCust <- wholeBuffer !(mkAsciiBuf ttcInputCustomization)
  dContig <- hashCustomSlice ttcCust !(wholeBuffer contig)
  must "sourcebuf-segmented-matches-contiguous" (dSeg == dContig)

  -- Poison trailing SourceBuf sentinel bytes + trailing header bytes; digest MUST NOT change
  fillConst srcBuf logicalLen 16 0xFF
  fillConst hdrBuf 20 4 0xFF
  dPoisoned <- hashTtcSlices [hdrSl, srcSl]
  must "sourcebuf-ignores-sentinels" (dPoisoned == dSeg)

  -- Flip one logical byte inside SourceBuf; digest MUST change
  orig <- getBits8 srcBuf (logicalLen - 1)
  setBits8 srcBuf (logicalLen - 1) (orig `xor` 0x01)
  dMutated <- hashTtcSlices [hdrSl, srcSl]
  must "sourcebuf-detects-logical-change" (dMutated /= dSeg)

  putStrLn "segmented-sourcebuf: pass"

main : IO ()
main = do
  checkRfcVectors
  checkWireFixtures
  checkWireSerialization
  checkRangesAndPadding
  checkChunkingSearch
  checkInterleavedAndDropped
  checkSegmentedSourceBuf
  putStrLn "ALL KT128 CHECKS PASSED"
