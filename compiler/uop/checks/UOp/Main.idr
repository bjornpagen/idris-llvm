-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Closed UOp contracts at the source, binary and physical boundaries.
module UOp.Main

import Data.Either
import Data.Fin
import Data.List
import Data.List1
import Data.Maybe
import Data.Nat
import Data.String
import Linear.ST
import System
import System.File
import UOp.Arena
import UOp.Bits
import UOp.BoundsCheck
import UOp.Check
import UOp.Codec
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Literal
import UOp.Module
import UOp.Op
import UOp.Pass.Carrier
import UOp.Pass.Inline
import UOp.Pass.Layout
import UOp.Pass.OptNotes
import UOp.Pass.Perceus
import UOp.Pass.Pipeline.Steps
import UOp.Pass.Rewrite.Search
import UOp.Props
import UOp.Refusal
import UOp.Run
import UOp.RustAbi
import UOp.Target
import UOp.TargetProofs
import UOp.Types
import UOp.Value
import UOp.Wire

%default total

assertLeftEq : (Eq e, Show e) => String -> e -> Either e a -> Tested String
assertLeftEq label expected (Left actual) = assertEq label expected actual
assertLeftEq label _ (Right _) = Left (Broken (label ++ " unexpectedly succeeded"))

sums : List (Nat, List (List Ty))
sums = [(1, [[], [TInt W64 Signed, TSum 1]])]

fnHello : FnGraph
fnHello = MkFnGraph 0 "hello" ti64 0
  [bindNode 0 TStr 0 [] (InstConst (CStr "hello\n")),
   allocatedNode 1 ti64 0 [0] (InstExtCall (BuiltinCall SymStrLength)),
   (mkTermNode 2 0 [1] InstReturn).node]
  [MkRegionNode 0 Nothing RgnFnBody [] [] [1] 2]

checked : String -> Phase -> ClosEnv -> FnGraph -> Tested FnGraph
checked label ph closures g = do
  let m = { sums := sums, closures := closures } (kernelModule g [])
  (decoded, _) <- roundTrip (label ++ " wire round trip") ph m
  entryGraph decoded

checkPrimitives : Tested (List String)
checkPrimitives = do
  _ <- assertEq "closed opcodes distinct" (length UOp.Op.allOps) (length (nub UOp.Op.allOps))
  r0 <- assertEq "closed opcode count" 38 (length UOp.Op.allOps)
  r2 <- assertEq "W8 unsigned wrap 255 + 1 == 0" 0 (bitAdd W8 255 1)
  r3 <- assertEq "W8 signed INT_MIN / -1 wraps to (INT_MIN, 0)" (128, 0) (bitEuclidDivMod W8 128 255)
  r4 <- assertEq "W64 Euclidean mod (-7) 3 == 2" 2 (bitEuclidMod W64 (-7) 3)
  r5 <- assertEq "W8 signed shift negative reverses dir (8 << -1 == 4)" 4 (bitShl W8 Signed 8 (-1))
  r6 <- assertEq "Unicode scalar rejects surrogate 0xD800" 0 (intToCharCode W32 Unsigned 0xD800)
  r7 <- assertEq "Unicode scalar accepts 'A' (65)" 65 (intToCharCode W32 Unsigned 65)
  r8 <- assertEq "IEEE-754 -0.0 /= +0.0 under eqF64Bits" False (eqF64Bits f64PosZeroBits f64NegZeroBits)
  r9 <- assertEq "IEEE-754 finite(+0.0) == True, finite(+Inf) == False" (True, False) (isFiniteF64Bits f64PosZeroBits, isFiniteF64Bits f64PosInfBits)
  Right [r0, r2, r3, r4, r5, r6, r7, r8, r9]

checkLebCases : List (Nat, Nat) -> Tested String
checkLebCases [] = Right "PASS: compact LEB128 exact byte lengths & round-trips (0..2^21)"
checkLebCases ((n, expLen) :: rest) = do
  let enc = encodeNat n
  _ <- assertEq ("LEB128 len(" ++ show n ++ ")") expLen (length enc)
  _ <- assertEq ("LEB128 rt(" ++ show n ++ ")") (Right (n, [0x42])) (decodeNat (enc ++ [0x42]))
  checkLebCases rest

checkIntWireCases : List Integer -> Tested String
checkIntWireCases [] = Right "PASS: arbitrary-precision signed Integer wire round-trips"
checkIntWireCases (n :: rest) = do
  _ <- assertEq ("int wire rt(" ++ show n ++ ")") (Right (n, [0x99])) (decodeInteger (encodeInteger n ++ [0x99]))
  checkIntWireCases rest

checkWire : Tested (List String)
checkWire = do
  let lebCases : List (Nat, Nat)
      lebCases = [(0, 1), (1, 1), (127, 1), (128, 2), (16383, 2), (16384, 3), (2097151, 3), (2097152, 4)]
  r72a <- checkLebCases lebCases
  let bigNat : Nat = 1000000000000000000
  r72b <- assertEq "LEB128 large 60-bit Nat round-trip with trailing bytes"
            (Right (bigNat, [0xAA, 0x55]))
            (decodeNat (encodeNat bigNat ++ [0xAA, 0x55]))
  let intCases : List Integer = [0, 1, -1, 127, -128, 9223372036854775807, -9223372036854775808, 123456789012345678901234567890, -123456789012345678901234567890]
  r72c <- checkIntWireCases intCases
  r72d <- assertEq "wire string preserves punctuation and suffix"
            (Right ("hello:uir/v1!", [0xFF]))
            (decodeString (encodeString "hello:uir/v1!" ++ [0xFF]))
  r72d2 <- assertEq "ASCII codec escapes quotes, backslashes, newlines, and control chars"
             "\\\"\\\\\\n\\a\\0\\x01"
             (escapeUirString "\"\\\n\a\0\x01")
  let childBeforeParentFn = MkFnGraph 0 "codec_order" TStr 1
          [ bindNode 1 TStr 0 [] (InstConst (CStr "a\nb"))
          , (mkTermNode 2 0 [1] InstReturn).node
          , (mkTermNode 3 1 [0] (InstSwitch [(1, 0)] 0)).node
          ]
          [ MkRegionNode 0 (Just 1) RgnSwitchArm [] [] [] 2
          , MkRegionNode 1 Nothing RgnFnBody [MkBlockArg 0 TBool Owned] [] [] 3
          ]
      printedCodec = printFn childBeforeParentFn
      headers = filter (isPrefixOf (unpack "  r") . unpack) (lines printedCodec)
      parentFirst = headers == ["  r1[fn](v0 : own bool):", "  r0[arm]^r1():"]
      escOk = isInfixOf (unpack "const \"a\\nb\"") (unpack printedCodec)
  r72d3 <- assertEq "ASCII codec prints parent region before child and escapes strings"
             True (parentFirst && escOk)
  let sampleMod = { sums := sums } (kernelModule fnHello [])
  (_, r72e) <- roundTrip "UIRModule verified wire round trip" PhPostTRMC sampleMod
  _ <- assertOk "constants at the edges of their types are read back as written" $
         traverse_ (\c => do
           (d, rest) <- decodeConst (encodeConst c)
           unless (d == c && null rest) (Left ErrNonCanonicalInt))
           [ CBig 0, CBig (-1), CBig 18446744073709551616, CBig (-18446744073709551616)
           , CBits W64 Unsigned 18446744073709551615, CF64 0, CF64 0xFFFFFFFFFFFFFFFF, CFin 0xFFFFFFFFFFFFFFFF 0
           , CChar '\0', CChar '\xD7FF', CChar '\xE000', CChar '\x10FFFF', CStr "", CStr "a\0\xE000\x10FFFF" ]
  r72f <- assertEq "DMP pointer-first sort puts TSum/TStr before scalars"
            [(1, TSum 1), (3, TStr), (0, TInt W64 Signed), (2, TF32)]
            (sortFieldsWithReprs (const Nothing) isDmpPtrTy [(0, TInt W64 Signed), (1, TSum 1), (2, TF32), (3, TStr)])
  let sp = divModTile 31 100
  r72g <- assertEq "Rangeify tile split (tile=32, idx=100) == (3, 4)" (3, 4) (sp.blockIdx, finToNat sp.laneIdx)
  Right [r72a, r72b, r72c, r72d, r72d2, r72d3, r72e, r72f, r72g]

runHardwareChecks : Tested (List String)
runHardwareChecks = do
  let mxf4BlockTy : Ty = TVec 16 (TPacked4 P4E2M1)
  r72i <- assertEq "TVec 16 (TPacked4 P4E2M1) layout == 16 bytes" (the Nat 16) (tySizeAlign mxf4BlockTy).byteSize
  r72j <- assertEq "AluLop3 0xEA eval ((a & b) | c)" True
            (foldAlu (AluLop3 0xEA) (TInt W32 Unsigned) (map (CBits W32 Unsigned) [0xF0F0, 0xCCCC, 0x00FF]) == Just (CBits W32 Unsigned 0xC0FF))
  r72k <- assertEq "shuffle and sync stay scheduled" True
            (all (\op => opRole op == RoleStmt && not (opCanHashCons op)) [OpShuffle, OpSync])
  let hwFn = MkFnGraph 0 "hardware_wire" TF32 0
        [ bindNode 4 (TInt W32 Unsigned) 0 [3, 3, 3] (InstAlu (AluLop3 0xEA))
        , bindNode 5 TF32 0 [2, 4] (InstShuffle ShflXor)
        , bindNode 6 TUnit 0 [] (InstSync ArriveCta)
        , (mkTermNode 7 0 [5] InstReturn).node
        ]
        [MkRegionNode 0 Nothing RgnFnBody
          [MkBlockArg 0 mxf4BlockTy Borrow, MkBlockArg 1 mxf4BlockTy Borrow,
           MkBlockArg 2 TF32 Borrow, MkBlockArg 3 (TInt W32 Unsigned) Borrow] [] [5, 6] 7]
  hwDec <- checked "hardware" PhPostDefunc [] hwFn
  r72l <- assertEq "shuffle/sync/lop3/vector wire round trip" True (hwFn == hwDec)
  let bytes = map (cast {to = Bits8}) (the (List Nat) [0..255])
      sig = encodeNode (bindNode 6 TUnit 0 [] (InstSync ArriveCta))
  r72m <- assertEq "synchronization ABI is closed" [0, 1, 2, 3, 4]
           (map syncCode (mapMaybe syncFromCode bytes))
  r72n <- assertEq "retired barrier and malformed rendezvous refuse" True
           (all (\raw => case decodeNode raw of Left _ => True; _ => False)
             [take 1 sig ++ [28] ++ drop 2 sig, take 4 sig, take 4 sig ++ [5] ++ drop 5 sig])
  r72o <- assertEq "target bytes and tombstones" (map (cast {to = Bits8}) (the (List Nat) ([0..14] ++ [16, 21, 22, 26, 27, 28])))
           (map concreteTargetCode (mapMaybe concreteTargetFromCode bytes))
  Right [r72i, r72j, r72k, r72l, r72m, r72n, r72o]

-- On three vertices every reachable type has a path of at most two edges.
checkPromotion : Tested (List String)
checkPromotion = do
  traverse_ trial [(a, b, c, blocked) | a <- sets, b <- sets, c <- sets, blocked <- sets]
  traverse_ boundary [1, 2, 4095, 4096]
  Right ["PASS: only scalar fields separate ownership of enclosing sums"]
  where
    ids : List Nat
    ids = [0,1,2]

    sets : List (List Nat)
    sets = [[], [0], [1], [2], [0,1], [0,2], [1,2], ids]

    allowed : List SumMeta -> List Bool
    allowed defs = runST (\s => do
      let fn = MkFnGraph 0 "relay" (TSum 0) 0
            [(mkTermNode 1 0 [0] InstReturn).node]
            [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TSum 0) Unique] [] [] 1]
      eligible <- closedSumsST {s} promotionDependencies (MkTypeEnv defs) [fn]
      traverse eligible ids)

    boundary : Nat -> Tested ()
    boundary n =
      let box = \i => MkSumMeta i [[TSum 1]] False
          tag = MkSumMeta 1 (replicate n []) False
       in expect ("shared enum " ++ show n) [False, n <= 4095, n <= 4095] (allowed [box 0, tag, box 2])

    trial : (List Nat, List Nat, List Nat, List Nat) -> Tested ()
    trial rows@(a,b,c,blocked) =
      let fields : Nat -> List Nat
          fields = \i => if i == 0 then a else if i == 1 then b else c
          payload = \i => i == 0 || elem i blocked || not (null (fields i))
          linked = \i, j => payload i && payload j && (elem j (fields i) || elem i (fields j))
          live = \i => i == 0 || elem i blocked || linked 0 i || any (\j => linked 0 j && linked j i) ids
          reach = \i => i :: fields i ++ concatMap fields (fields i)
          decl = \i => MkSumMeta i [[], map TSum (fields i) ++ (if elem i blocked then [TBuffer] else [])] False
       in expect ("promotion " ++ show rows) (map (not . any live . reach) ids) (allowed (map decl ids))

-- An argument may be used only once in the text and still be shared
-- across loop iterations. Moving its producer into the body must be legal.
checkLoopOwnership : Tested (List String)
checkLoopOwnership = traverse trial [False, True]
  where
    pair : Ty
    pair = TSum 0

    build : Bool -> UIRModule
    build inside =
      let create = MkFnGraph 1 "make" pair 0
            [ allocatedNode 2 pair 0 [0,1] (InstCon 0 0 FreshCell)
            , (mkTermNode 3 0 [2] InstReturn).node ]
            [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 ti64 Owned, MkBlockArg 1 ti64 Owned] [] [2] 3]
          step = MkFnGraph 2 "step" pair 0
            [ allocatedNode 2 ti64 0 [0] (InstField 0 0 0)
            , allocatedNode 3 ti64 0 [0] (InstField 0 0 1)
            , allocatedNode 4 ti64 0 [2,1] (InstAlu AluAdd)
            , allocatedNode 5 pair 0 [4,3] (InstCon 0 0 FreshCell)
            , (mkTermNode 6 0 [5] InstReturn).node ]
            [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 pair Unique, MkBlockArg 1 ti64 Owned] [] [2,3,5] 6]
          pre = if inside then [] else [2]
          start = MkFnGraph 0 "count" ti64 0
            [ allocatedNode 2 pair (if inside then 3 else 0) [0,1] (InstCall 1 Nothing)
            , (mkTermNode 3 0 [0,1] (InstJump 1)).node
            , (mkTermNode 6 1 [4] (InstSwitch [(0,2)] 3)).node
            , (mkTermNode 7 2 [5] InstReturn).node
            , allocatedNode 8 pair 3 [2,5] (InstCall 2 (Just (MkLoc "Loop.idr" 11 1)))
            , allocatedNode 9 ti64 3 [8] (InstField 0 0 0)
            , allocatedNode 10 ti64 3 [] (InstConst (CBits W64 Signed 1))
            , allocatedNode 11 ti64 3 [4,10] (InstAlu AluSub)
            , (mkTermNode 12 3 [11,9] (InstJump 1)).node ]
            [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 ti64 Owned, MkBlockArg 1 ti64 Owned] [(length pre,1)] pre 3
            , MkRegionNode 1 (Just 0) RgnLoop [MkBlockArg 4 ti64 Owned, MkBlockArg 5 ti64 Owned] [] [] 6
            , MkRegionNode 2 (Just 1) RgnSwitchArm [] [] [] 7
            , MkRegionNode 3 (Just 1) RgnSwitchArm [] [] (if inside then [2,8,9] else [8,9]) 12 ]
       in MkUIRModule (0 ::: []) (boundAt 3) [(0,[[ti64,ti64]])] [] [start,create,step]

    trial : Bool -> Tested String
    trial inside = do
      let m = build inside
          uses = observeCalls m
          layouts = computeLayouts m (targetHardware defaultHostTarget)
      _ <- assertOk "link loop" (checkLinked PhPostArrays noImports m)
      alloc <- assertOk "allocate loop" (allocateRowsWithNotes noImports OptNotesOff (const False) layouts uses)
      let post = ownedGraph uses alloc.outFns
      linked <- assertOk "link loop after allocation" (checkLinked PhPostMemory noImports post)
      case checkUniquenessPromises layouts post linked of
        Right _ => assertEq "fresh loop owner" True inside
        Left (MkDiag (MkRefusal RefUniqueness _ _) (MkLoc "Loop.idr" 11 1)) =>
          assertEq "shared loop owner" False inside
        Left err => Left (Broken (formatDiag err))

checkLinkage : Tested (List String)
checkLinkage = do
  let calls = [(fn, callee) | fn <- ids, callee <- ids]
  traverse_ judge [(entry, end, rows) | end <- [0..3], entry <- ids, n <- the (List Nat) [0..3], rows <- traverse (const calls) (replicate n ())]
  let good = encodeModule (image 2 3 [(0, 2), (1, 0), (2, 0)])
      others = filter (/= wireVersion) (map cast (the (List Nat) [0..255]))
  cut <- assertEq "no beginning of a file is read" [] (filter (\n => isRight (decodeModule (take n good))) [0 .. minus (length good) 1])
  more <- assertLeftEq "no byte may follow a file" (ErrTrailingBytes ContainerModule) (decodeModule (good ++ [0]))
  other <- assertEq "no other version is read" True
    (all (\v => decodeModule (take 4 good ++ v :: drop 5 good) == Left (ErrBadMagic ContainerModule)) others)
  Right ["PASS: a module links exactly when every id names one of its functions",
         "PASS: the wire admits only dense, uniquely labelled functions with resolved references", cut, more, other]
  where
    ids : List FnId
    ids = [0, 1, 2]

    graph : FnId -> FnId -> FnId -> FnGraph
    graph name fn callee = MkFnGraph fn ("f" ++ show name) TUnit 0
      [(mkTermNode 0 0 [] (InstTailCall callee Nothing)).node] [MkRegionNode 0 Nothing RgnFnBody [] [] [] 0]

    image : FnId -> Nat -> List (FnId, FnId) -> UIRModule
    image root end rows = MkUIRModule (root ::: []) (boundAt end) [] [] (map (\(f, c) => graph f f c) rows)

    judge : (FnId, Nat, List (FnId, FnId)) -> Tested ()
    judge (root, end, rows) =
      let names = map fst rows
          whole = nub names == names && all (\fn => elem fn names) (root :: map snd rows)
          linked = whole && all (within (boundAt end)) names
          dense = names == take (length rows) ids
          source = image root end rows
          place = \fn => idAt (length (takeWhile (/= fn) names))
          read = MkUIRModule (place root ::: []) (boundAt (length rows)) [] []
                 (map (\(fn, callee) => graph fn (place fn) (place callee)) rows)
          packed = image root (length rows) rows
      in unless (isRight (verifyModule PhPostTRMC noImports source) == linked
                 && isRight (decodeModule (encodeModule packed)) == (dense && whole)
                 && either (const Nothing) (Just . fst) (numbered (image root 3 rows)) == (if whole then Just read else Nothing)) $
           Left (Broken ("linkage of entry " ++ show root ++ ", end " ++ show end ++ ", calls " ++ show rows))

-- Where v is zero, v - 1 wraps to the top of its word, past every bound.
checkPredecessor : Tested (List String)
checkPredecessor = do
  r <- assertEq "v - 1 is below v's bound only in the arm that excludes zero" [0]
         (filter (\key => isRight (verifyModule PhPostDefunc noImports (kernelModule (belowExcept key) []))) [0 .. 63])
  Right [r]
  where
    belowExcept : Integer -> FnGraph
    belowExcept key = MkFnGraph 0 "below" (TFin 63) 0
      [ allocatedNode 1 (TInt W8 Unsigned) 0 [0] (InstCast CastBitcast)
      , (mkTermNode 2 0 [1] (InstSwitch [(key, 1)] 2)).node
      , allocatedNode 3 (TFin 63) 1 [] (InstConst (CFin 63 0))
      , (mkTermNode 4 1 [3] InstReturn).node
      , allocatedNode 5 (TInt W8 Unsigned) 2 [] (InstConst (CBits W8 Unsigned 1))
      , allocatedNode 6 (TInt W8 Unsigned) 2 [1, 5] (InstAlu AluSub)
      , allocatedNode 7 (TFin 63) 2 [6] (InstCast CastBitcast)
      , (mkTermNode 8 2 [7] InstReturn).node ]
      [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 0 (TFin 64) Owned] [] [] 2
      , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [] 4
      , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [] 8 ]

checkInlineIncremental : Tested (List String)
checkInlineIncremental = do
  let m10  = mkInlineMod 10
      m200 = mkInlineMod 200
  (ok10, done10) <- runOne "inline(K=10)" m10
  (ok200, done200) <- runOne "inline(K=200)" m200
  let w10  = done10.inlinedWork
      w200 = done200.inlinedWork
      s10  = done10.inlinedStats
      s200 = done200.inlinedStats
  let statsTuple : InlineStats -> List Nat
      statsTuple s = [s.callsInlined, s.tailCallsInlined, s.armsPeeled, s.dispatchesFused,
                      s.specsCreated, s.memosInlined, s.cafsMemoized, s.joinsSimplified]
  r1 <- assertEq "multi-round convergence (rounds >= 2, specs >= 2, calls >= 3)"
          True (w10.roundsRun >= 2 && s10.specsCreated >= 2 && s10.callsInlined >= 3 && statsTuple s10 == statsTuple s200)
  r2 <- assertEq "single final checkModuleDelta admission (links == 1) and 0 unchanged round scans"
          (the (List Nat) [1, 1, 0, 0]) [w10.linkAdmissions, w200.linkAdmissions, w10.unchangedRoundScans, w200.unchangedRoundScans]
  r3 <- assertEq "O(0) unchanged-island scaling across K=10 vs K=200 (dirtyVisits, rechecked, kept+190)"
          (w10.dirtyRoundVisits, w10.recheckedBodies, w10.keptBodies + 190)
          (w200.dirtyRoundVisits, w200.recheckedBodies, w200.keptBodies)
  r4 <- assertEq "cross-round callCount 2->1 invalidation retires step2 into untouched hold_step2"
          (True, True) (isNothing (linkedBody done10.inlinedLink 2), isNothing (linkedBody done200.inlinedLink 2))
  r5 <- assertEq "untouched island CheckedBody graph preserved across delta admission"
          True
          (isJust (linkedBody ok10 5) && isJust (linkedBody ok200 5)
           && map checkedGraph (linkedBody ok10 5) == map checkedGraph (linkedBody done10.inlinedLink 5)
           && map checkedGraph (linkedBody ok200 5) == map checkedGraph (linkedBody done200.inlinedLink 5))
  eBefore <- evalEntry "before(K=10)" m10
  eAfter10 <- evalEntry "after(K=10)" done10.inlinedModule
  eAfter200 <- evalEntry "after(K=200)" done200.inlinedModule
  hBefore <- evalSumFn "hold before" m10 3 0 11
  hAfter <- evalSumFn "hold after" done10.inlinedModule 3 0 11
  iBefore <- evalSumFn "island_0 before" m10 5 0 7
  iAfter <- evalSumFn "island_0 after" done10.inlinedModule 5 0 7
  r6 <- assertEq "semantic equivalence (entry=251, hold=111, island_0=107)"
          (the (List Integer) [251, 251, 251, 111, 111, 107, 107])
          [eBefore, eAfter10, eAfter200, hBefore, hAfter, iBefore, iAfter]
  Right [r1, r2, r3, r4, r5, r6]
  where
    mkInlineMod : Nat -> UIRModule
    mkInlineMod k =
      let i64 : Ty
          i64 = TInt W64 Signed
          u32 : Ty
          u32 = TInt W32 Unsigned
          sum1 : Ty
          sum1 = TSum 1
          sumDecl : SumRows
          sumDecl = [(1, [[i64], [i64], [i64]])]
          fnEntry : FnGraph
          fnEntry = MkFnGraph 0 "entry" i64 0
            [ allocatedNode 0 i64 0 [] (InstConst (CBits W64 Signed 10))
            , allocatedNode 1 sum1 0 [0] (InstCon 1 0 FreshCell)
            , allocatedNode 2 sum1 0 [1] (InstCall 1 Nothing)
            , allocatedNode 3 i64 0 [2] (InstCall 2 Nothing)
            , (mkTermNode 4 0 [3] InstReturn).node
            ]
            [MkRegionNode 0 Nothing RgnFnBody [] [] [1, 2, 3] 4]
          fnStep1 : FnGraph
          fnStep1 = MkFnGraph 1 "step1" sum1 0
            [ allocatedNode 0 i64 0 [] (InstConst (CBits W64 Signed 0))
            , allocatedNode 1 i64 0 [0] (InstCall 4 Nothing)
            , allocatedNode 2 u32 0 [15] InstTag
            , (mkTermNode 3 0 [2] (InstSwitch [(0, 1), (1, 2)] 3)).node
            , allocatedNode 4 i64 1 [15] (InstField 1 0 0)
            , allocatedNode 5 i64 1 [] (InstConst (CBits W64 Signed 1))
            , allocatedNode 6 i64 1 [4, 5] (InstAlu AluAdd)
            , allocatedNode 7 sum1 1 [6] (InstCon 1 1 FreshCell)
            , (mkTermNode 8 1 [7] InstReturn).node
            , allocatedNode 9 i64 2 [15] (InstField 1 1 0)
            , allocatedNode 10 sum1 2 [9] (InstCon 1 2 FreshCell)
            , (mkTermNode 11 2 [10] InstReturn).node
            , allocatedNode 12 i64 3 [15] (InstField 1 2 0)
            , allocatedNode 13 sum1 3 [12] (InstCon 1 2 FreshCell)
            , (mkTermNode 14 3 [13] InstReturn).node
            ]
            [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 15 sum1 Owned] [] [1, 2] 3
            , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [4, 7] 8
            , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [9, 10] 11
            , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] [12, 13] 14
            ]
          mkBranchFn : FnId -> String -> FnGraph
          mkBranchFn fid nm = MkFnGraph fid nm i64 0
            [ allocatedNode 0 i64 0 [] (InstConst (CBits W64 Signed 0))
            , allocatedNode 1 i64 0 [0] (InstCall 4 Nothing)
            , allocatedNode 2 u32 0 [16] InstTag
            , (mkTermNode 3 0 [2] (InstSwitch [(0, 1), (1, 2)] 3)).node
            , allocatedNode 4 i64 1 [16] (InstField 1 0 0)
            , allocatedNode 5 i64 1 [] (InstConst (CBits W64 Signed 100))
            , allocatedNode 6 i64 1 [4, 5] (InstAlu AluAdd)
            , (mkTermNode 7 1 [6] InstReturn).node
            , allocatedNode 8 i64 2 [16] (InstField 1 1 0)
            , allocatedNode 9 i64 2 [] (InstConst (CBits W64 Signed 240))
            , allocatedNode 10 i64 2 [8, 9] (InstAlu AluAdd)
            , (mkTermNode 11 2 [10] InstReturn).node
            , allocatedNode 12 i64 3 [16] (InstField 1 2 0)
            , allocatedNode 13 i64 3 [] (InstConst (CBits W64 Signed 300))
            , allocatedNode 14 i64 3 [12, 13] (InstAlu AluAdd)
            , (mkTermNode 15 3 [14] InstReturn).node
            ]
            [ MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 16 sum1 Owned] [] [1, 2] 3
            , MkRegionNode 1 (Just 0) RgnSwitchArm [] [] [4] 7
            , MkRegionNode 2 (Just 0) RgnSwitchArm [] [] [8] 11
            , MkRegionNode 3 (Just 0) RgnSwitchArm [] [] [12] 15
            ]
          fnStep2 : FnGraph
          fnStep2 = mkBranchFn 2 "step2"
          fnHold : FnGraph
          fnHold = MkFnGraph 3 "hold_step2" i64 0
            [ allocatedNode 0 i64 0 [2] (InstCall 2 Nothing)
            , (mkTermNode 1 0 [0] InstReturn).node
            ]
            [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 2 sum1 Owned] [] [0] 1]
          fnOpaque : FnGraph
          fnOpaque = MkFnGraph 4 "opaque_id" i64 0
            [(mkTermNode 0 0 [1] InstReturn).node]
            [MkRegionNode 0 Nothing RgnFnBody [MkBlockArg 1 i64 Owned] [] [] 0]
          idxs : List Nat
          idxs = if k == 0 then [] else [0 .. minus k 1]
          islandIds : List FnId
          islandIds = map (\j => idAt (5 + j)) idxs
          islands : List FnGraph
          islands = map (\j => mkBranchFn (idAt (5 + j)) ("island_" ++ show j)) idxs
      in MkUIRModule (0 ::: (3 :: 4 :: islandIds)) (boundAt (5 + k)) sumDecl [] (fnEntry :: fnStep1 :: fnStep2 :: fnHold :: fnOpaque :: islands)

    runOne : String -> (m : UIRModule) -> Tested (LinkedProof PhPostDefunc UOp.ExtSym.noImports m, Inlined UOp.ExtSym.noImports m.roots)
    runOne lbl m with (openProgram PhPostDefunc noImports m) proof opened
      _ | Left err = Left (Refused (lbl ++ " open") err)
      _ | Right prog = do
            let 0 eqM = openedGraph PhPostDefunc noImports m opened
            ok0 <- assertOk (lbl ++ " link") (linkProgram prog)
            done <- assertOk (lbl ++ " inline") (runInlining OptNotesOff prog (observeCalls (programModule prog)) (callsGraph (programModule prog)) ok0)
            let okM = replace {p = \g => LinkedProof PhPostDefunc noImports g} eqM ok0
                doneM = replace {p = \rs => Inlined noImports rs} (trans (sym (programRoots prog)) (cong (.roots) eqM)) done
            Right (okM, doneM)

    evalI64 : String -> List FnGraph -> FnGraph -> List Val -> Tested Integer
    evalI64 lbl fns fn args = case run 1000 fns fn args of
      Right (Scalar (CBits W64 Signed n)) => Right n
      _ => Left (Broken (lbl ++ ": no 64-bit answer"))

    evalEntry : String -> UIRModule -> Tested Integer
    evalEntry lbl m = do
      fn <- entryGraph m
      evalI64 lbl m.fns fn []

    evalSumFn : String -> UIRModule -> FnId -> Nat -> Integer -> Tested Integer
    evalSumFn lbl m fid cid x = do
      Just fn <- pure (find (\f => f.fnId == fid) m.fns) | Nothing => Left (Broken (lbl ++ ": missing fn"))
      evalI64 lbl m.fns fn [Built cid [Scalar (CBits W64 Signed x)]]

report : Maybe Nat -> List (Lazy (Tested (List String))) -> IO ()
report Nothing [] = exitFailure
report (Just count) [] = putStrLn ("ALL " ++ show count ++ " UOP CONTRACT CHECKS PASSED")
report count (group :: groups) = case force group of
  Left err => do
    ignore (fPutStrLn stderr (show err))
    report Nothing groups
  Right reports => do
    traverse_ putStrLn reports
    report (map (+ length reports) count) groups

covering
main : IO ()
main = do
  putStrLn "=== idris-llvm Scoped-Region UOp Kernel Verification ==="
  breaches <- runBoundsCheck
  let policy = case breaches of
        [] => Right ["PASS: core String and Nat ceilings, and no text errors in any source"]
        _ => Left (Broken (unlines ("what sources may not say" :: map show breaches)))
  report (Just 0)
    [ Delay policy
    , Delay checkPrimitives
    , Delay checkWire
    , Delay runHardwareChecks
    , Delay checkPromotion
    , Delay checkLoopOwnership
    , Delay checkLinkage
    , Delay checkPredecessor
    , Delay checkInlineIncremental
    , Delay checkSmallNats
    ]
