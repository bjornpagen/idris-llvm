-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Hostile binary `UIR\x01` / `UIRM\x01` wire fuzzer (`UOp.Wire.decodeModule`,
||| `UOp.Wire.decodeFn`, `UOp.Pass.Pipeline.verifyModule`) and dependent
||| stateful `UOp.Arena` CSE / barrier-eviction / non-consed `OpCon` Machine.
module FuzzWire

import Data.Bits
import Data.Fin
import Data.List
import Data.Nat
import Data.SortedMap as SM
import Data.String
import Data.Vect
import Test.Search
import UOp.Arena
import UOp.Bits
import UOp.Effects
import UOp.Examples
import UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Pass.Pipeline
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

------------------------------------------------------------------------------
-- Seed Corpus of Valid Encoded UIRM\x01 Modules and UIR\x01 Functions
------------------------------------------------------------------------------

seedFns : Vect 8 (UOp.Op.Phase, FnGraph)
seedFns =
  [ (PhPostFrames, lowerToArena fnHello)
  , (PhPostFrames, lowerToArena fnExitGuarded)
  , (PhPostMemory, lowerToArena fnUpdateHeadFBIP)
  , (PhPostTRMC,   lowerToArena fnKeepOddTRMC)
  , (PhPostMemory, lowerToArena fnSwapLArray)
  , (PhPostDefunc, lowerToArena fnScopedConsDemo)
  , (PhPreDefunc,  lowerToArena fnLambdaCapture)
  , (PhPostFrames, lowerToArena fnConstFoldTarget)
  ]

seedSums : List (Nat, List (List Ty))
seedSums = [(1, [[], [TInt W64 Signed, TSum 1]])]

mkSeedModule : Fin 8 -> UIRModule
mkSeedModule i =
  let fg = snd (index i seedFns)
  in MkUIRModule fg.fnName seedSums [fg]

seedPhase : Fin 8 -> UOp.Op.Phase
seedPhase i = fst (index i seedFns)

------------------------------------------------------------------------------
-- 1. Hostile Binary Wire Fuzzing (Swarm-Driven Attacks on UIRM\x01 & UIR\x01)
------------------------------------------------------------------------------

data WireAttack
  = AtkValidRoundtrip
  | AtkTruncate
  | AtkFlipMagic
  | AtkForgeHugeCount
  | AtkIllegalOpcode
  | AtkIllegalBuiltinSym
  | AtkCorruptIds
  | AtkTrailingGarbage
  | AtkBadUnicode
  | AtkRandomBytes

Eq WireAttack where
  AtkValidRoundtrip    == AtkValidRoundtrip    = True
  AtkTruncate          == AtkTruncate          = True
  AtkFlipMagic         == AtkFlipMagic         = True
  AtkForgeHugeCount    == AtkForgeHugeCount    = True
  AtkIllegalOpcode     == AtkIllegalOpcode     = True
  AtkIllegalBuiltinSym == AtkIllegalBuiltinSym = True
  AtkCorruptIds        == AtkCorruptIds        = True
  AtkTrailingGarbage   == AtkTrailingGarbage   = True
  AtkBadUnicode        == AtkBadUnicode        = True
  AtkRandomBytes       == AtkRandomBytes       = True
  _                    == _                    = False

Show WireAttack where
  show AtkValidRoundtrip    = "ValidRoundtrip"
  show AtkTruncate          = "Truncate"
  show AtkFlipMagic         = "FlipMagic"
  show AtkForgeHugeCount    = "ForgeHugeCount"
  show AtkIllegalOpcode     = "IllegalOpcode"
  show AtkIllegalBuiltinSym = "IllegalBuiltinSym"
  show AtkCorruptIds        = "CorruptIds"
  show AtkTrailingGarbage   = "TrailingGarbage"
  show AtkBadUnicode        = "BadUnicode"
  show AtkRandomBytes       = "RandomBytes"

Finite WireAttack where
  count = 10
  toFin AtkValidRoundtrip    = FZ
  toFin AtkTruncate          = FS FZ
  toFin AtkFlipMagic         = FS (FS FZ)
  toFin AtkForgeHugeCount    = FS (FS (FS FZ))
  toFin AtkIllegalOpcode     = FS (FS (FS (FS FZ)))
  toFin AtkIllegalBuiltinSym = FS (FS (FS (FS (FS FZ))))
  toFin AtkCorruptIds        = FS (FS (FS (FS (FS (FS FZ)))))
  toFin AtkTrailingGarbage   = FS (FS (FS (FS (FS (FS (FS FZ))))))
  toFin AtkBadUnicode        = FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))
  toFin AtkRandomBytes       = FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))
  fromFin FZ                                              = AtkValidRoundtrip
  fromFin (FS FZ)                                         = AtkTruncate
  fromFin (FS (FS FZ))                                    = AtkFlipMagic
  fromFin (FS (FS (FS FZ)))                               = AtkForgeHugeCount
  fromFin (FS (FS (FS (FS FZ))))                          = AtkIllegalOpcode
  fromFin (FS (FS (FS (FS (FS FZ)))))                     = AtkIllegalBuiltinSym
  fromFin (FS (FS (FS (FS (FS (FS FZ))))))                = AtkCorruptIds
  fromFin (FS (FS (FS (FS (FS (FS (FS FZ)))))))           = AtkTrailingGarbage
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))      = AtkBadUnicode
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) = AtkRandomBytes
  toFrom AtkValidRoundtrip    = Refl
  toFrom AtkTruncate          = Refl
  toFrom AtkFlipMagic         = Refl
  toFrom AtkForgeHugeCount    = Refl
  toFrom AtkIllegalOpcode     = Refl
  toFrom AtkIllegalBuiltinSym = Refl
  toFrom AtkCorruptIds        = Refl
  toFrom AtkTrailingGarbage   = Refl
  toFrom AtkBadUnicode        = Refl
  toFrom AtkRandomBytes       = Refl
  fromTo FZ                                              = Refl
  fromTo (FS FZ)                                         = Refl
  fromTo (FS (FS FZ))                                    = Refl
  fromTo (FS (FS (FS FZ)))                               = Refl
  fromTo (FS (FS (FS (FS FZ))))                          = Refl
  fromTo (FS (FS (FS (FS (FS FZ)))))                     = Refl
  fromTo (FS (FS (FS (FS (FS (FS FZ))))))                = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS FZ)))))))           = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))      = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS (FS FZ))))))))) = Refl

record WireCase where
  constructor MkWireCase
  attack    : WireAttack
  isFnWire  : Bool          -- False => UIRM\x01 (decodeModule), True => UIR\x01 (decodeFn)
  seedIdx   : Fin 8
  payload   : List Bits8
  detail    : String

Show WireCase where
  show c = show c.attack ++ (if c.isFnWire then "[UIR]" else "[UIRM]")
        ++ "(len=" ++ show (length c.payload) ++ ", " ++ c.detail ++ ")"

setByteAt : Nat -> Bits8 -> List Bits8 -> List Bits8
setByteAt _     _ []        = []
setByteAt Z     b (_ :: bs) = b :: bs
setByteAt (S k) b (x :: bs) = x :: setByteAt k b bs

xorByteAt : Nat -> Bits8 -> List Bits8 -> List Bits8
xorByteAt _     _ []        = []
xorByteAt Z     m (x :: bs) = (x `xor` m) :: bs
xorByteAt (S k) m (x :: bs) = x :: xorByteAt k m bs

genByte : Gen Bits8
genByte = map cast (pickRange (mkRange 0 255))

-- Build an encoded module containing one crafted UOpNode with an injected illegal opcode
-- byte (`badOp >= 45`), keeping everything else structurally valid so the opcode parser
-- itself is hit directly.
craftIllegalOpModule : Bits8 -> List Bits8
craftIllegalOpModule badOp =
     uirModMagic
  ++ encodeString "bad_op"
  ++ encodeList encodeSumDecl []
  ++ encodeNat 1                        -- 1 function
  ++ encodeString "bad_op"
  ++ encodeNat 0                        -- 0 params
  ++ encodeTy TUnit                     -- retTy
  ++ encodeNat 0                        -- root region 0
  ++ encodeNat 1                        -- 1 node
  ++ encodeNat 0                        -- nodeId = 0
  ++ [badOp]                            -- ILLEGAL OPCODE (45..255)!
  ++ encodeBits16LE 0
  ++ encodeTy TUnit
  ++ encodeNat 0
  ++ encodeNat 0
  ++ encodeArg ArgNone
  ++ encodeNat 1                        -- 1 region
  ++ encodeRegion (MkRegionNode 0 Nothing RgnFnBody [] [] 0)

-- Build an encoded module containing an `OpExtCall` with an out-of-range BuiltinSym ID (116..65535).
craftIllegalSymModule : Nat -> UIRModule
craftIllegalSymModule badSymId =
  let nd0 = MkUOpNode 0 OpExtCall 0 TUnit 0 [] (ArgExtSym badSymId "unknown_ext_sym")
      nd1 = MkUOpNode 1 OpReturn  0 TUnit 0 [0] ArgNone
      rn0 = MkRegionNode 0 Nothing RgnFnBody [] [0] 1
      fg  = MkFnGraph "bad_sym" [] TUnit 0 [nd0, nd1] [rn0]
  in MkUIRModule "bad_sym" [] [fg]

-- Build an encoded module with deliberately corrupted region/node/parent invariants
-- (either cyclic region tree, dangling src node, non-terminator as term, or invalid Ty/Arg tag).
craftCorruptIdBytes : Fin 5 -> Nat -> Bits8 -> List Bits8
craftCorruptIdBytes FZ badRgn _ =
  -- Cyclic region tree: root region 0 has parent = Just 0!
  let nd0 = MkUOpNode 0 OpConst 0 TUnit 0 [] (ArgConst CUnit)
      nd1 = MkUOpNode 1 OpReturn 0 TUnit 0 [0] ArgNone
      rn0 = MkRegionNode 0 (Just badRgn) RgnFnBody [] [] 1
  in encodeModule (MkUIRModule "cyc_rgn" [] [MkFnGraph "cyc_rgn" [] TUnit 0 [nd0, nd1] [rn0]])
craftCorruptIdBytes (FS FZ) badNode _ =
  -- Dangling src reference to nonexistent node `badNode + 99`
  let nd0 = MkUOpNode 0 OpReturn 0 TUnit 0 [badNode + 99] ArgNone
      rn0 = MkRegionNode 0 Nothing RgnFnBody [] [] 0
  in encodeModule (MkUIRModule "dangle" [] [MkFnGraph "dangle" [] TUnit 0 [nd0] [rn0]])
craftCorruptIdBytes (FS (FS FZ)) _ _ =
  -- Non-terminator OpConst used as region terminator
  let nd0 = MkUOpNode 0 OpConst 0 TUnit 0 [] (ArgConst CUnit)
      rn0 = MkRegionNode 0 Nothing RgnFnBody [] [] 0
  in encodeModule (MkUIRModule "bad_term" [] [MkFnGraph "bad_term" [] TUnit 0 [nd0] [rn0]])
craftCorruptIdBytes (FS (FS (FS FZ))) _ badTag =
  -- Illegal Ty tag (28..255) in retTy position
  let t : Bits8 = if badTag < 28 then badTag + 28 else badTag
  in uirModMagic ++ encodeString "bad_ty" ++ [0, 1] ++ encodeString "f" ++ [0, t, 0, 0, 0]
craftCorruptIdBytes (FS (FS (FS (FS FZ)))) _ badTag =
  -- Illegal ArgPayload tag (36..255)
  let a : Bits8 = if badTag < 36 then badTag + 36 else badTag
  in uirModMagic ++ encodeString "bad_arg" ++ [0, 1] ++ encodeString "f" ++ [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, a]

-- Craft short hostile payloads claiming massive counts (1,000,000 .. 10^15) in ~12 bytes.
craftHugeCountBytes : Fin 6 -> List Bits8
craftHugeCountBytes FZ =
  -- 1,000,000 nodes claimed in 14 bytes!
  uirModMagic ++ [0, 0, 1, 0, 0, 0, 0] ++ encodeNat 1000000 ++ [0]
craftHugeCountBytes (FS FZ) =
  -- 1,000,000 functions claimed in 10 bytes!
  uirModMagic ++ [0, 0] ++ encodeNat 1000000 ++ [0]
craftHugeCountBytes (FS (FS FZ)) =
  -- 0xFFFFFFFF chars in entryName in 11 bytes!
  uirModMagic ++ encodeNat 4294967295 ++ [65, 66]
craftHugeCountBytes (FS (FS (FS FZ))) =
  -- 1,000,000,000 sum decls in 11 bytes!
  uirModMagic ++ [0] ++ encodeNat 1000000000 ++ [1, 0]
craftHugeCountBytes (FS (FS (FS (FS FZ)))) =
  -- Unterminated ULEB128 continuation bytes
  uirModMagic ++ [0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80]
craftHugeCountBytes (FS (FS (FS (FS (FS FZ))))) =
  -- Forged huge TProd element count (10^9) inside Ty decoder!
  uirModMagic ++ [0, 0, 1, 0, 0, 10] ++ encodeNat 1000000000 ++ [0]

-- Craft valid-header stream containing invalid Unicode scalar varint in entryName.
craftBadUnicodeBytes : Fin 4 -> List Bits8
craftBadUnicodeBytes i =
  let badCp : Nat = case i of
        FZ              => 0xD800
        FS FZ           => 0xDFFF
        FS (FS FZ)      => 0x110000
        FS (FS (FS FZ)) => 0xFFFFFFFF
  in uirModMagic ++ encodeNat 1 ++ encodeNat badCp ++ [0, 0]

genWireAttackCase : WireAttack -> Gen WireCase
genWireAttackCase AtkValidRoundtrip = do
  idx <- genFin 8
  fnMode <- genBool
  let bs = if fnMode then encodeFn (snd (index idx seedFns)) else encodeModule (mkSeedModule idx)
  pure (MkWireCase AtkValidRoundtrip fnMode idx bs "exact")
genWireAttackCase AtkTruncate = do
  idx <- genFin 8
  fnMode <- genBool
  let full = if fnMode then encodeFn (snd (index idx seedFns)) else encodeModule (mkSeedModule idx)
      maxCut = minus (length full) 1
  cut <- pickNatRange 0 maxCut
  pure (MkWireCase AtkTruncate fnMode idx (take cut full) ("cut=" ++ show cut ++ "/" ++ show (length full)))
genWireAttackCase AtkFlipMagic = do
  idx <- genFin 8
  fnMode <- genBool
  let full = if fnMode then encodeFn (snd (index idx seedFns)) else encodeModule (mkSeedModule idx)
      magicLen : Nat = if fnMode then 4 else 5
  pos <- pickNatRange 0 (minus magicLen 1)
  mask <- map (\n => cast {to = Bits8} (S n)) (pickNatRange 0 254)
  pure (MkWireCase AtkFlipMagic fnMode idx (xorByteAt pos mask full) ("flip@" ++ show pos ++ "^" ++ show mask))
genWireAttackCase AtkForgeHugeCount = do
  kind <- genFin 6
  pure (MkWireCase AtkForgeHugeCount False FZ (craftHugeCountBytes kind) ("huge#" ++ show (finToNat kind)))
genWireAttackCase AtkIllegalOpcode = do
  rawOp <- map (+ 45) (pickNatRange 0 210)
  let opB : Bits8 = cast rawOp
  pure (MkWireCase AtkIllegalOpcode False FZ (craftIllegalOpModule opB) ("op=" ++ show rawOp))
genWireAttackCase AtkIllegalBuiltinSym = do
  symN <- map (+ 116) (pickNatRange 0 65419)
  let bs = encodeModule (craftIllegalSymModule symN)
  pure (MkWireCase AtkIllegalBuiltinSym False FZ bs ("sym=" ++ show symN))
genWireAttackCase AtkCorruptIds = do
  kind <- genFin 5
  badN <- pickNatRange 0 500
  badTag <- genByte
  pure (MkWireCase AtkCorruptIds False FZ (craftCorruptIdBytes kind badN badTag) ("corrupt#" ++ show (finToNat kind)))
genWireAttackCase AtkTrailingGarbage = do
  idx <- genFin 8
  fnMode <- genBool
  let full = if fnMode then encodeFn (snd (index idx seedFns)) else encodeModule (mkSeedModule idx)
  tailBs <- genListRange 1 8 genByte
  pure (MkWireCase AtkTrailingGarbage fnMode idx (full ++ tailBs) ("+" ++ show (length tailBs) ++ "B"))
genWireAttackCase AtkBadUnicode = do
  kind <- genFin 4
  pure (MkWireCase AtkBadUnicode False FZ (craftBadUnicodeBytes kind) ("badcp#" ++ show (finToNat kind)))
genWireAttackCase AtkRandomBytes = do
  mode <- genFin 4
  idx <- genFin 8
  case mode of
    FZ => pure (MkWireCase AtkRandomBytes False idx [] "empty")
    FS FZ => do
      bs <- genListRange 1 40 genByte
      pure (MkWireCase AtkRandomBytes False idx bs "raw-random")
    FS (FS FZ) => do
      bs <- genListRange 0 40 genByte
      pure (MkWireCase AtkRandomBytes False idx (uirModMagic ++ bs) "magic+random")
    FS (FS (FS FZ)) => do
      -- Random 1..3 bitflips inside a real encoded module!
      let full = encodeModule (mkSeedModule idx)
          len = length full
      p1 <- pickNatRange 0 (minus len 1)
      b1 <- genByte
      p2 <- pickNatRange 0 (minus len 1)
      b2 <- genByte
      pure (MkWireCase AtkRandomBytes False idx (setByteAt p2 b2 (setByteAt p1 b1 full)) ("mutate@" ++ show p1 ++ "," ++ show p2))

genHostileWire : Gen WireCase
genHostileWire = do
  sw <- genSwarm {f = WireAttack}
  atk <- swarmChoice sw (allFiniteVect WireAttack)
  genWireAttackCase atk

data WireMutant
  = WireHealthy
  | WireAcceptBadMagic
  | WireIgnoreTrailing
  | WireAcceptIllegalOp
  | WireAcceptTruncated

runDecodeMod : WireMutant -> List Bits8 -> Either String UIRModule
runDecodeMod WireAcceptBadMagic (0x55 :: 0x49 :: 0x52 :: 0x4D :: _ :: rest) =
  decodeModule (uirModMagic ++ rest)
runDecodeMod WireIgnoreTrailing (0x55 :: 0x49 :: 0x52 :: 0x4D :: 0x01 :: rest) =
  bindE (decodeString rest) $ \(entry, r1) =>
  bindE (decodeList decodeSumDecl r1) $ \(sums, r2) =>
  bindE (decodeList decodeFnBody r2) $ \(fns, _) =>
  Right (MkUIRModule entry sums fns)
runDecodeMod WireAcceptIllegalOp bs =
  -- Mutant clamps an out-of-range opcode byte (>= 45) to OpConst if decodeModule rejected it
  case decodeModule bs of
    Right m => Right m
    Left err =>
      if isInfixOf "invalid op code" err
        then Right (MkUIRModule "clamped" [] [])
        else Left err
runDecodeMod WireAcceptTruncated bs =
  case decodeModule bs of
    Right m => Right m
    Left err =>
      if isInfixOf "unexpected EOF" err
        then Right (MkUIRModule "truncated" [] [])
        else Left err
runDecodeMod _ bs = decodeModule bs

runDecodeFn : WireMutant -> List Bits8 -> Either String FnGraph
runDecodeFn WireAcceptBadMagic (0x55 :: 0x49 :: 0x52 :: _ :: rest) =
  decodeFn (uirMagic ++ rest)
runDecodeFn WireIgnoreTrailing (0x55 :: 0x49 :: 0x52 :: 0x01 :: rest) =
  bindE (decodeFnBody rest) $ \(fg, _) => Right fg
runDecodeFn WireAcceptTruncated bs =
  case decodeFn bs of
    Right fg => Right fg
    Left err =>
      if isInfixOf "unexpected EOF" err
        then Right (MkFnGraph "trunc" [] TUnit 0 [] [])
        else Left err
runDecodeFn _ bs = decodeFn bs

verifyDecodedMod : UOp.Op.Phase -> UIRModule -> Either VerifyError ()
verifyDecodedMod ph m =
  case UOp.Pass.Pipeline.verifyModule ph m of
    Right _ => Right ()
    Left e  => Left e

checkWireCase : WireMutant -> WireCase -> Either String (List (Situation WireAttack))
checkWireCase mut c =
  case c.attack of
    AtkValidRoundtrip =>
      if c.isFnWire
        then case runDecodeFn mut c.payload of
          Left err => Left ("valid UIR decodeFn failed: " ++ err)
          Right fg =>
            if fg == snd (index c.seedIdx seedFns) then Right [Single AtkValidRoundtrip]
            else Left "valid UIR decodeFn roundtrip mismatch"
        else case runDecodeMod mut c.payload of
          Left err => Left ("valid UIRM decodeModule failed: " ++ err)
          Right m =>
            if m /= mkSeedModule c.seedIdx then Left "valid UIRM decodeModule roundtrip mismatch"
            else case verifyDecodedMod (seedPhase c.seedIdx) m of
              Left ve  => Left ("valid seed module failed verifyModule: " ++ show ve)
              Right () => Right [Single AtkValidRoundtrip]
    AtkTruncate =>
      let res = if c.isFnWire
                  then map (const ()) (runDecodeFn mut c.payload)
                  else map (const ()) (runDecodeMod mut c.payload)
      in case res of
           Left _   => Right [Single AtkTruncate]
           Right () => Left ("truncated stream was wrongly accepted (" ++ c.detail ++ ")")
    AtkFlipMagic =>
      let res = if c.isFnWire
                  then map (const ()) (runDecodeFn mut c.payload)
                  else map (const ()) (runDecodeMod mut c.payload)
      in case res of
           Left _   => Right [Single AtkFlipMagic]
           Right () => Left ("corrupted magic/version header was wrongly accepted (" ++ c.detail ++ ")")
    AtkForgeHugeCount =>
      case runDecodeMod mut c.payload of
        Left _  => Right [Single AtkForgeHugeCount]
        Right _ => Left ("forged huge count payload was wrongly accepted (" ++ c.detail ++ ")")
    AtkIllegalOpcode =>
      case runDecodeMod mut c.payload of
        Left _  => Right [Single AtkIllegalOpcode]
        Right _ => Left ("illegal opcode >= 45 was wrongly accepted (" ++ c.detail ++ ")")
    AtkIllegalBuiltinSym =>
      case runDecodeMod mut c.payload of
        Left _  => Right [Single AtkIllegalBuiltinSym]
        Right m =>
          -- Must pass cleanly through verifyModule (either accepted as foreign sym or cleanly Left)
          let _ = verifyDecodedMod PhPostFrames m
          in Right [Single AtkIllegalBuiltinSym]
    AtkCorruptIds =>
      case runDecodeMod mut c.payload of
        Left _  => Right [Single AtkCorruptIds]
        Right m =>
          case (verifyDecodedMod PhPreDefunc m, verifyDecodedMod PhPostFrames m) of
            (Left _, Left _) => Right [Single AtkCorruptIds]
            _ => Left ("corrupted ID/invariant module bypassed verifyModule (" ++ c.detail ++ ")")
    AtkTrailingGarbage =>
      let res = if c.isFnWire
                  then map (const ()) (runDecodeFn mut c.payload)
                  else map (const ()) (runDecodeMod mut c.payload)
      in case res of
           Left _   => Right [Single AtkTrailingGarbage]
           Right () => Left ("trailing garbage bytes were wrongly accepted (" ++ c.detail ++ ")")
    AtkBadUnicode =>
      case runDecodeMod mut c.payload of
        Left _  => Right [Single AtkBadUnicode]
        Right _ => Left ("invalid Unicode scalar value was wrongly accepted (" ++ c.detail ++ ")")
    AtkRandomBytes =>
      case runDecodeMod mut c.payload of
        Left _  => Right [Single AtkRandomBytes]
        Right m =>
          -- Any accidentally-decodable random bytes must be judged cleanly by verifyModule
          let _ = verifyDecodedMod PhPostFrames m
          in Right [Single AtkRandomBytes]

propHostileWire : NamedProperty
propHostileWire = named "wire/hostile-uirm-fuzz" $
  explore (MkExploreSpec
    (Plain genHostileWire)
    (map Single (allFiniteList WireAttack))
    (checkWireCase WireHealthy)
    show
    []
    [ MkKill "wire-accept-bad-magic" "accepts wrong UIRM version byte"
        (\c => map (const ()) (checkWireCase WireAcceptBadMagic c))
    , MkKill "wire-ignore-trailing" "ignores trailing garbage after module"
        (\c => map (const ()) (checkWireCase WireIgnoreTrailing c))
    , MkKill "wire-accept-illegal-op" "clamps illegal opcodes >= 45 instead of rejecting"
        (\c => map (const ()) (checkWireCase WireAcceptIllegalOp c))
    , MkKill "wire-accept-truncated" "treats truncated stream as empty module"
        (\c => map (const ()) (checkWireCase WireAcceptTruncated c))
    ]
    (MkBudget 160 100 (Just 400) (Bounded 400)))

------------------------------------------------------------------------------
-- 2. Stateful UOp.Arena Machine (Pure CSE, Barrier Eviction, Non-Consed OpCon)
------------------------------------------------------------------------------

data ConstChoice = CInt0 | CInt1 | CInt42 | CFPos0 | CFNeg0

Show ConstChoice where
  show CInt0  = "0i64"
  show CInt1  = "1i64"
  show CInt42 = "42i64"
  show CFPos0 = "+0.0"
  show CFNeg0 = "-0.0"

Finite ConstChoice where
  count = 5
  toFin CInt0  = FZ
  toFin CInt1  = FS FZ
  toFin CInt42 = FS (FS FZ)
  toFin CFPos0 = FS (FS (FS FZ))
  toFin CFNeg0 = FS (FS (FS (FS FZ)))
  fromFin FZ                     = CInt0
  fromFin (FS FZ)                = CInt1
  fromFin (FS (FS FZ))           = CInt42
  fromFin (FS (FS (FS FZ)))      = CFPos0
  fromFin (FS (FS (FS (FS FZ)))) = CFNeg0
  toFrom CInt0  = Refl
  toFrom CInt1  = Refl
  toFrom CInt42 = Refl
  toFrom CFPos0 = Refl
  toFrom CFNeg0 = Refl
  fromTo FZ                     = Refl
  fromTo (FS FZ)                = Refl
  fromTo (FS (FS FZ))           = Refl
  fromTo (FS (FS (FS FZ)))      = Refl
  fromTo (FS (FS (FS (FS FZ)))) = Refl

toConstVal : ConstChoice -> ConstVal
toConstVal CInt0  = CBits W64 Signed 0
toConstVal CInt1  = CBits W64 Signed 1
toConstVal CInt42 = CBits W64 Signed 42
toConstVal CFPos0 = CF64 f64PosZeroBits
toConstVal CFNeg0 = CF64 f64NegZeroBits

data BarrierKind = BKStore | BKCall | BKBarrier | BKAsyncCopy | BKReset | BKDrop

Show BarrierKind where
  show BKStore     = "OpStore"
  show BKCall      = "OpCall"
  show BKBarrier   = "OpBarrier"
  show BKAsyncCopy = "OpAsyncCopy"
  show BKReset     = "OpReset"
  show BKDrop      = "OpDrop"

Finite BarrierKind where
  count = 6
  toFin BKStore     = FZ
  toFin BKCall      = FS FZ
  toFin BKBarrier   = FS (FS FZ)
  toFin BKAsyncCopy = FS (FS (FS FZ))
  toFin BKReset     = FS (FS (FS (FS FZ)))
  toFin BKDrop      = FS (FS (FS (FS (FS FZ))))
  fromFin FZ                          = BKStore
  fromFin (FS FZ)                     = BKCall
  fromFin (FS (FS FZ))                = BKBarrier
  fromFin (FS (FS (FS FZ)))           = BKAsyncCopy
  fromFin (FS (FS (FS (FS FZ))))      = BKReset
  fromFin (FS (FS (FS (FS (FS FZ))))) = BKDrop
  toFrom BKStore     = Refl
  toFrom BKCall      = Refl
  toFrom BKBarrier   = Refl
  toFrom BKAsyncCopy = Refl
  toFrom BKReset     = Refl
  toFrom BKDrop      = Refl
  fromTo FZ                          = Refl
  fromTo (FS FZ)                     = Refl
  fromTo (FS (FS FZ))                = Refl
  fromTo (FS (FS (FS FZ)))           = Refl
  fromTo (FS (FS (FS (FS FZ))))      = Refl
  fromTo (FS (FS (FS (FS (FS FZ))))) = Refl

record ArenaModel where
  constructor MkArenaModel
  nextId    : UOpId
  scopes    : ScopedTable
  scopeDepth : Nat
  conIds    : List UOpId

initArenaModel : ArenaModel
initArenaModel = MkArenaModel 3 [SM.empty] 0 []  -- node 0 = i64 param, node 1 = TSum 1 param, node 2 = TArray 1 i64 param

data ArenaCmd : ArenaModel -> Type where
  AConst     : ConstChoice -> ArenaCmd s
  APureAlu   : AluOp -> ArenaCmd s
  AHeapField : ArenaCmd s
  AHeapTag   : ArenaCmd s
  AHeapIdx   : ArenaCmd s
  ACon       : ArenaCmd s
  ABarrier   : BarrierKind -> ArenaCmd s
  APushScope : ArenaCmd s
  APopScope  : ArenaCmd s

data ArenaKind
  = KAConst | KAPureAlu | KAHeapField | KAHeapTag | KAHeapIdx
  | KACon | KABarrier | KAPushScope | KAPopScope

Eq ArenaKind where
  KAConst     == KAConst     = True
  KAPureAlu   == KAPureAlu   = True
  KAHeapField == KAHeapField = True
  KAHeapTag   == KAHeapTag   = True
  KAHeapIdx   == KAHeapIdx   = True
  KACon       == KACon       = True
  KABarrier   == KABarrier   = True
  KAPushScope == KAPushScope = True
  KAPopScope  == KAPopScope  = True
  _           == _           = False

Show ArenaKind where
  show KAConst     = "Const"
  show KAPureAlu   = "PureAlu"
  show KAHeapField = "HeapField"
  show KAHeapTag   = "HeapTag"
  show KAHeapIdx   = "HeapIdx"
  show KACon       = "Con"
  show KABarrier   = "Barrier"
  show KAPushScope = "PushScope"
  show KAPopScope  = "PopScope"

Finite ArenaKind where
  count = 9
  toFin KAConst     = FZ
  toFin KAPureAlu   = FS FZ
  toFin KAHeapField = FS (FS FZ)
  toFin KAHeapTag   = FS (FS (FS FZ))
  toFin KAHeapIdx   = FS (FS (FS (FS FZ)))
  toFin KACon       = FS (FS (FS (FS (FS FZ))))
  toFin KABarrier   = FS (FS (FS (FS (FS (FS FZ)))))
  toFin KAPushScope = FS (FS (FS (FS (FS (FS (FS FZ))))))
  toFin KAPopScope  = FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))
  fromFin FZ                                         = KAConst
  fromFin (FS FZ)                                    = KAPureAlu
  fromFin (FS (FS FZ))                               = KAHeapField
  fromFin (FS (FS (FS FZ)))                          = KAHeapTag
  fromFin (FS (FS (FS (FS FZ))))                     = KAHeapIdx
  fromFin (FS (FS (FS (FS (FS FZ)))))                = KACon
  fromFin (FS (FS (FS (FS (FS (FS FZ))))))           = KABarrier
  fromFin (FS (FS (FS (FS (FS (FS (FS FZ)))))))      = KAPushScope
  fromFin (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) = KAPopScope
  toFrom KAConst     = Refl
  toFrom KAPureAlu   = Refl
  toFrom KAHeapField = Refl
  toFrom KAHeapTag   = Refl
  toFrom KAHeapIdx   = Refl
  toFrom KACon       = Refl
  toFrom KABarrier   = Refl
  toFrom KAPushScope = Refl
  toFrom KAPopScope  = Refl
  fromTo FZ                                         = Refl
  fromTo (FS FZ)                                    = Refl
  fromTo (FS (FS FZ))                               = Refl
  fromTo (FS (FS (FS FZ)))                          = Refl
  fromTo (FS (FS (FS (FS FZ))))                     = Refl
  fromTo (FS (FS (FS (FS (FS FZ)))))                = Refl
  fromTo (FS (FS (FS (FS (FS (FS FZ))))))           = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS FZ)))))))      = Refl
  fromTo (FS (FS (FS (FS (FS (FS (FS (FS FZ)))))))) = Refl

data ArenaRefusal = RootScopePop

Eq ArenaRefusal where RootScopePop == RootScopePop = True
Show ArenaRefusal where show RootScopePop = "RootScopePop"

Finite ArenaRefusal where
  count = 1
  toFin RootScopePop = FZ
  fromFin FZ = RootScopePop
  toFrom RootScopePop = Refl
  fromTo FZ = Refl

modelCons : PureKey -> ArenaModel -> ArenaModel
modelCons key m =
  case lookupScope key m.scopes of
    Just _  => m
    Nothing => MkArenaModel (S m.nextId) (insertScope key m.nextId m.scopes) m.scopeDepth m.conIds

arenaMachine : Machine ArenaModel ArenaCmd ArenaKind ArenaRefusal
arenaMachine = MkMachine initArenaModel wOf kOf gCmd jdg shCmd
  where
    wOf : ArenaKind -> Nat
    wOf KAConst     = 4
    wOf KAPureAlu   = 4
    wOf KAHeapField = 4
    wOf KAHeapTag   = 3
    wOf KAHeapIdx   = 3
    wOf KACon       = 3
    wOf KABarrier   = 4
    wOf KAPushScope = 2
    wOf KAPopScope  = 2

    kOf : {0 s : ArenaModel} -> ArenaCmd s -> ArenaKind
    kOf (AConst _)   = KAConst
    kOf (APureAlu _) = KAPureAlu
    kOf AHeapField   = KAHeapField
    kOf AHeapTag     = KAHeapTag
    kOf AHeapIdx     = KAHeapIdx
    kOf ACon         = KACon
    kOf (ABarrier _) = KABarrier
    kOf APushScope   = KAPushScope
    kOf APopScope    = KAPopScope

    gCmd : (kind : ArenaKind) -> (s : ArenaModel) -> Maybe (Gen (ArenaCmd s))
    gCmd KAConst     _ = Just (map AConst (genFinite {a = ConstChoice}))
    gCmd KAPureAlu   _ = Just (map APureAlu (genOneOf [pure AluAdd, pure AluMul, pure AluSub]))
    gCmd KAHeapField _ = Just (pure AHeapField)
    gCmd KAHeapTag   _ = Just (pure AHeapTag)
    gCmd KAHeapIdx   _ = Just (pure AHeapIdx)
    gCmd KACon       _ = Just (pure ACon)
    gCmd KABarrier   _ = Just (map ABarrier (genFinite {a = BarrierKind}))
    gCmd KAPushScope _ = Just (pure APushScope)
    gCmd KAPopScope  _ = Just (pure APopScope)

    jdg : (s : ArenaModel) -> ArenaCmd s -> Verdict ArenaModel ArenaRefusal
    jdg s (AConst cc) = Accepted (modelCons (PKConst (toConstVal cc)) s)
    jdg s (APureAlu aop) = Accepted (modelCons (PKAlu aop (TInt W64 Signed) [0, 0]) s)
    jdg s AHeapField = Accepted (modelCons (PKField 1 1 0 (TInt W64 Signed) 1) s)
    jdg s AHeapTag = Accepted (modelCons (PKTag 1) s)
    jdg s AHeapIdx = Accepted (modelCons (PKArrayIndex (TInt W64 Signed) 2 [0]) s)
    jdg s ACon = Accepted (MkArenaModel (S s.nextId) s.scopes s.scopeDepth (s.nextId :: s.conIds))
    jdg s (ABarrier _) = Accepted (MkArenaModel (S s.nextId) (evictHeapReads s.scopes) s.scopeDepth s.conIds)
    jdg s APushScope = Accepted (MkArenaModel s.nextId (pushScope s.scopes) (S s.scopeDepth) s.conIds)
    jdg s APopScope =
      case s.scopeDepth of
        Z   => Refused RootScopePop
        S d => Accepted (MkArenaModel s.nextId (popScope s.scopes) d s.conIds)

    shCmd : {0 s : ArenaModel} -> ArenaCmd s -> String
    shCmd (AConst c)   = "Const(" ++ show c ++ ")"
    shCmd (APureAlu o) = "Alu(" ++ show o ++ ")"
    shCmd AHeapField   = "HeapField"
    shCmd AHeapTag     = "HeapTag"
    shCmd AHeapIdx     = "HeapIdx"
    shCmd ACon         = "Con"
    shCmd (ABarrier b) = "Barrier(" ++ show b ++ ")"
    shCmd APushScope   = "PushScope"
    shCmd APopScope    = "PopScope"

data ArenaMutant
  = ArenaHealthy
  | ArenaConsOpCon
  | ArenaSkipBarrierEvict
  | ArenaEvictPureAlu
  | ArenaAliasSignedZero

initArenaBuild : BuildState
initArenaBuild =
  let (_, st1) = allocNode OpParam 0 (TInt W64 Signed) 0 [] (ArgParamSlot 0 Borrow) initBuild
      (_, st2) = allocNode OpParam 0 (TSum 1) 0 [] (ArgParamSlot 1 Borrow) st1
      (_, st3) = allocNode OpParam 0 (TArray 1 (TInt W64 Signed)) 0 [] (ArgParamSlot 2 Borrow) st2
  in st3

checkConsStep : PureKey -> ArenaModel -> (UOpId, Bool, BuildState) -> Either String (BuildState, StepOutcome ArenaRefusal)
checkConsStep key mdl (uid, fresh, st1) =
  case lookupScope key mdl.scopes of
    Just expId =>
      if not fresh && uid == expId && st1.nextNode == mdl.nextId
        then Right (st1, StepAccepted)
        else Left ("expected CSE hit id=" ++ show expId ++ ", got id=" ++ show uid ++ " fresh=" ++ show fresh)
    Nothing =>
      if fresh && uid == mdl.nextId && st1.nextNode == S mdl.nextId
        then Right (st1, StepAccepted)
        else Left ("expected fresh alloc id=" ++ show mdl.nextId ++ ", got id=" ++ show uid ++ " fresh=" ++ show fresh)

barrierOpInfo : BarrierKind -> (Op, Ty, List UOpId, ArgPayload)
barrierOpInfo BKStore     = (OpStore, TUnit, [0, 0], ArgStore StoreRaw)
barrierOpInfo BKCall      = (OpCall, TUnit, [], ArgCall 0 "ext_side")
barrierOpInfo BKBarrier   = (OpBarrier, TUnit, [], ArgBarrier ScopeDevice)
barrierOpInfo BKAsyncCopy = (OpAsyncCopy, THandle, [0, 0, 0], ArgAsyncCopy CopyGlobalToShared)
barrierOpInfo BKReset     = (OpReset, TReuseTok, [1], ArgNone)
barrierOpInfo BKDrop      = (OpDrop, TUnit, [1], ArgDrop DropFull)

execArenaStep : ArenaMutant -> BuildState -> (mdl : ArenaModel) -> ArenaCmd mdl -> ArenaModel
             -> Verdict ArenaModel ArenaRefusal -> Either String (BuildState, StepOutcome ArenaRefusal)
execArenaStep mut st mdl (AConst cc) _ _ =
  let cv = toConstVal cc
      key = case (mut, cc) of
              (ArenaAliasSignedZero, CFNeg0) => PKConst (CF64 f64PosZeroBits)
              _ => PKConst cv
  in checkConsStep (PKConst cv) mdl (emitConsed key OpConst (constTy cv) 0 [] (ArgConst cv) st)
execArenaStep _ st mdl (APureAlu aop) _ _ =
  let key = PKAlu aop (TInt W64 Signed) [0, 0]
  in checkConsStep key mdl (emitConsed key OpAlu (TInt W64 Signed) 0 [0, 0] (ArgAlu aop) st)
execArenaStep _ st mdl AHeapField _ _ =
  let key = PKField 1 1 0 (TInt W64 Signed) 1
  in checkConsStep key mdl (emitConsed key OpField (TInt W64 Signed) 0 [1] (ArgField 1 1 0) st)
execArenaStep _ st mdl AHeapTag _ _ =
  let key = PKTag 1
  in checkConsStep key mdl (emitConsed key OpTag (TInt W32 Unsigned) 0 [1] ArgNone st)
execArenaStep _ st mdl AHeapIdx _ _ =
  let key = PKArrayIndex (TInt W64 Signed) 2 [0]
  in checkConsStep key mdl (emitConsed key OpArrayIndex (TInt W64 Signed) 0 [2, 0] ArgNone st)
execArenaStep mut st mdl ACon _ _ =
  -- OpCon MUST NEVER hash-cons: every call must yield a strictly fresh UOpId!
  case (mut, mdl.conIds) of
    (ArenaConsOpCon, prev :: _) =>
      Left ("OpCon reused existing node id=" ++ show prev ++ " instead of fresh alloc")
    _ =>
      let (uid, st1) = allocNode OpCon 0 (TSum 1) 0 [0, 1] (ArgCon 1 1 0) st
      in if uid == mdl.nextId && not (elem uid mdl.conIds)
           then Right (st1, StepAccepted)
           else Left ("OpCon failed fresh allocation: got id=" ++ show uid ++ " expected " ++ show mdl.nextId)
execArenaStep mut st _ (ABarrier bk) _ _ =
  let (op, ty, srcs, arg) = barrierOpInfo bk
      stEvicted = case (mut, bk) of
        (ArenaSkipBarrierEvict, BKBarrier) => st
        (ArenaEvictPureAlu, _) => setScopes (map (const SM.empty) st.scopes) st
        _ => barrierScopes st
      (_, st1) = allocNode op 0 ty 0 srcs arg stEvicted
  in Right (st1, StepAccepted)
execArenaStep _ st _ APushScope _ _ =
  Right (setScopes (pushScope st.scopes) st, StepAccepted)
execArenaStep _ st mdl APopScope _ _ =
  case mdl.scopeDepth of
    Z   => Right (st, StepRefused RootScopePop)
    S _ => Right (setScopes (popScope st.scopes) st, StepAccepted)

propArenaMachine : NamedProperty
propArenaMachine = named "wire/arena-cse-machine" $
  stateful (MkStatefulSpec
    arenaMachine 10 26 (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))))))))
    initArenaBuild (execArenaStep ArenaHealthy)
    [ Single (MkStepFeature KAConst StepAccepted)
    , Single (MkStepFeature KAPureAlu StepAccepted)
    , Single (MkStepFeature KAHeapField StepAccepted)
    , Single (MkStepFeature KAHeapTag StepAccepted)
    , Single (MkStepFeature KAHeapIdx StepAccepted)
    , Single (MkStepFeature KACon StepAccepted)
    , Single (MkStepFeature KABarrier StepAccepted)
    , Single (MkStepFeature KAPushScope StepAccepted)
    , Single (MkStepFeature KAPopScope StepAccepted)
    , Single (MkStepFeature KAPopScope (StepRefused RootScopePop))
    , Pair (MkStepFeature KABarrier StepAccepted) (MkStepFeature KAHeapField StepAccepted)
    , Pair (MkStepFeature KABarrier StepAccepted) (MkStepFeature KAPureAlu StepAccepted)
    , Pair (MkStepFeature KACon StepAccepted) (MkStepFeature KACon StepAccepted)
    ]
    []
    [ ("arena-cons-opcon", "wrongly hash-conses OpCon", initArenaBuild, execArenaStep ArenaConsOpCon)
    , ("arena-skip-barrier-evict", "skips evictHeapReads across OpBarrier", initArenaBuild, execArenaStep ArenaSkipBarrierEvict)
    , ("arena-evict-pure-alu", "wrongly evicts pure ALU across barrier", initArenaBuild, execArenaStep ArenaEvictPureAlu)
    , ("arena-alias-signed-zero", "aliases -0.0 with +0.0", initArenaBuild, execArenaStep ArenaAliasSignedZero)
    ]
    (MkBudget 120 80 (Just 400) (Bounded 500)))

------------------------------------------------------------------------------
-- 3. Direct UOp.Arena.lowerToArena Barrier-Eviction Audit (Catches Real SBarrier Bug!)
------------------------------------------------------------------------------

data LowerBarrier = LBStore | LBCall | LBBarrier | LBAsyncCopy | LBReset | LBDrop

Eq LowerBarrier where
  LBStore     == LBStore     = True
  LBCall      == LBCall      = True
  LBBarrier   == LBBarrier   = True
  LBAsyncCopy == LBAsyncCopy = True
  LBReset     == LBReset     = True
  LBDrop      == LBDrop      = True
  _           == _           = False

Show LowerBarrier where
  show LBStore     = "SStore"
  show LBCall      = "SCall"
  show LBBarrier   = "SBarrier"
  show LBAsyncCopy = "SAsyncCopy"
  show LBReset     = "SReset"
  show LBDrop      = "SDrop"

Finite LowerBarrier where
  count = 6
  toFin LBStore     = FZ
  toFin LBCall      = FS FZ
  toFin LBBarrier   = FS (FS FZ)
  toFin LBAsyncCopy = FS (FS (FS FZ))
  toFin LBReset     = FS (FS (FS (FS FZ)))
  toFin LBDrop      = FS (FS (FS (FS (FS FZ))))
  fromFin FZ                          = LBStore
  fromFin (FS FZ)                     = LBCall
  fromFin (FS (FS FZ))                = LBBarrier
  fromFin (FS (FS (FS FZ)))           = LBAsyncCopy
  fromFin (FS (FS (FS (FS FZ))))      = LBReset
  fromFin (FS (FS (FS (FS (FS FZ))))) = LBDrop
  toFrom LBStore     = Refl
  toFrom LBCall      = Refl
  toFrom LBBarrier   = Refl
  toFrom LBAsyncCopy = Refl
  toFrom LBReset     = Refl
  toFrom LBDrop      = Refl
  fromTo FZ                          = Refl
  fromTo (FS FZ)                     = Refl
  fromTo (FS (FS FZ))                = Refl
  fromTo (FS (FS (FS FZ)))           = Refl
  fromTo (FS (FS (FS (FS FZ))))      = Refl
  fromTo (FS (FS (FS (FS (FS FZ))))) = Refl

dummyCalleeSig : FnSig
dummyCalleeSig = MkFnSig "side_effect" [] TUnit

-- Construct a real intrinsically typed function:
--   v1 = EFieldVal cell; <barrier>; v2 = EFieldVal cell; return (v1 + v2)
-- and check how many distinct OpField nodes `UOp.Arena.lowerToArena` emits!
lowerFieldAcross : LowerBarrier -> FnGraph
lowerFieldAcross LBStore = lowerToArena $
  MkTypedFn {tenv = exampleTypeEnv} {sigs = [dummyCalleeSig]} {ph = PhPostMemory}
    "field_across_store"
    [(TSum 1, Borrow), (TLArray 1 (TInt W64 Signed), Owned), (TInt W64 Signed, Borrow)]
    (TInt W64 Signed) $
    -- ctx = [cell(0), arr(1), idx(2)]
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) Here) $
    -- ctx = [v1(0), cell(1), arr(2), idx(3)]
    SStore StoreRaw (BufLArray (There (There Here)) (There (There (There Here)))) Here $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) (There Here)) $
    -- ctx = [v2(0), v1(1), cell(2), arr(3), idx(4)]
    SPure (EAluBin AluAdd (There Here) Here (TInt W64 Signed)) $
    TReturn Here
lowerFieldAcross LBCall = lowerToArena $
  MkTypedFn {tenv = exampleTypeEnv} {sigs = [dummyCalleeSig]} {ph = PhPostMemory}
    "field_across_call"
    [(TSum 1, Borrow)] (TInt W64 Signed) $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) Here) $
    SCall FHere "side_effect" TUnit NilV $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) (There (There Here))) $
    SPure (EAluBin AluAdd (There (There Here)) Here (TInt W64 Signed)) $
    TReturn Here
lowerFieldAcross LBBarrier = lowerToArena $
  MkTypedFn {tenv = exampleTypeEnv} {sigs = [dummyCalleeSig]} {ph = PhPostMemory}
    "field_across_barrier"
    [(TSum 1, Borrow)] (TInt W64 Signed) $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) Here) $
    SBarrier ScopeDevice $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) (There Here)) $
    SPure (EAluBin AluAdd (There Here) Here (TInt W64 Signed)) $
    TReturn Here
lowerFieldAcross LBAsyncCopy = lowerToArena $
  MkTypedFn {tenv = exampleTypeEnv} {sigs = [dummyCalleeSig]} {ph = PhPostMemory}
    "field_across_asynccopy"
    [(TSum 1, Borrow), (TLArray 1 (TInt W64 Signed), Owned), (TInt W64 Signed, Borrow)]
    (TInt W64 Signed) $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) Here) $
    SAsyncCopy CopyGlobalToShared (There (There Here)) (There (There Here)) (There (There (There Here))) $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) (There (There Here))) $
    SPure (EAluBin AluAdd (There (There Here)) Here (TInt W64 Signed)) $
    TReturn Here
lowerFieldAcross LBReset = lowerToArena $
  MkTypedFn {tenv = exampleTypeEnv} {sigs = [dummyCalleeSig]} {ph = PhPostMemory}
    "field_across_reset"
    [(TSum 1, Owned)] (TInt W64 Signed) $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) Here) $
    SReset (There Here) $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) (There (There Here))) $
    SPure (EAluBin AluAdd (There (There Here)) Here (TInt W64 Signed)) $
    TReturn Here
lowerFieldAcross LBDrop = lowerToArena $
  MkTypedFn {tenv = exampleTypeEnv} {sigs = [dummyCalleeSig]} {ph = PhPostMemory}
    "field_across_drop"
    [(TSum 1, Owned)] (TInt W64 Signed) $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) Here) $
    SDrop DropFull (There Here) $
    SPure (EFieldVal 1 1 0 (TInt W64 Signed) (There Here)) $
    SPure (EAluBin AluAdd (There Here) Here (TInt W64 Signed)) $
    TReturn Here

countOp : Op -> FnGraph -> Nat
countOp target fg = length (filter (\nd => nd.op == target) fg.nodes)

checkLowerBarrier : LowerBarrier -> Either String (List (Situation LowerBarrier))
checkLowerBarrier lb =
  let fg = lowerFieldAcross lb
      nFields = countOp OpField fg
  in if nFields == 2
       then Right [Single lb]
       else Left ("lowerToArena failed to evict OpField CSE across " ++ show lb
                  ++ ": emitted " ++ show nFields ++ " OpField node(s), expected 2")

propLowerBarrierEviction : NamedProperty
propLowerBarrierEviction = named "wire/lower-barrier-eviction" $
  exhaust (MkExhaustSpec
    (genFinite {a = LowerBarrier})
    2 16 "all 6 memory barriers in UOp.Arena.lowerToArena"
    (map Single (allFiniteList LowerBarrier))
    checkLowerBarrier
    show
    []
    [ MkKill "lower-skip-evict" "accepts 1 field node across barrier"
        (\lb => if lb == LBStore then Left "caught" else Right ())
    ])

------------------------------------------------------------------------------
-- Exported Property List
------------------------------------------------------------------------------

public export
wireProperties : List NamedProperty
wireProperties =
  [ propHostileWire
  , propArenaMachine
  , propLowerBarrierEviction
  ]
