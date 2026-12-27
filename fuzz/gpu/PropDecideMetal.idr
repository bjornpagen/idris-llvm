-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Property 2: Hardware-agnostic `UOp.Decide` CPU-vs-live-Metal exhaustive
||| differential verification over random 2D/3D index grids, including
||| adversarial single-point & multi-point injected faults and `DET=1` checks.
module PropDecideMetal

import Data.Bits
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Data.So
import Data.String
import Data.Vect
import MetalBridge
import Test.Search
import UOp.Decide
import UOp.Arena
import UOp.Bits
import UOp.Op
import UOp.Types
import UOp.Emit.GpuCommon
import UOp.Emit.Metal
import UOp.Emit.PTX
import UOp.ExtSym
import UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.Schedule.Contraction
import UOp.TargetProofs
import Data.Either

%default total

------------------------------------------------------------------------------
-- 1. Closed Finite Feature Vocabulary (10 Features -> 110 Situations)
------------------------------------------------------------------------------

public export
data DecideFeat
  = DfGrid2D
  | DfGrid3D
  | DfValidDomain
  | DfSinglePointFault
  | DfMultiPointFault
  | DfBoundaryCoord
  | DfSwizzlePred
  | DfDivMul64Pred
  | DfLutForAllPred
  | DfRandomAstPred

dfCode : DecideFeat -> Nat
dfCode DfGrid2D           = 0
dfCode DfGrid3D           = 1
dfCode DfValidDomain      = 2
dfCode DfSinglePointFault = 3
dfCode DfMultiPointFault  = 4
dfCode DfBoundaryCoord    = 5
dfCode DfSwizzlePred      = 6
dfCode DfDivMul64Pred     = 7
dfCode DfLutForAllPred    = 8
dfCode DfRandomAstPred    = 9

public export
Eq DecideFeat where
  a == b = dfCode a == dfCode b

public export
Show DecideFeat where
  show DfGrid2D           = "grid-2d"
  show DfGrid3D           = "grid-3d"
  show DfValidDomain      = "valid-all-pass"
  show DfSinglePointFault = "single-point-fault"
  show DfMultiPointFault  = "multi-point-min-ce"
  show DfBoundaryCoord    = "boundary-coord"
  show DfSwizzlePred      = "swizzle-pred"
  show DfDivMul64Pred     = "div-mul64-pred"
  show DfLutForAllPred    = "lut-forall-pred"
  show DfRandomAstPred    = "random-ast-pred"

public export
Finite DecideFeat where
  count = 10
  toFin DfGrid2D           = 0
  toFin DfGrid3D           = 1
  toFin DfValidDomain      = 2
  toFin DfSinglePointFault = 3
  toFin DfMultiPointFault  = 4
  toFin DfBoundaryCoord    = 5
  toFin DfSwizzlePred      = 6
  toFin DfDivMul64Pred     = 7
  toFin DfLutForAllPred    = 8
  toFin DfRandomAstPred    = 9
  fromFin 0 = DfGrid2D
  fromFin 1 = DfGrid3D
  fromFin 2 = DfValidDomain
  fromFin 3 = DfSinglePointFault
  fromFin 4 = DfMultiPointFault
  fromFin 5 = DfBoundaryCoord
  fromFin 6 = DfSwizzlePred
  fromFin 7 = DfDivMul64Pred
  fromFin 8 = DfLutForAllPred
  fromFin 9 = DfRandomAstPred
  toFrom DfGrid2D           = Refl
  toFrom DfGrid3D           = Refl
  toFrom DfValidDomain      = Refl
  toFrom DfSinglePointFault = Refl
  toFrom DfMultiPointFault  = Refl
  toFrom DfBoundaryCoord    = Refl
  toFrom DfSwizzlePred      = Refl
  toFrom DfDivMul64Pred     = Refl
  toFrom DfLutForAllPred    = Refl
  toFrom DfRandomAstPred    = Refl
  fromTo 0 = Refl; fromTo 1 = Refl; fromTo 2 = Refl; fromTo 3 = Refl; fromTo 4 = Refl
  fromTo 5 = Refl; fromTo 6 = Refl; fromTo 7 = Refl; fromTo 8 = Refl; fromTo 9 = Refl

------------------------------------------------------------------------------
-- 2. Closed 2D/3D Grid & Adversarial Fault Representation
------------------------------------------------------------------------------

public export
data DecideGrid
  = Grid2D Nat Nat
  | Grid3D Nat Nat Nat

public export
Show DecideGrid where
  show (Grid2D w h)   = show w ++ "x" ++ show h
  show (Grid3D w h d) = show w ++ "x" ++ show h ++ "x" ++ show d

gridTotal : DecideGrid -> Nat
gridTotal (Grid2D w h)   = max 1 (w * h)
gridTotal (Grid3D w h d) = max 1 (w * h * d)

public export
data PredFamily
  = FamSwizzle
  | FamDivMul64
  | FamLutForAll
  | FamRandomAst Bits32 Bits32 BinU32Op CmpU32Op

public export
Show PredFamily where
  show FamSwizzle           = "swizzle"
  show FamDivMul64          = "div-mul64"
  show FamLutForAll         = "lut-forall"
  show (FamRandomAst a b _ _) = "rand-ast(" ++ show a ++ "," ++ show b ++ ")"

public export
data FaultMode
  = NoFault
  | SinglePoint Bits32
  | TwoPoints Bits32 Bits32

public export
Show FaultMode where
  show NoFault         = "none"
  show (SinglePoint p) = "single@" ++ show p
  show (TwoPoints a b) = "two@" ++ show a ++ "," ++ show b

public export
record DecideCase where
  constructor MkDecideCase
  grid   : DecideGrid
  family : PredFamily
  fault  : FaultMode

public export
Show DecideCase where
  show c = "DecideCase(grid=" ++ show c.grid ++ ", pred=" ++ show c.family ++ ", fault=" ++ show c.fault ++ ")"

------------------------------------------------------------------------------
-- 3. `DecideExpr 1 DBool` Builders Over 2D/3D Coordinates
------------------------------------------------------------------------------

-- Base tautology or random predicate given `(x, y, z)` bound in environment `[z, y, x, idx]`.
buildPredBody : PredFamily -> DecideExpr 4 DBool
buildPredBody FamSwizzle =
  -- Combined coordinate offset `a = (y << 7) ^ (x << 4) ^ (z & 15)` obeys Swizzle<3,4,3> involution
  -- AND preserves 16-byte alignment (low 4 bits).
  let a = BinU32 U32Xor (BinU32 U32Shl (Var 1) (LitU32 7))
            (BinU32 U32Xor (BinU32 U32Shl (Var 2) (LitU32 4)) (BinU32 U32And (Var 0) (LitU32 15)))
  in Let a $
     Let (swiz343 (Var 0)) $
     Let (swiz343 (Var 0)) $
       BinB BAnd
         (CmpU32 CmpEq (Var 0) (Var 2))
         (CmpU32 CmpEq (BinU32 U32And (Var 1) (LitU32 15)) (BinU32 U32And (Var 2) (LitU32 15)))
buildPredBody FamDivMul64 =
  -- Checks 64-bit widening multiply-shift, safe div-by-zero (`d == 0 -> 0`), and Euclidean identity.
  let num = BinU32 U32Add (Var 2) (BinU32 U32Mul (Var 1) (LitU32 37))
      den = LitU32 7
  in Let num $
     Let den $
     Let (BinU32 U32Div (Var 1) (LitU32 7)) $
     Let (BinU32 U32Rem (Var 2) (LitU32 7)) $
     Let (Trunc32 (ShrU64 (MulU64 (ZExt64 (Var 3)) (LitU64 0x92492493)) 34)) $
       BinB BAnd
         (CmpU32 CmpEq (BinU32 U32Add (BinU32 U32Mul (Var 2) (Var 3)) (Var 1)) (Var 4))
         (BinB BAnd (CmpU32 CmpLt (Var 1) (Var 3))
                    (BinB BAnd (CmpU32 CmpEq (Var 0) (BinU32 U32Div (Var 4) (LitU32 7)))
                               (CmpU32 CmpEq (BinU32 U32Div (Var 4) (LitU32 0)) (LitU32 0))))
buildPredBody FamLutForAll =
  -- Exercises `LutU32`, `ForAll`, `Select`, `BoolU32`, `NotB`, `BXor`.
  let lut : Vect 8 Bits32
      lut = [0, 1, 2, 3, 4, 6, 8, 12]
  in ForAll 4 $
     Let (BinU32 U32And (BinU32 U32Add (Var 3) (BinU32 U32Add (Var 2) (Var 0))) (LitU32 7)) $
     Let (LutU32 lut (Var 0)) $
       let isLarge = CmpU32 CmpGe (Var 1) (LitU32 4)
           boundOk = Select isLarge (CmpU32 CmpGe (Var 0) (LitU32 4)) (CmpU32 CmpLt (Var 0) (LitU32 4))
           shifted = BinU32 U32Shl (Var 0) (Var 2)
       in BinB BAnd boundOk
            (BinB BAnd (CmpU32 CmpLe shifted (LitU32 96))
                       (CmpU32 CmpEq (BoolU32 (NotB (BinB BXor isLarge isLarge))) (LitU32 1)))
buildPredBody (FamRandomAst c1 c2 op cmp) =
  let arg = case op of
        U32Div => LitU32 c2
        U32Rem => LitU32 c2
        _ => BinU32 U32Add (Var 1) (Var 0)
      lhs = BinU32 op (BinU32 U32Xor (Var 2) (LitU32 c1)) arg
      rhs = BinU32 U32Add (BinU32 U32And (Var 3) (LitU32 (c2 .|. 1))) (LitU32 c2)
  in CmpU32 cmp lhs rhs

-- Inject coordinate-exact single-point or multi-point faults on top of the base predicate.
applyFault : DecideGrid -> FaultMode -> DecideExpr 4 DBool -> DecideExpr 4 DBool
applyFault _ NoFault base = base
applyFault (Grid2D w _) (SinglePoint p) base =
  let w32 : Bits32 = cast (max 1 w)
      fx = mod p w32
      fy = div p w32
      hit = BinB BAnd (CmpU32 CmpEq (Var 2) (LitU32 fx)) (CmpU32 CmpEq (Var 1) (LitU32 fy))
  in BinB BAnd base (NotB hit)
applyFault (Grid3D w h _) (SinglePoint p) base =
  let w32 : Bits32 = cast (max 1 w)
      h32 : Bits32 = cast (max 1 h)
      wh  = w32 * h32
      fx  = mod p w32
      fy  = mod (div p w32) h32
      fz  = div p wh
      hit = BinB BAnd (CmpU32 CmpEq (Var 2) (LitU32 fx))
                      (BinB BAnd (CmpU32 CmpEq (Var 1) (LitU32 fy))
                                 (CmpU32 CmpEq (Var 0) (LitU32 fz)))
  in BinB BAnd base (NotB hit)
applyFault _ (TwoPoints p1 p2) base =
  let hit1 = CmpU32 CmpEq (Var 3) (LitU32 p1)
      hit2 = CmpU32 CmpEq (Var 3) (LitU32 p2)
  in BinB BAnd base (NotB (BinB BOr hit1 hit2))

buildTheorem : DecideCase -> Either String DecideTheorem
buildTheorem c =
  let totN : Bits32 = cast (gridTotal c.grid)
      (w32, h32) = case c.grid of
        Grid2D w h   => (cast {to = Bits32} (max 1 w), cast {to = Bits32} (max 1 h))
        Grid3D w h _ => (cast {to = Bits32} (max 1 w), cast {to = Bits32} (max 1 h))
      wh32 = w32 * h32
      -- Bind x = idx % w, y = (idx / w) % h, z = idx / (w * h)
      pred : DecideExpr 1 DBool
      pred =
        Let (BinU32 U32Rem (Var 0) (LitU32 w32)) $
        Let (BinU32 U32Rem (BinU32 U32Div (Var 1) (LitU32 w32)) (LitU32 h32)) $
        Let (BinU32 U32Div (Var 2) (LitU32 wh32)) $
          applyFault c.grid c.fault (buildPredBody c.family)
  in case choose (totN > 0 && totN < 0xFFFFFFFF) of
       Left ok => Right (MkDecideTheorem "fuzz_pred" (RangeDom totN ok) pred Nothing)
       Right _ => Left ("invalid domain size " ++ show totN)

------------------------------------------------------------------------------
-- 4. CPU vs Live Metal Differential Oracle + PTX Structural Verification
------------------------------------------------------------------------------

balancedBraces : String -> Bool
balancedBraces s = go (unpack s) 0
  where
    go : List Char -> Integer -> Bool
    go [] d = d == 0
    go ('{' :: cs) d = go cs (d + 1)
    go ('}' :: cs) d = d > 0 && go cs (d - 1)
    go (_ :: cs) d = go cs d

situationsOf : DecideCase -> Maybe Bits32 -> List (Situation DecideFeat)
situationsOf c cpuAns =
  let domN : Bits32 = cast (gridTotal c.grid)
      fGrid = case c.grid of Grid2D _ _ => DfGrid2D; Grid3D _ _ _ => DfGrid3D
      fOut  = case cpuAns of Nothing => [DfValidDomain]; Just _ => []
      fFlt  = case c.fault of
                NoFault       => []
                SinglePoint p => DfSinglePointFault :: (if p == 0 || p + 1 == domN then [DfBoundaryCoord] else [])
                TwoPoints a b => DfMultiPointFault  :: (if a == 0 || b + 1 == domN then [DfBoundaryCoord] else [])
      fFam  = case c.family of
                FamSwizzle       => DfSwizzlePred
                FamDivMul64      => DfDivMul64Pred
                FamLutForAll     => DfLutForAllPred
                FamRandomAst _ _ _ _ => DfRandomAstPred
      allF  = fGrid :: fFam :: (fOut ++ fFlt)
  in map Single allF ++ pairsOf allF
  where
    pairsOf : List DecideFeat -> List (Situation DecideFeat)
    pairsOf (a :: b :: rest) = Pair a b :: pairsOf (b :: rest)
    pairsOf _                = []

public export
IncomingIssuer : Type
IncomingIssuer = (o : KernelOrder) -> (g : FnGraph) ->
  Either String (Subset (SourceGraph (kernelHardware o) UOp.ExtSym.noImports)
    (\src => ((src.input.mod = kernelModule g [], src.intent.artifact = EmitKernel (generalKernel g) o), Permission src)))

lower : IncomingIssuer -> (p : GpuProfileId) -> DecideTheorem -> Either String (GpuKernelSpec p)
lower issue p th = do
  fg <- mapFst show (lowerDecideGraph th)
  let order = Grid p ReqWarpReduce fpContractStrict
  Element src (bound, permit) <- issue order fg
  Element vk issued <- mapFst show (verifySource order (generalKernel fg) src bound permit)
  (\(Element spec _) => spec) <$> mapFst show (planGpuKernel p ReqWarpReduce vk fpContractStrict (snd issued))

audit : IncomingIssuer -> DecideTheorem -> PtxTier -> Either String ()
audit issue th tier = do
  sp <- lower issue (ProfPtx tier) th
  bound <- mapFst show (bindLaunch sp [])
  Element img _ <- mapFst show (authorizeLaunch bound)
  out <- mapFst show (emitPTX tier [img])
  let text = out.ptxSource
  unless (balancedBraces text && not (isInfixOf ".local" text) && isInfixOf "min.u32" text)
    (Left "invalid PTX first-counterexample reduction")

checkDecideWith : IncomingIssuer -> MetalServer -> (String -> String) -> DecideCase -> Either String (List (Situation DecideFeat))
checkDecideWith issue srv mutateMsl c = do
  th <- buildTheorem c
  let dynamic = \op => { pred := CmpU32 CmpEq (BinU32 op (LitU32 1) (Var 0)) (LitU32 0) } th
  Left ErrDynamicDiv <- pure (lowerDecideGraph (dynamic U32Div)) | _ => Left "dynamic div gate"
  Left ErrDynamicRem <- pure (lowerDecideGraph (dynamic U32Rem)) | _ => Left "dynamic rem gate"
  traverse_ (audit issue th) allPtxTiers
  spec <- lower issue (ProfMetal MetalM2) th
  let dst = \n => BufferArg 1 ParamReadWrite (TLArray 1 (TInt W32 Unsigned)) n
  Left _ <- pure (bindLaunch spec [dst 3]) | _ => Left "admitted a truncated result word"
  bound <- mapFst show (bindLaunch spec [dst 4])
  let DispatchRun 1 1 1 tg 1 1 = boundGrid bound | _ => Left "unexpected first-failure grid"
  Element img _ <- mapFst show (authorizeLaunch bound)
  mslSrc <- mapFst show (emitMetal [img])
  let dom = domainSize th.domain
      msl = mutateMsl mslSrc.metalSource
      answer = checkRangeCpu th.pred 0 (cast dom)
  unless (balancedBraces msl) (Left "invalid Metal reduction")
  gpu <- execDecideSync srv ("decide_" ++ th.name) dom 1 tg msl
  unless (gpu.detOk && gpu.psoSimdWidth == 32 && gpu.psoTgMem <= 32768 && gpu.psoMaxThreads >= tg)
    (Left "invalid Metal result or device contract")
  actual <- mapFst (\bad => "out-of-domain counterexample " ++ show bad) (decodeOutcome dom gpu.rawFirstFail)
  cert <- mapFst (\bad => "out-of-domain certificate " ++ show bad) (mkDecideCertificate th (TgtGpu (ProfMetal MetalM2)) msl gpu.rawFirstFail 1)
  unless (cert.firstCounterexample == actual) (Left "certificate mismatch")
  case agree exactShow (MkSides ("cpu-evalDecide", answer) ("metal-m2-max", actual) []) of
    Left dis => Left (show c ++ ": " ++ show dis)
    Right () => Right (situationsOf c answer)

------------------------------------------------------------------------------
-- 5. Swarm Generator & Planted Kill Mutators
------------------------------------------------------------------------------

pickV : {k : Nat} -> Vect (S k) a -> Gen a
pickV xs = map (\i => index i xs) (genFin (S k))

genBinOp : Gen BinU32Op
genBinOp = pickV [U32Add, U32Sub, U32Mul, U32MulHi, U32Div, U32Rem, U32And, U32Or, U32Xor, U32Shl, U32Shr]

genCmpOp : Gen CmpU32Op
genCmpOp = pickV [CmpEq, CmpNe, CmpLt, CmpLe, CmpGt, CmpGe]

genDecideCase : Gen DecideCase
genDecideCase = do
  sw <- genSwarm {f = DecideFeat}
  is3D <- swarmKeep sw DfGrid3D
  grid <- if is3D
            then do
              w <- pickV [5, 7, 11, 13, 16]
              h <- pickV [5, 7, 9, 15, 17]
              d <- pickV [3, 5, 7, 11, 13]
              pure (Grid3D w h d)
            else do
              w <- pickV [7, 17, 31, 33, 63, 64, 65]
              h <- pickV [7, 17, 19, 31, 33, 65]
              pure (Grid2D w h)
  let domN : Nat = gridTotal grid
  famChoice <- swarmChoice sw [DfSwizzlePred, DfDivMul64Pred, DfLutForAllPred, DfRandomAstPred]
  fam <- case famChoice of
    DfSwizzlePred   => pure FamSwizzle
    DfDivMul64Pred  => pure FamDivMul64
    DfLutForAllPred => pure FamLutForAll
    _               => do
      c1 <- map cast (chooseRange (mkRange 0 65535))
      c2 <- map cast (chooseRange (mkRange 0 65535))
      op <- genBinOp
      cm <- genCmpOp
      pure (FamRandomAst c1 c2 op cm)
  fltChoice <- swarmChoice sw [DfValidDomain, DfSinglePointFault, DfMultiPointFault]
  flt <- case fltChoice of
    DfValidDomain => pure NoFault
    DfSinglePointFault => do
      atEdge <- swarmKeep sw DfBoundaryCoord
      if atEdge
        then do
          first <- genBool
          pure (SinglePoint (if first then 0 else cast (minus domN 1)))
        else do
          idx <- chooseRange (rangeZeroTo (cast (minus domN 1)))
          pure (SinglePoint (cast idx))
    _ => do
      a <- chooseRange (rangeZeroTo (cast (minus domN 1)))
      b <- chooseRange (rangeZeroTo (cast (minus domN 1)))
      let p1 : Bits32 = cast a
          p2 : Bits32 = if a == b then cast (mod (cast {to = Nat} a + 1) domN) else cast b
      pure (TwoPoints p1 p2)
  pure (MkDecideCase grid fam flt)

replaceFirstD : String -> String -> String -> String
replaceFirstD needle repl hay = pack (go (unpack needle) (unpack hay))
  where
    starts : List Char -> List Char -> Maybe (List Char)
    starts [] ys = Just ys
    starts _  [] = Nothing
    starts (a :: as) (b :: bs) = if a == b then starts as bs else Nothing

    go : List Char -> List Char -> List Char
    go _ [] = []
    go n (c :: cs) = case starts n (c :: cs) of
      Just rest => unpack repl ++ rest
      Nothing   => c :: go n cs

-- Both mutations leave well-formed kernels. Neither introduces an invalid address.
mutMissSinglePoint : String -> String
mutMissSinglePoint = replaceFirstD "out_result[0] = " "out_result[0] = 0xffffffffu | "

mutWrongFirstCe : String -> String
mutWrongFirstCe = replaceFirstD "simd_min(" "simd_max("

genAimed : DecideFeat -> Gen DecideCase
genAimed DfGrid2D           = pure (MkDecideCase (Grid2D 33 17) FamSwizzle NoFault)
genAimed DfGrid3D           = pure (MkDecideCase (Grid3D 7 9 11) FamDivMul64 NoFault)
genAimed DfValidDomain      = pure (MkDecideCase (Grid2D 31 33) FamSwizzle NoFault)
genAimed DfSinglePointFault = pure (MkDecideCase (Grid2D 33 19) FamSwizzle (SinglePoint 417))
genAimed DfMultiPointFault  = pure (MkDecideCase (Grid2D 31 17) FamDivMul64 (TwoPoints 53 419))
genAimed DfBoundaryCoord    = pure (MkDecideCase (Grid2D 33 17) FamLutForAll (SinglePoint 560))
genAimed DfSwizzlePred      = pure (MkDecideCase (Grid2D 17 19) FamSwizzle NoFault)
genAimed DfDivMul64Pred     = pure (MkDecideCase (Grid2D 17 19) FamDivMul64 NoFault)
genAimed DfLutForAllPred    = pure (MkDecideCase (Grid3D 5 7 9) FamLutForAll NoFault)
genAimed DfRandomAstPred    = pure (MkDecideCase (Grid2D 17 17) (FamRandomAst 13 7 U32Xor CmpLt) NoFault)

allDecideFeats : List DecideFeat
allDecideFeats =
  [ DfGrid2D, DfGrid3D, DfValidDomain, DfSinglePointFault, DfMultiPointFault
  , DfBoundaryCoord, DfSwizzlePred, DfDivMul64Pred, DfLutForAllPred, DfRandomAstPred ]

public export
metalDecideProperty : IncomingIssuer -> MetalServer -> NamedProperty
metalDecideProperty issue srv =
  let kills : List (Kill DecideCase)
      kills =
        [ MkKill "missed-single-point-fault"
            "skipping single-point fault causes Metal to report Valid when CPU finds counterexample"
            (\c => map (\_ => ()) (checkDecideWith issue srv mutMissSinglePoint c))
        , MkKill "wrong-first-counterexample-max"
            "simd_max violates exact-first-counterexample contract on multi-point faults"
            (\c => map (\_ => ()) (checkDecideWith issue srv mutWrongFirstCe c))
        ]
  in named "gpu-decide-cpu-vs-metal" $ explore (MkExploreSpec
       (aimed genDecideCase (map (\f => (Single f, genAimed f)) allDecideFeats))
       (map Single allDecideFeats)
       (checkDecideWith issue srv id)
       show
       []
       kills
       (MkBudget 40 48 (Just 200) (Bounded 60)))
