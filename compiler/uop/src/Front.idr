-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Front

import Data.DPair
import Data.List
import Data.List1
import Data.List.Quantifiers
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Naturals
import Core.TT.Primitive
import Core.TT.Term
import Decidable.Equality
import Front.Builder
import Front.Diag
import Front.Lower.Unify
import Front.Prims.Types
import Hash.KT128
import Idris.Snapshot
import UOp.Arena
import UOp.Contract
import UOp.ExtSym
import UOp.Id.Numbered
import UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Typed
import UOp.Types
import UOp.Wire
import Concurrent.Process

%default total

-- Project both the graph and the occurrence stream from one assembly.
export covering
assembled : List BuiltBody -> List FnGraph
assembled bodies = attribute (concatMap bodySites bodies) (map bodyGraph bodies)

export
placements : (FnId -> Either WireError FnId) -> List BuiltBody -> Either WireError (List (FnId, CarrierOutcome))
placements place bodies = traverse (\u => map (\f => (f,u)) (place (fst (carrierSite u)))) (concatMap bodyUses bodies)

||| Authentic source occurrence that requested a constructed kernel.
public export
record KernelSite where
  constructor MkKernelSite
  loc : Loc
  ordinal : Nat
  producer : (String, Bits64, Bits64, Bits64, Bits64)

public export
Eq KernelSite where
  a == b = a.loc == b.loc && a.ordinal == b.ordinal && a.producer == b.producer

public export
record Interpretation where
  constructor Interpreted
  producers : List (String, Bits64, Bits64, Bits64, Bits64)
  uses : List (FnId, CarrierOutcome)
  kernelOrigin : Maybe KernelSite

public export
record SiteAccount where
  constructor MkSiteAccount
  fn : FnId
  region : RegionId
  ordinal : Nat
  node : UOpId
  outcome : CarrierOutcome

public export
record ProgramAccount where
  constructor MkProgramAccount
  producers : List (String, Bits64, Bits64, Bits64, Bits64)
  roots : List1 FnId
  sites : List SiteAccount

export
producerKeys : CheckedWorld -> List (String, Bits64, Bits64, Bits64, Bits64)
producerKeys w = map (mapSnd toWordsLE) (worldInputs w)

public export
data RequestUse = Save | Revalidate

public export
data Delivery = RequestOnly | GenerateCode (Maybe (RequestUse, String))

-- Array LLVM and managed LLVM have different entry and storage contracts.
public export
data EmitKind = EmitExe | EmitObj | EmitLlvm | EmitAsm | EmitUir
              | EmitKernel KernelSource KernelOrder

public export
machineOutput : EmitKind -> Bool
machineOutput EmitExe = True
machineOutput EmitObj = True
machineOutput EmitLlvm = True
machineOutput EmitAsm = True
machineOutput _ = False

-- Retain the identity of the admission, including non-serializable
-- inputs. The runtime only needs the selected execution fields.
public export
data CommandOrigin : Type where
  BoundInputs : {0 t : Type} -> (0 value : t) -> CommandOrigin

-- A compiler process grant is distinct from any execution domain
-- requested by the program itself. Neither can imply the other.
public export
record Execution (0 hw : HwTarget) (0 imports : RustRegistry) where
  constructor Requested
  units : Nat
  tools : Maybe ProcessBudget
  checked : Bool
  improve : Bool
  debug : Bool
  thin : Bool
  rules : List String
  providers : List String
  artifact : EmitKind
  programName : String
  delivery : Delivery
  0 binding : CommandOrigin

||| Exact compatibility between a closed `KernelConstruction` and its requested
||| `KernelOrder`. Dense requirements stay specific to `ConstructDenseProduct`.
public export
kernelOrderMatchesSpec : KernelConstruction -> KernelOrder -> Bool
kernelOrderMatchesSpec (ConstructDenseProduct _ _ _ _ _ _ law _) (Rows _ (CPUMatrix _ _)) = True
kernelOrderMatchesSpec (ConstructDenseProduct _ _ _ _ _ _ law _) (Grid _ (ReqMatrixFixed _) g) = g == law
kernelOrderMatchesSpec (ConstructDenseProduct _ _ _ _ _ _ law _) (Grid _ ReqElement g) = g == law
kernelOrderMatchesSpec (ConstructRowScale _ _ _ _ _ _ _) (Rows _ CPUArray) = True
kernelOrderMatchesSpec (ConstructRowScale _ _ _ _ _ _ _) (Grid _ ReqElement g) = g == fpContractStrict
kernelOrderMatchesSpec (ConstructRowSum _ _ _ _ _ _ fp _ _) (Rows _ CPUArray) = True
kernelOrderMatchesSpec (ConstructRowSum _ _ _ _ _ _ fp _ _) (Grid _ ReqElement g) = g == fp
kernelOrderMatchesSpec (ConstructRowSum _ _ _ _ _ _ fp _ _) (Grid _ ReqWarpReduce g) = g == fp
kernelOrderMatchesSpec (ConstructRowSum _ _ _ _ _ _ fp _ _) (Grid _ ReqGroupReduce g) = g == fp
kernelOrderMatchesSpec (ConstructWeightedRows _ _ _) (Rows _ CPUArray) = True
kernelOrderMatchesSpec (ConstructWeightedRows _ _ _) (Grid _ ReqElement g) = g == fpContractStrict
kernelOrderMatchesSpec (ConstructWeightedRows _ _ _) (Grid _ ReqWarpReduce g) = g == fpContractStrict
kernelOrderMatchesSpec (ConstructWeightedRows _ _ _) (Grid _ ReqGroupReduce g) = g == fpContractStrict
kernelOrderMatchesSpec _ _ = False

||| Exact structural Core-term decoders for the four closed
||| `KernelConstruction` constructors and `KernelOrder`. No catch-alls,
||| no `show`-based matching, and no `generalKernel` / `Incoming` route.
modPathMatches : List String -> Name -> Maybe String
modPathMatches want nm = do
  (ns, leaf) <- splitLeaf nm
  guard (reverse (map (.text) ns) == want)
  Just leaf.text

matchConApp : List String -> String -> ClosedTerm -> Maybe (List ClosedTerm)
matchConApp modPath ctor tm = case unwindApp (stripWrap tm) of
  (Ref _ (DataCon _ _) nm, args) => do
    leaf <- modPathMatches modPath nm
    guard (leaf == ctor)
    Just args
  _ => Nothing

decodeEnum : List String -> List (String, a) -> ClosedTerm -> Maybe a
decodeEnum modPath table tm = case stripWrap tm of
  Ref _ (DataCon _ _) nm => modPathMatches modPath nm >>= (`lookup` table)
  _ => Nothing

||| Structurally recursive directly on `ClosedTerm` (never calls `stripWrap`
||| before recurring on `As` or `DCS`).
decodeNatTerm : ClosedTerm -> Maybe Nat
decodeNatTerm (As _ _ _ p) = decodeNatTerm p
decodeNatTerm (PrimVal _ (BI i)) = if i >= 0 then Just (cast i) else Nothing
decodeNatTerm (App _ (Ref _ Func f) (PrimVal _ (BI i))) =
  case naturalOperationNamed f of
    Just OfInteger => if i >= 0 then Just (cast i) else Nothing
    _ => Nothing
decodeNatTerm (Ref _ (DataCon _ _) cn) =
  case classifyDataCon cn of
    Just DCZ => Just Z
    _ => Nothing
decodeNatTerm (App _ (Ref _ (DataCon _ _) cn) arg) =
  case classifyDataCon cn of
    Just DCS => S <$> decodeNatTerm arg
    _ => Nothing
decodeNatTerm _ = Nothing

decodeBoolTerm : ClosedTerm -> Maybe Bool
decodeBoolTerm tm = case stripWrap tm of
  Ref _ (DataCon _ _) cn => case classifyDataCon cn of
    Just DCFalse => Just False
    Just DCTrue  => Just True
    _ => Nothing
  _ => Nothing

decodeStrTerm : ClosedTerm -> Maybe String
decodeStrTerm tm = case stripWrap tm of
  PrimVal _ (Str s) => Just s
  _ => Nothing

decodeBits64Term : ClosedTerm -> Maybe Bits64
decodeBits64Term tm = case stripWrap tm of
  PrimVal _ (B64 w) => Just w
  _ => Nothing

decodeFpContract : ClosedTerm -> Maybe FpContract
decodeFpContract tm = case stripWrap tm of
  Ref _ Func nm => do
    leaf <- modPathMatches ["UOp", "Op"] nm
    guard (leaf == "fpContractStrict")
    Just fpContractStrict
  t => do
    [a, b, c, d, e] <- matchConApp ["UOp", "Op"] "MkFpContract" t | _ => Nothing
    [| MkFpContract (decodeBoolTerm a) (decodeBoolTerm b) (decodeBoolTerm c)
                    (decodeBoolTerm d) (decodeBoolTerm e) |]

decodeRowExtent : ClosedTerm -> Maybe RowExtent
decodeRowExtent tm =
  case matchConApp ["UOp", "Schedule", "Apply"] "FixedRows" tm of
    Just [m] => FixedRows <$> decodeNatTerm m
    _ => case matchConApp ["UOp", "Schedule", "Apply"] "ArgumentRows" tm of
      Just [] => Just ArgumentRows
      _ => Nothing

decodeDensePrec : ClosedTerm -> Maybe DensePrec
decodeDensePrec = decodeEnum ["UOp", "Schedule", "Apply"]
  [ ("PrecF32",             PrecF32)
  , ("PrecF16F32",          PrecF16F32)
  , ("PrecF16",             PrecF16)
  , ("PrecBF16F32",         PrecBF16F32)
  , ("PrecBF16ViaF16F32",   PrecBF16ViaF16F32)
  , ("PrecF16F32CastF16",   PrecF16F32CastF16)
  , ("PrecBF16F32CastBF16", PrecBF16F32CastBF16)
  ]

decodeRhsLayout : ClosedTerm -> Maybe RhsLayout
decodeRhsLayout tm =
  case matchConApp ["UOp", "Schedule", "Apply"] "RhsNormal" tm of
    Just [] => Just RhsNormal
    _ => case matchConApp ["UOp", "Schedule", "Apply"] "RhsTransposed" tm of
      Just [] => Just RhsTransposed
      _ => case matchConApp ["UOp", "Schedule", "Apply"] "RhsBlockedN" tm of
        Just [bnTm, _] => do
          bn <- decodeNatTerm bnTm
          case decEq (isPow2Block bn) True of
            Yes validBn => Just (RhsBlockedN bn {validBn})
            No _ => Nothing
        _ => Nothing

decodeRowResultSpec : ClosedTerm -> Maybe RowResultSpec
decodeRowResultSpec tm =
  case matchConApp ["UOp", "Schedule", "Apply"] "RawRowOut" tm of
    Just [] => Just RawRowOut
    _ => case matchConApp ["UOp", "Schedule", "Apply"] "ScaledRowOut" tm of
      Just [b] => ScaledRowOut <$> decodeBits64Term b
      _ => case matchConApp ["UOp", "Schedule", "Apply"] "BothRowOut" tm of
        Just [b] => BothRowOut <$> decodeBits64Term b
        _ => Nothing

decodeKernelConstruction : ClosedTerm -> Maybe KernelConstruction
decodeKernelConstruction tm =
  case matchConApp ["UOp", "Schedule", "Apply"] "ConstructDenseProduct" tm of
    Just [nm, rows, cols, inner, prec, layout, law, seed] =>
      [| ConstructDenseProduct (decodeStrTerm nm) (decodeRowExtent rows)
                               (decodeNatTerm cols) (decodeNatTerm inner)
                               (decodeDensePrec prec) (decodeRhsLayout layout)
                               (decodeFpContract law) (decodeBits64Term seed) |]
    _ => case matchConApp ["UOp", "Schedule", "Apply"] "ConstructRowScale" tm of
      Just [nm, rows, cols, rs, cs, off, bits] =>
        [| ConstructRowScale (decodeStrTerm nm) (decodeRowExtent rows)
                             (decodeNatTerm cols) (decodeNatTerm rs)
                             (decodeNatTerm cs) (decodeNatTerm off)
                             (decodeBits64Term bits) |]
      _ => case matchConApp ["UOp", "Schedule", "Apply"] "ConstructRowSum" tm of
        Just [nm, rows, cols, rs, cs, off, law, bits, res] =>
          [| ConstructRowSum (decodeStrTerm nm) (decodeRowExtent rows)
                             (decodeNatTerm cols) (decodeNatTerm rs)
                             (decodeNatTerm cs) (decodeNatTerm off)
                             (decodeFpContract law) (decodeBits64Term bits)
                             (decodeRowResultSpec res) |]
        _ => case matchConApp ["UOp", "Schedule", "Apply"] "ConstructWeightedRows" tm of
          Just [nm, rows, bits] =>
            [| ConstructWeightedRows (decodeStrTerm nm) (decodeRowExtent rows) (decodeBits64Term bits) |]
          _ => Nothing

decodeCpuProfile : ClosedTerm -> Maybe CpuProfileId
decodeCpuProfile tm =
  let tp = ["UOp", "TargetProofs"]
      mac = decodeEnum tp [("MacHost", MacHost), ("MacM1", MacM1), ("MacM2", MacM2),
                           ("MacM3", MacM3), ("MacM4", MacM4), ("MacM5", MacM5), ("MacM6", MacM6)]
      ios = decodeEnum tp [("IosIPad", IosIPad), ("IosIPhone18Pro", IosIPhone18Pro)]
      arm = decodeEnum tp [("Arm64Linux4K", Arm64Linux4K), ("Arm64Linux16K", Arm64Linux16K)]
      x86 = decodeEnum tp [("Zen3", Zen3), ("Zen4", Zen4), ("Zen5", Zen5)]
      sp = ["UOp", "Schedule", "Spec"]
  in case matchConApp sp "CpuMac" tm of
    Just [t] => CpuMac <$> mac t
    _ => case matchConApp sp "CpuIos" tm of
      Just [t] => CpuIos <$> ios t
      _ => case matchConApp sp "CpuArm64" tm of
        Just [t] => CpuArm64 <$> arm t
        _ => case matchConApp sp "CpuX86" tm of
          Just [t] => CpuX86 <$> x86 t
          _ => Nothing

decodeCpuRequest : ClosedTerm -> Maybe CpuRequest
decodeCpuRequest tm =
  case matchConApp ["UOp", "Schedule", "Spec"] "CPUArray" tm of
    Just [] => Just CPUArray
    _ => case matchConApp ["UOp", "Schedule", "Spec"] "CPUMatrix" tm of
      Just [m, n] => [| CPUMatrix (decodeNatTerm m) (decodeNatTerm n) |]
      _ => Nothing

decodeGpuProfile : ClosedTerm -> Maybe GpuProfileId
decodeGpuProfile tm =
  let gp = ["Array", "Gpu"]
      apple = decodeEnum gp [("Apple10", Apple10), ("Apple11", Apple11)]
      bw = decodeEnum gp [("Sm100a", Sm100a), ("Sm103a", Sm103a)]
      metal = \t => case matchConApp gp "MetalM2" t of
        Just [] => Just MetalM2
        _ => case matchConApp gp "MetalFamily" t of
          Just [f] => MetalFamily <$> apple f
          _ => Nothing
      ptx = \t => case matchConApp gp "PtxSm86" t of
        Just [] => Just PtxSm86
        _ => case matchConApp gp "PtxBlackwell" t of
          Just [a] => PtxBlackwell <$> bw a
          _ => Nothing
  in case matchConApp gp "ProfMetal" tm of
    Just [m] => ProfMetal <$> metal m
    _ => case matchConApp gp "ProfPtx" tm of
      Just [p] => ProfPtx <$> ptx p
      _ => Nothing

decodeSchedule : ClosedTerm -> Maybe ContractionSchedule
decodeSchedule tm = do
  [tm', tn', tk', sgm, sgn, tx, ty, sl, sr, pad, stg, swz, dyn, tmem, clu, spk, kind, sh] <-
    matchConApp ["UOp", "Schedule", "Spec"] "MkContractionSchedule" tm | _ => Nothing
  tk <- decodeEnum ["UOp", "Schedule", "Spec"]
          [ ("TileScalarExact",      TileScalarExact)
          , ("TileSimdgroupMma",     TileSimdgroupMma)
          , ("TileMetal4Coop",       TileMetal4Coop)
          , ("TileAmpereMma",        TileAmpereMma)
          , ("TileBlackwellTcgen05", TileBlackwellTcgen05)
          , ("TileCpuRegBlock",      TileCpuRegBlock)
          ] kind
  [| MkContractionSchedule
      (decodeNatTerm tm') (decodeNatTerm tn') (decodeNatTerm tk')
      (decodeNatTerm sgm) (decodeNatTerm sgn)
      (decodeNatTerm tx) (decodeNatTerm ty)
      (decodeBoolTerm sl) (decodeBoolTerm sr)
      (decodeNatTerm pad) (decodeNatTerm stg)
      (decodeBoolTerm swz) (decodeBoolTerm dyn)
      (decodeNatTerm tmem) (decodeNatTerm clu)
      (decodeNatTerm spk) (pure tk) (decodeNatTerm sh) |]

decodePlanRequest : (p : GpuProfileId) -> ClosedTerm -> Maybe (PlanRequest p)
decodePlanRequest p tm =
  let sp = ["UOp", "Schedule", "Spec"]
      profOk : ClosedTerm -> Maybe ()
      profOk pTm = case stripWrap pTm of
        Erased _ _ => Just ()
        _ => guard (decodeGpuProfile pTm == Just p)
  in case matchConApp sp "ReqElement" tm of
    Just [pTm] => profOk pTm >> Just ReqElement
    _ => case matchConApp sp "ReqWarpReduce" tm of
      Just [pTm] => profOk pTm >> Just ReqWarpReduce
      _ => case matchConApp sp "ReqGroupReduce" tm of
        Just [pTm, _] => do
          profOk pTm
          case decEq (gpuBackend p) BackendMetal of
            Yes isMetal => Just (ReqGroupReduce {isMetal})
            No _ => Nothing
        _ => case matchConApp sp "ReqMatrixFixed" tm of
          Just [pTm, schedTm] => profOk pTm >> (ReqMatrixFixed <$> decodeSchedule schedTm)
          _ => Nothing

decodeKernelOrder : ClosedTerm -> Maybe KernelOrder
decodeKernelOrder tm =
  case matchConApp ["UOp", "Schedule", "Spec"] "Rows" tm of
    Just [c, r] => [| Rows (decodeCpuProfile c) (decodeCpuRequest r) |]
    _ => case matchConApp ["UOp", "Schedule", "Spec"] "Grid" tm of
      Just [pTm, reqTm, lawTm] => do
        p <- decodeGpuProfile pTm
        req <- decodePlanRequest p reqTm
        law <- decodeFpContract lawTm
        Just (Grid p req law)
      _ => Nothing

||| Sole closed case-tree extractor producing `(KernelConstruction, KernelOrder)`
||| strictly from a nullary `STerm _ (MkPair spec ord)` declaration body.
public export
extractKernelTree : CaseTree Scope.empty -> Maybe (KernelConstruction, KernelOrder)
extractKernelTree (STerm _ rhs) = case matchConApp ["Builtin"] "MkPair" rhs of
  Just [_, _, specTm, ordTm] => [| MkPair (decodeKernelConstruction specTm) (decodeKernelOrder ordTm) |]
  _ => Nothing
extractKernelTree _ = Nothing

-- Exact structural equality helpers for KernelConstruction / KernelOrder.
0 eqUnique : {0 x, y : a} -> (p, q : x = y) -> p = q
eqUnique Refl Refl = Refl

decBy : {0 a, b : Type} -> (k : a -> b) -> (dec : (x, y : b) -> Dec (x = y)) ->
        (0 inj : {0 u, v : a} -> k u = k v -> u = v) -> (u, v : a) -> Dec (u = v)
decBy k dec inj u v = case dec (k u) (k v) of
  Yes eq => Yes (inj eq)
  No neq => No (\eq => neq (cong k eq))

decEqRowExtent : (a, b : RowExtent) -> Dec (a = b)
decEqRowExtent = decBy (\case ArgumentRows => Nothing; FixedRows m => Just m) decEq
  (\case {u = ArgumentRows} {v = ArgumentRows} Refl => Refl
         {u = FixedRows _}  {v = FixedRows _}  Refl => Refl)

densePrecTag : DensePrec -> Bits8
densePrecTag PrecF32 = 0; densePrecTag PrecF16F32 = 1; densePrecTag PrecF16 = 2
densePrecTag PrecBF16F32 = 3; densePrecTag PrecBF16ViaF16F32 = 4
densePrecTag PrecF16F32CastF16 = 5; densePrecTag PrecBF16F32CastBF16 = 6

decEqDensePrec : (a, b : DensePrec) -> Dec (a = b)
decEqDensePrec = decBy densePrecTag decEq
  (\case {u = PrecF32} {v = PrecF32} Refl => Refl
         {u = PrecF16F32} {v = PrecF16F32} Refl => Refl
         {u = PrecF16} {v = PrecF16} Refl => Refl
         {u = PrecBF16F32} {v = PrecBF16F32} Refl => Refl
         {u = PrecBF16ViaF16F32} {v = PrecBF16ViaF16F32} Refl => Refl
         {u = PrecF16F32CastF16} {v = PrecF16F32CastF16} Refl => Refl
         {u = PrecBF16F32CastBF16} {v = PrecBF16F32CastBF16} Refl => Refl)

rhsLayoutKey : RhsLayout -> Either Bool Nat
rhsLayoutKey RhsNormal       = Left False
rhsLayoutKey RhsTransposed   = Left True
rhsLayoutKey (RhsBlockedN n) = Right n

decEqRhsLayout : (a, b : RhsLayout) -> Dec (a = b)
decEqRhsLayout = decBy rhsLayoutKey decEq
  (\case {u = RhsNormal} {v = RhsNormal} Refl => Refl
         {u = RhsTransposed} {v = RhsTransposed} Refl => Refl
         {u = RhsBlockedN _ {validBn = v1}} {v = RhsBlockedN _ {validBn = v2}} Refl => rewrite eqUnique v1 v2 in Refl)

fpKey : FpContract -> (Bool, Bool, Bool, Bool, Bool)
fpKey (MkFpContract a b c d e) = (a, b, c, d, e)

decEqFpContract : (a, b : FpContract) -> Dec (a = b)
decEqFpContract = decBy fpKey decEq
  (\case {u = MkFpContract {}} {v = MkFpContract {}} Refl => Refl)

rowResKey : RowResultSpec -> Either () (Bool, Bits64)
rowResKey RawRowOut        = Left ()
rowResKey (ScaledRowOut b) = Right (False, b)
rowResKey (BothRowOut b)   = Right (True, b)

decEqRowResultSpec : (a, b : RowResultSpec) -> Dec (a = b)
decEqRowResultSpec = decBy rowResKey decEq
  (\case {u = RawRowOut} {v = RawRowOut} Refl => Refl
         {u = ScaledRowOut _} {v = ScaledRowOut _} Refl => Refl
         {u = BothRowOut _} {v = BothRowOut _} Refl => Refl)

rowExtKey : RowExtent -> Maybe Nat
rowExtKey ArgumentRows  = Nothing
rowExtKey (FixedRows m) = Just m

public export
decEqKernelConstruction : (a, b : KernelConstruction) -> Dec (a = b)
decEqKernelConstruction = decBy key decEq
  (\case
    {u = ConstructDenseProduct _ _ _ _ _ l1 _ _} {v = ConstructDenseProduct _ _ _ _ _ l2 _ _} eq =>
      case (l1, l2, eq) of
        (RhsNormal, RhsNormal, Refl) => Refl
        (RhsTransposed, RhsTransposed, Refl) => Refl
        (RhsBlockedN _ {validBn = v1}, RhsBlockedN _ {validBn = v2}, Refl) => rewrite eqUnique v1 v2 in Refl
    {u = ConstructRowScale {}} {v = ConstructRowScale {}} Refl => Refl
    {u = ConstructRowSum {}} {v = ConstructRowSum {}} Refl => Refl
    {u = ConstructWeightedRows {}} {v = ConstructWeightedRows {}} Refl => Refl)
  where
    key : KernelConstruction -> Either
            (Either (String, Maybe Nat, Nat, Nat, Bits8, Either Bool Nat, (Bool, Bool, Bool, Bool, Bool), Bits64)
                    (String, Maybe Nat, Nat, Nat, Nat, Nat, Bits64))
            (Either (String, Maybe Nat, Nat, Nat, Nat, Nat, (Bool, Bool, Bool, Bool, Bool), Bits64, Either () (Bool, Bits64))
                    (String, Maybe Nat, Bits64))
    key (ConstructDenseProduct n r c k p l f s) = Left (Left (n, rowExtKey r, c, k, densePrecTag p, rhsLayoutKey l, fpKey f, s))
    key (ConstructRowScale n r c rs cs o b) = Left (Right (n, rowExtKey r, c, rs, cs, o, b))
    key (ConstructRowSum n r c rs cs o f b res) = Right (Left (n, rowExtKey r, c, rs, cs, o, fpKey f, b, rowResKey res))
    key (ConstructWeightedRows n r b) = Right (Right (n, rowExtKey r, b))

decEqCpuProfile : (a, b : CpuProfileId) -> Dec (a = b)
decEqCpuProfile = decBy cpuConcreteTarget decEq
  (\case {u = CpuMac _} {v = CpuMac _} Refl => Refl
         {u = CpuIos _} {v = CpuIos _} Refl => Refl
         {u = CpuArm64 _} {v = CpuArm64 _} Refl => Refl
         {u = CpuX86 _} {v = CpuX86 _} Refl => Refl)

cpuReqKey : CpuRequest -> Maybe (Nat, Nat)
cpuReqKey CPUArray        = Nothing
cpuReqKey (CPUMatrix m n) = Just (m, n)

decEqCpuRequest : (a, b : CpuRequest) -> Dec (a = b)
decEqCpuRequest = decBy cpuReqKey decEq
  (\case {u = CPUArray} {v = CPUArray} Refl => Refl
         {u = CPUMatrix _ _} {v = CPUMatrix _ _} Refl => Refl)

schedKey : ContractionSchedule ->
           ((Nat, Nat, Nat, Nat, Nat, Nat, Nat),
            (Bool, Bool, Nat, Nat, Bool, Bool),
            (Nat, Nat, Nat, ContractionTileKind, Nat))
schedKey s =
  ((s.tileM, s.tileN, s.tileK, s.sgM, s.sgN, s.threadsX, s.threadsY),
   (s.stageLhsSmem, s.stageRhsSmem, s.smemPadElems, s.pipelineStages, s.useXorSwizzle, s.dynamicSharedOptIn),
   (s.tmemCols, s.clusterBlocks, s.splitK, s.tileKind, s.sharedBytes))

DecEq ContractionTileKind where
  decEq = decBy tileKindCode decEq
    (\case {u = TileScalarExact} {v = TileScalarExact} Refl => Refl
           {u = TileSimdgroupMma} {v = TileSimdgroupMma} Refl => Refl
           {u = TileMetal4Coop} {v = TileMetal4Coop} Refl => Refl
           {u = TileAmpereMma} {v = TileAmpereMma} Refl => Refl
           {u = TileBlackwellTcgen05} {v = TileBlackwellTcgen05} Refl => Refl
           {u = TileCpuRegBlock} {v = TileCpuRegBlock} Refl => Refl)

DecEq ContractionSchedule where
  decEq = decBy schedKey decEq
    (\case {u = MkContractionSchedule {}} {v = MkContractionSchedule {}} Refl => Refl)

decEqPlanRequest : {0 p : GpuProfileId} -> (a, b : PlanRequest p) -> Dec (a = b)
decEqPlanRequest = decBy key decEq
  (\case
    {u = ReqElement} {v = ReqElement} Refl => Refl
    {u = ReqWarpReduce} {v = ReqWarpReduce} Refl => Refl
    {u = ReqGroupReduce {isMetal = m1}} {v = ReqGroupReduce {isMetal = m2}} Refl => rewrite eqUnique m1 m2 in Refl
    {u = ReqMatrixFixed _} {v = ReqMatrixFixed _} Refl => Refl)
  where
    key : PlanRequest p -> Either (Either () ()) (Maybe ContractionSchedule)
    key ReqElement         = Left (Left ())
    key ReqWarpReduce      = Left (Right ())
    key ReqGroupReduce     = Right Nothing
    key (ReqMatrixFixed s) = Right (Just s)

public export
decEqKernelOrder : (a, b : KernelOrder) -> Dec (a = b)
decEqKernelOrder (Rows c1 r1) (Rows c2 r2) = case (decEqCpuProfile c1 c2, decEqCpuRequest r1 r2) of
  (Yes Refl, Yes Refl) => Yes Refl
  (No neq, _) => No (\case Refl => neq Refl)
  (_, No neq) => No (\case Refl => neq Refl)
decEqKernelOrder (Grid p1 r1 f1) (Grid p2 r2 f2) = case decEq p1 p2 of
  No neq => No (\case Refl => neq Refl)
  Yes Refl => case (decEqPlanRequest r1 r2, decEqFpContract f1 f2) of
    (Yes Refl, Yes Refl) => Yes Refl
    (No neq, _) => No (\case Refl => neq Refl)
    (_, No neq) => No (\case Refl => neq Refl)
decEqKernelOrder (Rows _ _) (Grid _ _ _) = No (\case Refl impossible)
decEqKernelOrder (Grid _ _ _) (Rows _ _) = No (\case Refl impossible)

||| Sealed proof connecting a checked declaration and occurrence site to a
||| concrete `KernelConstruction` and `KernelOrder`. Private constructor only:
||| neither an unrelated `Declaration`, a unit-returning source, nor
||| `generalKernel` can manufacture provenance.
export
data KernelProvenance : (0 world : CheckedWorld) -> (0 gd : GlobalDef) ->
                        (0 owner : Declaration world gd) -> KernelSite ->
                        (spec : KernelConstruction) -> (ord : KernelOrder) -> Type where
  DerivedFromDecl : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
                    {0 owner : Declaration world gd} -> {0 site : KernelSite} ->
                    {0 spec : KernelConstruction} -> {0 ord : KernelOrder} ->
                    {0 meta : PMDefInfo} -> {0 source : Body Scope.empty} ->
                    {0 rawTree : CaseTree Scope.empty} ->
                    (0 pm : gd.definition = PMDef meta Scope.empty source) ->
                    (0 raw : TreeOf source rawTree) ->
                    (0 extracted : extractKernelTree rawTree = Just (spec, ord)) ->
                    (0 siteLoc : site.loc = fcToLoc gd.location) ->
                    KernelProvenance world gd owner site spec ord

||| Sealed origin witness required by `admitKernel`.
export
data KernelOrigin : (0 world : CheckedWorld) -> (0 gd : GlobalDef) ->
                    (0 owner : Declaration world gd) -> KernelSite ->
                    (spec : KernelConstruction) -> (ord : KernelOrder) -> Type where
  OriginIssued : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
                 {0 owner : Declaration world gd} -> {0 site : KernelSite} ->
                 {0 spec : KernelConstruction} -> {0 ord : KernelOrder} ->
                 (0 localRoot : (producerModule owner == worldRoot world) = True) ->
                 (0 ck : ConstructedKernel spec) ->
                 (0 orderOk : kernelOrderMatchesSpec spec ord = True) ->
                 (0 siteProducer : site.producer = (show (producerModule owner), toWordsLE (producerKey owner))) ->
                 (0 derived : KernelProvenance world gd owner site spec ord) ->
                 KernelOrigin world gd owner site spec ord

checkLibraryContract : ImageKind -> List1 FnGraph -> Either AdmitError ()
checkLibraryContract ProgramImage _ = Right ()
checkLibraryContract (LibraryImage contract) entryFns = do
  (ops, _) <- mapFst (ErrInvalidContract . show) (decodeRelease contract)
  mapFst (ErrInvalidContract . show) (verifyExportOrder ops (forget entryFns))

checkOk : (r : Either e a) -> (e -> FrontErr) -> Either FrontErr (Subset a (\v => r = Right v))
checkOk (Left err) f = Left (f err)
checkOk (Right x)  _ = Right (Element x Builtin.Refl)

checkTrue : (b : Bool) -> FrontErr -> Either FrontErr (Proven (b = True))
checkTrue True  _   = Right (Because Builtin.Refl)
checkTrue False err = Left err

checkNonEmpty : (xs : List a) -> FrontErr -> Either FrontErr (Subset (List1 a) (\vs => xs = forget vs))
checkNonEmpty []        err = Left err
checkNonEmpty (x :: xs) _   = Right (Element (x ::: xs) Builtin.Refl)

-- Only Front.Lower can issue a source. A linked module alone establishes
-- nothing about its producer. Never retain the checker context in a plan.
namespace Lower
  public export
  data Adapters : ImageKind -> Type where
    RunAction : Adapters ProgramImage
    Operations : (List ClosHandle, Ty) -> List (FnInfo, List ClosHandle, Ty) -> Adapters (LibraryImage contract)

  public export executes : ImageKind -> Bool
  executes ProgramImage = True
  executes (LibraryImage _) = False

  public export attached : List BuiltBody -> Adapters image -> Type
  attached workers RunAction = ()
  attached workers (Operations _ more) = All (\op => Any (\w => bodyInfo w = fst op) workers) more

  finish : FC -> List ClosHandle -> UOpId -> List UOpId -> FnBuilder -> Either FrontErr BuiltBody
  finish _ [] value [] b = mapFst (ErrInternal (builderFnName b) . Misbuilt . show) (finishRoot (YieldValue value, b))
  finish _ [] _ _ b = Left (ErrInternal (builderFnName b) Misfit)
  finish fc (h :: rest) value args b = do
    let (xs, more) = splitAt (length h.argParams) args
    (next, b1) <- mapFst (\err => refuse RefType fc (show err)
                       "ensure closure application supplies the exact parameter arity") (emitApplyHandle h value xs b)
    finish fc rest next more b1

  -- The first call takes its signature from the completed root itself.
  -- A library also applies any remaining closure groups inside the ABI.
  export wrap : FC -> BuiltBody -> Adapters image -> Bound Functions -> Either FrontErr (List1 BuiltBody, Bound Functions)
  wrap fc worker RunAction start = do
    let (self, end) = allot start
        (_, b) = initFnBuilder (MkFnInfo self ("entry_" ++ show self) [] TUnit)
        info = bodyInfo worker
    (value, b1) <- emitCall (fcToLoc fc) info [] b
    let (result, b2) = case info.retTy of TUnit => (value, b1); _ => emitConst CUnit b1
    pure (!(finish fc [] result [] b2) ::: [], end)
  wrap fc worker (Operations first more) start = go start (bodyInfo worker, first) more
    where
      go : Bound Functions -> (FnInfo, List ClosHandle, Ty) -> List (FnInfo, List ClosHandle, Ty) ->
           Either FrontErr (List1 BuiltBody, Bound Functions)
      go bound (info, groups, ret) rest = do
        let (self, end) = allot bound
            params = map (\(t, _) => (t, Owned)) (info.paramTys ++ concatMap (.argParams) groups)
            (args, b) = initFnBuilder (MkFnInfo self ("entry_" ++ show self) params ret)
            (direct, trailing) = splitAt (length info.paramTys) args
        (value, b1) <- emitCall (fcToLoc fc) info direct b
        top <- finish fc groups value trailing b1
        case rest of
          [] => Right (top ::: [], end)
          x :: xs => mapFst (List1.cons top) <$> go end x xs

  export
  data Admission : CheckedWorld -> ImageKind -> VerifiedModule PhPreDefunc imports -> Interpretation -> Type where
    Issued : {0 gd : GlobalDef} -> (0 owner : Declaration world gd) ->
             (0 localRoot : (producerModule owner == worldRoot world) = True) ->
             (0 fromWorld : facts.producers = producerKeys world) ->
             (0 noKernel : facts.kernelOrigin = Nothing) ->
             (0 worker : BuiltBody) -> (0 source : Specialized owner (executes image) worker) ->
             (0 others : List BuiltBody) -> (0 workers : All (Accounted world) (worker :: others)) ->
             (0 plan : Adapters image) -> (0 targets : attached (worker :: others) plan) ->
             (0 start : Bound Functions) -> (0 workersInBound : all (\b => within start (bodyGraph b).fnId) (worker :: others) = True) ->
             (0 wrappers : List1 BuiltBody) -> (0 raw : UIRModule) ->
             (0 wrapped : wrap gd.location worker plan start = Right (wrappers, raw.nextFn)) ->
             (0 selected : raw.roots = map (\w => (bodyGraph w).fnId) wrappers) ->
             (0 bodies : List BuiltBody) -> (0 listed : bodies = worker :: (others ++ forget wrappers)) ->
             (0 exact : raw.fns = assembled bodies) ->
             (0 place : FnId -> Either WireError FnId) ->
             (0 numbering : numbered raw = Right (checked.mod, place)) ->
             (0 labels : distinctLabels checked.mod.fns = Right ()) ->
             (0 entryFns : List1 FnGraph) ->
             (0 entries : imageEntries image checked.mod.roots Prelude.Basics.id (\fn => find (\f => f.fnId == fn) checked.mod.fns) = Right entryFns) ->
             (0 contractOk : checkLibraryContract image entryFns = Right ()) ->
             (0 sites : placements place bodies = Right facts.uses) -> Admission world image checked facts
    KernelIssued : {0 gd : GlobalDef} ->
                   (0 owner : Declaration world gd) ->
                   (0 localRoot : (producerModule owner == worldRoot world) = True) ->
                   (0 site : KernelSite) ->
                   (0 fromWorld : facts.producers = producerKeys world) ->
                   (0 nonEmpty : isNil facts.producers = False) ->
                   (0 spec : KernelConstruction) ->
                   (0 ord : KernelOrder) ->
                   (0 ck : ConstructedKernel spec) ->
                   (0 origin : KernelOrigin world gd owner site spec ord) ->
                   (0 exact : checked.mod = kernelModule (sourceGraph (constructKernel spec)) []) ->
                   (0 labels : distinctLabels checked.mod.fns = Right ()) ->
                   (0 siteRecorded : facts.kernelOrigin = Just site) ->
                   Admission world ProgramImage checked facts

  export
  0 admissionProducers : Admission world image checked facts -> facts.producers = producerKeys world
  admissionProducers (Issued _ _ fromWorld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = fromWorld
  admissionProducers (KernelIssued _ _ _ fromWorld _ _ _ _ _ _ _ _) = fromWorld

  export
  data SourceGraph : (0 hw : HwTarget) -> (0 imports : RustRegistry) -> Type where
    Translated : {0 world : CheckedWorld} -> Execution hw imports -> (image : ImageKind) -> String ->
                 (checked : VerifiedModule PhPreDefunc imports) -> (facts : Interpretation) ->
                 (0 issued : Admission world image checked facts) -> SourceGraph hw imports

  export 0 (.checkedIn) : SourceGraph hw imports -> CheckedWorld
  (.checkedIn) (Translated {world} _ _ _ _ _ _) = world
  export (.intent) : SourceGraph hw imports -> Execution hw imports
  (.intent) (Translated intent _ _ _ _ _) = intent
  export (.product) : SourceGraph hw imports -> ImageKind
  (.product) (Translated _ image _ _ _ _) = image
  export (.origin) : SourceGraph hw imports -> String
  (.origin) (Translated _ _ path _ _ _) = path
  export (.input) : SourceGraph hw imports -> VerifiedModule PhPreDefunc imports
  (.input) (Translated _ _ _ graph _ _) = graph
  export (.interpretation) : SourceGraph hw imports -> Interpretation
  (.interpretation) (Translated _ _ _ _ facts _) = facts

  ||| Dependent result matching `UOp.Emit.Driver.Translation i w` without
  ||| importing `Driver`. Carries erased intent and world equalities from the
  ||| single construction site.
  public export 0
  AdmittedSource : (0 hw : HwTarget) -> (0 imports : RustRegistry) ->
                   (0 intent : Execution hw imports) -> (0 world : CheckedWorld) -> Type
  AdmittedSource hw imports intent world =
    Subset (SourceGraph hw imports) (\src => (src.intent = intent, src.checkedIn = world))

  ||| Dependent result for a source-issued constructed kernel binding graph,
  ||| `EmitKernel` artifact, intent, and checked world together.
  public export 0
  AdmittedKernel : (0 ord : KernelOrder) -> (0 spec : KernelConstruction) ->
                   (0 intent : Execution (kernelHardware ord) UOp.ExtSym.noImports) ->
                   (0 world : CheckedWorld) -> Type
  AdmittedKernel ord spec intent world =
    Subset (SourceGraph (kernelHardware ord) UOp.ExtSym.noImports)
           (\src => ((src.input.mod = kernelModule (sourceGraph (constructKernel spec)) [],
                      src.intent.artifact = EmitKernel (constructKernel spec) ord),
                     (src.intent = intent, src.checkedIn = world)))

  ||| Project ordered producer closure, ordered roots, and per-site carrier
  ||| accounting for downstream pass pipelines.
  export
  programAccount : SourceGraph hw imports -> ProgramAccount
  programAccount src =
    let facts = src.interpretation
        toSite = \(fn, outcome) =>
          let (_, r, ord, u) = carrierSite outcome
          in MkSiteAccount fn r ord u outcome
    in MkProgramAccount facts.producers src.input.mod.roots (map toSite facts.uses)

  ||| Sealed admission constructor verifying worker reservation bounds, dense
  ||| numbering, distinct linker labels, ordered roots, and (for libraries)
  ||| IDRC export table order & arity. Returns `AdmittedSource` directly.
  export
  admitTranslation : {0 gd : GlobalDef} -> {0 hw : HwTarget} ->
                     (imports : RustRegistry) ->
                     (world : CheckedWorld) -> (intent : Execution hw imports) ->
                     (image : ImageKind) -> (path : String) ->
                     (0 owner : Declaration world gd) ->
                     (0 localRoot : (producerModule owner == worldRoot world) = True) ->
                     (worker : BuiltBody) -> (0 source : Specialized owner (executes image) worker) ->
                     (others : List BuiltBody) -> (0 workers : All (Accounted world) (worker :: others)) ->
                     (plan : Adapters image) -> (0 targets : attached (worker :: others) plan) ->
                     (start : Bound Functions) -> (wrappers : List1 BuiltBody) ->
                     (bodies : List BuiltBody) -> (raw : UIRModule) ->
                     (0 made : wrap gd.location worker plan start = Right (wrappers, raw.nextFn)) ->
                     (0 selected : raw.roots = map (\w => (bodyGraph w).fnId) wrappers) ->
                     (0 listed : bodies = worker :: (others ++ forget wrappers)) ->
                     (0 exact : raw.fns = assembled bodies) ->
                     Either FrontErr (AdmittedSource hw imports intent world)
  admitTranslation imports world intent image path owner localRoot worker source others workers plan targets start wrappers bodies raw made selected listed exact = do
    Because workersInBound <- checkTrue (all (\b => within start (bodyGraph b).fnId) (worker :: others))
      (ErrInternal path (Unadmitted (ErrAdmitVerify (ErrUnissuedFunction (bodyGraph (fromMaybe worker (find (\b => not (within start (bodyGraph b).fnId)) (worker :: others)))).fnId))))
    Element (m, place) numEq <- checkOk (numbered raw) (ErrInternal path . Misbuilt . show)
    Element linked _ <- checkOk (checkLinked PhPreDefunc imports m) (ErrInternal path . Unadmitted . ErrAdmitVerify)
    Element () labels <- checkOk (distinctLabels m.fns) (ErrInternal path . Unadmitted)
    Element entryFns entries <- checkOk (imageEntries image m.roots Prelude.Basics.id (\fn => find (\f => f.fnId == fn) m.fns)) (ErrInternal path . Unadmitted)
    Element () contractOk <- checkOk (checkLibraryContract image entryFns) (ErrInternal path . Unadmitted)
    Element uses sites <- checkOk (placements place bodies) (ErrInternal path . Misbuilt . show)
    Right (Element (Translated {world} intent image path (MkVerifiedModule m linked)
      (Interpreted (producerKeys world) uses Nothing)
      (Issued owner localRoot Builtin.Refl Builtin.Refl worker source others workers plan targets start workersInBound
              wrappers raw made selected bodies listed exact place numEq labels
              entryFns entries contractOk sites))
      (Builtin.Refl, Builtin.Refl))

  ||| Construction- and origin-indexed kernel admission covering all 4 closed
  ||| `KernelConstruction` constructors. Requires a sealed `KernelOrigin`.
  export
  admitKernel : (world : CheckedWorld) ->
                {0 gd : GlobalDef} ->
                (0 owner : Declaration world gd) ->
                (0 localRoot : (producerModule owner == worldRoot world) = True) ->
                (site : KernelSite) ->
                (spec : KernelConstruction) ->
                (ord : KernelOrder) ->
                (ck : ConstructedKernel spec) ->
                (0 provenance : KernelOrigin world gd owner site spec ord) ->
                (intent : Execution (kernelHardware ord) UOp.ExtSym.noImports) ->
                (0 intentEq : intent.artifact = EmitKernel (constructKernel spec) ord) ->
                (path : String) ->
                Either FrontErr (AdmittedKernel ord spec intent world)
  admitKernel world owner localRoot site spec ord ck provenance intent intentEq path = do
    Element (p ::: ps) prodEq <- checkNonEmpty (producerKeys world)
      (ErrInternal path (Unadmitted (ErrKernelOrigin "empty checked world producer closure")))
    Element () labels <- checkOk (distinctLabels (kernelModule (sourceGraph (constructKernel spec)) []).fns) (ErrInternal path . Unadmitted)
    Element linked _ <- checkOk (checkLinked PhPreDefunc UOp.ExtSym.noImports (kernelModule (sourceGraph (constructKernel spec)) [])) (ErrInternal path . Unadmitted . ErrAdmitVerify)
    Right (Element (Translated {world} intent ProgramImage path
      (MkVerifiedModule (kernelModule (sourceGraph (constructKernel spec)) []) linked)
      (Interpreted (p :: ps) [] (Just site))
      (KernelIssued owner localRoot site (sym prodEq) Builtin.Refl spec ord ck provenance Builtin.Refl labels Builtin.Refl))
      ((Builtin.Refl, intentEq), (Builtin.Refl, Builtin.Refl)))

  ||| Pure total sealed origin issuer operating directly on an authenticated
  ||| `TreeOf source rawTree`. Refuses non-local declarations, non-kernel or
  ||| unit-returning trees, rejected constructions, and mismatched orders.
  export
  deriveKernelOriginFromTree :
    (world : CheckedWorld) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (ordinal : Nat) ->
    {0 meta : PMDefInfo} ->
    {0 source : Body Scope.empty} ->
    (0 pm : gd.definition = PMDef meta Scope.empty source) ->
    (rawTree : CaseTree Scope.empty) ->
    (0 raw : TreeOf source rawTree) ->
    (path : String) ->
    Either FrontErr
      (ord : KernelOrder ** spec : KernelConstruction ** site : KernelSite **
       ((producerModule owner == worldRoot world) = True,
        ConstructedKernel spec,
        KernelOrigin world gd owner site spec ord))
  deriveKernelOriginFromTree world owner ordinal pm rawTree raw path = do
    Because localRoot <- checkTrue (producerModule owner == worldRoot world)
      (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel declaration does not belong to root module")))
    Element (spec, ord) extEq <- case extractKernelTree rawTree of
      Nothing => Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration body is not a closed (KernelConstruction, KernelOrder) pair")))
      Just pair => case decEq (extractKernelTree rawTree) (Just pair) of
        Yes eq => Right (Element pair eq)
        No _   => Left (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel extraction mismatch")))
    ck <- mapFst (ErrInternal path . Unadmitted . ErrKernelOrigin . show) (constructClaimed spec)
    Because orderOk <- checkTrue (kernelOrderMatchesSpec spec ord)
      (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel order disagrees with construction contract")))
    let def = declarationDef owner
        site = MkKernelSite (fcToLoc def.location) ordinal (show (producerModule owner), toWordsLE (producerKey owner))
        0 siteLoc : site.loc = fcToLoc gd.location
        siteLoc = cong (\d => fcToLoc d.location) (declarationDefEq owner)
        0 prov : KernelProvenance world gd owner site spec ord
        prov = DerivedFromDecl pm raw extEq siteLoc
        origin : KernelOrigin world gd owner site spec ord
        origin = OriginIssued localRoot ck orderOk Builtin.Refl prov
    Right (ord ** spec ** site ** (localRoot, ck, origin))

  ||| Sole Core issuer deriving a sealed `KernelOrigin` from a checked world's
  ||| actual `PMDef _ [] source` declaration body via `Core.Context.readTreeOf`.
  export
  deriveKernelOrigin :
    (world : CheckedWorld) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (ordinal : Nat) ->
    (path : String) ->
    Core (Either FrontErr
      (ord : KernelOrder ** spec : KernelConstruction ** site : KernelSite **
       ((producerModule owner == worldRoot world) = True,
        ConstructedKernel spec,
        KernelOrigin world gd owner site spec ord)))
  deriveKernelOrigin world owner ordinal path = go (declarationDef owner).definition Refl
    where
      go : (d : Def) -> (0 defEq : (declarationDef owner).definition = d) ->
           Core (Either FrontErr
             (ord : KernelOrder ** spec : KernelConstruction ** site : KernelSite **
              ((producerModule owner == worldRoot world) = True,
               ConstructedKernel spec,
               KernelOrigin world gd owner site spec ord)))
      go (PMDef meta [] source) defEq = do
        Element rawTree raw <- readTreeOf source
        let 0 pm : gd.definition = PMDef meta [] source
            pm = trans (cong (.definition) (sym (declarationDefEq owner))) defEq
        pure (deriveKernelOriginFromTree world owner ordinal pm rawTree raw path)
      go _ _ = pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel declaration must be a nullary pattern-matching definition"))))

  ||| End-to-end sealed declaration derivation and admission matching A8's
  ||| `UOp.Schedule.Contraction` / `Array.Device` contract.
  export
  deriveAndAdmitKernel :
    (world : CheckedWorld) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (ordinal : Nat) ->
    (mkIntent : (ord : KernelOrder) -> (spec : KernelConstruction) ->
                Subset (Execution (kernelHardware ord) UOp.ExtSym.noImports)
                       (\intent => intent.artifact = EmitKernel (constructKernel spec) ord)) ->
    (path : String) ->
    Core (Either FrontErr
      (ord : KernelOrder ** spec : KernelConstruction **
       intent : Execution (kernelHardware ord) UOp.ExtSym.noImports **
       (ck : ConstructedKernel spec ** AdmittedKernel ord spec intent world)))
  deriveAndAdmitKernel world owner ordinal mkIntent path = do
    Right (ord ** spec ** site ** (localRoot, ck, origin)) <- deriveKernelOrigin world owner ordinal path
      | Left err => pure (Left err)
    let Element intent intentEq = mkIntent ord spec
    case admitKernel world owner localRoot site spec ord ck origin intent intentEq path of
      Left err => pure (Left err)
      Right admitted => pure (Right (ord ** spec ** intent ** (ck ** admitted)))

  ||| Exact-match issuer for `Array.Device.sourcesFromAdmitted`: rejects
  ||| swapped same-signature declarations, swapped target/order, or
  ||| unit-returning sources before admission.
  export
  deriveAndAdmitExactKernel :
    (world : CheckedWorld) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (ordinal : Nat) ->
    (ord : KernelOrder) ->
    (spec : KernelConstruction) ->
    (intent : Execution (kernelHardware ord) UOp.ExtSym.noImports) ->
    (0 intentEq : intent.artifact = EmitKernel (constructKernel spec) ord) ->
    (path : String) ->
    Core (Either FrontErr (AdmittedKernel ord spec intent world))
  deriveAndAdmitExactKernel world owner ordinal ord spec intent intentEq path = do
    Right (foundOrd ** foundSpec ** site ** (localRoot, ck, origin)) <- deriveKernelOrigin world owner ordinal path
      | Left err => pure (Left err)
    case (decEqKernelOrder foundOrd ord, decEqKernelConstruction foundSpec spec) of
      (Yes Refl, Yes Refl) => pure (admitKernel world owner localRoot site spec ord ck origin intent intentEq path)
      (No _, _) => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration kernel order differs from requested order"))))
      (_, No _) => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration kernel construction differs from requested spec"))))
