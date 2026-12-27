-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Front

import Algebra
import Data.DPair
import Data.List
import Data.List1
import Data.List.Quantifiers
import Data.Maybe
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Naturals
import Core.Options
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

||| Exact singleton occurrence site derived strictly from the checked
||| declaration. Callers cannot supply an arbitrary ordinal or location.
public export
kernelSiteOf : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
               (owner : Declaration world gd) -> KernelSite
kernelSiteOf owner =
  MkKernelSite (fcToLoc (declarationDef owner).location) 0
               (show (producerModule owner), toWordsLE (producerKey owner))

record AuthCon where
  constructor MkAuthCon
  cName  : Name
  cTag   : Int
  cArity : Nat

record BaseAuth where
  constructor MkBaseAuth
  tyPair       : Name
  tyKC         : Name
  tyKO         : Name
  cMkPair      : AuthCon
  cFalse       : AuthCon
  cTrue        : AuthCon
  cZ           : AuthCon
  cS           : AuthCon
  cMkFp        : AuthCon
  strictFpName : Maybe Name

record ApplyPrecAuth where
  constructor MkApplyPrecAuth
  cFixedRows    : AuthCon
  cArgRows      : AuthCon
  cPrecF32      : AuthCon
  cPrecF16F32   : AuthCon
  cPrecF16      : AuthCon
  cPrecBF16F32  : AuthCon
  cPrecBF16Via  : AuthCon
  cPrecF16Cast  : AuthCon
  cPrecBF16Cast : AuthCon

record ApplyCtorAuth where
  constructor MkApplyCtorAuth
  cRhsNormal     : AuthCon
  cRhsTransposed : AuthCon
  cRhsBlockedN   : AuthCon
  cRawOut        : AuthCon
  cScaledOut     : AuthCon
  cBothOut       : AuthCon
  cDenseProd     : AuthCon
  cRowScale      : AuthCon
  cRowSum        : AuthCon
  cWeightedRows  : AuthCon

record TargetsMacAuth where
  constructor MkTargetsMacAuth
  cMacHost : AuthCon
  cMacM1   : AuthCon
  cMacM2   : AuthCon
  cMacM3   : AuthCon
  cMacM4   : AuthCon
  cMacM5   : AuthCon
  cMacM6   : AuthCon

record TargetsOtherAuth where
  constructor MkTargetsOtherAuth
  cIosIPad        : AuthCon
  cIosIPhone18Pro : AuthCon
  cArm4K          : AuthCon
  cArm16K         : AuthCon
  cZen3           : AuthCon
  cZen4           : AuthCon
  cZen5           : AuthCon

record GpuAuth where
  constructor MkGpuAuth
  cApple10   : AuthCon
  cApple11   : AuthCon
  cSm100a    : AuthCon
  cSm103a    : AuthCon
  cMetalM2   : AuthCon
  cMetalFam  : AuthCon
  cPtxSm86   : AuthCon
  cPtxBW     : AuthCon
  cProfMetal : AuthCon
  cProfPtx   : AuthCon

record SpecBaseAuth where
  constructor MkSpecBaseAuth
  cCpuMac    : AuthCon
  cCpuIos    : AuthCon
  cCpuArm64  : AuthCon
  cCpuX86    : AuthCon
  cCPUArray  : AuthCon
  cCPUMatrix : AuthCon
  cRows      : AuthCon
  cGrid      : AuthCon

record SpecSchedAuth where
  constructor MkSpecSchedAuth
  cTileScalar : AuthCon
  cTileSimd   : AuthCon
  cTileM4     : AuthCon
  cTileAmpere : AuthCon
  cTileBW     : AuthCon
  cTileCpu    : AuthCon
  cMkSched    : AuthCon
  cReqElem    : AuthCon
  cReqWarp    : AuthCon
  cReqGroup   : AuthCon
  cReqFixed   : AuthCon

record AuthTable where
  constructor MkAuthTable
  producerDigests : List (String, Digest)
  base            : BaseAuth
  appPrec         : ApplyPrecAuth
  appCtor         : ApplyCtorAuth
  tgtMac          : TargetsMacAuth
  tgtOth          : TargetsOtherAuth
  gpu             : GpuAuth
  spcBase         : SpecBaseAuth
  spcSched        : SpecSchedAuth

||| Sealed symbol table resolved strictly from installed-package producers in
||| `CheckedWorld` (`InPackage pkg` + `moduleDeclarations`), checked once per
||| world with no circular caller-supplied `KernelProducers`.
export
data KernelEnv : (0 world : CheckedWorld) -> Type where
  MkKernelEnv : {0 world : CheckedWorld} -> (table : AuthTable) -> KernelEnv world

||| The 5 authenticated compiler/GPU producer module digests captured when
||| `KernelEnv world` was resolved.
export
envProducerDigests : KernelEnv world -> List (String, Digest)
envProducerDigests (MkKernelEnv tbl) = tbl.producerDigests

matchAuthCon : AuthCon -> ClosedTerm -> Maybe (List ClosedTerm)
matchAuthCon c tm = case unwindApp (stripWrap tm) of
  (Ref _ (DataCon tag ar) nm, args) =>
    if nm == c.cName && tag == c.cTag && ar == c.cArity
      then Just args
      else Nothing
  _ => Nothing

matchAuthEnum : List (AuthCon, a) -> ClosedTerm -> Maybe a
matchAuthEnum [] _ = Nothing
matchAuthEnum ((c, v) :: rest) tm = case matchAuthCon c tm of
  Just [] => Just v
  _       => matchAuthEnum rest tm

||| Structurally recursive directly on `ClosedTerm` using authenticated `Z`/`S`.
decodeNatTerm : BaseAuth -> ClosedTerm -> Maybe Nat
decodeNatTerm tbl (As _ _ _ p) = decodeNatTerm tbl p
decodeNatTerm _   (PrimVal _ (BI i)) = if i >= 0 then Just (cast i) else Nothing
decodeNatTerm _   (App _ (Ref _ Func f) (PrimVal _ (BI i))) =
  case naturalOperationNamed f of
    Just OfInteger => if i >= 0 then Just (cast i) else Nothing
    _ => Nothing
decodeNatTerm tbl (Ref _ (DataCon tag ar) cn) =
  if cn == tbl.cZ.cName && tag == tbl.cZ.cTag && ar == tbl.cZ.cArity then Just Z else Nothing
decodeNatTerm tbl (App _ (Ref _ (DataCon tag ar) cn) arg) =
  if cn == tbl.cS.cName && tag == tbl.cS.cTag && ar == tbl.cS.cArity
    then S <$> decodeNatTerm tbl arg
    else Nothing
decodeNatTerm _   _ = Nothing

decodeBoolTerm : BaseAuth -> ClosedTerm -> Maybe Bool
decodeBoolTerm tbl = matchAuthEnum [(tbl.cFalse, False), (tbl.cTrue, True)]

decodeStrTerm : ClosedTerm -> Maybe String
decodeStrTerm tm = case stripWrap tm of
  PrimVal _ (Str s) => Just s
  _ => Nothing

decodeBits64Term : ClosedTerm -> Maybe Bits64
decodeBits64Term tm = case stripWrap tm of
  PrimVal _ (B64 w) => Just w
  _ => Nothing

decodeFpLit : AuthCon -> AuthCon -> AuthCon -> ClosedTerm -> Maybe FpContract
decodeFpLit cFalse cTrue cMkFp tm = do
  [a, b, c, d, e] <- matchAuthCon cMkFp tm | _ => Nothing
  let bOf = matchAuthEnum [(cFalse, False), (cTrue, True)]
  [| MkFpContract (bOf a) (bOf b) (bOf c) (bOf d) (bOf e) |]

decodeFpContract : BaseAuth -> ClosedTerm -> Maybe FpContract
decodeFpContract tbl tm = case stripWrap tm of
  Ref _ Func nm => case tbl.strictFpName of
    Just strictNm => if nm == strictNm then Just fpContractStrict else Nothing
    Nothing       => Nothing
  t => decodeFpLit tbl.cFalse tbl.cTrue tbl.cMkFp t

decodeRowExtent : AuthTable -> ClosedTerm -> Maybe RowExtent
decodeRowExtent tbl tm =
  case matchAuthCon tbl.appPrec.cFixedRows tm of
    Just [m] => FixedRows <$> decodeNatTerm tbl.base m
    _ => case matchAuthCon tbl.appPrec.cArgRows tm of
      Just [] => Just ArgumentRows
      _ => Nothing

decodeDensePrec : ApplyPrecAuth -> ClosedTerm -> Maybe DensePrec
decodeDensePrec a = matchAuthEnum
  [ (a.cPrecF32,      PrecF32)
  , (a.cPrecF16F32,   PrecF16F32)
  , (a.cPrecF16,      PrecF16)
  , (a.cPrecBF16F32,  PrecBF16F32)
  , (a.cPrecBF16Via,  PrecBF16ViaF16F32)
  , (a.cPrecF16Cast,  PrecF16F32CastF16)
  , (a.cPrecBF16Cast, PrecBF16F32CastBF16)
  ]

decodeRhsLayout : AuthTable -> ClosedTerm -> Maybe RhsLayout
decodeRhsLayout tbl tm =
  case matchAuthCon tbl.appCtor.cRhsNormal tm of
    Just [] => Just RhsNormal
    _ => case matchAuthCon tbl.appCtor.cRhsTransposed tm of
      Just [] => Just RhsTransposed
      _ => case matchAuthCon tbl.appCtor.cRhsBlockedN tm of
        Just [bnTm, _] => do
          bn <- decodeNatTerm tbl.base bnTm
          case decEq (isPow2Block bn) True of
            Yes validBn => Just (RhsBlockedN bn {validBn})
            No _ => Nothing
        _ => Nothing

decodeRowResultSpec : ApplyCtorAuth -> ClosedTerm -> Maybe RowResultSpec
decodeRowResultSpec a tm =
  case matchAuthCon a.cRawOut tm of
    Just [] => Just RawRowOut
    _ => case matchAuthCon a.cScaledOut tm of
      Just [b] => ScaledRowOut <$> decodeBits64Term b
      _ => case matchAuthCon a.cBothOut tm of
        Just [b] => BothRowOut <$> decodeBits64Term b
        _ => Nothing

decodeKernelConstruction : AuthTable -> ClosedTerm -> Maybe KernelConstruction
decodeKernelConstruction tbl tm =
  case matchAuthCon tbl.appCtor.cDenseProd tm of
    Just [nm, rows, cols, inner, prec, layout, law, seed] =>
      [| ConstructDenseProduct (decodeStrTerm nm) (decodeRowExtent tbl rows)
                               (decodeNatTerm tbl.base cols) (decodeNatTerm tbl.base inner)
                               (decodeDensePrec tbl.appPrec prec) (decodeRhsLayout tbl layout)
                               (decodeFpContract tbl.base law) (decodeBits64Term seed) |]
    _ => case matchAuthCon tbl.appCtor.cRowScale tm of
      Just [nm, rows, cols, rs, cs, off, bits] =>
        [| ConstructRowScale (decodeStrTerm nm) (decodeRowExtent tbl rows)
                             (decodeNatTerm tbl.base cols) (decodeNatTerm tbl.base rs)
                             (decodeNatTerm tbl.base cs) (decodeNatTerm tbl.base off)
                             (decodeBits64Term bits) |]
      _ => case matchAuthCon tbl.appCtor.cRowSum tm of
        Just [nm, rows, cols, rs, cs, off, law, bits, res] =>
          [| ConstructRowSum (decodeStrTerm nm) (decodeRowExtent tbl rows)
                             (decodeNatTerm tbl.base cols) (decodeNatTerm tbl.base rs)
                             (decodeNatTerm tbl.base cs) (decodeNatTerm tbl.base off)
                             (decodeFpContract tbl.base law) (decodeBits64Term bits)
                             (decodeRowResultSpec tbl.appCtor res) |]
        _ => case matchAuthCon tbl.appCtor.cWeightedRows tm of
          Just [nm, rows, bits] =>
            [| ConstructWeightedRows (decodeStrTerm nm) (decodeRowExtent tbl rows) (decodeBits64Term bits) |]
          _ => Nothing

decodeCpuProfile : AuthTable -> ClosedTerm -> Maybe CpuProfileId
decodeCpuProfile tbl tm =
  let tm1 = tbl.tgtMac
      to1 = tbl.tgtOth
      mac = matchAuthEnum [(tm1.cMacHost, MacHost), (tm1.cMacM1, MacM1), (tm1.cMacM2, MacM2),
                           (tm1.cMacM3, MacM3), (tm1.cMacM4, MacM4), (tm1.cMacM5, MacM5), (tm1.cMacM6, MacM6)]
      ios = matchAuthEnum [(to1.cIosIPad, IosIPad), (to1.cIosIPhone18Pro, IosIPhone18Pro)]
      arm = matchAuthEnum [(to1.cArm4K, Arm64Linux4K), (to1.cArm16K, Arm64Linux16K)]
      x86 = matchAuthEnum [(to1.cZen3, Zen3), (to1.cZen4, Zen4), (to1.cZen5, Zen5)]
  in case matchAuthCon tbl.spcBase.cCpuMac tm of
    Just [t] => CpuMac <$> mac t
    _ => case matchAuthCon tbl.spcBase.cCpuIos tm of
      Just [t] => CpuIos <$> ios t
      _ => case matchAuthCon tbl.spcBase.cCpuArm64 tm of
        Just [t] => CpuArm64 <$> arm t
        _ => case matchAuthCon tbl.spcBase.cCpuX86 tm of
          Just [t] => CpuX86 <$> x86 t
          _ => Nothing

decodeCpuRequest : AuthTable -> ClosedTerm -> Maybe CpuRequest
decodeCpuRequest tbl tm =
  case matchAuthCon tbl.spcBase.cCPUArray tm of
    Just [] => Just CPUArray
    _ => case matchAuthCon tbl.spcBase.cCPUMatrix tm of
      Just [m, n] => [| CPUMatrix (decodeNatTerm tbl.base m) (decodeNatTerm tbl.base n) |]
      _ => Nothing

decodeGpuProfile : GpuAuth -> ClosedTerm -> Maybe GpuProfileId
decodeGpuProfile g tm =
  let apple = matchAuthEnum [(g.cApple10, Apple10), (g.cApple11, Apple11)]
      bw = matchAuthEnum [(g.cSm100a, Sm100a), (g.cSm103a, Sm103a)]
      metal = \t => case matchAuthCon g.cMetalM2 t of
        Just [] => Just MetalM2
        _ => case matchAuthCon g.cMetalFam t of
          Just [f] => MetalFamily <$> apple f
          _ => Nothing
      ptx = \t => case matchAuthCon g.cPtxSm86 t of
        Just [] => Just PtxSm86
        _ => case matchAuthCon g.cPtxBW t of
          Just [a] => PtxBlackwell <$> bw a
          _ => Nothing
  in case matchAuthCon g.cProfMetal tm of
    Just [m] => ProfMetal <$> metal m
    _ => case matchAuthCon g.cProfPtx tm of
      Just [p] => ProfPtx <$> ptx p
      _ => Nothing

decodeSchedule : AuthTable -> ClosedTerm -> Maybe ContractionSchedule
decodeSchedule tbl tm = do
  let sc = tbl.spcSched
      b  = tbl.base
  [tm', tn', tk', sgm, sgn, tx, ty, sl, sr, pad, stg, swz, dyn, tmem, clu, spk, kind, sh] <-
    matchAuthCon sc.cMkSched tm | _ => Nothing
  tk <- matchAuthEnum
          [ (sc.cTileScalar, TileScalarExact)
          , (sc.cTileSimd,   TileSimdgroupMma)
          , (sc.cTileM4,     TileMetal4Coop)
          , (sc.cTileAmpere, TileAmpereMma)
          , (sc.cTileBW,     TileBlackwellTcgen05)
          , (sc.cTileCpu,    TileCpuRegBlock)
          ] kind
  [| MkContractionSchedule
      (decodeNatTerm b tm') (decodeNatTerm b tn') (decodeNatTerm b tk')
      (decodeNatTerm b sgm) (decodeNatTerm b sgn)
      (decodeNatTerm b tx) (decodeNatTerm b ty)
      (decodeBoolTerm b sl) (decodeBoolTerm b sr)
      (decodeNatTerm b pad) (decodeNatTerm b stg)
      (decodeBoolTerm b swz) (decodeBoolTerm b dyn)
      (decodeNatTerm b tmem) (decodeNatTerm b clu)
      (decodeNatTerm b spk) (pure tk) (decodeNatTerm b sh) |]

decodePlanRequest : AuthTable -> (p : GpuProfileId) -> ClosedTerm -> Maybe (PlanRequest p)
decodePlanRequest tbl p tm =
  let sc = tbl.spcSched
      profOk : ClosedTerm -> Maybe ()
      profOk pTm = case stripWrap pTm of
        Erased _ _ => Just ()
        _ => if decodeGpuProfile tbl.gpu pTm == Just p then Just () else Nothing
  in case matchAuthCon sc.cReqElem tm of
    Just [pTm] => do profOk pTm; Just ReqElement
    _ => case matchAuthCon sc.cReqWarp tm of
      Just [pTm] => do profOk pTm; Just ReqWarpReduce
      _ => case matchAuthCon sc.cReqGroup tm of
        Just [pTm, _] => do
          profOk pTm
          case decEq (gpuBackend p) BackendMetal of
            Yes isMetal => Just (ReqGroupReduce {isMetal})
            No _ => Nothing
        _ => case matchAuthCon sc.cReqFixed tm of
          Just [pTm, schedTm] => do profOk pTm; ReqMatrixFixed <$> decodeSchedule tbl schedTm
          _ => Nothing

decodeKernelOrder : AuthTable -> ClosedTerm -> Maybe KernelOrder
decodeKernelOrder tbl tm =
  case matchAuthCon tbl.spcBase.cRows tm of
    Just [c, r] => [| Rows (decodeCpuProfile tbl c) (decodeCpuRequest tbl r) |]
    _ => case matchAuthCon tbl.spcBase.cGrid tm of
      Just [pTm, reqTm, lawTm] => do
        p <- decodeGpuProfile tbl.gpu pTm
        req <- decodePlanRequest tbl p reqTm
        law <- decodeFpContract tbl.base lawTm
        Just (Grid p req law)
      _ => Nothing

||| Verify a declaration's type is exactly `(KernelConstruction, KernelOrder)`
||| using the authenticated `TyCon` names resolved in `env`.
public export
checkKernelDeclType : KernelEnv world -> ClosedTerm -> Bool
checkKernelDeclType (MkKernelEnv tbl) tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon 2) pTy, [Ref _ (TyCon 0) kcTy, Ref _ (TyCon 0) koTy]) =>
    pTy == tbl.base.tyPair && kcTy == tbl.base.tyKC && koTy == tbl.base.tyKO
  _ => False

||| Extract `(KernelConstruction, KernelOrder)` from a leaf RHS term strictly
||| using the authenticated `CheckedWorld` constructor/function table.
public export
extractKernelTerm : KernelEnv world -> ClosedTerm -> Maybe (KernelConstruction, KernelOrder)
extractKernelTerm (MkKernelEnv tbl) rhs = case matchAuthCon tbl.base.cMkPair rhs of
  Just [_, _, specTm, ordTm] => [| MkPair (decodeKernelConstruction tbl specTm) (decodeKernelOrder tbl ordTm) |]
  _ => Nothing

-- Resolve all kernel schema symbols strictly from installed-package
-- `CheckedWorld` producer modules (unique match, non-root, `InPackage`
-- belonging to the authorized package list, plus optional digest pin).
findInstalledMod : (world : CheckedWorld) -> (wantSegs : List String) ->
                   (allowedPkgs : List String) -> (expectedKey : Maybe Digest) ->
                   (path : String) -> Either FrontErr (ModuleIdent, Digest)
findInstalledMod world wantSegs allowedPkgs expectedKey path =
  let modLabel = showSep "." wantSegs
      matches = filter (\(m, _, _) => reverse (map (.text) (unsafeUnfoldModuleIdent m)) == wantSegs) (worldProducers world) in
  case matches of
    [] => Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("missing producer module " ++ modLabel))))
    [(m, d, found)] =>
      if m == worldRoot world
        then Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("root module cannot impersonate producer " ++ modLabel))))
        else case found of
          InPackage pkg =>
            if elem pkg.name allowedPkgs
              then case expectedKey of
                Nothing => Right (m, d)
                Just want =>
                  if d == want then Right (m, d)
                  else Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("producer digest mismatch for " ++ modLabel))))
              else Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("producer " ++ modLabel ++ " came from unauthorized package " ++ pkg.name))))
          _ => Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("producer " ++ modLabel ++ " is not from an installed package"))))
    _ => Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("ambiguous producer module " ++ modLabel))))

findLeaf : ModuleIdent -> String -> List (gd : GlobalDef ** Declaration world gd) ->
           String -> Either FrontErr (gd : GlobalDef ** Declaration world gd)
findLeaf mod leaf decls path =
  let targetNs = miAsNamespace mod
      isMatch : (gd : GlobalDef ** Declaration world gd) -> Bool
      isMatch (_ ** d) = case declarationName d of
        NS ns (UN (Basic ident)) => ns == targetNs && ident.text == leaf
        _ => False
      hits = filter isMatch decls in
  case hits of
    [one] => Right one
    []    => Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("missing declaration " ++ show mod ++ "." ++ leaf))))
    _     => Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("ambiguous declaration " ++ show mod ++ "." ++ leaf))))

requireTyCon : ModuleIdent -> String -> List (gd : GlobalDef ** Declaration world gd) ->
               String -> Either FrontErr Name
requireTyCon mod leaf decls path = do
  (_ ** d) <- findLeaf mod leaf decls path
  case (declarationDef d).definition of
    TCon {} => Right (declarationName d)
    _ => Left (ErrInternal path (Unadmitted (ErrKernelOrigin (show mod ++ "." ++ leaf ++ " is not a TyCon"))))

||| Expected parameter shape checked against a resolved `DataCon`'s Pi-type
||| telescope before decoding any term. Catches same-name, same-tag, same-arity
||| producer installs whose field types or named record fields were reordered.
public export
data ExpectedArgTy
  = ArgStr
  | ArgB64
  | ArgTyCon Name
  | ArgTyAppAtVar Name Nat
  | ArgAnyErased

public export
record ExpectedParam where
  constructor MkExpectedParam
  wantName     : Maybe String
  wantExplicit : Bool
  wantQty      : RigCount
  wantTy       : ExpectedArgTy

epExp : ExpectedArgTy -> ExpectedParam
epExp = MkExpectedParam Nothing True top

epNamed : String -> ExpectedArgTy -> ExpectedParam
epNamed nm = MkExpectedParam (Just nm) True top

epImp : ExpectedArgTy -> ExpectedParam
epImp = MkExpectedParam Nothing False erased

matchPiInfo : Bool -> PiInfo (Term vs) -> Bool
matchPiInfo True  Explicit = True
matchPiInfo False Explicit = False
matchPiInfo False _        = True
matchPiInfo True  _        = False

matchBinderName : Maybe String -> Name -> Bool
matchBinderName Nothing     _                  = True
matchBinderName (Just want) (UN (Basic ident)) = ident.text == want
matchBinderName (Just _)    _                  = False

matchArgTy : ExpectedArgTy -> Term vs -> Bool
matchArgTy ArgAnyErased _ = True
matchArgTy ArgStr tm = case stripWrap tm of
  PrimVal _ (PrT StringType) => True
  _ => False
matchArgTy ArgB64 tm = case stripWrap tm of
  PrimVal _ (PrT Bits64Type) => True
  _ => False
matchArgTy (ArgTyCon want) tm = case stripWrap tm of
  Ref _ (TyCon _) nm => nm == want
  _ => False
matchArgTy (ArgTyAppAtVar want wantIdx) tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) nm, [arg]) => case stripWrap arg of
    Local _ _ idx _ => nm == want && idx == wantIdx
    _               => False
  _ => False

||| Verify a constructor's exact Pi-telescope: parameter count, explicitness,
||| quantity (`RigCount`), optional binder name (used for same-typed record
||| fields such as `MkFpContract` and `MkContractionSchedule`), field types
||| (including exact De Bruijn variable index for dependent fields such as
||| `Grid`'s `(p : GpuProfileId) -> PlanRequest p`), and return `TyCon` head.
public export
checkConSig : List ExpectedParam -> Name -> Term vs -> Bool
checkConSig [] wantRet tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) nm, _) => nm == wantRet
  _ => False
checkConSig (p :: ps) wantRet (Bind _ x (Pi _ q info argTy) scope) =
  matchPiInfo p.wantExplicit info
    && q == p.wantQty
    && matchBinderName p.wantName x
    && matchArgTy p.wantTy argTy
    && checkConSig ps wantRet scope
checkConSig _ _ _ = False

requireConSig : ModuleIdent -> String -> List ExpectedParam -> Name ->
                List (gd : GlobalDef ** Declaration world gd) ->
                String -> Either FrontErr AuthCon
requireConSig mod leaf params retTy decls path = do
  (_ ** d) <- findLeaf mod leaf decls path
  case (declarationDef d).definition of
    DCon tag ar _ =>
      if checkConSig params retTy (declarationDef d).type
        then Right (MkAuthCon (declarationName d) tag ar)
        else Left (ErrInternal path (Unadmitted (ErrKernelOrigin (show mod ++ "." ++ leaf ++ " constructor signature/field order mismatch"))))
    _ => Left (ErrInternal path (Unadmitted (ErrKernelOrigin (show mod ++ "." ++ leaf ++ " is not a DataCon"))))

record TyConAuth where
  constructor MkTyConAuth
  tyBool   : Name
  tyNat    : Name
  tyFp     : Name
  tyRowExt : Name
  tyPrec   : Name
  tyLayout : Name
  tyRowRes : Name
  tyKC     : Name

record SpecTyAuth where
  constructor MkSpecTyAuth
  tyMac    : Name
  tyIos    : Name
  tyArm    : Name
  tyX86    : Name
  tyApple  : Name
  tyBW     : Name
  tyMetal  : Name
  tyPtx    : Name
  tyGpu    : Name
  tyCpu    : Name
  tyCpuReq : Name
  tyTile   : Name
  tySched  : Name
  tyPlan   : Name
  tyKO     : Name

buildTyConAuth : ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                 ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                 ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                 ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                 String -> Either FrontErr TyConAuth
buildTyConAuth mPb dPb mPt dPt mOp dOp mAp dAp path = do
  tyBool   <- requireTyCon mPb "Bool" dPb path
  tyNat    <- requireTyCon mPt "Nat" dPt path
  tyFp     <- requireTyCon mOp "FpContract" dOp path
  tyRowExt <- requireTyCon mAp "RowExtent" dAp path
  tyPrec   <- requireTyCon mAp "DensePrec" dAp path
  tyLayout <- requireTyCon mAp "RhsLayout" dAp path
  tyRowRes <- requireTyCon mAp "RowResultSpec" dAp path
  tyKC     <- requireTyCon mAp "KernelConstruction" dAp path
  Right (MkTyConAuth tyBool tyNat tyFp tyRowExt tyPrec tyLayout tyRowRes tyKC)

buildSpecTyAuthA : ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                   ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                   ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                   String -> Either FrontErr (Name, Name, Name, Name, Name, Name, Name, Name, Name)
buildSpecTyAuthA mTp dTp mGp dGp mSp dSp path = do
  tyMac   <- requireTyCon mTp "MacTier" dTp path
  tyIos   <- requireTyCon mTp "IosTier" dTp path
  tyArm   <- requireTyCon mTp "Arm64LinuxTier" dTp path
  tyX86   <- requireTyCon mTp "X86Tier" dTp path
  tyApple <- requireTyCon mGp "AppleFamily" dGp path
  tyBW    <- requireTyCon mGp "BlackwellArch" dGp path
  tyMetal <- requireTyCon mGp "MetalTier" dGp path
  tyPtx   <- requireTyCon mGp "PtxTier" dGp path
  tyGpu   <- requireTyCon mGp "GpuProfileId" dGp path
  Right (tyMac, tyIos, tyArm, tyX86, tyApple, tyBW, tyMetal, tyPtx, tyGpu)

buildSpecTyAuth : ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                  ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                  ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                  String -> Either FrontErr SpecTyAuth
buildSpecTyAuth mTp dTp mGp dGp mSp dSp path = do
  (tyMac, tyIos, tyArm, tyX86, tyApple, tyBW, tyMetal, tyPtx, tyGpu) <- buildSpecTyAuthA mTp dTp mGp dGp mSp dSp path
  tyCpu    <- requireTyCon mSp "CpuProfileId" dSp path
  tyCpuReq <- requireTyCon mSp "CpuRequest" dSp path
  tyTile   <- requireTyCon mSp "ContractionTileKind" dSp path
  tySched  <- requireTyCon mSp "ContractionSchedule" dSp path
  tyPlan   <- requireTyCon mSp "PlanRequest" dSp path
  tyKO     <- requireTyCon mSp "KernelOrder" dSp path
  Right (MkSpecTyAuth tyMac tyIos tyArm tyX86 tyApple tyBW tyMetal tyPtx tyGpu tyCpu tyCpuReq tyTile tySched tyPlan tyKO)

resolveStrictFp : AuthCon -> AuthCon -> AuthCon -> ModuleIdent ->
                  List (gd : GlobalDef ** Declaration world gd) -> String ->
                  Core (Either FrontErr (Maybe Name))
resolveStrictFp cFalse cTrue cMkFp mod decls path =
  case findLeaf mod "fpContractStrict" decls path of
    Left _ => pure (Right Nothing)
    Right (_ ** d) => case (declarationDef d).definition of
      PMDef _ [] src => do
        Element raw _ <- readTreeOf src
        case raw of
          STerm _ body => case decodeFpLit cFalse cTrue cMkFp body of
            Just fp =>
              if fp == fpContractStrict
                then pure (Right (Just (declarationName d)))
                else pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "UOp.Op.fpContractStrict body is not strict"))))
            Nothing => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "UOp.Op.fpContractStrict body is unreadable"))))
          _ => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "UOp.Op.fpContractStrict must be a closed value"))))
      _ => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "UOp.Op.fpContractStrict must be a nullary PMDef"))))

buildBaseAuth : TyConAuth -> Name ->
                ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                String -> Core (Either FrontErr BaseAuth)
buildBaseAuth tcs tyKO mBi dBi mPb dPb mPt dPt mOp dOp path =
  case (do
    tyPair  <- requireTyCon mBi "Pair" dBi path
    cMkPair <- requireConSig mBi "MkPair" [epImp ArgAnyErased, epImp ArgAnyErased, epExp ArgAnyErased, epExp ArgAnyErased] tyPair dBi path
    cFalse  <- requireConSig mPb "False" [] tcs.tyBool dPb path
    cTrue   <- requireConSig mPb "True" [] tcs.tyBool dPb path
    cZ      <- requireConSig mPt "Z" [] tcs.tyNat dPt path
    cS      <- requireConSig mPt "S" [epExp (ArgTyCon tcs.tyNat)] tcs.tyNat dPt path
    cMkFp   <- requireConSig mOp "MkFpContract"
      [ epNamed "allowFma"         (ArgTyCon tcs.tyBool)
      , epNamed "allowReassoc"     (ArgTyCon tcs.tyBool)
      , epNamed "allowScaleFactor" (ArgTyCon tcs.tyBool)
      , epNamed "allowApproxMath"  (ArgTyCon tcs.tyBool)
      , epNamed "allowAccWiden"    (ArgTyCon tcs.tyBool)
      ] tcs.tyFp dOp path
    Right (MkBaseAuth tyPair tcs.tyKC tyKO cMkPair cFalse cTrue cZ cS cMkFp Nothing)) of
    Left err => pure (Left err)
    Right b => do
      Right strictFp <- resolveStrictFp b.cFalse b.cTrue b.cMkFp mOp dOp path
        | Left err => pure (Left err)
      pure (Right ({ strictFpName := strictFp } b))

buildApplyPrecAuth : TyConAuth -> ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                     String -> Either FrontErr ApplyPrecAuth
buildApplyPrecAuth tcs mAp dAp path = do
  cFixedRows    <- requireConSig mAp "FixedRows" [epExp (ArgTyCon tcs.tyNat)] tcs.tyRowExt dAp path
  cArgRows      <- requireConSig mAp "ArgumentRows" [] tcs.tyRowExt dAp path
  cPrecF32      <- requireConSig mAp "PrecF32" [] tcs.tyPrec dAp path
  cPrecF16F32   <- requireConSig mAp "PrecF16F32" [] tcs.tyPrec dAp path
  cPrecF16      <- requireConSig mAp "PrecF16" [] tcs.tyPrec dAp path
  cPrecBF16F32  <- requireConSig mAp "PrecBF16F32" [] tcs.tyPrec dAp path
  cPrecBF16Via  <- requireConSig mAp "PrecBF16ViaF16F32" [] tcs.tyPrec dAp path
  cPrecF16Cast  <- requireConSig mAp "PrecF16F32CastF16" [] tcs.tyPrec dAp path
  cPrecBF16Cast <- requireConSig mAp "PrecBF16F32CastBF16" [] tcs.tyPrec dAp path
  Right (MkApplyPrecAuth cFixedRows cArgRows cPrecF32 cPrecF16F32 cPrecF16 cPrecBF16F32 cPrecBF16Via cPrecF16Cast cPrecBF16Cast)

buildApplyCtorAuth : TyConAuth -> ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                     String -> Either FrontErr ApplyCtorAuth
buildApplyCtorAuth tcs mAp dAp path = do
  let tc = ArgTyCon
  cRhsNormal     <- requireConSig mAp "RhsNormal" [] tcs.tyLayout dAp path
  cRhsTransposed <- requireConSig mAp "RhsTransposed" [] tcs.tyLayout dAp path
  cRhsBlockedN   <- requireConSig mAp "RhsBlockedN" [epExp (tc tcs.tyNat), epImp ArgAnyErased] tcs.tyLayout dAp path
  cRawOut        <- requireConSig mAp "RawRowOut" [] tcs.tyRowRes dAp path
  cScaledOut     <- requireConSig mAp "ScaledRowOut" [epExp ArgB64] tcs.tyRowRes dAp path
  cBothOut       <- requireConSig mAp "BothRowOut" [epExp ArgB64] tcs.tyRowRes dAp path
  cDenseProd     <- requireConSig mAp "ConstructDenseProduct"
    [epExp ArgStr, epExp (tc tcs.tyRowExt), epExp (tc tcs.tyNat), epExp (tc tcs.tyNat),
     epExp (tc tcs.tyPrec), epExp (tc tcs.tyLayout), epExp (tc tcs.tyFp), epExp ArgB64] tcs.tyKC dAp path
  cRowScale      <- requireConSig mAp "ConstructRowScale"
    [epExp ArgStr, epExp (tc tcs.tyRowExt), epExp (tc tcs.tyNat), epExp (tc tcs.tyNat),
     epExp (tc tcs.tyNat), epExp (tc tcs.tyNat), epExp ArgB64] tcs.tyKC dAp path
  cRowSum        <- requireConSig mAp "ConstructRowSum"
    [epExp ArgStr, epExp (tc tcs.tyRowExt), epExp (tc tcs.tyNat), epExp (tc tcs.tyNat),
     epExp (tc tcs.tyNat), epExp (tc tcs.tyNat), epExp (tc tcs.tyFp), epExp ArgB64, epExp (tc tcs.tyRowRes)] tcs.tyKC dAp path
  cWeightedRows  <- requireConSig mAp "ConstructWeightedRows"
    [epExp ArgStr, epExp (tc tcs.tyRowExt), epExp ArgB64] tcs.tyKC dAp path
  Right (MkApplyCtorAuth cRhsNormal cRhsTransposed cRhsBlockedN cRawOut cScaledOut cBothOut cDenseProd cRowScale cRowSum cWeightedRows)

buildTargetsMacAuth : SpecTyAuth -> ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                      String -> Either FrontErr TargetsMacAuth
buildTargetsMacAuth st mTp dTp path = do
  cMacHost <- requireConSig mTp "MacHost" [] st.tyMac dTp path
  cMacM1   <- requireConSig mTp "MacM1" [] st.tyMac dTp path
  cMacM2   <- requireConSig mTp "MacM2" [] st.tyMac dTp path
  cMacM3   <- requireConSig mTp "MacM3" [] st.tyMac dTp path
  cMacM4   <- requireConSig mTp "MacM4" [] st.tyMac dTp path
  cMacM5   <- requireConSig mTp "MacM5" [] st.tyMac dTp path
  cMacM6   <- requireConSig mTp "MacM6" [] st.tyMac dTp path
  Right (MkTargetsMacAuth cMacHost cMacM1 cMacM2 cMacM3 cMacM4 cMacM5 cMacM6)

buildTargetsOtherAuth : SpecTyAuth -> ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                        String -> Either FrontErr TargetsOtherAuth
buildTargetsOtherAuth st mTp dTp path = do
  cIosIPad        <- requireConSig mTp "IosIPad" [] st.tyIos dTp path
  cIosIPhone18Pro <- requireConSig mTp "IosIPhone18Pro" [] st.tyIos dTp path
  cArm4K          <- requireConSig mTp "Arm64Linux4K" [] st.tyArm dTp path
  cArm16K         <- requireConSig mTp "Arm64Linux16K" [] st.tyArm dTp path
  cZen3           <- requireConSig mTp "Zen3" [] st.tyX86 dTp path
  cZen4           <- requireConSig mTp "Zen4" [] st.tyX86 dTp path
  cZen5           <- requireConSig mTp "Zen5" [] st.tyX86 dTp path
  Right (MkTargetsOtherAuth cIosIPad cIosIPhone18Pro cArm4K cArm16K cZen3 cZen4 cZen5)

buildGpuAuth : SpecTyAuth -> ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
               String -> Either FrontErr GpuAuth
buildGpuAuth st mGp dGp path = do
  let tc = ArgTyCon
  cApple10   <- requireConSig mGp "Apple10" [] st.tyApple dGp path
  cApple11   <- requireConSig mGp "Apple11" [] st.tyApple dGp path
  cSm100a    <- requireConSig mGp "Sm100a" [] st.tyBW dGp path
  cSm103a    <- requireConSig mGp "Sm103a" [] st.tyBW dGp path
  cMetalM2   <- requireConSig mGp "MetalM2" [] st.tyMetal dGp path
  cMetalFam  <- requireConSig mGp "MetalFamily" [epExp (tc st.tyApple)] st.tyMetal dGp path
  cPtxSm86   <- requireConSig mGp "PtxSm86" [] st.tyPtx dGp path
  cPtxBW     <- requireConSig mGp "PtxBlackwell" [epExp (tc st.tyBW)] st.tyPtx dGp path
  cProfMetal <- requireConSig mGp "ProfMetal" [epExp (tc st.tyMetal)] st.tyGpu dGp path
  cProfPtx   <- requireConSig mGp "ProfPtx" [epExp (tc st.tyPtx)] st.tyGpu dGp path
  Right (MkGpuAuth cApple10 cApple11 cSm100a cSm103a cMetalM2 cMetalFam cPtxSm86 cPtxBW cProfMetal cProfPtx)

buildSpecBaseAuth : TyConAuth -> SpecTyAuth -> ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                    String -> Either FrontErr SpecBaseAuth
buildSpecBaseAuth tcs st mSp dSp path = do
  let tc = ArgTyCon
  cCpuMac    <- requireConSig mSp "CpuMac" [epExp (tc st.tyMac)] st.tyCpu dSp path
  cCpuIos    <- requireConSig mSp "CpuIos" [epExp (tc st.tyIos)] st.tyCpu dSp path
  cCpuArm64  <- requireConSig mSp "CpuArm64" [epExp (tc st.tyArm)] st.tyCpu dSp path
  cCpuX86    <- requireConSig mSp "CpuX86" [epExp (tc st.tyX86)] st.tyCpu dSp path
  cCPUArray  <- requireConSig mSp "CPUArray" [] st.tyCpuReq dSp path
  cCPUMatrix <- requireConSig mSp "CPUMatrix" [epExp (tc tcs.tyNat), epExp (tc tcs.tyNat)] st.tyCpuReq dSp path
  cRows      <- requireConSig mSp "Rows" [epExp (tc st.tyCpu), epExp (tc st.tyCpuReq)] st.tyKO dSp path
  cGrid      <- requireConSig mSp "Grid" [epExp (tc st.tyGpu), epExp (ArgTyAppAtVar st.tyPlan 0), epExp (tc tcs.tyFp)] st.tyKO dSp path
  Right (MkSpecBaseAuth cCpuMac cCpuIos cCpuArm64 cCpuX86 cCPUArray cCPUMatrix cRows cGrid)

buildSpecSchedAuth : TyConAuth -> SpecTyAuth -> ModuleIdent -> List (gd : GlobalDef ** Declaration world gd) ->
                     String -> Either FrontErr SpecSchedAuth
buildSpecSchedAuth tcs st mSp dSp path = do
  let tc = ArgTyCon
  cTileScalar <- requireConSig mSp "TileScalarExact" [] st.tyTile dSp path
  cTileSimd   <- requireConSig mSp "TileSimdgroupMma" [] st.tyTile dSp path
  cTileM4     <- requireConSig mSp "TileMetal4Coop" [] st.tyTile dSp path
  cTileAmpere <- requireConSig mSp "TileAmpereMma" [] st.tyTile dSp path
  cTileBW     <- requireConSig mSp "TileBlackwellTcgen05" [] st.tyTile dSp path
  cTileCpu    <- requireConSig mSp "TileCpuRegBlock" [] st.tyTile dSp path
  cMkSched    <- requireConSig mSp "MkContractionSchedule"
    [ epNamed "tileM"              (tc tcs.tyNat)
    , epNamed "tileN"              (tc tcs.tyNat)
    , epNamed "tileK"              (tc tcs.tyNat)
    , epNamed "sgM"                (tc tcs.tyNat)
    , epNamed "sgN"                (tc tcs.tyNat)
    , epNamed "threadsX"           (tc tcs.tyNat)
    , epNamed "threadsY"           (tc tcs.tyNat)
    , epNamed "stageLhsSmem"       (tc tcs.tyBool)
    , epNamed "stageRhsSmem"       (tc tcs.tyBool)
    , epNamed "smemPadElems"       (tc tcs.tyNat)
    , epNamed "pipelineStages"     (tc tcs.tyNat)
    , epNamed "useXorSwizzle"      (tc tcs.tyBool)
    , epNamed "dynamicSharedOptIn" (tc tcs.tyBool)
    , epNamed "tmemCols"           (tc tcs.tyNat)
    , epNamed "clusterBlocks"      (tc tcs.tyNat)
    , epNamed "splitK"             (tc tcs.tyNat)
    , epNamed "tileKind"           (tc st.tyTile)
    , epNamed "sharedBytes"        (tc tcs.tyNat)
    ] st.tySched dSp path
  cReqElem    <- requireConSig mSp "ReqElement" [epImp (tc st.tyGpu)] st.tyPlan dSp path
  cReqWarp    <- requireConSig mSp "ReqWarpReduce" [epImp (tc st.tyGpu)] st.tyPlan dSp path
  cReqGroup   <- requireConSig mSp "ReqGroupReduce" [epImp (tc st.tyGpu), epImp ArgAnyErased] st.tyPlan dSp path
  cReqFixed   <- requireConSig mSp "ReqMatrixFixed" [epImp (tc st.tyGpu), epExp (tc st.tySched)] st.tyPlan dSp path
  Right (MkSpecSchedAuth cTileScalar cTileSimd cTileM4 cTileAmpere cTileBW cTileCpu cMkSched cReqElem cReqWarp cReqGroup cReqFixed)

||| Closed installed-package producer resolver checked once per `CheckedWorld`.
||| Rejects non-`InPackage` modules, unauthorized packages, root impersonation,
||| wrong `TyCon` heads, and same-name/same-tag/same-arity constructors whose
||| field types or named record fields were reordered.
export
resolveKernelEnv : (world : CheckedWorld) -> (path : String) ->
                   Core (Either FrontErr (KernelEnv world))
resolveKernelEnv world path = do
  let compilerPkgs = ["idris-llvm-uop", "idris-llvm-pipeline"]
  Right (mBi, _)    <- pure (findInstalledMod world ["Builtin"] ["prelude"] Nothing path)
    | Left e => pure (Left e)
  Right (mPb, _)    <- pure (findInstalledMod world ["Prelude", "Basics"] ["prelude"] Nothing path)
    | Left e => pure (Left e)
  Right (mPt, _)    <- pure (findInstalledMod world ["Prelude", "Types"] ["prelude"] Nothing path)
    | Left e => pure (Left e)
  Right (mOp, dOpK) <- pure (findInstalledMod world ["UOp", "Op"] compilerPkgs Nothing path)
    | Left e => pure (Left e)
  Right (mAp, dApK) <- pure (findInstalledMod world ["UOp", "Schedule", "Apply"] compilerPkgs Nothing path)
    | Left e => pure (Left e)
  Right (mTp, dTpK) <- pure (findInstalledMod world ["UOp", "TargetProofs"] compilerPkgs Nothing path)
    | Left e => pure (Left e)
  Right (mGp, dGpK) <- pure (findInstalledMod world ["Array", "Gpu"] ["idris-array"] Nothing path)
    | Left e => pure (Left e)
  Right (mSp, dSpK) <- pure (findInstalledMod world ["UOp", "Schedule", "Spec"] compilerPkgs Nothing path)
    | Left e => pure (Left e)
  dBi <- moduleDeclarations world mBi
  dPb <- moduleDeclarations world mPb
  dPt <- moduleDeclarations world mPt
  dOp <- moduleDeclarations world mOp
  dAp <- moduleDeclarations world mAp
  dTp <- moduleDeclarations world mTp
  dGp <- moduleDeclarations world mGp
  dSp <- moduleDeclarations world mSp
  Right tcs     <- pure (buildTyConAuth mPb dPb mPt dPt mOp dOp mAp dAp path) | Left e => pure (Left e)
  Right st      <- pure (buildSpecTyAuth mTp dTp mGp dGp mSp dSp path) | Left e => pure (Left e)
  Right base    <- buildBaseAuth tcs st.tyKO mBi dBi mPb dPb mPt dPt mOp dOp path
    | Left e => pure (Left e)
  Right appPrec <- pure (buildApplyPrecAuth tcs mAp dAp path) | Left e => pure (Left e)
  Right appCtor <- pure (buildApplyCtorAuth tcs mAp dAp path) | Left e => pure (Left e)
  Right tgtMac  <- pure (buildTargetsMacAuth st mTp dTp path) | Left e => pure (Left e)
  Right tgtOth  <- pure (buildTargetsOtherAuth st mTp dTp path) | Left e => pure (Left e)
  Right gpu     <- pure (buildGpuAuth st mGp dGp path) | Left e => pure (Left e)
  Right spcBase <- pure (buildSpecBaseAuth tcs st mSp dSp path) | Left e => pure (Left e)
  Right spcSch  <- pure (buildSpecSchedAuth tcs st mSp dSp path) | Left e => pure (Left e)
  let digests = [ ("UOp.Op", dOpK)
                , ("UOp.Schedule.Apply", dApK)
                , ("UOp.TargetProofs", dTpK)
                , ("Array.Gpu", dGpK)
                , ("UOp.Schedule.Spec", dSpK)
                ]
  pure (Right (MkKernelEnv (MkAuthTable digests base appPrec appCtor tgtMac tgtOth gpu spcBase spcSch)))

-- Exact flat structural equality helpers for KernelConstruction / KernelOrder.
-- Avoids large nested-tuple DecEq searches during elaboration.
0 eqUnique : {0 x, y : a} -> (p, q : x = y) -> p = q
eqUnique Refl Refl = Refl

dec2 : Dec (a1 = b1) -> Dec (a2 = b2) -> Dec ((a1, a2) = (b1, b2))
dec2 (Yes Refl) (Yes Refl) = Yes Refl
dec2 (No h)     _          = No (\case Refl => h Refl)
dec2 _          (No h)     = No (\case Refl => h Refl)

dec3 : Dec (a1 = b1) -> Dec (a2 = b2) -> Dec (a3 = b3) -> Dec ((a1, a2, a3) = (b1, b2, b3))
dec3 (Yes Refl) (Yes Refl) (Yes Refl) = Yes Refl
dec3 (No h)     _          _          = No (\case Refl => h Refl)
dec3 _          (No h)     _          = No (\case Refl => h Refl)
dec3 _          _          (No h)     = No (\case Refl => h Refl)

decEqRowExtent : (a, b : RowExtent) -> Dec (a = b)
decEqRowExtent ArgumentRows  ArgumentRows  = Yes Refl
decEqRowExtent (FixedRows m) (FixedRows n) = case decEq m n of
  Yes Refl => Yes Refl
  No h     => No (\case Refl => h Refl)
decEqRowExtent ArgumentRows  (FixedRows _) = No (\case Refl impossible)
decEqRowExtent (FixedRows _) ArgumentRows  = No (\case Refl impossible)

densePrecCode : DensePrec -> Bits8
densePrecCode PrecF32             = 0
densePrecCode PrecF16F32          = 1
densePrecCode PrecF16             = 2
densePrecCode PrecBF16F32         = 3
densePrecCode PrecBF16ViaF16F32   = 4
densePrecCode PrecF16F32CastF16   = 5
densePrecCode PrecBF16F32CastBF16 = 6

densePrecInj : (x, y : DensePrec) -> densePrecCode x = densePrecCode y -> x = y
densePrecInj PrecF32             PrecF32             Refl = Refl
densePrecInj PrecF16F32          PrecF16F32          Refl = Refl
densePrecInj PrecF16             PrecF16             Refl = Refl
densePrecInj PrecBF16F32         PrecBF16F32         Refl = Refl
densePrecInj PrecBF16ViaF16F32   PrecBF16ViaF16F32   Refl = Refl
densePrecInj PrecF16F32CastF16   PrecF16F32CastF16   Refl = Refl
densePrecInj PrecBF16F32CastBF16 PrecBF16F32CastBF16 Refl = Refl

decEqDensePrec : (a, b : DensePrec) -> Dec (a = b)
decEqDensePrec a b = case decEq (densePrecCode a) (densePrecCode b) of
  Yes eq => Yes (densePrecInj a b eq)
  No h   => No (\eq => h (cong densePrecCode eq))

decEqRhsLayout : (a, b : RhsLayout) -> Dec (a = b)
decEqRhsLayout RhsNormal     RhsNormal     = Yes Refl
decEqRhsLayout RhsTransposed RhsTransposed = Yes Refl
decEqRhsLayout (RhsBlockedN m {validBn = v1}) (RhsBlockedN n {validBn = v2}) = case decEq m n of
  Yes Refl => Yes (rewrite eqUnique v1 v2 in Refl)
  No h     => No (\case Refl => h Refl)
decEqRhsLayout RhsNormal     RhsTransposed    = No (\case Refl impossible)
decEqRhsLayout RhsNormal     (RhsBlockedN _)  = No (\case Refl impossible)
decEqRhsLayout RhsTransposed RhsNormal        = No (\case Refl impossible)
decEqRhsLayout RhsTransposed (RhsBlockedN _)  = No (\case Refl impossible)
decEqRhsLayout (RhsBlockedN _) RhsNormal      = No (\case Refl impossible)
decEqRhsLayout (RhsBlockedN _) RhsTransposed  = No (\case Refl impossible)

decEqFpContract : (a, b : FpContract) -> Dec (a = b)
decEqFpContract (MkFpContract a1 a2 a3 a4 a5) (MkFpContract b1 b2 b3 b4 b5) =
  case dec2 (dec3 (decEq a1 b1) (decEq a2 b2) (decEq a3 b3)) (dec2 (decEq a4 b4) (decEq a5 b5)) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)

decEqRowResultSpec : (a, b : RowResultSpec) -> Dec (a = b)
decEqRowResultSpec RawRowOut        RawRowOut        = Yes Refl
decEqRowResultSpec (ScaledRowOut x) (ScaledRowOut y) = case decEq x y of
  Yes Refl => Yes Refl
  No h     => No (\case Refl => h Refl)
decEqRowResultSpec (BothRowOut x)   (BothRowOut y)   = case decEq x y of
  Yes Refl => Yes Refl
  No h     => No (\case Refl => h Refl)
decEqRowResultSpec RawRowOut        (ScaledRowOut _) = No (\case Refl impossible)
decEqRowResultSpec RawRowOut        (BothRowOut _)   = No (\case Refl impossible)
decEqRowResultSpec (ScaledRowOut _) RawRowOut        = No (\case Refl impossible)
decEqRowResultSpec (ScaledRowOut _) (BothRowOut _)   = No (\case Refl impossible)
decEqRowResultSpec (BothRowOut _)   RawRowOut        = No (\case Refl impossible)
decEqRowResultSpec (BothRowOut _)   (ScaledRowOut _) = No (\case Refl impossible)

export
decEqKernelConstruction : (a, b : KernelConstruction) -> Dec (a = b)
decEqKernelConstruction (ConstructDenseProduct n1 r1 c1 k1 p1 l1 f1 s1) (ConstructDenseProduct n2 r2 c2 k2 p2 l2 f2 s2) =
  case dec2 (dec2 (dec2 (decEq n1 n2) (decEqRowExtent r1 r2)) (dec2 (decEq c1 c2) (decEq k1 k2)))
            (dec2 (dec2 (decEqDensePrec p1 p2) (decEqRhsLayout l1 l2)) (dec2 (decEqFpContract f1 f2) (decEq s1 s2))) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)
decEqKernelConstruction (ConstructRowScale n1 r1 c1 rs1 cs1 o1 b1) (ConstructRowScale n2 r2 c2 rs2 cs2 o2 b2) =
  case dec2 (dec2 (decEq n1 n2) (decEqRowExtent r1 r2))
            (dec2 (dec3 (decEq c1 c2) (decEq rs1 rs2) (decEq cs1 cs2)) (dec2 (decEq o1 o2) (decEq b1 b2))) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)
decEqKernelConstruction (ConstructRowSum n1 r1 c1 rs1 cs1 o1 f1 b1 res1) (ConstructRowSum n2 r2 c2 rs2 cs2 o2 f2 b2 res2) =
  case dec3 (dec3 (decEq n1 n2) (decEqRowExtent r1 r2) (decEq c1 c2))
            (dec3 (decEq rs1 rs2) (decEq cs1 cs2) (decEq o1 o2))
            (dec3 (decEqFpContract f1 f2) (decEq b1 b2) (decEqRowResultSpec res1 res2)) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)
decEqKernelConstruction (ConstructWeightedRows n1 r1 b1) (ConstructWeightedRows n2 r2 b2) =
  case dec3 (decEq n1 n2) (decEqRowExtent r1 r2) (decEq b1 b2) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)
decEqKernelConstruction (ConstructDenseProduct {}) (ConstructRowScale {})     = No (\case Refl impossible)
decEqKernelConstruction (ConstructDenseProduct {}) (ConstructRowSum {})       = No (\case Refl impossible)
decEqKernelConstruction (ConstructDenseProduct {}) (ConstructWeightedRows {}) = No (\case Refl impossible)
decEqKernelConstruction (ConstructRowScale {})     (ConstructDenseProduct {}) = No (\case Refl impossible)
decEqKernelConstruction (ConstructRowScale {})     (ConstructRowSum {})       = No (\case Refl impossible)
decEqKernelConstruction (ConstructRowScale {})     (ConstructWeightedRows {}) = No (\case Refl impossible)
decEqKernelConstruction (ConstructRowSum {})       (ConstructDenseProduct {}) = No (\case Refl impossible)
decEqKernelConstruction (ConstructRowSum {})       (ConstructRowScale {})     = No (\case Refl impossible)
decEqKernelConstruction (ConstructRowSum {})       (ConstructWeightedRows {}) = No (\case Refl impossible)
decEqKernelConstruction (ConstructWeightedRows {}) (ConstructDenseProduct {}) = No (\case Refl impossible)
decEqKernelConstruction (ConstructWeightedRows {}) (ConstructRowScale {})     = No (\case Refl impossible)
decEqKernelConstruction (ConstructWeightedRows {}) (ConstructRowSum {})       = No (\case Refl impossible)

decEqCpuProfile : (a, b : CpuProfileId) -> Dec (a = b)
decEqCpuProfile (CpuMac x)   (CpuMac y)   = case decEq x y of
  Yes Refl => Yes Refl
  No h     => No (\case Refl => h Refl)
decEqCpuProfile (CpuIos x)   (CpuIos y)   = case decEq x y of
  Yes Refl => Yes Refl
  No h     => No (\case Refl => h Refl)
decEqCpuProfile (CpuArm64 x) (CpuArm64 y) = case decEq x y of
  Yes Refl => Yes Refl
  No h     => No (\case Refl => h Refl)
decEqCpuProfile (CpuX86 x)   (CpuX86 y)   = case decEq x y of
  Yes Refl => Yes Refl
  No h     => No (\case Refl => h Refl)
decEqCpuProfile (CpuMac _)   (CpuIos _)   = No (\case Refl impossible)
decEqCpuProfile (CpuMac _)   (CpuArm64 _) = No (\case Refl impossible)
decEqCpuProfile (CpuMac _)   (CpuX86 _)   = No (\case Refl impossible)
decEqCpuProfile (CpuIos _)   (CpuMac _)   = No (\case Refl impossible)
decEqCpuProfile (CpuIos _)   (CpuArm64 _) = No (\case Refl impossible)
decEqCpuProfile (CpuIos _)   (CpuX86 _)   = No (\case Refl impossible)
decEqCpuProfile (CpuArm64 _) (CpuMac _)   = No (\case Refl impossible)
decEqCpuProfile (CpuArm64 _) (CpuIos _)   = No (\case Refl impossible)
decEqCpuProfile (CpuArm64 _) (CpuX86 _)   = No (\case Refl impossible)
decEqCpuProfile (CpuX86 _)   (CpuMac _)   = No (\case Refl impossible)
decEqCpuProfile (CpuX86 _)   (CpuIos _)   = No (\case Refl impossible)
decEqCpuProfile (CpuX86 _)   (CpuArm64 _) = No (\case Refl impossible)

decEqCpuRequest : (a, b : CpuRequest) -> Dec (a = b)
decEqCpuRequest CPUArray          CPUArray          = Yes Refl
decEqCpuRequest (CPUMatrix m1 n1) (CPUMatrix m2 n2) = case dec2 (decEq m1 m2) (decEq n1 n2) of
  Yes Refl => Yes Refl
  No h     => No (\case Refl => h Refl)
decEqCpuRequest CPUArray        (CPUMatrix _ _) = No (\case Refl impossible)
decEqCpuRequest (CPUMatrix _ _) CPUArray        = No (\case Refl impossible)

tkCode : ContractionTileKind -> Bits8
tkCode TileScalarExact      = 0
tkCode TileSimdgroupMma     = 1
tkCode TileMetal4Coop       = 2
tkCode TileAmpereMma        = 3
tkCode TileBlackwellTcgen05 = 4
tkCode TileCpuRegBlock      = 6

tkFrom : Bits8 -> Maybe ContractionTileKind
tkFrom 0 = Just TileScalarExact
tkFrom 1 = Just TileSimdgroupMma
tkFrom 2 = Just TileMetal4Coop
tkFrom 3 = Just TileAmpereMma
tkFrom 4 = Just TileBlackwellTcgen05
tkFrom 6 = Just TileCpuRegBlock
tkFrom _ = Nothing

tkFromOk : (x : ContractionTileKind) -> tkFrom (tkCode x) = Just x
tkFromOk TileScalarExact      = Refl
tkFromOk TileSimdgroupMma     = Refl
tkFromOk TileMetal4Coop       = Refl
tkFromOk TileAmpereMma        = Refl
tkFromOk TileBlackwellTcgen05 = Refl
tkFromOk TileCpuRegBlock      = Refl

tileKindInj : (x, y : ContractionTileKind) -> tkCode x = tkCode y -> x = y
tileKindInj x y eq =
  let j : (Just x = Just y)
      j = trans (sym (tkFromOk x)) (trans (cong tkFrom eq) (tkFromOk y))
  in case j of Refl => Refl

decEqTileKind : (a, b : ContractionTileKind) -> Dec (a = b)
decEqTileKind a b = case decEq (tkCode a) (tkCode b) of
  Yes eq => Yes (tileKindInj a b eq)
  No h   => No (\eq => h (cong tkCode eq))

decEqContractionSchedule : (a, b : ContractionSchedule) -> Dec (a = b)
decEqContractionSchedule
  (MkContractionSchedule a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18)
  (MkContractionSchedule b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18) =
  case dec2
         (dec3 (dec3 (decEq a1 b1) (decEq a2 b2) (decEq a3 b3))
               (dec3 (decEq a4 b4) (decEq a5 b5) (decEq a6 b6))
               (dec3 (decEq a7 b7) (decEq a8 b8) (decEq a9 b9)))
         (dec3 (dec3 (decEq a10 b10) (decEq a11 b11) (decEq a12 b12))
               (dec3 (decEq a13 b13) (decEq a14 b14) (decEq a15 b15))
               (dec3 (decEq a16 b16) (decEqTileKind a17 b17) (decEq a18 b18))) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)

decEqPlanRequest : {0 p : GpuProfileId} -> (a, b : PlanRequest p) -> Dec (a = b)
decEqPlanRequest ReqElement    ReqElement    = Yes Refl
decEqPlanRequest ReqWarpReduce ReqWarpReduce = Yes Refl
decEqPlanRequest (ReqGroupReduce {isMetal = m1}) (ReqGroupReduce {isMetal = m2}) =
  Yes (rewrite eqUnique m1 m2 in Refl)
decEqPlanRequest (ReqMatrixFixed s1) (ReqMatrixFixed s2) = case decEqContractionSchedule s1 s2 of
  Yes Refl => Yes Refl
  No h     => No (\case Refl => h Refl)
decEqPlanRequest ReqElement         ReqWarpReduce      = No (\case Refl impossible)
decEqPlanRequest ReqElement         ReqGroupReduce     = No (\case Refl impossible)
decEqPlanRequest ReqElement         (ReqMatrixFixed _) = No (\case Refl impossible)
decEqPlanRequest ReqWarpReduce      ReqElement         = No (\case Refl impossible)
decEqPlanRequest ReqWarpReduce      ReqGroupReduce     = No (\case Refl impossible)
decEqPlanRequest ReqWarpReduce      (ReqMatrixFixed _) = No (\case Refl impossible)
decEqPlanRequest ReqGroupReduce     ReqElement         = No (\case Refl impossible)
decEqPlanRequest ReqGroupReduce     ReqWarpReduce      = No (\case Refl impossible)
decEqPlanRequest ReqGroupReduce     (ReqMatrixFixed _) = No (\case Refl impossible)
decEqPlanRequest (ReqMatrixFixed _) ReqElement         = No (\case Refl impossible)
decEqPlanRequest (ReqMatrixFixed _) ReqWarpReduce      = No (\case Refl impossible)
decEqPlanRequest (ReqMatrixFixed _) ReqGroupReduce     = No (\case Refl impossible)

export
decEqKernelOrder : (a, b : KernelOrder) -> Dec (a = b)
decEqKernelOrder (Rows c1 r1) (Rows c2 r2) = case dec2 (decEqCpuProfile c1 c2) (decEqCpuRequest r1 r2) of
  Yes Refl => Yes Refl
  No h     => No (\case Refl => h Refl)
decEqKernelOrder (Grid p1 r1 f1) (Grid p2 r2 f2) = case decEq p1 p2 of
  No h     => No (\case Refl => h Refl)
  Yes Refl => case dec2 (decEqPlanRequest r1 r2) (decEqFpContract f1 f2) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)
decEqKernelOrder (Rows _ _) (Grid _ _ _) = No (\case Refl impossible)
decEqKernelOrder (Grid _ _ _) (Rows _ _) = No (\case Refl impossible)

||| Sealed proof connecting a checked declaration, authenticated producer
||| table, declaration type, exact `DeclOccurrence`, and singleton site to a
||| concrete `KernelConstruction` and `KernelOrder`. Private constructor only.
export
data KernelProvenance : (0 world : CheckedWorld) -> (0 gd : GlobalDef) ->
                        (0 owner : Declaration world gd) -> KernelSite ->
                        (spec : KernelConstruction) -> (ord : KernelOrder) -> Type where
  DerivedFromDecl : {0 world : CheckedWorld} ->
                    {0 gd : GlobalDef} ->
                    {0 owner : Declaration world gd} -> {0 site : KernelSite} ->
                    {0 spec : KernelConstruction} -> {0 ord : KernelOrder} ->
                    {0 meta : PMDefInfo} -> {0 source : Body Scope.empty} ->
                    {0 rawTree : CaseTree Scope.empty} ->
                    {0 clIdx : Int} -> {0 rhs : ClosedTerm} ->
                    (0 env : KernelEnv world) ->
                    (0 pm : gd.definition = PMDef meta Scope.empty source) ->
                    (0 raw : TreeOf source rawTree) ->
                    (0 leafEq : rawTree = STerm clIdx rhs) ->
                    (0 occ : DeclOccurrence world gd Scope.empty rhs) ->
                    (0 typeOk : checkKernelDeclType env gd.type = True) ->
                    (0 extracted : extractKernelTerm env rhs = Just (spec, ord)) ->
                    (0 exactSite : site = kernelSiteOf owner) ->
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

checkJust : (x : Maybe a) -> FrontErr -> Either FrontErr (Subset a (\v => x = Just v))
checkJust Nothing  err = Left err
checkJust (Just v) _   = Right (Element v Builtin.Refl)

checkSTerm : (t : CaseTree Scope.empty) -> FrontErr ->
             Either FrontErr (clIdx : Int ** rhs : ClosedTerm ** t = STerm clIdx rhs)
checkSTerm (STerm clIdx rhs) _   = Right (clIdx ** rhs ** Builtin.Refl)
checkSTerm _                 err = Left err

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

  public export attached : List BuiltBody -> Adapters img -> Type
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
  export wrap : FC -> BuiltBody -> Adapters img -> Bound Functions -> Either FrontErr (List1 BuiltBody, Bound Functions)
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
    Issued : {0 img : ImageKind} -> {0 chk : VerifiedModule PhPreDefunc imports} ->
             {0 gd : GlobalDef} -> (0 owner : Declaration world gd) ->
             (0 localRoot : (producerModule owner == worldRoot world) = True) ->
             (0 fromWorld : facts.producers = producerKeys world) ->
             (0 noKernel : facts.kernelOrigin = Nothing) ->
             (0 worker : BuiltBody) -> (0 source : Specialized owner (executes img) worker) ->
             (0 others : List BuiltBody) -> (0 workers : All (\b => Accounted world b) (worker :: others)) ->
             (0 plan : Adapters img) -> (0 targets : attached (worker :: others) plan) ->
             (0 start : Bound Functions) -> (0 workersInBound : all (\b => within start (bodyGraph b).fnId) (worker :: others) = True) ->
             (0 wrappers : List1 BuiltBody) -> (0 raw : UIRModule) ->
             (0 wrapped : wrap gd.location worker plan start = Right (wrappers, raw.nextFn)) ->
             (0 selected : raw.roots = map (\w => (bodyGraph w).fnId) wrappers) ->
             (0 bodies : List BuiltBody) -> (0 listed : bodies = worker :: (others ++ forget wrappers)) ->
             (0 exact : raw.fns = assembled bodies) ->
             (0 place : FnId -> Either WireError FnId) ->
             (0 numbering : numbered raw = Right (chk.mod, place)) ->
             (0 labels : distinctLabels chk.mod.fns = Right ()) ->
             (0 entryFns : List1 FnGraph) ->
             (0 entries : imageEntries img chk.mod.roots Prelude.Basics.id (\fn => find (\f => f.fnId == fn) chk.mod.fns) = Right entryFns) ->
             (0 contractOk : checkLibraryContract img entryFns = Right ()) ->
             (0 sites : placements place bodies = Right facts.uses) -> Admission world img chk facts
    KernelIssued : {0 chk : VerifiedModule PhPreDefunc imports} ->
                   {0 gd : GlobalDef} ->
                   (0 owner : Declaration world gd) ->
                   (0 localRoot : (producerModule owner == worldRoot world) = True) ->
                   (0 site : KernelSite) ->
                   (0 fromWorld : facts.producers = producerKeys world) ->
                   (0 nonEmpty : isNil facts.producers = False) ->
                   (0 spec : KernelConstruction) ->
                   (0 ord : KernelOrder) ->
                   (0 ck : ConstructedKernel spec) ->
                   (0 origin : KernelOrigin world gd owner site spec ord) ->
                   (0 exact : chk.mod = kernelModule (sourceGraph (constructKernel spec)) []) ->
                   (0 labels : distinctLabels chk.mod.fns = Right ()) ->
                   (0 siteRecorded : facts.kernelOrigin = Just site) ->
                   Admission world ProgramImage chk facts

  export
  0 admissionProducers : {0 img : ImageKind} -> {0 chk : VerifiedModule PhPreDefunc imports} ->
                         Admission world img chk facts -> facts.producers = producerKeys world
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
                     (others : List BuiltBody) -> (0 workers : All (\b => Accounted world b) (worker :: others)) ->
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
  ||| `KernelEnv` and `TreeOf source rawTree`. Fixes the site strictly to
  ||| `kernelSiteOf owner` (no caller-supplied ordinal) and captures
  ||| extraction equality in a single pass.
  deriveKernelOriginFromTree :
    (world : CheckedWorld) ->
    (env : KernelEnv world) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    {0 meta : PMDefInfo} ->
    {0 source : Body Scope.empty} ->
    (0 pm : gd.definition = PMDef meta Scope.empty source) ->
    (rawTree : CaseTree Scope.empty) ->
    (0 raw : TreeOf source rawTree) ->
    (path : String) ->
    Either FrontErr
      (ord : KernelOrder ** spec : KernelConstruction **
       Subset (ConstructedKernel spec, KernelOrigin world gd owner (kernelSiteOf owner) spec ord)
              (\_ => (producerModule owner == worldRoot world) = True))
  deriveKernelOriginFromTree world env owner pm rawTree raw path = do
    Because localRoot <- checkTrue (producerModule owner == worldRoot world)
      (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel declaration does not belong to root module")))
    Because typeOk <- checkTrue (checkKernelDeclType env (declarationDef owner).type)
      (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel declaration type is not (KernelConstruction, KernelOrder)")))
    (clIdx ** rhs ** leafEq) <- checkSTerm rawTree
      (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration body is not a single STerm leaf")))
    Element (spec, ord) extEq <- checkJust (extractKernelTerm env rhs)
      (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration body is not a closed authenticated (KernelConstruction, KernelOrder) pair")))
    ck <- mapFst (ErrInternal path . Unadmitted . ErrKernelOrigin . show) (constructClaimed spec)
    Because orderOk <- checkTrue (kernelOrderMatchesSpec spec ord)
      (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel order disagrees with construction contract")))
    let 0 gdTypeOk : (checkKernelDeclType env gd.type = True)
        gdTypeOk = rewrite sym (declarationDefEq owner) in typeOk
        0 occ : DeclOccurrence world gd Scope.empty rhs
        occ = declOccurrence owner pm raw (rewrite leafEq in HereTree) HereTerm
        0 prov : KernelProvenance world gd owner (kernelSiteOf owner) spec ord
        prov = DerivedFromDecl env pm raw leafEq occ gdTypeOk extEq Builtin.Refl
        origin : KernelOrigin world gd owner (kernelSiteOf owner) spec ord
        origin = OriginIssued localRoot ck orderOk Builtin.Refl prov
    Right (ord ** spec ** Element (ck, origin) localRoot)

  ||| Derive a sealed `KernelOrigin` reusing a `KernelEnv` resolved once per
  ||| `CheckedWorld`.
  deriveKernelOriginWithEnv :
    (world : CheckedWorld) ->
    (env : KernelEnv world) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (path : String) ->
    Core (Either FrontErr
      (ord : KernelOrder ** spec : KernelConstruction **
       Subset (ConstructedKernel spec, KernelOrigin world gd owner (kernelSiteOf owner) spec ord)
              (\_ => (producerModule owner == worldRoot world) = True)))
  deriveKernelOriginWithEnv world env owner path =
    go (declarationDef owner).definition Builtin.Refl
    where
      go : (d : Def) -> (0 defEq : (declarationDef owner).definition = d) ->
           Core (Either FrontErr
             (ord : KernelOrder ** spec : KernelConstruction **
              Subset (ConstructedKernel spec, KernelOrigin world gd owner (kernelSiteOf owner) spec ord)
                     (\_ => (producerModule owner == worldRoot world) = True)))
      go (PMDef meta [] source) defEq = do
        Element rawTree raw <- readTreeOf source
        let 0 pm : (gd.definition = PMDef meta [] source)
            pm = trans (cong (.definition) (sym (declarationDefEq owner))) defEq
        pure (deriveKernelOriginFromTree world env owner pm rawTree raw path)
      go _ _ = pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel declaration must be a nullary pattern-matching definition"))))

  ||| Sole Core issuer deriving a sealed `KernelOrigin` from installed-package
  ||| producers in `world` and the actual `PMDef _ [] source` body.
  deriveKernelOrigin :
    (world : CheckedWorld) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (path : String) ->
    Core (Either FrontErr
      (ord : KernelOrder ** spec : KernelConstruction **
       Subset (ConstructedKernel spec, KernelOrigin world gd owner (kernelSiteOf owner) spec ord)
              (\_ => (producerModule owner == worldRoot world) = True)))
  deriveKernelOrigin world owner path = do
    Right env <- resolveKernelEnv world path | Left err => pure (Left err)
    deriveKernelOriginWithEnv world env owner path

  ||| End-to-end sealed derivation & admission reusing a `KernelEnv` resolved
  ||| once per `CheckedWorld`. Returns dependent `(ord, spec, intent, ck,
  ||| AdmittedKernel)` directly without redeciding record equality.
  export
  deriveAndAdmitKernelWithEnv :
    (world : CheckedWorld) ->
    (env : KernelEnv world) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (mkIntent : (ord : KernelOrder) -> (spec : KernelConstruction) ->
                Subset (Execution (kernelHardware ord) UOp.ExtSym.noImports)
                       (\intent => intent.artifact = EmitKernel (constructKernel spec) ord)) ->
    (path : String) ->
    Core (Either FrontErr
      (ord : KernelOrder ** spec : KernelConstruction **
       intent : Execution (kernelHardware ord) UOp.ExtSym.noImports **
       (ck : ConstructedKernel spec ** AdmittedKernel ord spec intent world)))
  deriveAndAdmitKernelWithEnv world env owner mkIntent path = do
    Right (ord ** spec ** Element (ck, origin) localRoot) <- deriveKernelOriginWithEnv world env owner path
      | Left err => pure (Left err)
    let Element intent intentEq = mkIntent ord spec
    case admitKernel world owner localRoot (kernelSiteOf owner) spec ord ck origin intent intentEq path of
      Left err => pure (Left err)
      Right admitted => pure (Right (ord ** spec ** intent ** (ck ** admitted)))

  ||| End-to-end sealed declaration derivation and admission matching A8's
  ||| `UOp.Schedule.Contraction` / `Array.Device` contract.
  export
  deriveAndAdmitKernel :
    (world : CheckedWorld) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (mkIntent : (ord : KernelOrder) -> (spec : KernelConstruction) ->
                Subset (Execution (kernelHardware ord) UOp.ExtSym.noImports)
                       (\intent => intent.artifact = EmitKernel (constructKernel spec) ord)) ->
    (path : String) ->
    Core (Either FrontErr
      (ord : KernelOrder ** spec : KernelConstruction **
       intent : Execution (kernelHardware ord) UOp.ExtSym.noImports **
       (ck : ConstructedKernel spec ** AdmittedKernel ord spec intent world)))
  deriveAndAdmitKernel world owner mkIntent path = do
    Right env <- resolveKernelEnv world path | Left err => pure (Left err)
    deriveAndAdmitKernelWithEnv world env owner mkIntent path

  ||| Exact-match issuer for external requests supplying an independent
  ||| `(ord, spec)`: rejects unauthorized producers, rogue `fpContractStrict`,
  ||| swapped same-signature declarations, swapped target/order, or
  ||| unit-returning sources.
  export
  deriveAndAdmitExactKernel :
    (world : CheckedWorld) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (ord : KernelOrder) ->
    (spec : KernelConstruction) ->
    (intent : Execution (kernelHardware ord) UOp.ExtSym.noImports) ->
    (0 intentEq : intent.artifact = EmitKernel (constructKernel spec) ord) ->
    (path : String) ->
    Core (Either FrontErr (AdmittedKernel ord spec intent world))
  deriveAndAdmitExactKernel world owner ord spec intent intentEq path = do
    Right (foundOrd ** foundSpec ** Element (ck, origin) localRoot) <- deriveKernelOrigin world owner path
      | Left err => pure (Left err)
    case (decEqKernelOrder foundOrd ord, decEqKernelConstruction foundSpec spec) of
      (Yes Refl, Yes Refl) => pure (admitKernel world owner localRoot (kernelSiteOf owner) spec ord ck origin intent intentEq path)
      (No _, _) => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration kernel order differs from requested order"))))
      (_, No _) => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration kernel construction differs from requested spec"))))
