-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Front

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

||| Authentic KT128 digests pinning the five compiler/GPU modules that define
||| `KernelConstruction`, `KernelOrder`, `FpContract`, target tiers, and
||| `GpuProfileId`. A matching module name with a different digest is rejected.
public export
record KernelProducers where
  constructor MkKernelProducers
  applyKey   : Digest
  specKey    : Digest
  opKey      : Digest
  targetsKey : Digest
  gpuKey     : Digest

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

record AuthTable where
  constructor MkAuthTable
  -- Type constructors
  tyPair, tyKC, tyKO : Name
  -- Builtin / Prelude
  cMkPair, cFalse, cTrue, cZ, cS : AuthCon
  -- UOp.Op
  cMkFp : AuthCon
  strictFpName : Maybe Name
  -- UOp.Schedule.Apply
  cFixedRows, cArgRows : AuthCon
  cPrecF32, cPrecF16F32, cPrecF16, cPrecBF16F32, cPrecBF16Via, cPrecF16Cast, cPrecBF16Cast : AuthCon
  cRhsNormal, cRhsTransposed, cRhsBlockedN : AuthCon
  cRawOut, cScaledOut, cBothOut : AuthCon
  cDenseProd, cRowScale, cRowSum, cWeightedRows : AuthCon
  -- UOp.TargetProofs
  cMacHost, cMacM1, cMacM2, cMacM3, cMacM4, cMacM5, cMacM6 : AuthCon
  cIosIPad, cIosIPhone18Pro : AuthCon
  cArm4K, cArm16K : AuthCon
  cZen3, cZen4, cZen5 : AuthCon
  -- Array.Gpu
  cApple10, cApple11, cSm100a, cSm103a : AuthCon
  cMetalM2, cMetalFam, cPtxSm86, cPtxBW : AuthCon
  cProfMetal, cProfPtx : AuthCon
  -- UOp.Schedule.Spec
  cCpuMac, cCpuIos, cCpuArm64, cCpuX86 : AuthCon
  cCPUArray, cCPUMatrix : AuthCon
  cTileScalar, cTileSimd, cTileM4, cTileAmpere, cTileBW, cTileCpu : AuthCon
  cMkSched, cReqElem, cReqWarp, cReqGroup, cReqFixed, cRows, cGrid : AuthCon

||| Sealed symbol table resolved strictly from authenticated `CheckedWorld`
||| producer declarations (`moduleDeclarations` + verified producer digests).
export
data KernelEnv : (0 world : CheckedWorld) -> (0 auth : KernelProducers) -> Type where
  MkKernelEnv : {0 world : CheckedWorld} -> {0 auth : KernelProducers} ->
                (table : AuthTable) -> KernelEnv world auth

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
decodeNatTerm : AuthTable -> ClosedTerm -> Maybe Nat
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

decodeBoolTerm : AuthTable -> ClosedTerm -> Maybe Bool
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

decodeFpContract : AuthTable -> ClosedTerm -> Maybe FpContract
decodeFpContract tbl tm = case stripWrap tm of
  Ref _ Func nm => case tbl.strictFpName of
    Just strictNm => if nm == strictNm then Just fpContractStrict else Nothing
    Nothing       => Nothing
  t => decodeFpLit tbl.cFalse tbl.cTrue tbl.cMkFp t

decodeRowExtent : AuthTable -> ClosedTerm -> Maybe RowExtent
decodeRowExtent tbl tm =
  case matchAuthCon tbl.cFixedRows tm of
    Just [m] => FixedRows <$> decodeNatTerm tbl m
    _ => case matchAuthCon tbl.cArgRows tm of
      Just [] => Just ArgumentRows
      _ => Nothing

decodeDensePrec : AuthTable -> ClosedTerm -> Maybe DensePrec
decodeDensePrec tbl = matchAuthEnum
  [ (tbl.cPrecF32,      PrecF32)
  , (tbl.cPrecF16F32,   PrecF16F32)
  , (tbl.cPrecF16,      PrecF16)
  , (tbl.cPrecBF16F32,  PrecBF16F32)
  , (tbl.cPrecBF16Via,  PrecBF16ViaF16F32)
  , (tbl.cPrecF16Cast,  PrecF16F32CastF16)
  , (tbl.cPrecBF16Cast, PrecBF16F32CastBF16)
  ]

decodeRhsLayout : AuthTable -> ClosedTerm -> Maybe RhsLayout
decodeRhsLayout tbl tm =
  case matchAuthCon tbl.cRhsNormal tm of
    Just [] => Just RhsNormal
    _ => case matchAuthCon tbl.cRhsTransposed tm of
      Just [] => Just RhsTransposed
      _ => case matchAuthCon tbl.cRhsBlockedN tm of
        Just [bnTm, _] => do
          bn <- decodeNatTerm tbl bnTm
          case decEq (isPow2Block bn) True of
            Yes validBn => Just (RhsBlockedN bn {validBn})
            No _ => Nothing
        _ => Nothing

decodeRowResultSpec : AuthTable -> ClosedTerm -> Maybe RowResultSpec
decodeRowResultSpec tbl tm =
  case matchAuthCon tbl.cRawOut tm of
    Just [] => Just RawRowOut
    _ => case matchAuthCon tbl.cScaledOut tm of
      Just [b] => ScaledRowOut <$> decodeBits64Term b
      _ => case matchAuthCon tbl.cBothOut tm of
        Just [b] => BothRowOut <$> decodeBits64Term b
        _ => Nothing

decodeKernelConstruction : AuthTable -> ClosedTerm -> Maybe KernelConstruction
decodeKernelConstruction tbl tm =
  case matchAuthCon tbl.cDenseProd tm of
    Just [nm, rows, cols, inner, prec, layout, law, seed] =>
      [| ConstructDenseProduct (decodeStrTerm nm) (decodeRowExtent tbl rows)
                               (decodeNatTerm tbl cols) (decodeNatTerm tbl inner)
                               (decodeDensePrec tbl prec) (decodeRhsLayout tbl layout)
                               (decodeFpContract tbl law) (decodeBits64Term seed) |]
    _ => case matchAuthCon tbl.cRowScale tm of
      Just [nm, rows, cols, rs, cs, off, bits] =>
        [| ConstructRowScale (decodeStrTerm nm) (decodeRowExtent tbl rows)
                             (decodeNatTerm tbl cols) (decodeNatTerm tbl rs)
                             (decodeNatTerm tbl cs) (decodeNatTerm tbl off)
                             (decodeBits64Term bits) |]
      _ => case matchAuthCon tbl.cRowSum tm of
        Just [nm, rows, cols, rs, cs, off, law, bits, res] =>
          [| ConstructRowSum (decodeStrTerm nm) (decodeRowExtent tbl rows)
                             (decodeNatTerm tbl cols) (decodeNatTerm tbl rs)
                             (decodeNatTerm tbl cs) (decodeNatTerm tbl off)
                             (decodeFpContract tbl law) (decodeBits64Term bits)
                             (decodeRowResultSpec tbl res) |]
        _ => case matchAuthCon tbl.cWeightedRows tm of
          Just [nm, rows, bits] =>
            [| ConstructWeightedRows (decodeStrTerm nm) (decodeRowExtent tbl rows) (decodeBits64Term bits) |]
          _ => Nothing

decodeCpuProfile : AuthTable -> ClosedTerm -> Maybe CpuProfileId
decodeCpuProfile tbl tm =
  let mac = matchAuthEnum [(tbl.cMacHost, MacHost), (tbl.cMacM1, MacM1), (tbl.cMacM2, MacM2),
                           (tbl.cMacM3, MacM3), (tbl.cMacM4, MacM4), (tbl.cMacM5, MacM5), (tbl.cMacM6, MacM6)]
      ios = matchAuthEnum [(tbl.cIosIPad, IosIPad), (tbl.cIosIPhone18Pro, IosIPhone18Pro)]
      arm = matchAuthEnum [(tbl.cArm4K, Arm64Linux4K), (tbl.cArm16K, Arm64Linux16K)]
      x86 = matchAuthEnum [(tbl.cZen3, Zen3), (tbl.cZen4, Zen4), (tbl.cZen5, Zen5)]
  in case matchAuthCon tbl.cCpuMac tm of
    Just [t] => CpuMac <$> mac t
    _ => case matchAuthCon tbl.cCpuIos tm of
      Just [t] => CpuIos <$> ios t
      _ => case matchAuthCon tbl.cCpuArm64 tm of
        Just [t] => CpuArm64 <$> arm t
        _ => case matchAuthCon tbl.cCpuX86 tm of
          Just [t] => CpuX86 <$> x86 t
          _ => Nothing

decodeCpuRequest : AuthTable -> ClosedTerm -> Maybe CpuRequest
decodeCpuRequest tbl tm =
  case matchAuthCon tbl.cCPUArray tm of
    Just [] => Just CPUArray
    _ => case matchAuthCon tbl.cCPUMatrix tm of
      Just [m, n] => [| CPUMatrix (decodeNatTerm tbl m) (decodeNatTerm tbl n) |]
      _ => Nothing

decodeGpuProfile : AuthTable -> ClosedTerm -> Maybe GpuProfileId
decodeGpuProfile tbl tm =
  let apple = matchAuthEnum [(tbl.cApple10, Apple10), (tbl.cApple11, Apple11)]
      bw = matchAuthEnum [(tbl.cSm100a, Sm100a), (tbl.cSm103a, Sm103a)]
      metal = \t => case matchAuthCon tbl.cMetalM2 t of
        Just [] => Just MetalM2
        _ => case matchAuthCon tbl.cMetalFam t of
          Just [f] => MetalFamily <$> apple f
          _ => Nothing
      ptx = \t => case matchAuthCon tbl.cPtxSm86 t of
        Just [] => Just PtxSm86
        _ => case matchAuthCon tbl.cPtxBW t of
          Just [a] => PtxBlackwell <$> bw a
          _ => Nothing
  in case matchAuthCon tbl.cProfMetal tm of
    Just [m] => ProfMetal <$> metal m
    _ => case matchAuthCon tbl.cProfPtx tm of
      Just [p] => ProfPtx <$> ptx p
      _ => Nothing

decodeSchedule : AuthTable -> ClosedTerm -> Maybe ContractionSchedule
decodeSchedule tbl tm = do
  [tm', tn', tk', sgm, sgn, tx, ty, sl, sr, pad, stg, swz, dyn, tmem, clu, spk, kind, sh] <-
    matchAuthCon tbl.cMkSched tm | _ => Nothing
  tk <- matchAuthEnum
          [ (tbl.cTileScalar, TileScalarExact)
          , (tbl.cTileSimd,   TileSimdgroupMma)
          , (tbl.cTileM4,     TileMetal4Coop)
          , (tbl.cTileAmpere, TileAmpereMma)
          , (tbl.cTileBW,     TileBlackwellTcgen05)
          , (tbl.cTileCpu,    TileCpuRegBlock)
          ] kind
  [| MkContractionSchedule
      (decodeNatTerm tbl tm') (decodeNatTerm tbl tn') (decodeNatTerm tbl tk')
      (decodeNatTerm tbl sgm) (decodeNatTerm tbl sgn)
      (decodeNatTerm tbl tx) (decodeNatTerm tbl ty)
      (decodeBoolTerm tbl sl) (decodeBoolTerm tbl sr)
      (decodeNatTerm tbl pad) (decodeNatTerm tbl stg)
      (decodeBoolTerm tbl swz) (decodeBoolTerm tbl dyn)
      (decodeNatTerm tbl tmem) (decodeNatTerm tbl clu)
      (decodeNatTerm tbl spk) (pure tk) (decodeNatTerm tbl sh) |]

decodePlanRequest : AuthTable -> (p : GpuProfileId) -> ClosedTerm -> Maybe (PlanRequest p)
decodePlanRequest tbl p tm =
  let profOk : ClosedTerm -> Maybe ()
      profOk pTm = case stripWrap pTm of
        Erased _ _ => Just ()
        _ => guard (decodeGpuProfile tbl pTm == Just p)
  in case matchAuthCon tbl.cReqElem tm of
    Just [pTm] => profOk pTm >> Just ReqElement
    _ => case matchAuthCon tbl.cReqWarp tm of
      Just [pTm] => profOk pTm >> Just ReqWarpReduce
      _ => case matchAuthCon tbl.cReqGroup tm of
        Just [pTm, _] => do
          profOk pTm
          case decEq (gpuBackend p) BackendMetal of
            Yes isMetal => Just (ReqGroupReduce {isMetal})
            No _ => Nothing
        _ => case matchAuthCon tbl.cReqFixed tm of
          Just [pTm, schedTm] => profOk pTm >> (ReqMatrixFixed <$> decodeSchedule tbl schedTm)
          _ => Nothing

decodeKernelOrder : AuthTable -> ClosedTerm -> Maybe KernelOrder
decodeKernelOrder tbl tm =
  case matchAuthCon tbl.cRows tm of
    Just [c, r] => [| Rows (decodeCpuProfile tbl c) (decodeCpuRequest tbl r) |]
    _ => case matchAuthCon tbl.cGrid tm of
      Just [pTm, reqTm, lawTm] => do
        p <- decodeGpuProfile tbl pTm
        req <- decodePlanRequest tbl p reqTm
        law <- decodeFpContract tbl lawTm
        Just (Grid p req law)
      _ => Nothing

||| Verify a declaration's type is exactly `(KernelConstruction, KernelOrder)`
||| using the authenticated `TyCon` names resolved in `env`.
public export
checkKernelDeclType : KernelEnv world auth -> ClosedTerm -> Bool
checkKernelDeclType (MkKernelEnv tbl) tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon 2) pTy, [Ref _ (TyCon 0) kcTy, Ref _ (TyCon 0) koTy]) =>
    pTy == tbl.tyPair && kcTy == tbl.tyKC && koTy == tbl.tyKO
  _ => False

||| Extract `(KernelConstruction, KernelOrder)` from a leaf RHS term strictly
||| using the authenticated `CheckedWorld` constructor/function table.
public export
extractKernelTerm : KernelEnv world auth -> ClosedTerm -> Maybe (KernelConstruction, KernelOrder)
extractKernelTerm (MkKernelEnv tbl) rhs = case matchAuthCon tbl.cMkPair rhs of
  Just [_, _, specTm, ordTm] => [| MkPair (decodeKernelConstruction tbl specTm) (decodeKernelOrder tbl ordTm) |]
  _ => Nothing

-- Resolve all kernel schema symbols strictly from authenticated `CheckedWorld`
-- producer modules (unique module match, non-root, exact producer digest).
findUniqueMod : (world : CheckedWorld) -> List String -> Maybe Digest -> String ->
                Either FrontErr ModuleIdent
findUniqueMod world wantSegs mKey path =
  let modLabel = showSep "." wantSegs
      matches = filter (\(m, _, _) => reverse (map (.text) (unsafeUnfoldModuleIdent m)) == wantSegs) (worldProducers world) in
  case matches of
    [] => Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("missing producer module " ++ modLabel))))
    [(m, d, _)] =>
      if m == worldRoot world
        then Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("root module cannot impersonate producer " ++ modLabel))))
        else case mKey of
          Nothing => Right m
          Just want =>
            if d == want then Right m
            else Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("producer digest mismatch for " ++ modLabel))))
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

requireCon : ModuleIdent -> String -> List (gd : GlobalDef ** Declaration world gd) ->
             String -> Either FrontErr AuthCon
requireCon mod leaf decls path = do
  (_ ** d) <- findLeaf mod leaf decls path
  case (declarationDef d).definition of
    DCon tag ar _ => Right (MkAuthCon (declarationName d) tag ar)
    _ => Left (ErrInternal path (Unadmitted (ErrKernelOrigin (show mod ++ "." ++ leaf ++ " is not a DataCon"))))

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

||| Resolve and authenticate every constructor, type constructor, and
||| `fpContractStrict` definition from `world` against `auth` digests.
export
resolveKernelEnv : (world : CheckedWorld) -> (auth : KernelProducers) -> (path : String) ->
                   Core (Either FrontErr (KernelEnv world auth))
resolveKernelEnv world auth path =
  case ( findUniqueMod world ["Builtin"] Nothing path
       , findUniqueMod world ["Prelude", "Basics"] Nothing path
       , findUniqueMod world ["Prelude", "Types"] Nothing path
       , findUniqueMod world ["UOp", "Op"] (Just auth.opKey) path
       , findUniqueMod world ["UOp", "Schedule", "Apply"] (Just auth.applyKey) path
       , findUniqueMod world ["UOp", "TargetProofs"] (Just auth.targetsKey) path
       , findUniqueMod world ["Array", "Gpu"] (Just auth.gpuKey) path
       , findUniqueMod world ["UOp", "Schedule", "Spec"] (Just auth.specKey) path ) of
    (Right mBi, Right mPb, Right mPt, Right mOp, Right mAp, Right mTp, Right mGp, Right mSp) => do
      dBi <- moduleDeclarations world mBi
      dPb <- moduleDeclarations world mPb
      dPt <- moduleDeclarations world mPt
      dOp <- moduleDeclarations world mOp
      dAp <- moduleDeclarations world mAp
      dTp <- moduleDeclarations world mTp
      dGp <- moduleDeclarations world mGp
      dSp <- moduleDeclarations world mSp
      case (do
        tyPair <- requireTyCon mBi "Pair" dBi path
        tyKC   <- requireTyCon mAp "KernelConstruction" dAp path
        tyKO   <- requireTyCon mSp "KernelOrder" dSp path
        cMkPair <- requireCon mBi "MkPair" dBi path
        cFalse  <- requireCon mPb "False" dPb path
        cTrue   <- requireCon mPb "True" dPb path
        cZ      <- requireCon mPt "Z" dPt path
        cS      <- requireCon mPt "S" dPt path
        cMkFp   <- requireCon mOp "MkFpContract" dOp path
        cFixedRows <- requireCon mAp "FixedRows" dAp path
        cArgRows   <- requireCon mAp "ArgumentRows" dAp path
        cPrecF32      <- requireCon mAp "PrecF32" dAp path
        cPrecF16F32   <- requireCon mAp "PrecF16F32" dAp path
        cPrecF16      <- requireCon mAp "PrecF16" dAp path
        cPrecBF16F32  <- requireCon mAp "PrecBF16F32" dAp path
        cPrecBF16Via  <- requireCon mAp "PrecBF16ViaF16F32" dAp path
        cPrecF16Cast  <- requireCon mAp "PrecF16F32CastF16" dAp path
        cPrecBF16Cast <- requireCon mAp "PrecBF16F32CastBF16" dAp path
        cRhsNormal     <- requireCon mAp "RhsNormal" dAp path
        cRhsTransposed <- requireCon mAp "RhsTransposed" dAp path
        cRhsBlockedN   <- requireCon mAp "RhsBlockedN" dAp path
        cRawOut    <- requireCon mAp "RawRowOut" dAp path
        cScaledOut <- requireCon mAp "ScaledRowOut" dAp path
        cBothOut   <- requireCon mAp "BothRowOut" dAp path
        cDenseProd    <- requireCon mAp "ConstructDenseProduct" dAp path
        cRowScale     <- requireCon mAp "ConstructRowScale" dAp path
        cRowSum       <- requireCon mAp "ConstructRowSum" dAp path
        cWeightedRows <- requireCon mAp "ConstructWeightedRows" dAp path
        cMacHost <- requireCon mTp "MacHost" dTp path
        cMacM1 <- requireCon mTp "MacM1" dTp path
        cMacM2 <- requireCon mTp "MacM2" dTp path
        cMacM3 <- requireCon mTp "MacM3" dTp path
        cMacM4 <- requireCon mTp "MacM4" dTp path
        cMacM5 <- requireCon mTp "MacM5" dTp path
        cMacM6 <- requireCon mTp "MacM6" dTp path
        cIosIPad <- requireCon mTp "IosIPad" dTp path
        cIosIPhone18Pro <- requireCon mTp "IosIPhone18Pro" dTp path
        cArm4K <- requireCon mTp "Arm64Linux4K" dTp path
        cArm16K <- requireCon mTp "Arm64Linux16K" dTp path
        cZen3 <- requireCon mTp "Zen3" dTp path
        cZen4 <- requireCon mTp "Zen4" dTp path
        cZen5 <- requireCon mTp "Zen5" dTp path
        cApple10 <- requireCon mGp "Apple10" dGp path
        cApple11 <- requireCon mGp "Apple11" dGp path
        cSm100a <- requireCon mGp "Sm100a" dGp path
        cSm103a <- requireCon mGp "Sm103a" dGp path
        cMetalM2 <- requireCon mGp "MetalM2" dGp path
        cMetalFam <- requireCon mGp "MetalFamily" dGp path
        cPtxSm86 <- requireCon mGp "PtxSm86" dGp path
        cPtxBW <- requireCon mGp "PtxBlackwell" dGp path
        cProfMetal <- requireCon mGp "ProfMetal" dGp path
        cProfPtx <- requireCon mGp "ProfPtx" dGp path
        cCpuMac <- requireCon mSp "CpuMac" dSp path
        cCpuIos <- requireCon mSp "CpuIos" dSp path
        cCpuArm64 <- requireCon mSp "CpuArm64" dSp path
        cCpuX86 <- requireCon mSp "CpuX86" dSp path
        cCPUArray <- requireCon mSp "CPUArray" dSp path
        cCPUMatrix <- requireCon mSp "CPUMatrix" dSp path
        cTileScalar <- requireCon mSp "TileScalarExact" dSp path
        cTileSimd <- requireCon mSp "TileSimdgroupMma" dSp path
        cTileM4 <- requireCon mSp "TileMetal4Coop" dSp path
        cTileAmpere <- requireCon mSp "TileAmpereMma" dSp path
        cTileBW <- requireCon mSp "TileBlackwellTcgen05" dSp path
        cTileCpu <- requireCon mSp "TileCpuRegBlock" dSp path
        cMkSched <- requireCon mSp "MkContractionSchedule" dSp path
        cReqElem <- requireCon mSp "ReqElement" dSp path
        cReqWarp <- requireCon mSp "ReqWarpReduce" dSp path
        cReqGroup <- requireCon mSp "ReqGroupReduce" dSp path
        cReqFixed <- requireCon mSp "ReqMatrixFixed" dSp path
        cRows <- requireCon mSp "Rows" dSp path
        cGrid <- requireCon mSp "Grid" dSp path
        Right (tyPair, tyKC, tyKO, cMkPair, cFalse, cTrue, cZ, cS, cMkFp,
               (cFixedRows, cArgRows, cPrecF32, cPrecF16F32, cPrecF16, cPrecBF16F32, cPrecBF16Via, cPrecF16Cast, cPrecBF16Cast),
               (cRhsNormal, cRhsTransposed, cRhsBlockedN, cRawOut, cScaledOut, cBothOut, cDenseProd, cRowScale, cRowSum, cWeightedRows),
               (cMacHost, cMacM1, cMacM2, cMacM3, cMacM4, cMacM5, cMacM6, cIosIPad, cIosIPhone18Pro, cArm4K, cArm16K, cZen3, cZen4, cZen5),
               (cApple10, cApple11, cSm100a, cSm103a, cMetalM2, cMetalFam, cPtxSm86, cPtxBW, cProfMetal, cProfPtx),
               (cCpuMac, cCpuIos, cCpuArm64, cCpuX86, cCPUArray, cCPUMatrix, cTileScalar, cTileSimd, cTileM4, cTileAmpere, cTileBW, cTileCpu, cMkSched, cReqElem, cReqWarp, cReqGroup, cReqFixed, cRows, cGrid))) of
        Left err => pure (Left err)
        Right (tyPair, tyKC, tyKO, cMkPair, cFalse, cTrue, cZ, cS, cMkFp,
               (cFixedRows, cArgRows, cPrecF32, cPrecF16F32, cPrecF16, cPrecBF16F32, cPrecBF16Via, cPrecF16Cast, cPrecBF16Cast),
               (cRhsNormal, cRhsTransposed, cRhsBlockedN, cRawOut, cScaledOut, cBothOut, cDenseProd, cRowScale, cRowSum, cWeightedRows),
               (cMacHost, cMacM1, cMacM2, cMacM3, cMacM4, cMacM5, cMacM6, cIosIPad, cIosIPhone18Pro, cArm4K, cArm16K, cZen3, cZen4, cZen5),
               (cApple10, cApple11, cSm100a, cSm103a, cMetalM2, cMetalFam, cPtxSm86, cPtxBW, cProfMetal, cProfPtx),
               (cCpuMac, cCpuIos, cCpuArm64, cCpuX86, cCPUArray, cCPUMatrix, cTileScalar, cTileSimd, cTileM4, cTileAmpere, cTileBW, cTileCpu, cMkSched, cReqElem, cReqWarp, cReqGroup, cReqFixed, cRows, cGrid)) => do
          Right strictFp <- resolveStrictFp cFalse cTrue cMkFp mOp dOp path
            | Left err => pure (Left err)
          pure (Right (MkKernelEnv (MkAuthTable
            tyPair tyKC tyKO cMkPair cFalse cTrue cZ cS cMkFp strictFp
            cFixedRows cArgRows cPrecF32 cPrecF16F32 cPrecF16 cPrecBF16F32 cPrecBF16Via cPrecF16Cast cPrecBF16Cast
            cRhsNormal cRhsTransposed cRhsBlockedN cRawOut cScaledOut cBothOut cDenseProd cRowScale cRowSum cWeightedRows
            cMacHost cMacM1 cMacM2 cMacM3 cMacM4 cMacM5 cMacM6 cIosIPad cIosIPhone18Pro cArm4K cArm16K cZen3 cZen4 cZen5
            cApple10 cApple11 cSm100a cSm103a cMetalM2 cMetalFam cPtxSm86 cPtxBW cProfMetal cProfPtx
            cCpuMac cCpuIos cCpuArm64 cCpuX86 cCPUArray cCPUMatrix cTileScalar cTileSimd cTileM4 cTileAmpere cTileBW cTileCpu
            cMkSched cReqElem cReqWarp cReqGroup cReqFixed cRows cGrid)))
    (Left e, _, _, _, _, _, _, _) => pure (Left e)
    (_, Left e, _, _, _, _, _, _) => pure (Left e)
    (_, _, Left e, _, _, _, _, _) => pure (Left e)
    (_, _, _, Left e, _, _, _, _) => pure (Left e)
    (_, _, _, _, Left e, _, _, _) => pure (Left e)
    (_, _, _, _, _, Left e, _, _) => pure (Left e)
    (_, _, _, _, _, _, Left e, _) => pure (Left e)
    (_, _, _, _, _, _, _, Left e) => pure (Left e)

-- Exact structural equality helpers for KernelConstruction / KernelOrder.
0 eqUnique : {0 x, y : a} -> (p, q : x = y) -> p = q
eqUnique Refl Refl = Refl

decBy : {0 a, b : Type} -> (k : a -> b) -> (dec : (x, y : b) -> Dec (x = y)) ->
        (0 inj : (0 u, v : a) -> k u = k v -> u = v) -> (u, v : a) -> Dec (u = v)
decBy k dec inj u v = case dec (k u) (k v) of
  Yes eq => Yes (inj u v eq)
  No neq => No (\eq => neq (cong k eq))

rowExtKey : RowExtent -> Maybe Nat
rowExtKey ArgumentRows  = Nothing
rowExtKey (FixedRows m) = Just m

DecEq RowExtent where
  decEq = decBy rowExtKey decEq inj
    where
      0 inj : (0 u, v : RowExtent) -> rowExtKey u = rowExtKey v -> u = v
      inj ArgumentRows  ArgumentRows  Refl = Refl
      inj (FixedRows _) (FixedRows _) Refl = Refl

densePrecTag : DensePrec -> Bits8
densePrecTag PrecF32 = 0
densePrecTag PrecF16F32 = 1
densePrecTag PrecF16 = 2
densePrecTag PrecBF16F32 = 3
densePrecTag PrecBF16ViaF16F32 = 4
densePrecTag PrecF16F32CastF16 = 5
densePrecTag PrecBF16F32CastBF16 = 6

DecEq DensePrec where
  decEq = decBy densePrecTag decEq inj
    where
      0 inj : (0 u, v : DensePrec) -> densePrecTag u = densePrecTag v -> u = v
      inj PrecF32             PrecF32             Refl = Refl
      inj PrecF16F32          PrecF16F32          Refl = Refl
      inj PrecF16             PrecF16             Refl = Refl
      inj PrecBF16F32         PrecBF16F32         Refl = Refl
      inj PrecBF16ViaF16F32   PrecBF16ViaF16F32   Refl = Refl
      inj PrecF16F32CastF16   PrecF16F32CastF16   Refl = Refl
      inj PrecBF16F32CastBF16 PrecBF16F32CastBF16 Refl = Refl

rhsLayoutKey : RhsLayout -> Either Bool Nat
rhsLayoutKey RhsNormal       = Left False
rhsLayoutKey RhsTransposed   = Left True
rhsLayoutKey (RhsBlockedN n) = Right n

DecEq RhsLayout where
  decEq = decBy rhsLayoutKey decEq inj
    where
      0 inj : (0 u, v : RhsLayout) -> rhsLayoutKey u = rhsLayoutKey v -> u = v
      inj RhsNormal     RhsNormal     Refl = Refl
      inj RhsTransposed RhsTransposed Refl = Refl
      inj (RhsBlockedN _ {validBn = v1}) (RhsBlockedN _ {validBn = v2}) Refl =
        rewrite eqUnique v1 v2 in Refl

fpKey : FpContract -> (Bool, Bool, Bool, Bool, Bool)
fpKey (MkFpContract a b c d e) = (a, b, c, d, e)

DecEq FpContract where
  decEq = decBy fpKey decEq inj
    where
      0 inj : (0 u, v : FpContract) -> fpKey u = fpKey v -> u = v
      inj (MkFpContract {}) (MkFpContract {}) Refl = Refl

rowResKey : RowResultSpec -> Either () (Bool, Bits64)
rowResKey RawRowOut        = Left ()
rowResKey (ScaledRowOut b) = Right (False, b)
rowResKey (BothRowOut b)   = Right (True, b)

DecEq RowResultSpec where
  decEq = decBy rowResKey decEq inj
    where
      0 inj : (0 u, v : RowResultSpec) -> rowResKey u = rowResKey v -> u = v
      inj RawRowOut        RawRowOut        Refl = Refl
      inj (ScaledRowOut _) (ScaledRowOut _) Refl = Refl
      inj (BothRowOut _)   (BothRowOut _)   Refl = Refl

kernelSpecKey : KernelConstruction -> Either
  (Either (String, RowExtent, Nat, Nat, DensePrec, RhsLayout, FpContract, Bits64)
          (String, RowExtent, Nat, Nat, Nat, Nat, Bits64))
  (Either (String, RowExtent, Nat, Nat, Nat, Nat, FpContract, Bits64, RowResultSpec)
          (String, RowExtent, Bits64))
kernelSpecKey (ConstructDenseProduct n r c k p l f s) = Left (Left (n, r, c, k, p, l, f, s))
kernelSpecKey (ConstructRowScale n r c rs cs o b)     = Left (Right (n, r, c, rs, cs, o, b))
kernelSpecKey (ConstructRowSum n r c rs cs o f b res) = Right (Left (n, r, c, rs, cs, o, f, b, res))
kernelSpecKey (ConstructWeightedRows n r b)           = Right (Right (n, r, b))

export
decEqKernelConstruction : (a, b : KernelConstruction) -> Dec (a = b)
decEqKernelConstruction = decBy kernelSpecKey decEq inj
  where
    0 inj : (0 u, v : KernelConstruction) -> kernelSpecKey u = kernelSpecKey v -> u = v
    inj (ConstructDenseProduct {}) (ConstructDenseProduct {}) Refl = Refl
    inj (ConstructRowScale {})     (ConstructRowScale {})     Refl = Refl
    inj (ConstructRowSum {})       (ConstructRowSum {})       Refl = Refl
    inj (ConstructWeightedRows {}) (ConstructWeightedRows {}) Refl = Refl

DecEq CpuProfileId where
  decEq = decBy cpuConcreteTarget decEq inj
    where
      0 inj : (0 u, v : CpuProfileId) -> cpuConcreteTarget u = cpuConcreteTarget v -> u = v
      inj (CpuMac _)   (CpuMac _)   Refl = Refl
      inj (CpuIos _)   (CpuIos _)   Refl = Refl
      inj (CpuArm64 _) (CpuArm64 _) Refl = Refl
      inj (CpuX86 _)   (CpuX86 _)   Refl = Refl

cpuReqKey : CpuRequest -> Maybe (Nat, Nat)
cpuReqKey CPUArray        = Nothing
cpuReqKey (CPUMatrix m n) = Just (m, n)

DecEq CpuRequest where
  decEq = decBy cpuReqKey decEq inj
    where
      0 inj : (0 u, v : CpuRequest) -> cpuReqKey u = cpuReqKey v -> u = v
      inj CPUArray        CPUArray        Refl = Refl
      inj (CPUMatrix _ _) (CPUMatrix _ _) Refl = Refl

DecEq ContractionTileKind where
  decEq = decBy tileKindCode decEq inj
    where
      0 inj : (0 u, v : ContractionTileKind) -> tileKindCode u = tileKindCode v -> u = v
      inj TileScalarExact      TileScalarExact      Refl = Refl
      inj TileSimdgroupMma     TileSimdgroupMma     Refl = Refl
      inj TileMetal4Coop       TileMetal4Coop       Refl = Refl
      inj TileAmpereMma        TileAmpereMma        Refl = Refl
      inj TileBlackwellTcgen05 TileBlackwellTcgen05 Refl = Refl
      inj TileCpuRegBlock      TileCpuRegBlock      Refl = Refl

schedKey : ContractionSchedule ->
           ((Nat, Nat, Nat, Nat, Nat, Nat, Nat),
            (Bool, Bool, Nat, Nat, Bool, Bool),
            (Nat, Nat, Nat, ContractionTileKind, Nat))
schedKey s =
  ((s.tileM, s.tileN, s.tileK, s.sgM, s.sgN, s.threadsX, s.threadsY),
   (s.stageLhsSmem, s.stageRhsSmem, s.smemPadElems, s.pipelineStages, s.useXorSwizzle, s.dynamicSharedOptIn),
   (s.tmemCols, s.clusterBlocks, s.splitK, s.tileKind, s.sharedBytes))

DecEq ContractionSchedule where
  decEq = decBy schedKey decEq inj
    where
      0 inj : (0 u, v : ContractionSchedule) -> schedKey u = schedKey v -> u = v
      inj (MkContractionSchedule {}) (MkContractionSchedule {}) Refl = Refl

planReqKey : PlanRequest p -> Either (Either () ()) (Maybe ContractionSchedule)
planReqKey ReqElement         = Left (Left ())
planReqKey ReqWarpReduce      = Left (Right ())
planReqKey ReqGroupReduce     = Right Nothing
planReqKey (ReqMatrixFixed s) = Right (Just s)

decEqPlanRequest : {0 p : GpuProfileId} -> (a, b : PlanRequest p) -> Dec (a = b)
decEqPlanRequest = decBy planReqKey decEq inj
  where
    0 inj : (0 u, v : PlanRequest p) -> planReqKey u = planReqKey v -> u = v
    inj ReqElement     ReqElement     Refl = Refl
    inj ReqWarpReduce  ReqWarpReduce  Refl = Refl
    inj (ReqGroupReduce {isMetal = m1}) (ReqGroupReduce {isMetal = m2}) Refl =
      rewrite eqUnique m1 m2 in Refl
    inj (ReqMatrixFixed _) (ReqMatrixFixed _) Refl = Refl

export
decEqKernelOrder : (a, b : KernelOrder) -> Dec (a = b)
decEqKernelOrder (Rows c1 r1) (Rows c2 r2) = case (decEq c1 c2, decEq r1 r2) of
  (Yes Refl, Yes Refl) => Yes Refl
  (No neq, _) => No (\case Refl => neq Refl)
  (_, No neq) => No (\case Refl => neq Refl)
decEqKernelOrder (Grid p1 r1 f1) (Grid p2 r2 f2) = case decEq p1 p2 of
  No neq => No (\case Refl => neq Refl)
  Yes Refl => case (decEqPlanRequest r1 r2, decEq f1 f2) of
    (Yes Refl, Yes Refl) => Yes Refl
    (No neq, _) => No (\case Refl => neq Refl)
    (_, No neq) => No (\case Refl => neq Refl)
decEqKernelOrder (Rows _ _) (Grid _ _ _) = No (\case Refl impossible)
decEqKernelOrder (Grid _ _ _) (Rows _ _) = No (\case Refl impossible)

||| Sealed proof connecting a checked declaration, authenticated producer
||| table, declaration type, exact `DeclOccurrence`, and singleton site to a
||| concrete `KernelConstruction` and `KernelOrder`. Private constructor only.
export
data KernelProvenance : (0 world : CheckedWorld) -> (0 gd : GlobalDef) ->
                        (0 owner : Declaration world gd) -> KernelSite ->
                        (spec : KernelConstruction) -> (ord : KernelOrder) -> Type where
  DerivedFromDecl : {0 world : CheckedWorld} -> {0 auth : KernelProducers} ->
                    {0 gd : GlobalDef} ->
                    {0 owner : Declaration world gd} -> {0 site : KernelSite} ->
                    {0 spec : KernelConstruction} -> {0 ord : KernelOrder} ->
                    {0 meta : PMDefInfo} -> {0 source : Body Scope.empty} ->
                    {0 rawTree : CaseTree Scope.empty} ->
                    {0 clIdx : Int} -> {0 rhs : ClosedTerm} ->
                    (0 env : KernelEnv world auth) ->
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
  ||| `KernelEnv` and `TreeOf source rawTree`. Fixes the site strictly to
  ||| `kernelSiteOf owner` (no caller-supplied ordinal) and captures
  ||| extraction equality in a single pass.
  export
  deriveKernelOriginFromTree :
    {0 auth : KernelProducers} ->
    (world : CheckedWorld) ->
    (env : KernelEnv world auth) ->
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
       ((producerModule owner == worldRoot world) = True,
        ConstructedKernel spec,
        KernelOrigin world gd owner (kernelSiteOf owner) spec ord))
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
    let 0 gdTypeOk : checkKernelDeclType env gd.type = True
        gdTypeOk = rewrite sym (declarationDefEq owner) in typeOk
        0 occ : DeclOccurrence world gd Scope.empty rhs
        occ = declOccurrence owner pm raw (rewrite leafEq in HereTree) HereTerm
        0 prov : KernelProvenance world gd owner (kernelSiteOf owner) spec ord
        prov = DerivedFromDecl env pm raw leafEq occ gdTypeOk extEq Builtin.Refl
        origin : KernelOrigin world gd owner (kernelSiteOf owner) spec ord
        origin = OriginIssued localRoot ck orderOk Builtin.Refl prov
    Right (ord ** spec ** (localRoot, ck, origin))

  ||| Sole Core issuer deriving a sealed `KernelOrigin` from a checked world's
  ||| authenticated `KernelProducers` and actual `PMDef _ [] source` body.
  export
  deriveKernelOrigin :
    (world : CheckedWorld) ->
    (auth : KernelProducers) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (path : String) ->
    Core (Either FrontErr
      (ord : KernelOrder ** spec : KernelConstruction **
       ((producerModule owner == worldRoot world) = True,
        ConstructedKernel spec,
        KernelOrigin world gd owner (kernelSiteOf owner) spec ord)))
  deriveKernelOrigin world auth owner path = do
    Right env <- resolveKernelEnv world auth path | Left err => pure (Left err)
    go env (declarationDef owner).definition Builtin.Refl
    where
      go : KernelEnv world auth -> (d : Def) -> (0 defEq : (declarationDef owner).definition = d) ->
           Core (Either FrontErr
             (ord : KernelOrder ** spec : KernelConstruction **
              ((producerModule owner == worldRoot world) = True,
               ConstructedKernel spec,
               KernelOrigin world gd owner (kernelSiteOf owner) spec ord)))
      go env (PMDef meta [] source) defEq = do
        Element rawTree raw <- readTreeOf source
        let 0 pm : gd.definition = PMDef meta [] source
            pm = trans (cong (.definition) (sym (declarationDefEq owner))) defEq
        pure (deriveKernelOriginFromTree world env owner pm rawTree raw path)
      go _ _ _ = pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel declaration must be a nullary pattern-matching definition"))))

  ||| End-to-end sealed declaration derivation and admission matching A8's
  ||| `UOp.Schedule.Contraction` / `Array.Device` contract.
  export
  deriveAndAdmitKernel :
    (world : CheckedWorld) ->
    (auth : KernelProducers) ->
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
  deriveAndAdmitKernel world auth owner mkIntent path = do
    Right (ord ** spec ** (localRoot, ck, origin)) <- deriveKernelOrigin world auth owner path
      | Left err => pure (Left err)
    let Element intent intentEq = mkIntent ord spec
    case admitKernel world owner localRoot (kernelSiteOf owner) spec ord ck origin intent intentEq path of
      Left err => pure (Left err)
      Right admitted => pure (Right (ord ** spec ** intent ** (ck ** admitted)))

  ||| Exact-match issuer for `Array.Device.sourcesFromAdmitted`: rejects
  ||| changed producers, rogue `fpContractStrict`, swapped same-signature
  ||| declarations, swapped target/order, or unit-returning sources.
  export
  deriveAndAdmitExactKernel :
    (world : CheckedWorld) ->
    (auth : KernelProducers) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (ord : KernelOrder) ->
    (spec : KernelConstruction) ->
    (intent : Execution (kernelHardware ord) UOp.ExtSym.noImports) ->
    (0 intentEq : intent.artifact = EmitKernel (constructKernel spec) ord) ->
    (path : String) ->
    Core (Either FrontErr (AdmittedKernel ord spec intent world))
  deriveAndAdmitExactKernel world auth owner ord spec intent intentEq path = do
    Right (foundOrd ** foundSpec ** (localRoot, ck, origin)) <- deriveKernelOrigin world auth owner path
      | Left err => pure (Left err)
    case (decEqKernelOrder foundOrd ord, decEqKernelConstruction foundSpec spec) of
      (Yes Refl, Yes Refl) => pure (admitKernel world owner localRoot (kernelSiteOf owner) spec ord ck origin intent intentEq path)
      (No _, _) => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration kernel order differs from requested order"))))
      (_, No _) => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration kernel construction differs from requested spec"))))
