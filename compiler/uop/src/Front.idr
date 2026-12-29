-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Front

import Algebra
import Data.DPair
import Data.List
import Data.List1
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedSet as SS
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
import Front.Worker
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
placements place bodies = go SS.empty [] (concatMap bodyUses bodies)
  where
    go : SS.SortedSet (Nat, Nat, Nat) -> List (FnId, CarrierOutcome) -> List CarrierOutcome ->
         Either WireError (List (FnId, CarrierOutcome))
    go _ acc [] = Right (reverse acc)
    go seen acc (u :: rest) =
      let (fn, rgn, ord, _) = carrierSite u
      in case place fn of
           Left err => Left err
           Right f  =>
             let key = (f.ordinal, rgn.ordinal, ord)
             in if SS.contains key seen
                  then Left (ErrUnwritableFunction f)
                  else go (SS.insert key seen) ((f, u) :: acc) rest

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

record ApplyCtorAuth where
  constructor MkApplyCtorAuth
  cFixedRows     : AuthCon
  cArgRows       : AuthCon
  precEnum       : List (AuthCon, DensePrec)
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

record TargetEnums where
  constructor MkTargetEnums
  macEnum : List (AuthCon, MacTier)
  iosEnum : List (AuthCon, IosTier)
  armEnum : List (AuthCon, Arm64LinuxTier)
  x86Enum : List (AuthCon, X86Tier)

record GpuAuth where
  constructor MkGpuAuth
  appleEnum  : List (AuthCon, AppleFamily)
  bwEnum     : List (AuthCon, BlackwellArch)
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
  tileEnum  : List (AuthCon, ContractionTileKind)
  cMkSched  : AuthCon
  cReqElem  : AuthCon
  cReqWarp  : AuthCon
  cReqGroup : AuthCon
  cReqFixed : AuthCon

record AuthTable where
  constructor MkAuthTable
  base            : BaseAuth
  appCtor         : ApplyCtorAuth
  tgts            : TargetEnums
  gpu             : GpuAuth
  spcBase         : SpecBaseAuth
  spcSched        : SpecSchedAuth

||| Sealed symbol table resolved strictly from installed-package producers in
||| `CheckedWorld` (`InPackage pkg` + `moduleDeclarations`), checked once per
||| world with no circular caller-supplied `KernelProducers`.
export
data KernelEnv : (0 world : CheckedWorld) -> Type where
  MkKernelEnv : {0 world : CheckedWorld} -> (table : AuthTable) -> KernelEnv world

matchesCon : Name -> Int -> Nat -> AuthCon -> Bool
matchesCon nm tag ar c = nm == c.cName && tag == c.cTag && ar == c.cArity

matchAuthCon : AuthCon -> ClosedTerm -> Maybe (List ClosedTerm)
matchAuthCon c tm = case unwindApp (stripWrap tm) of
  (Ref _ (DataCon tag ar) nm, args) => toMaybe (matchesCon nm tag ar c) args
  _ => Nothing

matchAuthEnum : List (AuthCon, a) -> ClosedTerm -> Maybe a
matchAuthEnum cases tm = case unwindApp (stripWrap tm) of
  (Ref _ (DataCon tag ar) nm, []) => map snd (find (matchesCon nm tag ar . fst) cases)
  _ => Nothing

||| Structurally recursive directly on `ClosedTerm` using authenticated `Z`/`S`.
decodeNatTerm : BaseAuth -> ClosedTerm -> Maybe Nat
decodeNatTerm tbl (As _ _ _ p) = decodeNatTerm tbl p
decodeNatTerm _   (PrimVal _ (BI i)) = if i >= 0 then Just (cast i) else Nothing
decodeNatTerm _   (App _ (Ref _ Func f) (PrimVal _ (BI i))) =
  case naturalOperationNamed f of
    Just OfInteger => if i >= 0 then Just (cast i) else Nothing
    _ => Nothing
decodeNatTerm tbl (Ref _ (DataCon tag ar) cn) =
  toMaybe (matchesCon cn tag ar tbl.cZ) Z
decodeNatTerm tbl (App _ (Ref _ (DataCon tag ar) cn) arg) =
  if matchesCon cn tag ar tbl.cS
    then S <$> decodeNatTerm tbl arg
    else Nothing
decodeNatTerm _   _ = Nothing

decodeBoolTerm : BaseAuth -> ClosedTerm -> Maybe Bool
decodeBoolTerm tbl = matchAuthEnum [(tbl.cFalse, False), (tbl.cTrue, True)]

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

matchConHead : ClosedTerm -> Maybe (Name, Int, Nat, List ClosedTerm)
matchConHead tm = case unwindApp (stripWrap tm) of
  (Ref _ (DataCon tag ar) nm, args) => Just (nm, tag, ar, args)
  _ => Nothing

pickCon : List (AuthCon, List ClosedTerm -> Maybe a) -> ClosedTerm -> Maybe a
pickCon alts tm = do
  (nm, tag, ar, args) <- matchConHead tm
  go nm tag ar args alts
  where
    go : Name -> Int -> Nat -> List ClosedTerm -> List (AuthCon, List ClosedTerm -> Maybe a) -> Maybe a
    go _ _ _ _ [] = Nothing
    go nm tag ar args ((c, f) :: rest) =
      if matchesCon nm tag ar c then f args else go nm tag ar args rest

decodeRowExtent : AuthTable -> ClosedTerm -> Maybe RowExtent
decodeRowExtent tbl = pickCon
  [ (tbl.appCtor.cFixedRows, \case [m] => FixedRows <$> decodeNatTerm tbl.base m; _ => Nothing)
  , (tbl.appCtor.cArgRows,   \case []  => Just ArgumentRows; _ => Nothing)
  ]

decodeDensePrec : ApplyCtorAuth -> ClosedTerm -> Maybe DensePrec
decodeDensePrec a = matchAuthEnum a.precEnum

decodeRhsLayout : AuthTable -> ClosedTerm -> Maybe RhsLayout
decodeRhsLayout tbl = pickCon
  [ (tbl.appCtor.cRhsNormal,     \case [] => Just RhsNormal; _ => Nothing)
  , (tbl.appCtor.cRhsTransposed, \case [] => Just RhsTransposed; _ => Nothing)
  , (tbl.appCtor.cRhsBlockedN,   \case
      [bnTm, _] => do
        bn <- decodeNatTerm tbl.base bnTm
        case decEq (isPow2Block bn) True of
          Yes validBn => Just (RhsBlockedN bn {validBn})
          No _ => Nothing
      _ => Nothing)
  ]

decodeRowResultSpec : ApplyCtorAuth -> ClosedTerm -> Maybe RowResultSpec
decodeRowResultSpec a = pickCon
  [ (a.cRawOut,    \case []  => Just RawRowOut; _ => Nothing)
  , (a.cScaledOut, \case [b] => ScaledRowOut <$> decodeBits64Term b; _ => Nothing)
  , (a.cBothOut,   \case [b] => BothRowOut <$> decodeBits64Term b; _ => Nothing)
  ]

decodeKernelConstruction : AuthTable -> ClosedTerm -> Maybe KernelConstruction
decodeKernelConstruction tbl tm = do
  (Ref _ (DataCon tag ar) cn, nm :: rows :: args) <- pure (unwindApp (stripWrap tm)) | _ => Nothing
  PrimVal _ (Str label) <- pure (stripWrap nm) | _ => Nothing
  extent <- decodeRowExtent tbl rows
  let isCtor = matchesCon cn tag ar
      nat = decodeNatTerm tbl.base
  case args of
    [cols, inner, prec, layout, law, seed] => do
      guard (isCtor tbl.appCtor.cDenseProd)
      ConstructDenseProduct label extent <$> nat cols <*> nat inner <*> decodeDensePrec tbl.appCtor prec
        <*> decodeRhsLayout tbl layout <*> decodeFpContract tbl.base law <*> decodeBits64Term seed
    [cols, rs, cs, off, bits] => do
      guard (isCtor tbl.appCtor.cRowScale)
      ConstructRowScale label extent <$> nat cols <*> nat rs <*> nat cs <*> nat off <*> decodeBits64Term bits
    [cols, rs, cs, off, law, bits, res] => do
      guard (isCtor tbl.appCtor.cRowSum)
      ConstructRowSum label extent <$> nat cols <*> nat rs <*> nat cs <*> nat off
        <*> decodeFpContract tbl.base law <*> decodeBits64Term bits <*> decodeRowResultSpec tbl.appCtor res
    [bits] => do
      guard (isCtor tbl.appCtor.cWeightedRows)
      ConstructWeightedRows label extent <$> decodeBits64Term bits
    _ => Nothing

decodeCpuProfile : AuthTable -> ClosedTerm -> Maybe CpuProfileId
decodeCpuProfile tbl = pickCon
  [ (tbl.spcBase.cCpuMac,   \case [t] => CpuMac <$> matchAuthEnum tbl.tgts.macEnum t; _ => Nothing)
  , (tbl.spcBase.cCpuIos,   \case [t] => CpuIos <$> matchAuthEnum tbl.tgts.iosEnum t; _ => Nothing)
  , (tbl.spcBase.cCpuArm64, \case [t] => CpuArm64 <$> matchAuthEnum tbl.tgts.armEnum t; _ => Nothing)
  , (tbl.spcBase.cCpuX86,   \case [t] => CpuX86 <$> matchAuthEnum tbl.tgts.x86Enum t; _ => Nothing)
  ]

decodeCpuRequest : AuthTable -> ClosedTerm -> Maybe CpuRequest
decodeCpuRequest tbl = pickCon
  [ (tbl.spcBase.cCPUArray,  \case []     => Just CPUArray; _ => Nothing)
  , (tbl.spcBase.cCPUMatrix, \case [m, n] => [| CPUMatrix (decodeNatTerm tbl.base m) (decodeNatTerm tbl.base n) |]; _ => Nothing)
  ]

decodeGpuProfile : GpuAuth -> ClosedTerm -> Maybe GpuProfileId
decodeGpuProfile g =
  let metal = pickCon
        [ (g.cMetalM2,  \case []  => Just MetalM2; _ => Nothing)
        , (g.cMetalFam, \case [f] => MetalFamily <$> matchAuthEnum g.appleEnum f; _ => Nothing)
        ]
      ptx = pickCon
        [ (g.cPtxSm86, \case []  => Just PtxSm86; _ => Nothing)
        , (g.cPtxBW,   \case [a] => PtxBlackwell <$> matchAuthEnum g.bwEnum a; _ => Nothing)
        ]
  in pickCon
       [ (g.cProfMetal, \case [m] => ProfMetal <$> metal m; _ => Nothing)
       , (g.cProfPtx,   \case [p] => ProfPtx <$> ptx p; _ => Nothing)
       ]

decodeSchedule : AuthTable -> ClosedTerm -> Maybe ContractionSchedule
decodeSchedule tbl tm = do
  let sc = tbl.spcSched
      b  = tbl.base
  [tm', tn', tk', sgm, sgn, tx, ty, sl, sr, pad, stg, swz, dyn, tmem, clu, spk, kind, sh] <-
    matchAuthCon sc.cMkSched tm | _ => Nothing
  tk <- matchAuthEnum sc.tileEnum kind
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
decodePlanRequest tbl p =
  let sc = tbl.spcSched
      profOk : ClosedTerm -> Maybe ()
      profOk pTm = case stripWrap pTm of
        Erased _ _ => Just ()
        _ => if decodeGpuProfile tbl.gpu pTm == Just p then Just () else Nothing
  in pickCon
       [ (sc.cReqElem,  \case [pTm] => profOk pTm >> Just ReqElement; _ => Nothing)
       , (sc.cReqWarp,  \case [pTm] => profOk pTm >> Just ReqWarpReduce; _ => Nothing)
       , (sc.cReqGroup, \case
           [pTm, _] => do
             profOk pTm
             case decEq (gpuBackend p) BackendMetal of
               Yes isMetal => Just (ReqGroupReduce {isMetal})
               No _ => Nothing
           _ => Nothing)
       , (sc.cReqFixed, \case [pTm, schedTm] => profOk pTm >> (ReqMatrixFixed <$> decodeSchedule tbl schedTm); _ => Nothing)
       ]

decodeKernelOrder : AuthTable -> ClosedTerm -> Maybe KernelOrder
decodeKernelOrder tbl = pickCon
  [ (tbl.spcBase.cRows, \case [c, r] => [| Rows (decodeCpuProfile tbl c) (decodeCpuRequest tbl r) |]; _ => Nothing)
  , (tbl.spcBase.cGrid, \case
      [pTm, reqTm, lawTm] => do
        p <- decodeGpuProfile tbl.gpu pTm
        req <- decodePlanRequest tbl p reqTm
        law <- decodeFpContract tbl.base lawTm
        Just (Grid p req law)
      _ => Nothing)
  ]

||| Verify a declaration's type is exactly `(KernelConstruction, KernelOrder)`
||| using the authenticated `TyCon` names resolved in `env`.
public export
checkKernelDeclType : KernelEnv world -> ClosedTerm -> Bool
checkKernelDeclType (MkKernelEnv tbl) tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon 2) pTy, [kcArg, koArg]) => case (stripWrap kcArg, stripWrap koArg) of
    (Ref _ (TyCon 0) kcTy, Ref _ (TyCon 0) koTy) =>
      pTy == tbl.base.tyPair && kcTy == tbl.base.tyKC && koTy == tbl.base.tyKO
    _ => False
  _ => False

||| Extract `(KernelConstruction, KernelOrder)` from a leaf RHS term strictly
||| using the authenticated `CheckedWorld` constructor/function table.
public export
extractKernelTerm : KernelEnv world -> ClosedTerm -> Maybe (KernelConstruction, KernelOrder)
extractKernelTerm (MkKernelEnv tbl) rhs = case matchAuthCon tbl.base.cMkPair rhs of
  Just [_, _, specTm, ordTm] => [| MkPair (decodeKernelConstruction tbl specTm) (decodeKernelOrder tbl ordTm) |]
  _ => Nothing

ModAuth : Type
ModAuth = (ModuleIdent, Digest)

findDecl : (w : CheckedWorld) -> ModAuth -> String -> String ->
           Core (Either FrontErr (gd : GlobalDef ** Declaration w gd))
findDecl w (mod, key) leaf path = do
  Just d@(_ ** decl) <- worldModuleDeclaration w mod leaf
    | Nothing => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("missing or ambiguous declaration " ++ show mod ++ "." ++ leaf)))))
  if producerKey decl == key
    then pure (Right d)
    else pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin ("producer digest mismatch for " ++ show mod ++ "." ++ leaf)))))

requireTyCon : (w : CheckedWorld) -> ModAuth -> String -> String -> Core (Either FrontErr Name)
requireTyCon w ma@(mod, _) leaf path = do
  Right (_ ** d) <- findDecl w ma leaf path | Left e => pure (Left e)
  pure $ case (declarationDef d).definition of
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
data ExpectedBinder = PositionalArg | RecordField String | ErasedImplicit

public export
record ExpectedParam where
  constructor MkExpectedParam
  binderKind : ExpectedBinder
  wantTy     : ExpectedArgTy

epExp : ExpectedArgTy -> ExpectedParam
epExp = MkExpectedParam PositionalArg

epNamed : String -> ExpectedArgTy -> ExpectedParam
epNamed nm = MkExpectedParam (RecordField nm)

epImp : ExpectedArgTy -> ExpectedParam
epImp = MkExpectedParam ErasedImplicit

matchBinder : ExpectedBinder -> Name -> RigCount -> PiInfo (Term vs) -> Bool
matchBinder PositionalArg _ q Explicit = q == top
matchBinder (RecordField want) (UN (Basic ident)) q Explicit = q == top && ident.text == want
matchBinder ErasedImplicit _ _ Explicit = False
matchBinder ErasedImplicit _ q _ = q == erased
matchBinder _ _ _ _ = False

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
  matchBinder p.binderKind x q info
    && matchArgTy p.wantTy argTy
    && checkConSig ps wantRet scope
checkConSig _ _ _ = False

requireConSig : (w : CheckedWorld) -> ModAuth -> String -> List ExpectedParam -> Name ->
                String -> Core (Either FrontErr AuthCon)
requireConSig w ma@(mod, _) leaf params retTy path = do
  Right (_ ** d) <- findDecl w ma leaf path | Left e => pure (Left e)
  pure $ case (declarationDef d).definition of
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

-- Resolve the exact installed owner before inspecting its declarations.
-- A test executable and another package with the same exports cannot issue them.
installed : (w : CheckedWorld) -> String -> String -> List String ->
            Core (Either FrontErr ModAuth)
installed w path owner parts =
  let label = showSep "." parts
      fail : String -> Core (Either FrontErr ModAuth)
      fail = \why => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin (why ++ label)))))
  in case filter (\(m, _, _) => reverse (map (.text) (unsafeUnfoldModuleIdent m)) == parts) (worldProducers w) of
    [] => fail "missing producer module "
    [(m, key, found)] => do
      False <- pure (m == worldRoot w) | True => fail "root module cannot impersonate producer "
      let InPackage pkg = found | _ => fail "producer is not from an installed package: "
      True <- pure (pkg.name == owner) | False => fail ("unauthorized producer package " ++ pkg.name ++ " for ")
      pure (Right (m, key))
    _ => fail "ambiguous producer module "

resolveEnum : (w : CheckedWorld) -> ModAuth -> Name -> String -> List (String, a) ->
              Core (Either FrontErr (List (AuthCon, a)))
resolveEnum _ _ _ _ [] = pure (Right [])
resolveEnum w ma retTy path ((leaf, val) :: rest) = do
  Right con <- requireConSig w ma leaf [] retTy path | Left e => pure (Left e)
  Right more <- resolveEnum w ma retTy path rest | Left e => pure (Left e)
  pure (Right ((con, val) :: more))

buildTyConAuth : (w : CheckedWorld) -> ModAuth -> ModAuth -> ModAuth -> ModAuth ->
                 String -> Core (Either FrontErr TyConAuth)
buildTyConAuth w pb pt op ap path = do
  Right tyBool   <- requireTyCon w pb "Bool" path | Left e => pure (Left e)
  Right tyNat    <- requireTyCon w pt "Nat" path | Left e => pure (Left e)
  Right tyFp     <- requireTyCon w op "FpContract" path | Left e => pure (Left e)
  Right tyRowExt <- requireTyCon w ap "RowExtent" path | Left e => pure (Left e)
  Right tyPrec   <- requireTyCon w ap "DensePrec" path | Left e => pure (Left e)
  Right tyLayout <- requireTyCon w ap "RhsLayout" path | Left e => pure (Left e)
  Right tyRowRes <- requireTyCon w ap "RowResultSpec" path | Left e => pure (Left e)
  Right tyKC     <- requireTyCon w ap "KernelConstruction" path | Left e => pure (Left e)
  pure (Right (MkTyConAuth tyBool tyNat tyFp tyRowExt tyPrec tyLayout tyRowRes tyKC))

buildSpecTyAuth : (w : CheckedWorld) -> ModAuth -> ModAuth -> ModAuth ->
                  String -> Core (Either FrontErr SpecTyAuth)
buildSpecTyAuth w tp gp sp path = do
  Right tyMac    <- requireTyCon w tp "MacTier" path | Left e => pure (Left e)
  Right tyIos    <- requireTyCon w tp "IosTier" path | Left e => pure (Left e)
  Right tyArm    <- requireTyCon w tp "Arm64LinuxTier" path | Left e => pure (Left e)
  Right tyX86    <- requireTyCon w tp "X86Tier" path | Left e => pure (Left e)
  Right tyApple  <- requireTyCon w gp "AppleFamily" path | Left e => pure (Left e)
  Right tyBW     <- requireTyCon w gp "BlackwellArch" path | Left e => pure (Left e)
  Right tyMetal  <- requireTyCon w gp "MetalTier" path | Left e => pure (Left e)
  Right tyPtx    <- requireTyCon w gp "PtxTier" path | Left e => pure (Left e)
  Right tyGpu    <- requireTyCon w gp "GpuProfileId" path | Left e => pure (Left e)
  Right tyCpu    <- requireTyCon w sp "CpuProfileId" path | Left e => pure (Left e)
  Right tyCpuReq <- requireTyCon w sp "CpuRequest" path | Left e => pure (Left e)
  Right tyTile   <- requireTyCon w sp "ContractionTileKind" path | Left e => pure (Left e)
  Right tySched  <- requireTyCon w sp "ContractionSchedule" path | Left e => pure (Left e)
  Right tyPlan   <- requireTyCon w sp "PlanRequest" path | Left e => pure (Left e)
  Right tyKO     <- requireTyCon w sp "KernelOrder" path | Left e => pure (Left e)
  pure (Right (MkSpecTyAuth tyMac tyIos tyArm tyX86 tyApple tyBW tyMetal tyPtx tyGpu tyCpu tyCpuReq tyTile tySched tyPlan tyKO))

resolveStrictFp : (w : CheckedWorld) -> AuthCon -> AuthCon -> AuthCon -> ModAuth -> String ->
                  Core (Either FrontErr (Maybe Name))
resolveStrictFp w cFalse cTrue cMkFp op path = do
  Right (_ ** d) <- findDecl w op "fpContractStrict" path | Left _ => pure (Right Nothing)
  case (declarationDef d).definition of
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

buildBaseAuth : (w : CheckedWorld) -> TyConAuth -> Name ->
                ModAuth -> ModAuth -> ModAuth -> ModAuth ->
                String -> Core (Either FrontErr BaseAuth)
buildBaseAuth w tcs tyKO bi pb pt op path = do
  Right tyPair  <- requireTyCon w bi "Pair" path | Left e => pure (Left e)
  Right cMkPair <- requireConSig w bi "MkPair" [epImp ArgAnyErased, epImp ArgAnyErased, epExp ArgAnyErased, epExp ArgAnyErased] tyPair path | Left e => pure (Left e)
  Right cFalse  <- requireConSig w pb "False" [] tcs.tyBool path | Left e => pure (Left e)
  Right cTrue   <- requireConSig w pb "True" [] tcs.tyBool path | Left e => pure (Left e)
  Right cZ      <- requireConSig w pt "Z" [] tcs.tyNat path | Left e => pure (Left e)
  Right cS      <- requireConSig w pt "S" [epExp (ArgTyCon tcs.tyNat)] tcs.tyNat path | Left e => pure (Left e)
  Right cMkFp   <- requireConSig w op "MkFpContract"
    [ epNamed "allowFma"         (ArgTyCon tcs.tyBool)
    , epNamed "allowReassoc"     (ArgTyCon tcs.tyBool)
    , epNamed "allowScaleFactor" (ArgTyCon tcs.tyBool)
    , epNamed "allowApproxMath"  (ArgTyCon tcs.tyBool)
    , epNamed "allowAccWiden"    (ArgTyCon tcs.tyBool)
    ] tcs.tyFp path | Left e => pure (Left e)
  Right strictFp <- resolveStrictFp w cFalse cTrue cMkFp op path | Left e => pure (Left e)
  pure (Right (MkBaseAuth tyPair tcs.tyKC tyKO cMkPair cFalse cTrue cZ cS cMkFp strictFp))

buildApplyCtorAuth : (w : CheckedWorld) -> TyConAuth -> ModAuth -> String -> Core (Either FrontErr ApplyCtorAuth)
buildApplyCtorAuth w tcs ap path = do
  let tc = ArgTyCon
  Right cFixedRows     <- requireConSig w ap "FixedRows" [epExp (tc tcs.tyNat)] tcs.tyRowExt path | Left e => pure (Left e)
  Right cArgRows       <- requireConSig w ap "ArgumentRows" [] tcs.tyRowExt path | Left e => pure (Left e)
  Right precEnum       <- resolveEnum w ap tcs.tyPrec path
    [ ("PrecF32", PrecF32), ("PrecF16F32", PrecF16F32), ("PrecF16", PrecF16)
    , ("PrecBF16F32", PrecBF16F32), ("PrecBF16ViaF16F32", PrecBF16ViaF16F32)
    , ("PrecF16F32CastF16", PrecF16F32CastF16), ("PrecBF16F32CastBF16", PrecBF16F32CastBF16)
    ] | Left e => pure (Left e)
  Right cRhsNormal     <- requireConSig w ap "RhsNormal" [] tcs.tyLayout path | Left e => pure (Left e)
  Right cRhsTransposed <- requireConSig w ap "RhsTransposed" [] tcs.tyLayout path | Left e => pure (Left e)
  Right cRhsBlockedN   <- requireConSig w ap "RhsBlockedN" [epExp (tc tcs.tyNat), epImp ArgAnyErased] tcs.tyLayout path | Left e => pure (Left e)
  Right cRawOut        <- requireConSig w ap "RawRowOut" [] tcs.tyRowRes path | Left e => pure (Left e)
  Right cScaledOut     <- requireConSig w ap "ScaledRowOut" [epExp ArgB64] tcs.tyRowRes path | Left e => pure (Left e)
  Right cBothOut       <- requireConSig w ap "BothRowOut" [epExp ArgB64] tcs.tyRowRes path | Left e => pure (Left e)
  Right cDenseProd     <- requireConSig w ap "ConstructDenseProduct"
    [epExp ArgStr, epExp (tc tcs.tyRowExt), epExp (tc tcs.tyNat), epExp (tc tcs.tyNat),
     epExp (tc tcs.tyPrec), epExp (tc tcs.tyLayout), epExp (tc tcs.tyFp), epExp ArgB64] tcs.tyKC path | Left e => pure (Left e)
  Right cRowScale      <- requireConSig w ap "ConstructRowScale"
    [epExp ArgStr, epExp (tc tcs.tyRowExt), epExp (tc tcs.tyNat), epExp (tc tcs.tyNat),
     epExp (tc tcs.tyNat), epExp (tc tcs.tyNat), epExp ArgB64] tcs.tyKC path | Left e => pure (Left e)
  Right cRowSum        <- requireConSig w ap "ConstructRowSum"
    [epExp ArgStr, epExp (tc tcs.tyRowExt), epExp (tc tcs.tyNat), epExp (tc tcs.tyNat),
     epExp (tc tcs.tyNat), epExp (tc tcs.tyNat), epExp (tc tcs.tyFp), epExp ArgB64, epExp (tc tcs.tyRowRes)] tcs.tyKC path | Left e => pure (Left e)
  Right cWeightedRows  <- requireConSig w ap "ConstructWeightedRows"
    [epExp ArgStr, epExp (tc tcs.tyRowExt), epExp ArgB64] tcs.tyKC path | Left e => pure (Left e)
  pure (Right (MkApplyCtorAuth cFixedRows cArgRows precEnum cRhsNormal cRhsTransposed cRhsBlockedN cRawOut cScaledOut cBothOut cDenseProd cRowScale cRowSum cWeightedRows))

buildTargetEnums : (w : CheckedWorld) -> SpecTyAuth -> ModAuth -> String -> Core (Either FrontErr TargetEnums)
buildTargetEnums w st tp path = do
  Right macEnum <- resolveEnum w tp st.tyMac path
    [("MacHost", MacHost), ("MacM1", MacM1), ("MacM2", MacM2), ("MacM3", MacM3),
     ("MacM4", MacM4), ("MacM5", MacM5), ("MacM6", MacM6)] | Left e => pure (Left e)
  Right iosEnum <- resolveEnum w tp st.tyIos path [("IosIPad", IosIPad), ("IosIPhone18Pro", IosIPhone18Pro)] | Left e => pure (Left e)
  Right armEnum <- resolveEnum w tp st.tyArm path [("Arm64Linux4K", Arm64Linux4K), ("Arm64Linux16K", Arm64Linux16K)] | Left e => pure (Left e)
  Right x86Enum <- resolveEnum w tp st.tyX86 path [("Zen3", Zen3), ("Zen4", Zen4), ("Zen5", Zen5)] | Left e => pure (Left e)
  pure (Right (MkTargetEnums macEnum iosEnum armEnum x86Enum))

buildGpuAuth : (w : CheckedWorld) -> SpecTyAuth -> ModAuth -> String -> Core (Either FrontErr GpuAuth)
buildGpuAuth w st gp path = do
  let tc = ArgTyCon
  Right appleEnum  <- resolveEnum w gp st.tyApple path [("Apple10", Apple10), ("Apple11", Apple11)] | Left e => pure (Left e)
  Right bwEnum     <- resolveEnum w gp st.tyBW path [("Sm100a", Sm100a), ("Sm103a", Sm103a)] | Left e => pure (Left e)
  Right cMetalM2   <- requireConSig w gp "MetalM2" [] st.tyMetal path | Left e => pure (Left e)
  Right cMetalFam  <- requireConSig w gp "MetalFamily" [epExp (tc st.tyApple)] st.tyMetal path | Left e => pure (Left e)
  Right cPtxSm86   <- requireConSig w gp "PtxSm86" [] st.tyPtx path | Left e => pure (Left e)
  Right cPtxBW     <- requireConSig w gp "PtxBlackwell" [epExp (tc st.tyBW)] st.tyPtx path | Left e => pure (Left e)
  Right cProfMetal <- requireConSig w gp "ProfMetal" [epExp (tc st.tyMetal)] st.tyGpu path | Left e => pure (Left e)
  Right cProfPtx   <- requireConSig w gp "ProfPtx" [epExp (tc st.tyPtx)] st.tyGpu path | Left e => pure (Left e)
  pure (Right (MkGpuAuth appleEnum bwEnum cMetalM2 cMetalFam cPtxSm86 cPtxBW cProfMetal cProfPtx))

buildSpecBaseAuth : (w : CheckedWorld) -> TyConAuth -> SpecTyAuth -> ModAuth -> String -> Core (Either FrontErr SpecBaseAuth)
buildSpecBaseAuth w tcs st sp path = do
  let tc = ArgTyCon
  Right cCpuMac    <- requireConSig w sp "CpuMac" [epExp (tc st.tyMac)] st.tyCpu path | Left e => pure (Left e)
  Right cCpuIos    <- requireConSig w sp "CpuIos" [epExp (tc st.tyIos)] st.tyCpu path | Left e => pure (Left e)
  Right cCpuArm64  <- requireConSig w sp "CpuArm64" [epExp (tc st.tyArm)] st.tyCpu path | Left e => pure (Left e)
  Right cCpuX86    <- requireConSig w sp "CpuX86" [epExp (tc st.tyX86)] st.tyCpu path | Left e => pure (Left e)
  Right cCPUArray  <- requireConSig w sp "CPUArray" [] st.tyCpuReq path | Left e => pure (Left e)
  Right cCPUMatrix <- requireConSig w sp "CPUMatrix" [epExp (tc tcs.tyNat), epExp (tc tcs.tyNat)] st.tyCpuReq path | Left e => pure (Left e)
  Right cRows      <- requireConSig w sp "Rows" [epExp (tc st.tyCpu), epExp (tc st.tyCpuReq)] st.tyKO path | Left e => pure (Left e)
  Right cGrid      <- requireConSig w sp "Grid" [epExp (tc st.tyGpu), epExp (ArgTyAppAtVar st.tyPlan 0), epExp (tc tcs.tyFp)] st.tyKO path | Left e => pure (Left e)
  pure (Right (MkSpecBaseAuth cCpuMac cCpuIos cCpuArm64 cCpuX86 cCPUArray cCPUMatrix cRows cGrid))

buildSpecSchedAuth : (w : CheckedWorld) -> TyConAuth -> SpecTyAuth -> ModAuth -> String -> Core (Either FrontErr SpecSchedAuth)
buildSpecSchedAuth w tcs st sp path = do
  let tc = ArgTyCon
  Right tileEnum <- resolveEnum w sp st.tyTile path
    [ ("TileScalarExact", TileScalarExact), ("TileSimdgroupMma", TileSimdgroupMma)
    , ("TileMetal4Coop", TileMetal4Coop), ("TileAmpereMma", TileAmpereMma)
    , ("TileBlackwellTcgen05", TileBlackwellTcgen05), ("TileCpuRegBlock", TileCpuRegBlock)
    ] | Left e => pure (Left e)
  Right cMkSched <- requireConSig w sp "MkContractionSchedule"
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
    ] st.tySched path | Left e => pure (Left e)
  Right cReqElem  <- requireConSig w sp "ReqElement" [epImp (tc st.tyGpu)] st.tyPlan path | Left e => pure (Left e)
  Right cReqWarp  <- requireConSig w sp "ReqWarpReduce" [epImp (tc st.tyGpu)] st.tyPlan path | Left e => pure (Left e)
  Right cReqGroup <- requireConSig w sp "ReqGroupReduce" [epImp (tc st.tyGpu), epImp ArgAnyErased] st.tyPlan path | Left e => pure (Left e)
  Right cReqFixed <- requireConSig w sp "ReqMatrixFixed" [epImp (tc st.tyGpu), epExp (tc st.tySched)] st.tyPlan path | Left e => pure (Left e)
  pure (Right (MkSpecSchedAuth tileEnum cMkSched cReqElem cReqWarp cReqGroup cReqFixed))

||| Closed installed-package producer resolver checked once per `CheckedWorld`.
||| Rejects non-`InPackage` modules, unauthorized packages, root impersonation,
||| wrong `TyCon` heads, and same-name/same-tag/same-arity constructors whose
||| field types or named record fields were reordered.
export
resolveKernelEnv : (world : CheckedWorld) -> (path : String) ->
                   Core (Either FrontErr (KernelEnv world))
resolveKernelEnv world path = do
  Right bi <- installed world path "prelude" ["Builtin"] | Left e => pure (Left e)
  Right pb <- installed world path "prelude" ["Prelude", "Basics"] | Left e => pure (Left e)
  Right pt <- installed world path "prelude" ["Prelude", "Types"] | Left e => pure (Left e)
  Right op <- installed world path "idris-llvm-foundation" ["UOp", "Op"] | Left e => pure (Left e)
  Right ap <- installed world path "idris-llvm-pipeline" ["UOp", "Schedule", "Apply"] | Left e => pure (Left e)
  Right tp <- installed world path "idris-llvm-foundation" ["UOp", "Target"] | Left e => pure (Left e)
  Right gp <- installed world path "idris-array" ["Array", "Gpu"] | Left e => pure (Left e)
  Right sp <- installed world path "idris-llvm-pipeline" ["UOp", "Schedule", "Spec"] | Left e => pure (Left e)
  Right tcs     <- buildTyConAuth world pb pt op ap path | Left e => pure (Left e)
  Right st      <- buildSpecTyAuth world tp gp sp path | Left e => pure (Left e)
  Right base    <- buildBaseAuth world tcs st.tyKO bi pb pt op path | Left e => pure (Left e)
  Right appCtor <- buildApplyCtorAuth world tcs ap path | Left e => pure (Left e)
  Right tgts    <- buildTargetEnums world st tp path | Left e => pure (Left e)
  Right gpu     <- buildGpuAuth world st gp path | Left e => pure (Left e)
  Right spcBase <- buildSpecBaseAuth world tcs st sp path | Left e => pure (Left e)
  Right spcSch  <- buildSpecSchedAuth world tcs st sp path | Left e => pure (Left e)
  pure (Right (MkKernelEnv (MkAuthTable base appCtor tgts gpu spcBase spcSch)))

-- Exact flat structural equality helpers for KernelConstruction / KernelOrder.
-- Avoids large nested-tuple DecEq searches during elaboration.
0 eqUnique : {0 x, y : a} -> (p, q : x = y) -> p = q
eqUnique Refl Refl = Refl

pairDec : Dec (a1 = b1) -> Dec (a2 = b2) -> Dec ((a1, a2) = (b1, b2))
pairDec = UOp.Types.dec2 {f = MkPair} (\case Refl => (Refl, Refl))

dec3 : Dec (a1 = b1) -> Dec (a2 = b2) -> Dec (a3 = b3) -> Dec ((a1, a2, a3) = (b1, b2, b3))
dec3 (Yes Refl) (Yes Refl) (Yes Refl) = Yes Refl
dec3 (No h)     _          _          = No (\case Refl => h Refl)
dec3 _          (No h)     _          = No (\case Refl => h Refl)
dec3 _          _          (No h)     = No (\case Refl => h Refl)

decEqRowExtent : (a, b : RowExtent) -> Dec (a = b)
decEqRowExtent ArgumentRows  ArgumentRows  = Yes Refl
decEqRowExtent (FixedRows m) (FixedRows n) = dec1 {f = FixedRows} (\case Refl => Refl) (decEq m n)
decEqRowExtent ArgumentRows  (FixedRows _) = No (\case Refl impossible)
decEqRowExtent (FixedRows _) ArgumentRows  = No (\case Refl impossible)

public export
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

rhsLayoutCode : RhsLayout -> Bits8
rhsLayoutCode RhsNormal       = 0
rhsLayoutCode RhsTransposed   = 1
rhsLayoutCode (RhsBlockedN _) = 2

decEqRhsLayout : (a, b : RhsLayout) -> Dec (a = b)
decEqRhsLayout a b = case decEq (rhsLayoutCode a) (rhsLayoutCode b) of
  No h   => No (\eq => h (cong rhsLayoutCode eq))
  Yes eq => same a b eq
  where
    same : (x, y : RhsLayout) -> rhsLayoutCode x = rhsLayoutCode y -> Dec (x = y)
    same RhsNormal     RhsNormal     Refl = Yes Refl
    same RhsTransposed RhsTransposed Refl = Yes Refl
    same (RhsBlockedN m {validBn = v1}) (RhsBlockedN n {validBn = v2}) Refl = case decEq m n of
      Yes Refl => Yes (rewrite eqUnique v1 v2 in Refl)
      No h     => No (\case Refl => h Refl)

decEqFpContract : (a, b : FpContract) -> Dec (a = b)
decEqFpContract (MkFpContract a1 a2 a3 a4 a5) (MkFpContract b1 b2 b3 b4 b5) =
  case pairDec (dec3 (decEq a1 b1) (decEq a2 b2) (decEq a3 b3)) (pairDec (decEq a4 b4) (decEq a5 b5)) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)

rowResultCode : RowResultSpec -> Bits8
rowResultCode RawRowOut        = 0
rowResultCode (ScaledRowOut _) = 1
rowResultCode (BothRowOut _)   = 2

decEqRowResultSpec : (a, b : RowResultSpec) -> Dec (a = b)
decEqRowResultSpec a b = case decEq (rowResultCode a) (rowResultCode b) of
  No h   => No (\eq => h (cong rowResultCode eq))
  Yes eq => same a b eq
  where
    same : (x, y : RowResultSpec) -> rowResultCode x = rowResultCode y -> Dec (x = y)
    same RawRowOut        RawRowOut        Refl = Yes Refl
    same (ScaledRowOut x) (ScaledRowOut y) Refl = dec1 {f = ScaledRowOut} (\case Refl => Refl) (decEq x y)
    same (BothRowOut x)   (BothRowOut y)   Refl = dec1 {f = BothRowOut} (\case Refl => Refl) (decEq x y)

kcCode : KernelConstruction -> Bits8
kcCode (ConstructDenseProduct {}) = 0
kcCode (ConstructRowScale {})     = 1
kcCode (ConstructRowSum {})       = 2
kcCode (ConstructWeightedRows {}) = 3

export
decEqKernelConstruction : (a, b : KernelConstruction) -> Dec (a = b)
decEqKernelConstruction a b = case decEq (kcCode a) (kcCode b) of
  No h   => No (\eq => h (cong kcCode eq))
  Yes eq => same a b eq
  where
    same : (x, y : KernelConstruction) -> kcCode x = kcCode y -> Dec (x = y)
    same (ConstructDenseProduct n1 r1 c1 k1 p1 l1 f1 s1) (ConstructDenseProduct n2 r2 c2 k2 p2 l2 f2 s2) Refl =
      case pairDec (pairDec (pairDec (decEq n1 n2) (decEqRowExtent r1 r2)) (pairDec (decEq c1 c2) (decEq k1 k2)))
                   (pairDec (pairDec (decEqDensePrec p1 p2) (decEqRhsLayout l1 l2)) (pairDec (decEqFpContract f1 f2) (decEq s1 s2))) of
        Yes Refl => Yes Refl
        No h     => No (\case Refl => h Refl)
    same (ConstructRowScale n1 r1 c1 rs1 cs1 o1 b1) (ConstructRowScale n2 r2 c2 rs2 cs2 o2 b2) Refl =
      case pairDec (pairDec (decEq n1 n2) (decEqRowExtent r1 r2))
                   (pairDec (dec3 (decEq c1 c2) (decEq rs1 rs2) (decEq cs1 cs2)) (pairDec (decEq o1 o2) (decEq b1 b2))) of
        Yes Refl => Yes Refl
        No h     => No (\case Refl => h Refl)
    same (ConstructRowSum n1 r1 c1 rs1 cs1 o1 f1 b1 res1) (ConstructRowSum n2 r2 c2 rs2 cs2 o2 f2 b2 res2) Refl =
      case dec3 (dec3 (decEq n1 n2) (decEqRowExtent r1 r2) (decEq c1 c2))
                (dec3 (decEq rs1 rs2) (decEq cs1 cs2) (decEq o1 o2))
                (dec3 (decEqFpContract f1 f2) (decEq b1 b2) (decEqRowResultSpec res1 res2)) of
        Yes Refl => Yes Refl
        No h     => No (\case Refl => h Refl)
    same (ConstructWeightedRows n1 r1 b1) (ConstructWeightedRows n2 r2 b2) Refl =
      case dec3 (decEq n1 n2) (decEqRowExtent r1 r2) (decEq b1 b2) of
        Yes Refl => Yes Refl
        No h     => No (\case Refl => h Refl)

cpuProfCode : CpuProfileId -> Bits8
cpuProfCode (CpuMac _)   = 0
cpuProfCode (CpuIos _)   = 1
cpuProfCode (CpuArm64 _) = 2
cpuProfCode (CpuX86 _)   = 3

decEqCpuProfile : (a, b : CpuProfileId) -> Dec (a = b)
decEqCpuProfile a b = case decEq (cpuProfCode a) (cpuProfCode b) of
  No h   => No (\eq => h (cong cpuProfCode eq))
  Yes eq => same a b eq
  where
    same : (x, y : CpuProfileId) -> cpuProfCode x = cpuProfCode y -> Dec (x = y)
    same (CpuMac x)   (CpuMac y)   Refl = dec1 {f = CpuMac} (\case Refl => Refl) (decEq x y)
    same (CpuIos x)   (CpuIos y)   Refl = dec1 {f = CpuIos} (\case Refl => Refl) (decEq x y)
    same (CpuArm64 x) (CpuArm64 y) Refl = dec1 {f = CpuArm64} (\case Refl => Refl) (decEq x y)
    same (CpuX86 x)   (CpuX86 y)   Refl = dec1 {f = CpuX86} (\case Refl => Refl) (decEq x y)

decEqCpuRequest : (a, b : CpuRequest) -> Dec (a = b)
decEqCpuRequest CPUArray          CPUArray          = Yes Refl
decEqCpuRequest (CPUMatrix m1 n1) (CPUMatrix m2 n2) =
  UOp.Types.dec2 {f = CPUMatrix} (\case Refl => (Refl, Refl)) (decEq m1 m2) (decEq n1 n2)
decEqCpuRequest CPUArray        (CPUMatrix _ _) = No (\case Refl impossible)
decEqCpuRequest (CPUMatrix _ _) CPUArray        = No (\case Refl impossible)

decEqContractionSchedule : (a, b : ContractionSchedule) -> Dec (a = b)
decEqContractionSchedule
  (MkContractionSchedule a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18)
  (MkContractionSchedule b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18) =
  case pairDec
         (dec3 (dec3 (decEq a1 b1) (decEq a2 b2) (decEq a3 b3))
               (dec3 (decEq a4 b4) (decEq a5 b5) (decEq a6 b6))
               (dec3 (decEq a7 b7) (decEq a8 b8) (decEq a9 b9)))
         (dec3 (dec3 (decEq a10 b10) (decEq a11 b11) (decEq a12 b12))
               (dec3 (decEq a13 b13) (decEq a14 b14) (decEq a15 b15))
               (dec3 (decEq a16 b16) (decEq a17 b17) (decEq a18 b18))) of
    Yes Refl => Yes Refl
    No h     => No (\case Refl => h Refl)

planReqCode : PlanRequest p -> Bits8
planReqCode ReqElement         = 0
planReqCode ReqWarpReduce      = 1
planReqCode ReqGroupReduce     = 2
planReqCode (ReqMatrixFixed _) = 3

decEqPlanRequest : {0 p : GpuProfileId} -> (a, b : PlanRequest p) -> Dec (a = b)
decEqPlanRequest a b = case decEq (planReqCode a) (planReqCode b) of
  No h   => No (\eq => h (cong planReqCode eq))
  Yes eq => same a b eq
  where
    same : (x, y : PlanRequest p) -> planReqCode x = planReqCode y -> Dec (x = y)
    same ReqElement    ReqElement    Refl = Yes Refl
    same ReqWarpReduce ReqWarpReduce Refl = Yes Refl
    same (ReqGroupReduce {isMetal = m1}) (ReqGroupReduce {isMetal = m2}) Refl =
      Yes (rewrite eqUnique m1 m2 in Refl)
    same (ReqMatrixFixed s1) (ReqMatrixFixed s2) Refl =
      dec1 {f = ReqMatrixFixed} (\case Refl => Refl) (decEqContractionSchedule s1 s2)

export
decEqKernelOrder : (a, b : KernelOrder) -> Dec (a = b)
decEqKernelOrder (Rows c1 r1) (Rows c2 r2) =
  UOp.Types.dec2 {f = Rows} (\case Refl => (Refl, Refl)) (decEqCpuProfile c1 c2) (decEqCpuRequest r1 r2)
decEqKernelOrder (Grid p1 r1 f1) (Grid p2 r2 f2) = case decEq p1 p2 of
  No h     => No (\case Refl => h Refl)
  Yes Refl => UOp.Types.dec2 {f = Grid p1} (\case Refl => (Refl, Refl)) (decEqPlanRequest r1 r2) (decEqFpContract f1 f2)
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

export
data ImageLibrary : ImageKind -> Type where
  NoLibrary   : ImageLibrary ProgramImage
  WithLibrary : {0 rawSums : List (Nat, List (List Ty))} -> {0 rootFns : List FnGraph} ->
                AdmittedContract contract rawSums rootFns -> ImageLibrary (LibraryImage contract)

admitImageContract : (img : ImageKind) -> (ds : Declarations) -> List1 FnGraph -> Either AdmitError (ImageLibrary img)
admitImageContract ProgramImage _ _ = Right NoLibrary
admitImageContract (LibraryImage contract) ds entryFns =
  map WithLibrary (mapFst (ErrInvalidContract . show) (admitLibraryContractForDecls contract ds (forget entryFns)))

export
libraryOps : ImageLibrary (LibraryImage contract) -> List WireOp
libraryOps (WithLibrary c) = contractOps c

export
libraryDefs : ImageLibrary (LibraryImage contract) -> List WireDef
libraryDefs (WithLibrary c) = contractDefs c

export
0 libraryReleased : (lib : ImageLibrary (LibraryImage contract)) ->
                    decodeRelease contract = Right (libraryOps lib, libraryDefs lib)
libraryReleased (WithLibrary c) = contractReleased c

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
             (0 lib : ImageLibrary img) ->
             (0 contractOk : admitImageContract img (linkedDeclarations chk.linked) entryFns = Right lib) ->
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
  admissionProducers (Issued _ _ fromWorld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = fromWorld
  admissionProducers (KernelIssued _ _ _ fromWorld _ _ _ _ _ _ _ _) = fromWorld

  export
  data SourceGraph : (0 hw : HwTarget) -> (0 imports : RustRegistry) -> Type where
    Translated : {0 world : CheckedWorld} -> Execution hw imports -> (image : ImageKind) -> String ->
                 (checked : VerifiedModule PhPreDefunc imports) -> (facts : Interpretation) ->
                 (decls : Declarations) -> (0 declsEq : decls = linkedDeclarations checked.linked) ->
                 ImageLibrary image ->
                 (0 issued : Admission world image checked facts) -> SourceGraph hw imports

  export 0 (.checkedIn) : SourceGraph hw imports -> CheckedWorld
  (.checkedIn) (Translated {world} _ _ _ _ _ _ _ _ _) = world
  export (.intent) : SourceGraph hw imports -> Execution hw imports
  (.intent) (Translated intent _ _ _ _ _ _ _ _) = intent
  export (.product) : SourceGraph hw imports -> ImageKind
  (.product) (Translated _ image _ _ _ _ _ _ _) = image
  export (.origin) : SourceGraph hw imports -> String
  (.origin) (Translated _ _ path _ _ _ _ _ _) = path
  export (.input) : SourceGraph hw imports -> VerifiedModule PhPreDefunc imports
  (.input) (Translated _ _ _ graph _ _ _ _ _) = graph
  export (.interpretation) : SourceGraph hw imports -> Interpretation
  (.interpretation) (Translated _ _ _ _ facts _ _ _ _) = facts

  ||| Single checked `Declarations` (incl. `declaredSumTree` and `sumImmutable`)
  ||| built once at admission and carried through downstream verification.
  export
  sourceDeclarations : SourceGraph hw imports -> Declarations
  sourceDeclarations (Translated _ _ _ _ _ decls _ _ _) = decls

  export
  0 sourceDeclarationsEq : (src : SourceGraph hw imports) ->
                           sourceDeclarations src = linkedDeclarations src.input.linked
  sourceDeclarationsEq (Translated _ _ _ _ _ _ eq _ _) = eq

  export
  0 sourceDeclaredSums : (src : SourceGraph hw imports) ->
                         declaredSums (sourceDeclarations src) = src.input.mod.sums
  sourceDeclaredSums src =
    rewrite sourceDeclarationsEq src in linkedDeclaredSums src.input.linked

  ||| Sealed library contract decoded and order-verified once at admission.
  export
  sourceLibrary : (src : SourceGraph hw imports) -> ImageLibrary src.product
  sourceLibrary (Translated _ _ _ _ _ _ _ lib _) = lib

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
    Element lib contractOk <- checkOk (admitImageContract image (linkedDeclarations linked) entryFns) (ErrInternal path . Unadmitted)
    Element uses sites <- checkOk (placements place bodies) (ErrInternal path . Misbuilt . show)
    Right (Element (Translated {world} intent image path (MkVerifiedModule m linked)
      (Interpreted (producerKeys world) uses Nothing) (linkedDeclarations linked) Builtin.Refl lib
      (Issued owner localRoot Builtin.Refl Builtin.Refl worker source others workers plan targets start workersInBound
              wrappers raw made selected bodies listed exact place numEq labels
              entryFns entries lib contractOk sites))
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
      (Interpreted (p :: ps) [] (Just site)) (linkedDeclarations linked) Builtin.Refl NoLibrary
      (KernelIssued owner localRoot site (sym prodEq) Builtin.Refl spec ord ck provenance Builtin.Refl labels Builtin.Refl))
      ((Builtin.Refl, intentEq), (Builtin.Refl, Builtin.Refl)))

  0 DerivedKernel : (0 world : CheckedWorld) -> {0 gd : GlobalDef} -> (0 owner : Declaration world gd) -> Type
  DerivedKernel world owner =
    (ord : KernelOrder ** spec : KernelConstruction **
     Subset (ConstructedKernel spec, KernelOrigin world gd owner (kernelSiteOf owner) spec ord)
            (\_ => (producerModule owner == worldRoot world) = True))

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
    Either FrontErr (DerivedKernel world owner)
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
    Core (Either FrontErr (DerivedKernel world owner))
  deriveKernelOriginWithEnv world env owner path =
    go (declarationDef owner).definition Builtin.Refl
    where
      go : (d : Def) -> (0 defEq : (declarationDef owner).definition = d) ->
           Core (Either FrontErr (DerivedKernel world owner))
      go (PMDef meta [] source) defEq = do
        Element rawTree raw <- readTreeOf source
        let 0 pm : (gd.definition = PMDef meta [] source)
            pm = trans (cong (.definition) (sym (declarationDefEq owner))) defEq
        pure (deriveKernelOriginFromTree world env owner pm rawTree raw path)
      go _ _ = pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel declaration must be a nullary pattern-matching definition"))))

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
    Right env <- resolveKernelEnv world path | Left err => pure (Left err)
    Right (foundOrd ** foundSpec ** Element (ck, origin) localRoot) <- deriveKernelOriginWithEnv world env owner path
      | Left err => pure (Left err)
    case (decEqKernelOrder foundOrd ord, decEqKernelConstruction foundSpec spec) of
      (Yes Refl, Yes Refl) => pure (admitKernel world owner localRoot (kernelSiteOf owner) spec ord ck origin intent intentEq path)
      (No _, _) => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration kernel order differs from requested order"))))
      (_, No _) => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration kernel construction differs from requested spec"))))
