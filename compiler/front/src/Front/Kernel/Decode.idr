-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Front.Kernel.Decode

import Data.DPair
import Data.List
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
import Front.Diag
import Front.Lower.Unify
import Idris.Snapshot
import UOp.Arena
import UOp.Contract
import UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

record AuthCon where
  constructor MkAuthCon
  cName  : Name
  cTag   : Int
  cArity : Nat

||| Sealed installed-package kernel decoder resolved strictly from
||| `CheckedWorld` (`InPackage pkg` + `worldModuleDeclaration`), checked once
||| per world with no circular caller-supplied `KernelProducers`.
export
data KernelEnv : (0 world : CheckedWorld) -> Type where
  MkKernelEnv : {0 world : CheckedWorld} ->
                (tyPair, tyKC, tyKO : Name) ->
                (extract : ClosedTerm -> Maybe (KernelConstruction, KernelOrder)) ->
                KernelEnv world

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
decodeNatTerm : (cZ, cS : AuthCon) -> ClosedTerm -> Maybe Nat
decodeNatTerm cZ cS (As _ _ _ p) = decodeNatTerm cZ cS p
decodeNatTerm _  _  (PrimVal _ (BI i)) = if i >= 0 then Just (cast i) else Nothing
decodeNatTerm _  _  (App _ (Ref _ Func f) (PrimVal _ (BI i))) =
  case naturalOperationNamed f of
    Just OfInteger => if i >= 0 then Just (cast i) else Nothing
    _ => Nothing
decodeNatTerm cZ _  (Ref _ (DataCon tag ar) cn) =
  toMaybe (matchesCon cn tag ar cZ) Z
decodeNatTerm cZ cS (App _ (Ref _ (DataCon tag ar) cn) arg) =
  if matchesCon cn tag ar cS
    then S <$> decodeNatTerm cZ cS arg
    else Nothing
decodeNatTerm _  _  _ = Nothing

decodeBits64Term : ClosedTerm -> Maybe Bits64
decodeBits64Term tm = case stripWrap tm of
  PrimVal _ (B64 w) => Just w
  _ => Nothing

decodeFpLit : AuthCon -> AuthCon -> AuthCon -> ClosedTerm -> Maybe FpContract
decodeFpLit cFalse cTrue cMkFp tm = do
  [a, b, c, d, e] <- matchAuthCon cMkFp tm | _ => Nothing
  let bOf = matchAuthEnum [(cFalse, False), (cTrue, True)]
  [| MkFpContract (bOf a) (bOf b) (bOf c) (bOf d) (bOf e) |]

pickCon : List (AuthCon, List ClosedTerm -> Maybe a) -> ClosedTerm -> Maybe a
pickCon alts tm = do
  (Ref _ (DataCon tag ar) nm, args) <- pure (unwindApp (stripWrap tm)) | _ => Nothing
  go nm tag ar args alts
  where
    go : Name -> Int -> Nat -> List ClosedTerm -> List (AuthCon, List ClosedTerm -> Maybe a) -> Maybe a
    go _ _ _ _ [] = Nothing
    go nm tag ar args ((c, f) :: rest) =
      if matchesCon nm tag ar c then f args else go nm tag ar args rest

||| Verify a declaration's type is exactly `(KernelConstruction, KernelOrder)`
||| using the authenticated `TyCon` names resolved in `env`.
public export
checkKernelDeclType : KernelEnv world -> ClosedTerm -> Bool
checkKernelDeclType (MkKernelEnv tyPair tyKC tyKO _) tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon 2) pTy, [kcArg, koArg]) => case (stripWrap kcArg, stripWrap koArg) of
    (Ref _ (TyCon 0) kcTy, Ref _ (TyCon 0) koTy) =>
      pTy == tyPair && kcTy == tyKC && koTy == tyKO
    _ => False
  _ => False

||| Extract `(KernelConstruction, KernelOrder)` from a leaf RHS term strictly
||| using the authenticated `CheckedWorld` decoder in `env`.
public export
extractKernelTerm : KernelEnv world -> ClosedTerm -> Maybe (KernelConstruction, KernelOrder)
extractKernelTerm (MkKernelEnv _ _ _ extract) = extract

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

data Res : Type -> Type where
  MkRes : Core (Either FrontErr a) -> Res a

runRes : Res a -> Core (Either FrontErr a)
runRes (MkRes m) = m

Functor Res where
  map f (MkRes m) = MkRes (do x <- m; pure (map f x))

Applicative Res where
  pure x = MkRes (pure (Right x))
  MkRes mf <*> MkRes mx = MkRes (do
    Right f <- mf | Left e => pure (Left e)
    x <- mx
    pure (map f x))

Monad Res where
  MkRes mx >>= k = MkRes (do
    Right x <- mx | Left e => pure (Left e)
    runRes (k x))

-- Client policies use only Prelude and Array.Gpu. The full kernel
-- declaration decoder consumes the same authenticated plan constructors.
export
data GpuEnv : (0 world : CheckedWorld) -> Type where
  MkGpuEnv : (tyBool, tyNat, tyGpu, tyPlan : Name) ->
             (cFalse, cTrue, cZ, cS : AuthCon) ->
             (ClosedTerm -> Maybe GpuProfileId) ->
             ((p : GpuProfileId) -> ClosedTerm -> Maybe (PlanRequest p)) ->
             GpuEnv world

resolveGpuEnv : (world : CheckedWorld) -> String -> Res (GpuEnv world)
resolveGpuEnv world path = do
  let pkg = \owner, parts => MkRes (installed world path owner parts)
      tc  = \ma, nm => MkRes (requireTyCon world ma nm path)
      con = \ma, nm, ps, r => MkRes (requireConSig world ma nm ps r path)
      en : {0 a : Type} -> ModAuth -> Name -> List (String, a) -> Res (ClosedTerm -> Maybe a)
      en ma r xs = matchAuthEnum <$> MkRes (resolveEnum world ma r path xs)
      t   = ArgTyCon
  pb <- pkg "prelude" ["Prelude", "Basics"]
  pt <- pkg "prelude" ["Prelude", "Types"]
  gp <- pkg "idris-array" ["Array", "Gpu"]
  tyBool   <- tc pb "Bool"
  tyNat    <- tc pt "Nat"
  tyApple  <- tc gp "AppleFamily"
  tyBW     <- tc gp "BlackwellArch"
  tyMetal  <- tc gp "MetalTier"
  tyPtx    <- tc gp "PtxTier"
  tyGpu    <- tc gp "GpuProfileId"
  tyTile   <- tc gp "ContractionTileKind"
  tySched  <- tc gp "ContractionSchedule"
  tyPlan   <- tc gp "PlanRequest"
  cFalse   <- con pb "False" [] tyBool
  cTrue    <- con pb "True" [] tyBool
  cZ       <- con pt "Z" [] tyNat
  cS       <- con pt "S" [epExp (t tyNat)] tyNat
  dApple         <- en gp tyApple [("Apple10", Apple10), ("Apple11", Apple11)]
  dBW            <- en gp tyBW [("Sm100a", Sm100a), ("Sm103a", Sm103a)]
  cMetalM2       <- con gp "MetalM2" [] tyMetal
  cMetalFam      <- con gp "MetalFamily" [epExp (t tyApple)] tyMetal
  cPtxSm86       <- con gp "PtxSm86" [] tyPtx
  cPtxBW         <- con gp "PtxBlackwell" [epExp (t tyBW)] tyPtx
  cProfMetal     <- con gp "ProfMetal" [epExp (t tyMetal)] tyGpu
  cProfPtx       <- con gp "ProfPtx" [epExp (t tyPtx)] tyGpu
  dTile          <- en gp tyTile
    [ ("TileScalarExact", TileScalarExact), ("TileSimdgroupMma", TileSimdgroupMma)
    , ("TileMetal4Coop", TileMetal4Coop), ("TileAmpereMma", TileAmpereMma)
    , ("TileBlackwellTcgen05", TileBlackwellTcgen05), ("TileCpuRegBlock", TileCpuRegBlock) ]
  cMkSched       <- con gp "MkContractionSchedule"
    [ epNamed "tileM" (t tyNat), epNamed "tileN" (t tyNat), epNamed "tileK" (t tyNat)
    , epNamed "sgM" (t tyNat), epNamed "sgN" (t tyNat), epNamed "threadsX" (t tyNat), epNamed "threadsY" (t tyNat)
    , epNamed "stageLhsSmem" (t tyBool), epNamed "stageRhsSmem" (t tyBool)
    , epNamed "smemPadElems" (t tyNat), epNamed "pipelineStages" (t tyNat)
    , epNamed "useXorSwizzle" (t tyBool), epNamed "dynamicSharedOptIn" (t tyBool)
    , epNamed "tmemCols" (t tyNat), epNamed "clusterBlocks" (t tyNat), epNamed "splitK" (t tyNat)
    , epNamed "tileKind" (t tyTile), epNamed "sharedBytes" (t tyNat) ] tySched
  cReqElem       <- con gp "ReqElement" [epImp (t tyGpu)] tyPlan
  cReqWarp       <- con gp "ReqWarpReduce" [epImp (t tyGpu)] tyPlan
  cReqGroup      <- con gp "ReqGroupReduce" [epImp (t tyMetal)] tyPlan
  cReqFixed      <- con gp "ReqMatrixFixed" [epImp (t tyGpu), epExp (t tySched)] tyPlan
  let nat : ClosedTerm -> Maybe Nat
      nat = decodeNatTerm cZ cS
      bl : ClosedTerm -> Maybe Bool
      bl = matchAuthEnum [(cFalse, False), (cTrue, True)]
      dMetal : ClosedTerm -> Maybe MetalTier
      dMetal = pickCon [(cMetalM2, \case [] => Just MetalM2; _ => Nothing),
                        (cMetalFam, \case [f] => MetalFamily <$> dApple f; _ => Nothing)]
      dPtx : ClosedTerm -> Maybe PtxTier
      dPtx = pickCon [(cPtxSm86, \case [] => Just PtxSm86; _ => Nothing),
                        (cPtxBW, \case [a] => PtxBlackwell <$> dBW a; _ => Nothing)]
      dGpu : ClosedTerm -> Maybe GpuProfileId
      dGpu = pickCon [(cProfMetal, \case [m] => ProfMetal <$> dMetal m; _ => Nothing),
                        (cProfPtx, \case [p'] => ProfPtx <$> dPtx p'; _ => Nothing)]
      dSched : ClosedTerm -> Maybe ContractionSchedule
      dSched = \tm => do
        [tm', tn', tk', sgm, sgn, tx, ty, sl, sr, pad, stg, swz, dyn, tmem, clu, spk, kind, sh] <- matchAuthCon cMkSched tm | _ => Nothing
        tk <- dTile kind
        [| MkContractionSchedule (nat tm') (nat tn') (nat tk') (nat sgm) (nat sgn) (nat tx) (nat ty)
             (bl sl) (bl sr) (nat pad) (nat stg) (bl swz) (bl dyn) (nat tmem) (nat clu) (nat spk) (pure tk) (nat sh) |]
      dGroup : (p : GpuProfileId) -> List ClosedTerm -> Maybe (PlanRequest p)
      dGroup (ProfMetal tier) [tierTm] = case stripWrap tierTm of
        Erased _ _ => Just ReqGroupReduce
        _ => if dMetal tierTm == Just tier then Just ReqGroupReduce else Nothing
      dGroup _ _ = Nothing
      dPlan : (p : GpuProfileId) -> ClosedTerm -> Maybe (PlanRequest p)
      dPlan p =
        let profOk : ClosedTerm -> Maybe ()
            profOk pTm = case stripWrap pTm of Erased _ _ => Just (); _ => if dGpu pTm == Just p then Just () else Nothing
        in pickCon [(cReqElem, \case [pTm] => profOk pTm >> Just ReqElement; _ => Nothing),
                    (cReqWarp, \case [pTm] => profOk pTm >> Just ReqWarpReduce; _ => Nothing),
                    (cReqGroup, dGroup p),
                    (cReqFixed, \case [pTm, sch] => profOk pTm >> (ReqMatrixFixed <$> dSched sch); _ => Nothing)]
  pure (MkGpuEnv tyBool tyNat tyGpu tyPlan cFalse cTrue cZ cS dGpu dPlan)

export
profileRequest : GpuEnv world -> (p : GpuProfileId) -> ClosedTerm -> ClosedTerm -> Maybe (PlanRequest p)
profileRequest (MkGpuEnv _ _ _ tyPlan _ _ _ _ dGpu dPlan) p ty rhs =
  case unwindApp (stripWrap ty) of
    (Ref _ (TyCon 1) nm, [profile]) => do
      guard (nm == tyPlan && dGpu profile == Just p)
      dPlan p rhs
    _ => Nothing

||| Closed installed-package producer resolver checked once per `CheckedWorld`.
||| Rejects non-`InPackage` modules, unauthorized packages, root impersonation,
||| wrong `TyCon` heads, and same-name/same-tag/same-arity constructors whose
||| field types or named record fields were reordered.
export
resolveKernelEnv : (world : CheckedWorld) -> (path : String) ->
                   Core (Either FrontErr (KernelEnv world))
resolveKernelEnv world path = runRes $ do
  let pkg = \owner, parts => MkRes (installed world path owner parts)
      tc  = \ma, nm => MkRes (requireTyCon world ma nm path)
      con = \ma, nm, ps, r => MkRes (requireConSig world ma nm ps r path)
      en : {0 a : Type} -> ModAuth -> Name -> List (String, a) -> Res (ClosedTerm -> Maybe a)
      en ma r xs = matchAuthEnum <$> MkRes (resolveEnum world ma r path xs)
      t   = ArgTyCon
  MkGpuEnv tyBool tyNat tyGpu tyPlan cFalse cTrue cZ cS dGpu dPlan <- resolveGpuEnv world path
  bi <- pkg "prelude" ["Builtin"]
  op <- pkg "idris-llvm-foundation" ["UOp", "Op"]
  ap <- pkg "idris-llvm-pipeline" ["UOp", "Schedule", "Apply"]
  tp <- pkg "idris-llvm-foundation" ["UOp", "Target"]
  sp <- pkg "idris-llvm-pipeline" ["UOp", "Schedule", "Spec"]
  tyPair   <- tc bi "Pair"
  tyFp     <- tc op "FpContract"
  tyRowExt <- tc ap "RowExtent"
  tyPrec   <- tc ap "DensePrec"
  tyLayout <- tc ap "RhsLayout"
  tyRowRes <- tc ap "RowResultSpec"
  tyKC     <- tc ap "KernelConstruction"
  tyMac    <- tc tp "MacTier"
  tyIos    <- tc tp "IosTier"
  tyArm    <- tc tp "Arm64LinuxTier"
  tyX86    <- tc tp "X86Tier"
  tyCpu    <- tc sp "CpuProfileId"
  tyCpuReq <- tc sp "CpuRequest"
  tyKO     <- tc sp "KernelOrder"
  cMkPair  <- con bi "MkPair" [epImp ArgAnyErased, epImp ArgAnyErased, epExp ArgAnyErased, epExp ArgAnyErased] tyPair
  cMkFp    <- con op "MkFpContract"
    [ epNamed "allowFma" (t tyBool), epNamed "allowReassoc" (t tyBool)
    , epNamed "allowScaleFactor" (t tyBool), epNamed "allowApproxMath" (t tyBool)
    , epNamed "allowAccWiden" (t tyBool) ] tyFp
  strictFp <- MkRes (resolveStrictFp world cFalse cTrue cMkFp op path)
  cFixedRows     <- con ap "FixedRows" [epExp (t tyNat)] tyRowExt
  cArgRows       <- con ap "ArgumentRows" [] tyRowExt
  dPrec          <- en ap tyPrec
    [ ("PrecF32", PrecF32), ("PrecF16F32", PrecF16F32), ("PrecF16", PrecF16)
    , ("PrecBF16F32", PrecBF16F32), ("PrecBF16ViaF16F32", PrecBF16ViaF16F32)
    , ("PrecF16F32CastF16", PrecF16F32CastF16), ("PrecBF16F32CastBF16", PrecBF16F32CastBF16) ]
  cRhsNormal     <- con ap "RhsNormal" [] tyLayout
  cRhsTransposed <- con ap "RhsTransposed" [] tyLayout
  cRhsBlockedN   <- con ap "RhsBlockedN" [epExp (t tyNat), epImp ArgAnyErased] tyLayout
  cRawOut        <- con ap "RawRowOut" [] tyRowRes
  cScaledOut     <- con ap "ScaledRowOut" [epExp ArgB64] tyRowRes
  cBothOut       <- con ap "BothRowOut" [epExp ArgB64] tyRowRes
  cDenseProd     <- con ap "ConstructDenseProduct"
    [epExp ArgStr, epExp (t tyRowExt), epExp (t tyNat), epExp (t tyNat),
     epExp (t tyPrec), epExp (t tyLayout), epExp (t tyFp), epExp ArgB64] tyKC
  cRowScale      <- con ap "ConstructRowScale"
    [epExp ArgStr, epExp (t tyRowExt), epExp (t tyNat), epExp (t tyNat),
     epExp (t tyNat), epExp (t tyNat), epExp ArgB64] tyKC
  cRowSum        <- con ap "ConstructRowSum"
    [epExp ArgStr, epExp (t tyRowExt), epExp (t tyNat), epExp (t tyNat),
     epExp (t tyNat), epExp (t tyNat), epExp (t tyFp), epExp ArgB64, epExp (t tyRowRes)] tyKC
  cWeightedRows  <- con ap "ConstructWeightedRows"
    [epExp ArgStr, epExp (t tyRowExt), epExp ArgB64] tyKC
  dMac           <- en tp tyMac [("MacHost", MacHost), ("MacM1", MacM1), ("MacM2", MacM2), ("MacM3", MacM3),
                                ("MacM4", MacM4), ("MacM5", MacM5), ("MacM6", MacM6)]
  dIos           <- en tp tyIos [("IosIPad", IosIPad), ("IosIPhone18Pro", IosIPhone18Pro)]
  dArm           <- en tp tyArm [("Arm64Linux4K", Arm64Linux4K), ("Arm64Linux16K", Arm64Linux16K)]
  dX86           <- en tp tyX86 [("Zen3", Zen3), ("Zen4", Zen4), ("Zen5", Zen5)]
  cCpuMac        <- con sp "CpuMac" [epExp (t tyMac)] tyCpu
  cCpuIos        <- con sp "CpuIos" [epExp (t tyIos)] tyCpu
  cCpuArm64      <- con sp "CpuArm64" [epExp (t tyArm)] tyCpu
  cCpuX86        <- con sp "CpuX86" [epExp (t tyX86)] tyCpu
  cCPUArray      <- con sp "CPUArray" [] tyCpuReq
  cCPUMatrix     <- con sp "CPUMatrix" [epExp (t tyNat), epExp (t tyNat)] tyCpuReq
  cRows          <- con sp "Rows" [epExp (t tyCpu), epExp (t tyCpuReq)] tyKO
  cGrid          <- con sp "Grid" [epExp (t tyGpu), epExp (ArgTyAppAtVar tyPlan 0), epExp (t tyFp)] tyKO
  let nat : ClosedTerm -> Maybe Nat
      nat = decodeNatTerm cZ cS
      fp : ClosedTerm -> Maybe FpContract
      fp = \tm => case stripWrap tm of
              Ref _ Func nm => if strictFp == Just nm then Just fpContractStrict else Nothing
              other => decodeFpLit cFalse cTrue cMkFp other
      dExtent : ClosedTerm -> Maybe RowExtent
      dExtent = pickCon [(cFixedRows, \case [m] => FixedRows <$> nat m; _ => Nothing),
                         (cArgRows,   \case [] => Just ArgumentRows; _ => Nothing)]
      dLayout : ClosedTerm -> Maybe RhsLayout
      dLayout = pickCon [(cRhsNormal,     \case [] => Just RhsNormal; _ => Nothing),
                         (cRhsTransposed, \case [] => Just RhsTransposed; _ => Nothing),
                         (cRhsBlockedN,   \case
                           [bnTm, _] => do
                             bn <- nat bnTm
                             (case decEq (isPow2Block bn) True of
                               Yes validBn => Just (RhsBlockedN bn {validBn})
                               No _ => Nothing)
                           _ => Nothing)]
      dRowRes : ClosedTerm -> Maybe RowResultSpec
      dRowRes = pickCon [(cRawOut,    \case [] => Just RawRowOut; _ => Nothing),
                         (cScaledOut, \case [b] => ScaledRowOut <$> decodeBits64Term b; _ => Nothing),
                         (cBothOut,   \case [b] => BothRowOut <$> decodeBits64Term b; _ => Nothing)]
      dKC : ClosedTerm -> Maybe KernelConstruction
      dKC = \tm => do
        (Ref _ (DataCon tag ar) cn, nm :: rows :: args) <- pure (unwindApp (stripWrap tm)) | _ => Nothing
        PrimVal _ (Str label) <- pure (stripWrap nm) | _ => Nothing
        ext <- dExtent rows
        let isC = matchesCon cn tag ar
        case args of
          [cols, inner, prec, layout, law, seed] => guard (isC cDenseProd) >>
            ConstructDenseProduct label ext <$> nat cols <*> nat inner <*> dPrec prec <*> dLayout layout <*> fp law <*> decodeBits64Term seed
          [cols, rs, cs, off, bits] => guard (isC cRowScale) >>
            ConstructRowScale label ext <$> nat cols <*> nat rs <*> nat cs <*> nat off <*> decodeBits64Term bits
          [cols, rs, cs, off, law, bits, res] => guard (isC cRowSum) >>
            ConstructRowSum label ext <$> nat cols <*> nat rs <*> nat cs <*> nat off <*> fp law <*> decodeBits64Term bits <*> dRowRes res
          [bits] => guard (isC cWeightedRows) >> ConstructWeightedRows label ext <$> decodeBits64Term bits
          _ => Nothing
      dCpu : ClosedTerm -> Maybe CpuProfileId
      dCpu = pickCon [(cCpuMac, \case [x] => CpuMac <$> dMac x; _ => Nothing),
                      (cCpuIos, \case [x] => CpuIos <$> dIos x; _ => Nothing),
                      (cCpuArm64, \case [x] => CpuArm64 <$> dArm x; _ => Nothing),
                      (cCpuX86, \case [x] => CpuX86 <$> dX86 x; _ => Nothing)]
      dCpuReq : ClosedTerm -> Maybe CpuRequest
      dCpuReq = pickCon [(cCPUArray, \case [] => Just CPUArray; _ => Nothing),
                         (cCPUMatrix, \case [m, n] => [| CPUMatrix (nat m) (nat n) |]; _ => Nothing)]
      dKO : ClosedTerm -> Maybe KernelOrder
      dKO = pickCon [(cRows, \case [c, r] => [| Rows (dCpu c) (dCpuReq r) |]; _ => Nothing),
                     (cGrid, \case
                       [pTm, rTm, lTm] => do
                         p <- dGpu pTm
                         req <- dPlan p rTm
                         law <- fp lTm
                         Just (Grid p req law)
                       _ => Nothing)]
      extract : ClosedTerm -> Maybe (KernelConstruction, KernelOrder)
      extract = \rhs => case matchAuthCon cMkPair rhs of
        Just [_, _, specTm, ordTm] => [| MkPair (dKC specTm) (dKO ordTm) |]
        _ => Nothing
  pure (MkKernelEnv tyPair tyKC tyKO extract)

export
resolvePolicy : (world : CheckedWorld) -> String -> Core (Either FrontErr (GpuEnv world))
resolvePolicy world path = runRes (resolveGpuEnv world path)
