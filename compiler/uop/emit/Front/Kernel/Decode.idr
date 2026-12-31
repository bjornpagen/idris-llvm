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
import Idris.Snapshot
import UOp.Arena
import UOp.Contract
import UOp.Schedule.Apply
import UOp.Schedule.Spec
import UOp.TargetProofs
import UOp.Types

%default total

public export
decodeUnwindApp : Term vars -> (Term vars, List (Term vars))
decodeUnwindApp = go []
  where
    go : List (Term vars) -> Term vars -> (Term vars, List (Term vars))
    go acc (App _ f a) = go (a :: acc) f
    go acc t           = (t, acc)

public export
decodeStripWrap : {0 vs : Scope} -> Term vs -> Term vs
decodeStripWrap (As _ _ _ p) = decodeStripWrap p
decodeStripWrap t            = t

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
matchAuthCon c tm = case decodeUnwindApp (decodeStripWrap tm) of
  (Ref _ (DataCon tag ar) nm, args) => toMaybe (matchesCon nm tag ar c) args
  _ => Nothing

matchAuthEnum : List (AuthCon, a) -> ClosedTerm -> Maybe a
matchAuthEnum cases tm = case decodeUnwindApp (decodeStripWrap tm) of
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
decodeBits64Term tm = case decodeStripWrap tm of
  PrimVal _ (B64 w) => Just w
  _ => Nothing

decodeFpLit : AuthCon -> AuthCon -> AuthCon -> ClosedTerm -> Maybe FpContract
decodeFpLit cFalse cTrue cMkFp tm = do
  [a, b, c, d, e] <- matchAuthCon cMkFp tm | _ => Nothing
  let bOf = matchAuthEnum [(cFalse, False), (cTrue, True)]
  [| MkFpContract (bOf a) (bOf b) (bOf c) (bOf d) (bOf e) |]

pickCon : List (AuthCon, List ClosedTerm -> Maybe a) -> ClosedTerm -> Maybe a
pickCon alts tm = do
  (Ref _ (DataCon tag ar) nm, args) <- pure (decodeUnwindApp (decodeStripWrap tm)) | _ => Nothing
  (_, f) <- find (matchesCon nm tag ar . fst) alts
  f args

erasedOr : Eq a => (ClosedTerm -> Maybe a) -> a -> ClosedTerm -> Maybe ()
erasedOr dec want tm = case decodeStripWrap tm of
  Erased _ _ => Just ()
  _ => toMaybe (dec tm == Just want) ()

||| Verify a declaration's type is exactly `(KernelConstruction, KernelOrder)`
||| using the authenticated `TyCon` names resolved in `env`.
public export
checkKernelDeclType : KernelEnv world -> ClosedTerm -> Bool
checkKernelDeclType (MkKernelEnv tyPair tyKC tyKO _) tm = case decodeUnwindApp (decodeStripWrap tm) of
  (Ref _ (TyCon 2) pTy, [kcArg, koArg]) => case (decodeStripWrap kcArg, decodeStripWrap koArg) of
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

data DecodeM : CheckedWorld -> Type -> Type where
  MkDecodeM : (String -> Core (Either FrontErr a)) -> DecodeM w a

runDecodeM : String -> DecodeM w a -> Core (Either FrontErr a)
runDecodeM path (MkDecodeM m) = m path

Functor (DecodeM w) where
  map f (MkDecodeM m) = MkDecodeM (\p => map (map f) (m p))

Applicative (DecodeM w) where
  pure x = MkDecodeM (\_ => pure (Right x))
  MkDecodeM mf <*> MkDecodeM mx = MkDecodeM $ \p => do
    Right f <- mf p | Left e => pure (Left e)
    map (map f) (mx p)

Monad (DecodeM w) where
  MkDecodeM mx >>= k = MkDecodeM $ \p => do
    Right x <- mx p | Left e => pure (Left e)
    runDecodeM p (k x)

errOrigin : String -> String -> Either FrontErr a
errOrigin path msg = Left (ErrInternal path (Unadmitted (ErrKernelOrigin msg)))

failOrigin : String -> DecodeM w a
failOrigin msg = MkDecodeM (\path => pure (errOrigin path msg))

findDecl : {w : CheckedWorld} -> ModAuth -> String -> DecodeM w (gd : GlobalDef ** Declaration w gd)
findDecl {w} (mod, key) leaf = MkDecodeM $ \path => do
  Just d@(_ ** decl) <- worldModuleDeclaration w mod leaf
    | Nothing => pure (errOrigin path ("missing or ambiguous declaration " ++ show mod ++ "." ++ leaf))
  if producerKey decl == key
    then pure (Right d)
    else pure (errOrigin path ("producer digest mismatch for " ++ show mod ++ "." ++ leaf))

tc : {w : CheckedWorld} -> ModAuth -> String -> DecodeM w Name
tc {w} ma@(mod, _) leaf = do
  (_ ** d) <- findDecl {w} ma leaf
  case (declarationDef d).definition of
    TCon {} => pure (declarationName d)
    _ => failOrigin (show mod ++ "." ++ leaf ++ " is not a TyCon")

-- Expected parameter shape checked against a resolved `DataCon`'s Pi-type
-- telescope before decoding any term. Catches same-name, same-tag, same-arity
-- producer installs whose field types or named record fields were reordered.
data ExpectedArgTy
  = ArgStr
  | ArgB64
  | ArgTyCon Name
  | ArgTyAppAtVar Name Ix
  | ArgAnyErased

data ExpectedBinder = PositionalArg | RecordField String | ErasedImplicit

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

ex : Name -> ExpectedParam
ex = epExp . ArgTyCon

matchBinder : ExpectedBinder -> Name -> RigCount -> PiInfo (Term vs) -> Bool
matchBinder PositionalArg _ q Explicit = q == top
matchBinder (RecordField want) (UN (Basic ident)) q Explicit = q == top && ident.text == want
matchBinder ErasedImplicit _ _ Explicit = False
matchBinder ErasedImplicit _ q _ = q == erased
matchBinder _ _ _ _ = False

matchArgTy : ExpectedArgTy -> Term vs -> Bool
matchArgTy ArgAnyErased _ = True
matchArgTy ArgStr tm = case decodeStripWrap tm of
  PrimVal _ (PrT StringType) => True
  _ => False
matchArgTy ArgB64 tm = case decodeStripWrap tm of
  PrimVal _ (PrT Bits64Type) => True
  _ => False
matchArgTy (ArgTyCon want) tm = case decodeStripWrap tm of
  Ref _ (TyCon _) nm => nm == want
  _ => False
matchArgTy (ArgTyAppAtVar want wantIdx) tm = case decodeUnwindApp (decodeStripWrap tm) of
  (Ref _ (TyCon _) nm, [arg]) => case decodeStripWrap arg of
    Local _ _ idx => nm == want && idx == wantIdx
    _               => False
  _ => False

-- Verify a constructor's exact Pi-telescope: parameter count, explicitness,
-- quantity (`RigCount`), optional binder name (used for same-typed record
-- fields such as `MkFpContract` and `MkContractionSchedule`), field types
-- (including exact De Bruijn variable index for dependent fields such as
-- `Grid`'s `(p : GpuProfileId) -> PlanRequest p`), and return `TyCon` head.
checkConSig : List ExpectedParam -> Name -> Term vs -> Bool
checkConSig [] wantRet tm = case decodeUnwindApp (decodeStripWrap tm) of
  (Ref _ (TyCon _) nm, _) => nm == wantRet
  _ => False
checkConSig (p :: ps) wantRet (Bind _ x (Pi _ q info argTy) scope) =
  matchBinder p.binderKind x q info
    && matchArgTy p.wantTy argTy
    && checkConSig ps wantRet scope
checkConSig _ _ _ = False

con : {w : CheckedWorld} -> ModAuth -> String -> List ExpectedParam -> Name -> DecodeM w AuthCon
con {w} ma@(mod, _) leaf params retTy = do
  (_ ** d) <- findDecl {w} ma leaf
  case (declarationDef d).definition of
    DCon tag ar _ =>
      if checkConSig params retTy (declarationDef d).type
        then pure (MkAuthCon (declarationName d) tag ar)
        else failOrigin (show mod ++ "." ++ leaf ++ " constructor signature/field order mismatch")
    _ => failOrigin (show mod ++ "." ++ leaf ++ " is not a DataCon")

-- Resolve the exact installed owner before inspecting its declarations.
-- A test executable and another package with the same exports cannot issue them.
pkg : {w : CheckedWorld} -> String -> List String -> DecodeM w ModAuth
pkg {w} owner parts =
  let label = showSep "." parts in
  case filter (\(m, _, _) => reverse (map (.text) (unsafeUnfoldModuleIdent m)) == parts) (worldProducers w) of
    [] => failOrigin ("missing producer module " ++ label)
    [(m, key, found)] =>
      if m == worldRoot w then failOrigin ("root module cannot impersonate producer " ++ label)
      else case found of
        InPackage p =>
          if p.name == owner then pure (m, key)
          else failOrigin ("unauthorized producer package " ++ p.name ++ " for " ++ label)
        _ => failOrigin ("producer is not from an installed package: " ++ label)
    _ => failOrigin ("ambiguous producer module " ++ label)

enumTy : {w : CheckedWorld} -> ModAuth -> String -> List (String, a) -> DecodeM w (Name, ClosedTerm -> Maybe a)
enumTy {w} ma tyName xs = do
  ty <- tc {w} ma tyName
  cases <- traverse (\(leaf, val) => (, val) <$> con {w} ma leaf [] ty) xs
  pure (ty, matchAuthEnum cases)

arm : {w : CheckedWorld} -> ModAuth -> Name -> String -> List ExpectedParam ->
      (List ClosedTerm -> Maybe a) -> DecodeM w (AuthCon, List ClosedTerm -> Maybe a)
arm {w} ma ret leaf ps dec = (, dec) <$> con {w} ma leaf ps ret

arm0 : {w : CheckedWorld} -> ModAuth -> Name -> String -> a -> DecodeM w (AuthCon, List ClosedTerm -> Maybe a)
arm0 {w} ma ret leaf val = arm {w} ma ret leaf [] (\case [] => Just val; _ => Nothing)

arm1 : {w : CheckedWorld} -> ModAuth -> Name -> String -> ExpectedParam ->
       (ClosedTerm -> Maybe b) -> (b -> a) -> DecodeM w (AuthCon, List ClosedTerm -> Maybe a)
arm1 {w} ma ret leaf p dec f = arm {w} ma ret leaf [p] (\case [x] => f <$> dec x; _ => Nothing)

sumDec : List (DecodeM w (AuthCon, List ClosedTerm -> Maybe a)) -> DecodeM w (ClosedTerm -> Maybe a)
sumDec xs = pickCon <$> sequence xs

resolveStrictFp : {w : CheckedWorld} -> AuthCon -> AuthCon -> AuthCon -> ModAuth -> DecodeM w (Maybe Name)
resolveStrictFp {w} cFalse cTrue cMkFp op = MkDecodeM $ \path => do
  Right (_ ** d) <- runDecodeM path (findDecl {w} op "fpContractStrict") | Left _ => pure (Right Nothing)
  case (declarationDef d).definition of
    PMDef _ [] src => do
      Element raw _ <- readTreeOf src
      case raw of
        STerm _ body => case decodeFpLit cFalse cTrue cMkFp body of
          Just fp =>
            if fp == fpContractStrict
              then pure (Right (Just (declarationName d)))
              else pure (errOrigin path "UOp.Op.fpContractStrict body is not strict")
          Nothing => pure (errOrigin path "UOp.Op.fpContractStrict body is unreadable")
        _ => pure (errOrigin path "UOp.Op.fpContractStrict must be a closed value")
    _ => pure (errOrigin path "UOp.Op.fpContractStrict must be a nullary PMDef")

-- Client policies use only Prelude and Array.Gpu. The full kernel
-- declaration decoder consumes the same authenticated plan constructors.
export
data GpuEnv : (0 world : CheckedWorld) -> Type where
  MkGpuEnv : (tyBool, tyNat, tyGpu, tyPlan : Name) ->
             (cFalse, cTrue, cZ, cS : AuthCon) ->
             (ClosedTerm -> Maybe GpuProfileId) ->
             ((p : GpuProfileId) -> ClosedTerm -> Maybe (PlanRequest p)) ->
             GpuEnv world

resolveGpuEnv : (w : CheckedWorld) -> DecodeM w (GpuEnv w)
resolveGpuEnv w = do
  pb <- pkg "prelude" ["Prelude", "Basics"]
  pt <- pkg "prelude" ["Prelude", "Types"]
  gp <- pkg "idris-array" ["Array", "Gpu"]
  tyBool  <- tc pb "Bool"
  tyNat   <- tc pt "Nat"
  tyMetal <- tc gp "MetalTier"
  tyPtx   <- tc gp "PtxTier"
  tyGpu   <- tc gp "GpuProfileId"
  tySched <- tc gp "ContractionSchedule"
  tyPlan  <- tc gp "PlanRequest"
  cFalse  <- con pb "False" [] tyBool
  cTrue   <- con pb "True" [] tyBool
  cZ      <- con pt "Z" [] tyNat
  cS      <- con pt "S" [ex tyNat] tyNat
  (tyApple, dApple) <- enumTy gp "AppleFamily" [("Apple10", Apple10), ("Apple11", Apple11)]
  (tyBW, dBW)       <- enumTy gp "BlackwellArch" [("Sm100a", Sm100a), ("Sm103a", Sm103a)]
  (tyTile, dTile)   <- enumTy gp "ContractionTileKind"
    [ ("TileScalarExact", TileScalarExact), ("TileSimdgroupMma", TileSimdgroupMma)
    , ("TileMetal4Coop", TileMetal4Coop), ("TileAmpereMma", TileAmpereMma)
    , ("TileBlackwellTcgen05", TileBlackwellTcgen05), ("TileCpuRegBlock", TileCpuRegBlock) ]
  dMetal <- sumDec
    [ arm0 gp tyMetal "MetalM2" MetalM2
    , arm1 gp tyMetal "MetalFamily" (ex tyApple) dApple MetalFamily ]
  dPtx <- sumDec
    [ arm0 gp tyPtx "PtxSm86" PtxSm86
    , arm1 gp tyPtx "PtxBlackwell" (ex tyBW) dBW PtxBlackwell ]
  dGpu <- sumDec
    [ arm1 gp tyGpu "ProfMetal" (ex tyMetal) dMetal ProfMetal
    , arm1 gp tyGpu "ProfPtx" (ex tyPtx) dPtx ProfPtx ]
  let nf = \s => epNamed s (ArgTyCon tyNat)
      bf = \s => epNamed s (ArgTyCon tyBool)
  cMkSched <- con gp "MkContractionSchedule"
    [ nf "tileM", nf "tileN", nf "tileK", nf "sgM", nf "sgN", nf "threadsX", nf "threadsY"
    , bf "stageLhsSmem", bf "stageRhsSmem", nf "smemPadElems", nf "pipelineStages"
    , bf "useXorSwizzle", bf "dynamicSharedOptIn", nf "tmemCols", nf "clusterBlocks", nf "splitK"
    , epNamed "tileKind" (ArgTyCon tyTile), nf "sharedBytes" ] tySched
  cReqElem  <- con gp "ReqElement"     [epImp (ArgTyCon tyGpu)] tyPlan
  cReqWarp  <- con gp "ReqWarpReduce"  [epImp (ArgTyCon tyGpu)] tyPlan
  cReqGroup <- con gp "ReqGroupReduce" [epImp (ArgTyCon tyMetal)] tyPlan
  cReqFixed <- con gp "ReqMatrixFixed" [epImp (ArgTyCon tyGpu), ex tySched] tyPlan
  let nat = decodeNatTerm cZ cS
      bl  = matchAuthEnum [(cFalse, False), (cTrue, True)]
      dSched : ClosedTerm -> Maybe ContractionSchedule
      dSched tm = do
        [tm', tn', tk', sgm, sgn, tx, ty, sl, sr, pad, stg, swz, dyn, tmem, clu, spk, kind, sh] <- matchAuthCon cMkSched tm
          | _ => Nothing
        tk <- dTile kind
        [| MkContractionSchedule (nat tm') (nat tn') (nat tk') (nat sgm) (nat sgn) (nat tx) (nat ty)
             (bl sl) (bl sr) (nat pad) (nat stg) (bl swz) (bl dyn) (nat tmem) (nat clu) (nat spk) (pure tk) (nat sh) |]
      dGroup : (p : GpuProfileId) -> List ClosedTerm -> Maybe (PlanRequest p)
      dGroup (ProfMetal tier) [tierTm] = erasedOr dMetal tier tierTm >> Just ReqGroupReduce
      dGroup _ _ = Nothing
      dPlan : (p : GpuProfileId) -> ClosedTerm -> Maybe (PlanRequest p)
      dPlan p =
        let profOk = erasedOr dGpu p
        in pickCon [(cReqElem,  \case [pTm] => profOk pTm >> Just ReqElement; _ => Nothing),
                    (cReqWarp,  \case [pTm] => profOk pTm >> Just ReqWarpReduce; _ => Nothing),
                    (cReqGroup, dGroup p),
                    (cReqFixed, \case [pTm, sch] => profOk pTm >> (ReqMatrixFixed <$> dSched sch); _ => Nothing)]
  pure (MkGpuEnv tyBool tyNat tyGpu tyPlan cFalse cTrue cZ cS dGpu dPlan)

export
profileRequest : GpuEnv world -> (p : GpuProfileId) -> ClosedTerm -> ClosedTerm -> Maybe (PlanRequest p)
profileRequest (MkGpuEnv _ _ _ tyPlan _ _ _ _ dGpu dPlan) p ty rhs =
  case decodeUnwindApp (decodeStripWrap ty) of
    (Ref _ (TyCon 1) nm, [profile]) => do
      guard (nm == tyPlan && dGpu profile == Just p)
      dPlan p rhs
    _ => Nothing

||| Closed installed-package producer resolver checked once per `CheckedWorld`.
||| Rejects non-`InPackage` modules, unauthorized packages, root impersonation,
||| wrong `TyCon` heads, and same-name/same-tag/same-arity constructors whose
||| field types or named record fields were reordered.
export
resolveKernelEnv : (world : CheckedWorld) -> (path : String) -> Core (Either FrontErr (KernelEnv world))
resolveKernelEnv world path = runDecodeM path $ do
  MkGpuEnv tyBool tyNat tyGpu tyPlan cFalse cTrue cZ cS dGpu dPlan <- resolveGpuEnv world
  bi <- pkg "prelude" ["Builtin"]
  op <- pkg "idris-llvm-foundation" ["UOp", "Op"]
  ap <- pkg "idris-llvm-pipeline" ["UOp", "Schedule", "Apply"]
  tp <- pkg "idris-llvm-foundation" ["UOp", "Target"]
  sp <- pkg "idris-llvm-pipeline" ["UOp", "Schedule", "Spec"]
  tyPair   <- tc bi "Pair"
  tyFp     <- tc op "FpContract"
  tyRowExt <- tc ap "RowExtent"
  tyLayout <- tc ap "RhsLayout"
  tyRowRes <- tc ap "RowResultSpec"
  tyKC     <- tc ap "KernelConstruction"
  tyCpu    <- tc sp "CpuProfileId"
  tyCpuReq <- tc sp "CpuRequest"
  tyKO     <- tc sp "KernelOrder"
  cMkPair  <- con bi "MkPair" [epImp ArgAnyErased, epImp ArgAnyErased, epExp ArgAnyErased, epExp ArgAnyErased] tyPair
  cMkFp    <- con op "MkFpContract"
    (map (\s => epNamed s (ArgTyCon tyBool))
      ["allowFma", "allowReassoc", "allowScaleFactor", "allowApproxMath", "allowAccWiden"]) tyFp
  strictFp <- resolveStrictFp cFalse cTrue cMkFp op
  let nat = decodeNatTerm cZ cS
      fp : ClosedTerm -> Maybe FpContract
      fp tm = case decodeStripWrap tm of
        Ref _ Func nm => toMaybe (strictFp == Just nm) fpContractStrict
        other => decodeFpLit cFalse cTrue cMkFp other
  dExtent <- sumDec
    [ arm1 ap tyRowExt "FixedRows" (ex tyNat) nat FixedRows
    , arm0 ap tyRowExt "ArgumentRows" ArgumentRows ]
  (tyPrec, dPrec) <- enumTy ap "DensePrec"
    [ ("PrecF32", PrecF32), ("PrecF16F32", PrecF16F32), ("PrecF16", PrecF16)
    , ("PrecBF16F32", PrecBF16F32), ("PrecBF16ViaF16F32", PrecBF16ViaF16F32)
    , ("PrecF16F32CastF16", PrecF16F32CastF16), ("PrecBF16F32CastBF16", PrecBF16F32CastBF16) ]
  dLayout <- sumDec
    [ arm0 ap tyLayout "RhsNormal" RhsNormal
    , arm0 ap tyLayout "RhsTransposed" RhsTransposed
    , arm  ap tyLayout "RhsBlockedN" [ex tyNat, epImp ArgAnyErased] $ \case
        [bnTm, _] => do
          bn <- nat bnTm
          case decEq (isPow2Block bn) True of
            Yes validBn => Just (RhsBlockedN bn {validBn})
            No _ => Nothing
        _ => Nothing ]
  dRowRes <- sumDec
    [ arm0 ap tyRowRes "RawRowOut" RawRowOut
    , arm1 ap tyRowRes "ScaledRowOut" (epExp ArgB64) decodeBits64Term ScaledRowOut
    , arm1 ap tyRowRes "BothRowOut"   (epExp ArgB64) decodeBits64Term BothRowOut ]
  let kcArm : String -> List ExpectedParam -> (String -> RowExtent -> List ClosedTerm -> Maybe KernelConstruction) ->
              DecodeM world (AuthCon, List ClosedTerm -> Maybe KernelConstruction)
      kcArm leaf extra dec =
        arm ap tyKC leaf (epExp ArgStr :: ex tyRowExt :: extra) $ \case
          (nm :: rows :: rest) => case decodeStripWrap nm of
            PrimVal _ (Str label) => dExtent rows >>= \ext => dec label ext rest
            _ => Nothing
          _ => Nothing
  dKC <- sumDec
    [ kcArm "ConstructDenseProduct" [ex tyNat, ex tyNat, ex tyPrec, ex tyLayout, ex tyFp, epExp ArgB64] $ \label, ext => \case
        [cols, inner, prec, layout, law, seed] =>
          ConstructDenseProduct label ext <$> nat cols <*> nat inner <*> dPrec prec
            <*> dLayout layout <*> fp law <*> decodeBits64Term seed
        _ => Nothing
    , kcArm "ConstructRowScale" [ex tyNat, ex tyNat, ex tyNat, ex tyNat, epExp ArgB64] $ \label, ext => \case
        [cols, rs, cs, off, bits] =>
          ConstructRowScale label ext <$> nat cols <*> nat rs <*> nat cs <*> nat off <*> decodeBits64Term bits
        _ => Nothing
    , kcArm "ConstructRowSum" [ex tyNat, ex tyNat, ex tyNat, ex tyNat, ex tyFp, epExp ArgB64, ex tyRowRes] $ \label, ext => \case
        [cols, rs, cs, off, law, bits, res] =>
          ConstructRowSum label ext <$> nat cols <*> nat rs <*> nat cs <*> nat off
            <*> fp law <*> decodeBits64Term bits <*> dRowRes res
        _ => Nothing
    , kcArm "ConstructWeightedRows" [epExp ArgB64] $ \label, ext => \case
        [bits] => ConstructWeightedRows label ext <$> decodeBits64Term bits
        _ => Nothing ]
  let cpuArm : String -> String -> List (String, a) -> (a -> CpuProfileId) ->
               DecodeM world (AuthCon, List ClosedTerm -> Maybe CpuProfileId)
      cpuArm tyName conName xs wrap = do
        (ty, dec) <- enumTy tp tyName xs
        arm1 sp tyCpu conName (ex ty) dec wrap
  dCpu <- sumDec
    [ cpuArm "MacTier" "CpuMac" [("MacHost", MacHost), ("MacM1", MacM1), ("MacM2", MacM2), ("MacM3", MacM3),
                                 ("MacM4", MacM4), ("MacM5", MacM5), ("MacM6", MacM6)] CpuMac
    , cpuArm "IosTier" "CpuIos" [("IosIPad", IosIPad), ("IosIPhone18Pro", IosIPhone18Pro)] CpuIos
    , cpuArm "Arm64LinuxTier" "CpuArm64" [("Arm64Linux4K", Arm64Linux4K), ("Arm64Linux16K", Arm64Linux16K)] CpuArm64
    , cpuArm "X86Tier" "CpuX86" [("Zen3", Zen3), ("Zen4", Zen4), ("Zen5", Zen5)] CpuX86 ]
  dCpuReq <- sumDec
    [ arm0 sp tyCpuReq "CPUArray" CPUArray
    , arm  sp tyCpuReq "CPUMatrix" [ex tyNat, ex tyNat] $ \case [m, n] => [| CPUMatrix (nat m) (nat n) |]; _ => Nothing ]
  dKO <- sumDec
    [ arm sp tyKO "Rows" [ex tyCpu, ex tyCpuReq] $ \case [c, r] => [| Rows (dCpu c) (dCpuReq r) |]; _ => Nothing
    , arm sp tyKO "Grid" [ex tyGpu, epExp (ArgTyAppAtVar tyPlan (MkIx 0)), ex tyFp] $ \case
        [pTm, rTm, lTm] => do
          p <- dGpu pTm
          Grid p <$> dPlan p rTm <*> fp lTm
        _ => Nothing ]
  let extract : ClosedTerm -> Maybe (KernelConstruction, KernelOrder)
      extract rhs = case matchAuthCon cMkPair rhs of
        Just [_, _, specTm, ordTm] => [| MkPair (dKC specTm) (dKO ordTm) |]
        _ => Nothing
  pure (MkKernelEnv tyPair tyKC tyKO extract)

export
resolvePolicy : (world : CheckedWorld) -> String -> Core (Either FrontErr (GpuEnv world))
resolvePolicy world path = runDecodeM path (resolveGpuEnv world)
