-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Front

import Algebra
import Data.DPair
import Data.List
import Data.List1
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedMap as SM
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

-- Compute the premise-attribution plan once per module and reuse both the plan
-- and its applied graphs across cycle checking and `CarriedUses` transport.
export
assembledPlan : List BuiltBody -> List (FnGraph, Maybe (UOpNode -> UOpNode))
assembledPlan bodies = attributePlan (concatMap bodySites bodies) (map bodyGraph bodies)

public export
applyPlan : List (FnGraph, Maybe (UOpNode -> UOpNode)) -> List FnGraph
applyPlan = map (\(f, mAdj) => maybe f (\adj => { nodes $= map adj } f) mAdj)

public export
assembled : List BuiltBody -> List FnGraph
assembled bodies = applyPlan (assembledPlan bodies)

||| Per-body authorization witness linking each lowered `BuiltBody` to its
||| attributed, relocated `FnGraph` and exact transported `CarrierOutcome`s.
public export
data AllCarried : List BuiltBody -> List FnGraph -> List CarrierOutcome -> Type where
  AllCarriedNil  : AllCarried [] [] []
  AllCarriedCons : {0 b : BuiltBody} -> {0 fg : FnGraph} -> {0 u1, us : List CarrierOutcome} ->
                   (0 step : CarriedUses (bodyGraph b) fg (bodyUses b) u1) ->
                   (0 rest : AllCarried bs fgs us) ->
                   AllCarried (b :: bs) (fg :: fgs) (u1 ++ us)

||| Mandatory production transport across premise annotation and function-ID
||| numbering. Reuses the single `assembledPlan` result and the already-built
||| `rawFns` graphs (zero second `attributePlan` call, zero throwaway graph
||| allocation).
transportAdmitted : (place : FnId -> Either WireError FnId) ->
                    (bodies : List BuiltBody) ->
                    (plan : List (FnGraph, Maybe (UOpNode -> UOpNode))) ->
                    (rawFns : List FnGraph) ->
                    (numberedFns : List FnGraph) ->
                    Either TransportError (uses : List CarrierOutcome ** AllCarried bodies numberedFns uses)
transportAdmitted place bodies plan rawFns numberedFns =
  go SS.empty bodies plan rawFns numberedFns
  where
    go : SS.SortedSet FnId -> (bs : List BuiltBody) ->
         List (FnGraph, Maybe (UOpNode -> UOpNode)) ->
         (raws : List FnGraph) ->
         (fgs : List FnGraph) ->
         Either TransportError (uses : List CarrierOutcome ** AllCarried bs fgs uses)
    go _ [] _ _ [] = Right ([] ** AllCarriedNil)
    go seen (b :: bs) ((_, mAdj) :: ps) (rawFg :: raws) (fg :: fgs) =
      if SS.contains fg.fnId seen
        then Left (ErrWrongFn (bodyGraph b).fnId fg.fnId)
        else case mAdj of
          Nothing => do
            (u2 ** step) <- relocateBodyEdit place (bodyGraph b) fg (bodyUses b)
            (rest ** restCarried) <- go (SS.insert fg.fnId seen) bs ps raws fgs
            Right (u2 ++ rest ** AllCarriedCons step restCarried)
          Just _ => do
            (u1 ** step1) <- authorizeAnnotatedEdit (bodyGraph b) rawFg (bodyUses b)
            (u2 ** step2) <- relocateBodyEdit place rawFg fg u1
            (rest ** restCarried) <- go (SS.insert fg.fnId seen) bs ps raws fgs
            Right (u2 ++ rest ** AllCarriedCons (chainCarried step1 step2) restCarried)
    go _ (b :: _) _ _ [] = Left (ErrWrongFn (bodyGraph b).fnId (bodyGraph b).fnId)
    go _ [] _ _ (fg :: _) = Left (ErrWrongFn fg.fnId fg.fnId)
    go _ (b :: _) [] _ (fg :: _) = Left (ErrWrongFn (bodyGraph b).fnId fg.fnId)
    go _ (b :: _) (_ :: _) [] (fg :: _) = Left (ErrWrongFn (bodyGraph b).fnId fg.fnId)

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
  uses : List CarrierOutcome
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

-- A matrix policy licenses only the two operations intrinsic to MMA.
-- Auxiliary graphs stay strictly ordered and never receive a matrix request.
policyGrant : PlanRequest p -> FpContract
policyGrant (ReqMatrixFixed _) = MkFpContract True True False False False
policyGrant _ = fpContractStrict

auxiliary : PlanRequest p -> PlanRequest p
auxiliary (ReqMatrixFixed _) = ReqElement
auxiliary req = req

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

decEqByCode : (code : a -> Bits8) ->
              ((x, y : a) -> code x = code y -> Dec (x = y)) ->
              (x, y : a) -> Dec (x = y)
decEqByCode code same x y = case decEq (code x) (code y) of
  No h   => No (\eq => h (cong code eq))
  Yes eq => same x y eq

decEqDensePrec : (a, b : DensePrec) -> Dec (a = b)
decEqDensePrec = decEqByCode densePrecCode (\x, y, eq => Yes (densePrecInj x y eq))

rhsLayoutCode : RhsLayout -> Bits8
rhsLayoutCode RhsNormal       = 0
rhsLayoutCode RhsTransposed   = 1
rhsLayoutCode (RhsBlockedN _) = 2

decEqRhsLayout : (a, b : RhsLayout) -> Dec (a = b)
decEqRhsLayout = decEqByCode rhsLayoutCode same
  where
    same : (x, y : RhsLayout) -> rhsLayoutCode x = rhsLayoutCode y -> Dec (x = y)
    same RhsNormal RhsNormal Refl = Yes Refl
    same RhsTransposed RhsTransposed Refl = Yes Refl
    same (RhsBlockedN m {validBn = v1}) (RhsBlockedN n {validBn = v2}) Refl =
      case decEq m n of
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
decEqRowResultSpec = decEqByCode rowResultCode same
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
decEqKernelConstruction = decEqByCode kcCode same
  where
    same : (x, y : KernelConstruction) -> kcCode x = kcCode y -> Dec (x = y)
    same (ConstructDenseProduct n1 r1 c1 k1 p1 l1 f1 s1)
         (ConstructDenseProduct n2 r2 c2 k2 p2 l2 f2 s2) Refl =
      case pairDec (pairDec (pairDec (decEq n1 n2) (decEqRowExtent r1 r2)) (pairDec (decEq c1 c2) (decEq k1 k2)))
                   (pairDec (pairDec (decEqDensePrec p1 p2) (decEqRhsLayout l1 l2)) (pairDec (decEqFpContract f1 f2) (decEq s1 s2))) of
        Yes Refl => Yes Refl; No h => No (\case Refl => h Refl)
    same (ConstructRowScale n1 r1 c1 rs1 cs1 o1 b1)
         (ConstructRowScale n2 r2 c2 rs2 cs2 o2 b2) Refl =
      case pairDec (pairDec (decEq n1 n2) (decEqRowExtent r1 r2))
                   (pairDec (dec3 (decEq c1 c2) (decEq rs1 rs2) (decEq cs1 cs2)) (pairDec (decEq o1 o2) (decEq b1 b2))) of
        Yes Refl => Yes Refl; No h => No (\case Refl => h Refl)
    same (ConstructRowSum n1 r1 c1 rs1 cs1 o1 f1 b1 res1)
         (ConstructRowSum n2 r2 c2 rs2 cs2 o2 f2 b2 res2) Refl =
      case dec3 (dec3 (decEq n1 n2) (decEqRowExtent r1 r2) (decEq c1 c2))
                (dec3 (decEq rs1 rs2) (decEq cs1 cs2) (decEq o1 o2))
                (dec3 (decEqFpContract f1 f2) (decEq b1 b2) (decEqRowResultSpec res1 res2)) of
        Yes Refl => Yes Refl; No h => No (\case Refl => h Refl)
    same (ConstructWeightedRows n1 r1 b1)
         (ConstructWeightedRows n2 r2 b2) Refl =
      case dec3 (decEq n1 n2) (decEqRowExtent r1 r2) (decEq b1 b2) of
        Yes Refl => Yes Refl; No h => No (\case Refl => h Refl)

cpuProfCode : CpuProfileId -> Bits8
cpuProfCode (CpuMac _)   = 0
cpuProfCode (CpuIos _)   = 1
cpuProfCode (CpuArm64 _) = 2
cpuProfCode (CpuX86 _)   = 3

decEqCpuProfile : (a, b : CpuProfileId) -> Dec (a = b)
decEqCpuProfile = decEqByCode cpuProfCode same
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
decEqPlanRequest = decEqByCode planReqCode same
  where
    same : {0 q : GpuProfileId} -> (x, y : PlanRequest q) -> planReqCode x = planReqCode y -> Dec (x = y)
    same ReqElement    ReqElement    Refl = Yes Refl
    same ReqWarpReduce ReqWarpReduce Refl = Yes Refl
    same ReqGroupReduce ReqGroupReduce Refl = Yes Refl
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

-- Both a single kernel and a multi-kernel schedule must be the actual
-- nullary root declaration, with one authenticated term occurrence.
data RootLeaf : (0 world : CheckedWorld) -> (0 gd : GlobalDef) ->
                (0 owner : Declaration world gd) -> ClosedTerm -> Type where
  ReadLeaf : {0 meta : PMDefInfo} -> {0 source : Body Scope.empty} ->
             {0 rawTree : CaseTree Scope.empty} -> {0 clIdx : Int} ->
             (0 pm : gd.definition = PMDef meta Scope.empty source) ->
             (0 raw : TreeOf source rawTree) ->
             (0 leafEq : rawTree = STerm clIdx rhs) ->
             (0 occ : DeclOccurrence world gd Scope.empty rhs) ->
             RootLeaf world gd owner rhs

data PolicyProof : (0 world : CheckedWorld) -> (0 gd : GlobalDef) ->
                   (0 owner : Declaration world gd) -> (p : GpuProfileId) -> PlanRequest p -> Type where
  DecodedPolicy : (0 env : GpuEnv world) -> (0 leaf : RootLeaf world gd owner rhs) ->
                  (0 decoded : profileRequest env p gd.type rhs = Just req) ->
                  PolicyProof world gd owner p req

export
data GpuPolicy : (0 world : CheckedWorld) -> GpuProfileId -> Type where
  Policy : {0 gd : GlobalDef} -> (owner : Declaration world gd) ->
           (0 localRoot : (producerModule owner == worldRoot world) = True) ->
           (req : PlanRequest p) -> (0 declared : PolicyProof world gd owner p req) ->
           GpuPolicy world p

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
                    (0 env : KernelEnv world) ->
                    (0 leaf : RootLeaf world gd owner rhs) ->
                    (0 typeOk : checkKernelDeclType env gd.type = True) ->
                    (0 extracted : extractKernelTerm env rhs = Just (spec, ord)) ->
                    (0 exactSite : site = kernelSiteOf owner) ->
                    KernelProvenance world gd owner site spec ord

||| Sealed origin witness required by `admitKernel`. Covers both closed
||| declaration-derived kernels (`OriginIssued`) and DAG kernels admitted from
||| a checked producer declaration (`OriginDagConstructed`, `OriginDagIncoming`)
||| under the single `Admission.KernelIssued` protocol.
export
data KernelOrigin : (0 world : CheckedWorld) -> (0 gd : GlobalDef) ->
                    (0 owner : Declaration world gd) -> KernelSite ->
                    (input : KernelSource) -> (ord : KernelOrder) -> Type where
  OriginIssued : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
                 {0 owner : Declaration world gd} -> {0 site : KernelSite} ->
                 {0 spec : KernelConstruction} -> {0 ord : KernelOrder} ->
                 (0 localRoot : (producerModule owner == worldRoot world) = True) ->
                 (0 ck : ConstructedKernel spec) ->
                 (0 orderOk : kernelOrderMatchesSpec spec ord = True) ->
                 (0 siteProducer : site.producer = (show (producerModule owner), toWordsLE (producerKey owner))) ->
                 (0 derived : KernelProvenance world gd owner site spec ord) ->
                 KernelOrigin world gd owner site (constructKernel spec) ord
  OriginDagConstructed : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
                         {0 owner : Declaration world gd} -> {0 spec : KernelConstruction} ->
                         {0 p : GpuProfileId} -> {0 req : PlanRequest p} ->
                         (0 declared : PolicyProof world gd owner p req) ->
                         (0 ck : ConstructedKernel spec) ->
                         (0 orderOk : kernelOrderMatchesSpec spec (Grid p req (policyGrant req)) = True) ->
                         KernelOrigin world gd owner (kernelSiteOf owner)
                           (constructKernel spec) (Grid p req (policyGrant req))
  OriginDagIncoming : {0 world : CheckedWorld} -> {0 gd : GlobalDef} ->
                      {0 owner : Declaration world gd} -> {0 g : FnGraph} ->
                      {0 p : GpuProfileId} -> {0 req : PlanRequest p} ->
                      (0 declared : PolicyProof world gd owner p req) ->
                      KernelOrigin world gd owner (kernelSiteOf owner)
                        (generalKernel g) (Grid p (auxiliary req) UOp.Op.fpContractStrict)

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
             (0 transported : AllCarried bodies chk.mod.fns facts.uses) -> Admission world img chk facts
    KernelIssued : {0 chk : VerifiedModule PhPreDefunc imports} ->
                   {0 gd : GlobalDef} ->
                   (0 owner : Declaration world gd) ->
                   (0 localRoot : (producerModule owner == worldRoot world) = True) ->
                   (0 site : KernelSite) ->
                   (0 fromWorld : facts.producers = producerKeys world) ->
                   (0 nonEmpty : isNil facts.producers = False) ->
                   (0 input : KernelSource) ->
                   (0 ord : KernelOrder) ->
                   (0 origin : KernelOrigin world gd owner site input ord) ->
                   (0 exact : chk.mod = kernelModule (sourceGraph input) []) ->
                   (0 labels : distinctLabels chk.mod.fns = Right ()) ->
                   (0 siteRecorded : facts.kernelOrigin = Just site) ->
                   Admission world ProgramImage chk facts

  export
  data SourceGraph : (0 hw : HwTarget) -> (0 imports : RustRegistry) -> Type where
    Translated : {0 world : CheckedWorld} -> Execution hw imports -> (image : ImageKind) -> String ->
                 (checked : VerifiedModule PhPreDefunc imports) -> (facts : Interpretation) ->
                 ImageLibrary image ->
                 (0 issued : Admission world image checked facts) -> SourceGraph hw imports

  export 0 (.checkedIn) : SourceGraph hw imports -> CheckedWorld
  (.checkedIn) (Translated {world} _ _ _ _ _ _ _) = world
  export (.intent) : SourceGraph hw imports -> Execution hw imports
  (.intent) (Translated intent _ _ _ _ _ _) = intent
  export (.product) : SourceGraph hw imports -> ImageKind
  (.product) (Translated _ image _ _ _ _ _) = image
  export (.origin) : SourceGraph hw imports -> String
  (.origin) (Translated _ _ path _ _ _ _) = path
  export (.input) : SourceGraph hw imports -> VerifiedModule PhPreDefunc imports
  (.input) (Translated _ _ _ graph _ _ _) = graph
  export (.interpretation) : SourceGraph hw imports -> Interpretation
  (.interpretation) (Translated _ _ _ _ facts _ _) = facts

  ||| Sealed library contract decoded and order-verified once at admission.
  export
  sourceLibrary : (src : SourceGraph hw imports) -> ImageLibrary src.product
  sourceLibrary (Translated _ _ _ _ _ lib _) = lib

  ||| Dependent result matching `UOp.Emit.Driver.Translation i w` without
  ||| importing `Driver`. Carries erased intent and world equalities from the
  ||| single construction site.
  public export 0
  AdmittedSource : (0 hw : HwTarget) -> (0 imports : RustRegistry) ->
                   (0 intent : Execution hw imports) -> (0 world : CheckedWorld) -> Type
  AdmittedSource hw imports intent world =
    Subset (SourceGraph hw imports) (\src => (src.intent = intent, src.checkedIn = world))

  ||| Dependent result for any source-issued kernel (constructed or non-matrix
  ||| incoming DAG graph) binding graph, `EmitKernel` artifact, intent, and
  ||| checked world together under the single `KernelIssued` protocol.
  public export 0
  AdmittedKernelSource : (0 ord : KernelOrder) -> (0 input : KernelSource) ->
                         (0 intent : Execution (kernelHardware ord) UOp.ExtSym.noImports) ->
                         (0 world : CheckedWorld) -> Type
  AdmittedKernelSource ord input intent world =
    Subset (SourceGraph (kernelHardware ord) UOp.ExtSym.noImports)
           (\src => ((src.input.mod = kernelModule (sourceGraph input) [],
                      src.intent.artifact = EmitKernel input ord),
                     (src.intent = intent, src.checkedIn = world)))

  ||| Dependent result for a source-issued constructed kernel binding graph,
  ||| `EmitKernel` artifact, intent, and checked world together.
  public export 0
  AdmittedKernel : (0 ord : KernelOrder) -> (0 spec : KernelConstruction) ->
                   (0 intent : Execution (kernelHardware ord) UOp.ExtSym.noImports) ->
                   (0 world : CheckedWorld) -> Type
  AdmittedKernel ord spec intent world =
    AdmittedKernelSource ord (constructKernel spec) intent world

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
                     (bodies : List BuiltBody) ->
                     (attrPlan : List (FnGraph, Maybe (UOpNode -> UOpNode))) ->
                     (raw : UIRModule) ->
                     (0 made : wrap gd.location worker plan start = Right (wrappers, raw.nextFn)) ->
                     (0 selected : raw.roots = map (\w => (bodyGraph w).fnId) wrappers) ->
                     (0 listed : bodies = worker :: (others ++ forget wrappers)) ->
                     (0 attrPlanned : attrPlan = assembledPlan bodies) ->
                     (0 exact : raw.fns = applyPlan attrPlan) ->
                     Either FrontErr (AdmittedSource hw imports intent world)
  admitTranslation imports world intent image path owner localRoot worker source others workers plan targets start wrappers bodies attrPlan raw made selected listed attrPlanned exact = do
    Because workersInBound <- checkTrue (all (\b => within start (bodyGraph b).fnId) (worker :: others))
      (ErrInternal path (Unadmitted (ErrAdmitVerify (ErrUnissuedFunction (bodyGraph (fromMaybe worker (find (\b => not (within start (bodyGraph b).fnId)) (worker :: others)))).fnId))))
    Element (m, place) numEq <- checkOk (numbered raw) (ErrInternal path . Misbuilt . show)
    Element linked _ <- checkOk (checkLinked PhPreDefunc imports m) (ErrInternal path . Unadmitted . ErrAdmitVerify)
    Element entryFns entries <- checkOk (imageEntries image m.roots Prelude.Basics.id (\fn => find (\f => f.fnId == fn) m.fns)) (ErrInternal path . Unadmitted)
    Element lib contractOk <- checkOk (admitImageContract image (linkedDeclarations linked) entryFns) (ErrInternal path . Unadmitted)
    (uses ** transported) <- mapFst (ErrInternal path . Misbuilt . show) (transportAdmitted place bodies attrPlan raw.fns m.fns)
    Right (Element (Translated {world} intent image path (MkVerifiedModule m linked)
      (Interpreted (producerKeys world) uses Nothing) lib
      (Issued owner localRoot Builtin.Refl Builtin.Refl worker source others workers plan targets start workersInBound
              wrappers raw made selected bodies listed (trans exact (cong applyPlan attrPlanned)) place numEq (linkedDistinctLabels linked)
              entryFns entries lib contractOk transported))
      (Builtin.Refl, Builtin.Refl))

  ||| Unified origin-indexed kernel admission for both closed constructed
  ||| kernels and non-matrix incoming DAG graphs. Requires a sealed `KernelOrigin`.
  admitKernel : (world : CheckedWorld) ->
                {0 gd : GlobalDef} ->
                (0 owner : Declaration world gd) ->
                (0 localRoot : (producerModule owner == worldRoot world) = True) ->
                (site : KernelSite) ->
                (input : KernelSource) ->
                (ord : KernelOrder) ->
                (0 provenance : KernelOrigin world gd owner site input ord) ->
                (intent : Execution (kernelHardware ord) UOp.ExtSym.noImports) ->
                (0 intentEq : intent.artifact = EmitKernel input ord) ->
                (path : String) ->
                Either FrontErr (AdmittedKernelSource ord input intent world)
  admitKernel world owner localRoot site input ord provenance intent intentEq path = do
    Element (p ::: ps) prodEq <- checkNonEmpty (producerKeys world)
      (ErrInternal path (Unadmitted (ErrKernelOrigin "empty checked world producer closure")))
    Element linked _ <- checkOk (checkLinked PhPreDefunc UOp.ExtSym.noImports (kernelModule (sourceGraph input) []))
      (ErrInternal path . Unadmitted . ErrAdmitVerify)
    Right (Element (Translated {world} intent ProgramImage path
      (MkVerifiedModule (kernelModule (sourceGraph input) []) linked)
      (Interpreted (p :: ps) [] (Just site)) NoLibrary
      (KernelIssued owner localRoot site (sym prodEq) Builtin.Refl input ord provenance Builtin.Refl (linkedDistinctLabels linked) Builtin.Refl))
      ((Builtin.Refl, intentEq), (Builtin.Refl, Builtin.Refl)))

  0 CheckedLeaf : (world : CheckedWorld) -> {0 gd : GlobalDef} -> Declaration world gd -> Type
  CheckedLeaf world owner =
    (rhs : ClosedTerm ** Subset (RootLeaf world gd owner rhs)
      (\_ => (producerModule owner == worldRoot world) = True))

  readRoot : (world : CheckedWorld) -> {0 gd : GlobalDef} -> (owner : Declaration world gd) ->
             String -> Core (Either FrontErr (CheckedLeaf world owner))
  readRoot world owner path = go (declarationDef owner).definition Builtin.Refl
    where
      go : (d : Def) -> (0 defEq : (declarationDef owner).definition = d) ->
           Core (Either FrontErr (CheckedLeaf world owner))
      go (PMDef meta [] source) defEq = do
        Element rawTree raw <- readTreeOf source
        let 0 pm : (gd.definition = PMDef meta [] source)
            pm = trans (cong (.definition) (sym (declarationDefEq owner))) defEq
        pure $ do
          Because localRoot <- checkTrue (producerModule owner == worldRoot world)
            (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel declaration does not belong to root module")))
          (clIdx ** rhs ** leafEq) <- checkSTerm rawTree
            (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration body is not a single STerm leaf")))
          let 0 occ : DeclOccurrence world gd Scope.empty rhs
              occ = declOccurrence owner pm raw (rewrite leafEq in HereTree) HereTerm
          Right (rhs ** Element (ReadLeaf pm raw leafEq occ) localRoot)
      go _ _ = pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel declaration must be a nullary pattern-matching definition"))))

  ||| Decode the exact profile in the type and the plan in the body once.
  export
  deriveGpuPolicy : (world : CheckedWorld) -> {0 gd : GlobalDef} ->
                    Declaration world gd -> (p : GpuProfileId) -> String ->
                    Core (Either FrontErr (GpuPolicy world p))
  deriveGpuPolicy world owner p path = do
    Right env <- runRes (resolveGpuEnv world path) | Left err => pure (Left err)
    Right (rhs ** Element leaf localRoot) <- readRoot world owner path | Left err => pure (Left err)
    pure $ do
      Element req decoded <- checkJust (profileRequest env p (declarationDef owner).type rhs)
        (ErrInternal path (Unadmitted (ErrKernelOrigin "expected a closed PlanRequest for the requested GPU profile")))
      let 0 exact : (profileRequest env p gd.type rhs = Just req)
          exact = rewrite sym (declarationDefEq owner) in decoded
      Right (Policy owner localRoot req (DecodedPolicy env leaf exact))

  ||| Only the checked policy supplies the order. A caller supplies its
  ||| graph and requested arithmetic, never a replacement plan.
  export
  admitDagKernel : (world : CheckedWorld) -> (p : GpuProfileId) -> GpuPolicy world p ->
                   (input : KernelSource) -> (grant : FpContract) -> String ->
                   Either FrontErr
                     (req : PlanRequest p ** intent : Execution (kernelHardware (Grid p req grant)) UOp.ExtSym.noImports **
                      AdmittedKernelSource (Grid p req grant) input intent world)
  admitDagKernel world p (Policy {gd} owner localRoot req declared) input grant path =
    case splitKernelSource input of
      Left (g ** kEq) => case decEqFpContract grant fpContractStrict of
        No _ => Left (ErrInternal path (Unadmitted (ErrKernelOrigin "incoming DAG graph requires strict arithmetic")))
        Yes Refl => issue fpContractStrict (auxiliary req)
          (replace {p = \src => KernelOrigin world gd owner (kernelSiteOf owner) src (Grid p (auxiliary req) UOp.Op.fpContractStrict)}
                   (sym kEq) (OriginDagIncoming {g} declared))
      Right (_ ** (_, Left rej)) => Left (ErrInternal path (Unadmitted (ErrKernelOrigin (show rej))))
      Right (spec ** (kEq, Right ck)) => case decEqFpContract grant (policyGrant req) of
        No _ => Left (ErrInternal path (Unadmitted (ErrKernelOrigin "DAG arithmetic differs from the checked policy")))
        Yes Refl => do
          Because orderOk <- checkTrue (kernelOrderMatchesSpec spec (Grid p req (policyGrant req)))
            (ErrInternal path (Unadmitted (ErrKernelOrigin "DAG kernel order disagrees with construction contract")))
          issue (policyGrant req) req (replace {p = \src => KernelOrigin world gd owner (kernelSiteOf owner) src (Grid p req (policyGrant req))}
                             (sym kEq) (OriginDagConstructed declared ck orderOk))
    where
      makeIntent : (ord : KernelOrder) ->
                   Subset (Execution (kernelHardware ord) UOp.ExtSym.noImports)
                          (\intent => intent.artifact = EmitKernel input ord)
      makeIntent ord = Element (Requested 1 Nothing True False False False [] [] (EmitKernel input ord)
                         (sourceGraph input).fnName (GenerateCode Nothing) (BoundInputs (ord, input))) Builtin.Refl

      issue : (grant : FpContract) -> (chosen : PlanRequest p) ->
              (0 origin : KernelOrigin world gd owner (kernelSiteOf owner) input (Grid p chosen grant)) ->
              Either FrontErr
                (r : PlanRequest p ** intent : Execution (kernelHardware (Grid p r grant)) UOp.ExtSym.noImports **
                 AdmittedKernelSource (Grid p r grant) input intent world)
      issue grant chosen origin = do
        let Element intent exact = makeIntent (Grid p chosen grant)
        admitted <- admitKernel world owner localRoot (kernelSiteOf owner) input (Grid p chosen grant) origin intent exact path
        Right (chosen ** intent ** admitted)

  0 DerivedKernel : (0 world : CheckedWorld) -> {0 gd : GlobalDef} -> (0 owner : Declaration world gd) -> Type
  DerivedKernel world owner =
    (ord : KernelOrder ** spec : KernelConstruction **
     Subset (ConstructedKernel spec, KernelOrigin world gd owner (kernelSiteOf owner) (constructKernel spec) ord)
            (\_ => (producerModule owner == worldRoot world) = True))

  deriveKernelOriginWithEnv :
    (world : CheckedWorld) ->
    (env : KernelEnv world) ->
    {0 gd : GlobalDef} ->
    (owner : Declaration world gd) ->
    (path : String) ->
    Core (Either FrontErr (DerivedKernel world owner))
  deriveKernelOriginWithEnv world env owner path =
    do Right (rhs ** Element leaf localRoot) <- readRoot world owner path | Left err => pure (Left err)
       pure $ do
         Because typeOk <- checkTrue (checkKernelDeclType env (declarationDef owner).type)
           (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel declaration type is not (KernelConstruction, KernelOrder)")))
         Element (spec, ord) extEq <- checkJust (extractKernelTerm env rhs)
           (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration body is not a closed authenticated (KernelConstruction, KernelOrder) pair")))
         ck <- mapFst (ErrInternal path . Unadmitted . ErrKernelOrigin . show) (constructClaimed spec)
         Because orderOk <- checkTrue (kernelOrderMatchesSpec spec ord)
           (ErrInternal path (Unadmitted (ErrKernelOrigin "kernel order disagrees with construction contract")))
         let 0 gdTypeOk : (checkKernelDeclType env gd.type = True)
             gdTypeOk = rewrite sym (declarationDefEq owner) in typeOk
             0 prov : KernelProvenance world gd owner (kernelSiteOf owner) spec ord
             prov = DerivedFromDecl env leaf gdTypeOk extEq Builtin.Refl
             origin : KernelOrigin world gd owner (kernelSiteOf owner) (constructKernel spec) ord
             origin = OriginIssued localRoot ck orderOk Builtin.Refl prov
         Right (ord ** spec ** Element (ck, origin) localRoot)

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
    case admitKernel world owner localRoot (kernelSiteOf owner) (constructKernel spec) ord origin intent intentEq path of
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
      (Yes Refl, Yes Refl) => pure (admitKernel world owner localRoot (kernelSiteOf owner) (constructKernel spec) ord origin intent intentEq path)
      (No _, _) => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration kernel order differs from requested order"))))
      (_, No _) => pure (Left (ErrInternal path (Unadmitted (ErrKernelOrigin "declaration kernel construction differs from requested spec"))))
