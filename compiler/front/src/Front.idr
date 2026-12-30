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
import public Front.Kernel.Decode
import Front.Kernel.Equality
import UOp.Pass.Pipeline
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
    Right env <- resolvePolicy world path | Left err => pure (Left err)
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

-- Optimization is independent of the language that supplies a graph.
-- The emitter requires this exact indexed receipt, including the source.
public export
data SourceOf : (0 hw : HwTarget) -> (0 imports : RustRegistry) ->
                VerifiedModule PhPreDefunc imports -> ImageKind -> Bool -> String -> Type where
  FromSource : (0 src : SourceGraph hw imports) ->
               SourceOf hw imports src.input src.product src.intent.improve src.origin

public export
subjectOf : {0 hw : HwTarget} -> {0 imports : RustRegistry} ->
            SourceGraph hw imports -> PassInput hw imports
subjectOf src = PlanInput src.input src.product src.intent.improve src.origin
                   (Produced {issuer = SourceOf hw imports} (FromSource src))
