-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
module Front

import Data.List
import Data.List1
import Data.List.Quantifiers
import Core.Context
import Core.FC
import Front.Builder
import Front.Diag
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

public export
record Interpretation where
  constructor Interpreted
  producers : List (String, Bits64, Bits64, Bits64, Bits64)
  uses : List (FnId, CarrierOutcome)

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
             (0 worker : BuiltBody) -> (0 source : Specialized owner (executes image) worker) ->
             (0 others : List BuiltBody) -> (0 workers : All (Accounted world) (worker :: others)) ->
             (0 plan : Adapters image) -> (0 targets : attached (worker :: others) plan) ->
             (0 start : Bound Functions) -> (0 wrappers : List1 BuiltBody) -> (0 raw : UIRModule) ->
             (0 wrapped : wrap gd.location worker plan start = Right (wrappers, raw.nextFn)) ->
             (0 selected : raw.roots = map (\w => (bodyGraph w).fnId) wrappers) ->
             (0 bodies : List BuiltBody) -> (0 listed : bodies = worker :: (others ++ forget wrappers)) ->
             (0 exact : raw.fns = assembled bodies) ->
             (0 place : FnId -> Either WireError FnId) ->
             (0 numbering : numbered raw = Right (checked.mod, place)) ->
             (0 labels : distinctLabels checked.mod.fns = Right ()) ->
             (0 root : FnGraph) ->
             (0 entry : imageEntry image checked.mod.entry id (find (\f => f.fnId == checked.mod.entry) checked.mod.fns) = Right root) ->
             (0 sites : placements place bodies = Right facts.uses) -> Admission world image checked facts
    KernelIssued : {0 originImports : RustRegistry} -> {0 originImage : ImageKind} ->
                   {0 originMod : VerifiedModule PhPreDefunc originImports} ->
                   {0 originFacts : Interpretation} ->
                   (0 origin : Admission world originImage originMod originFacts) ->
                   (0 fromWorld : facts.producers = producerKeys world) ->
                   (0 sameProducers : facts.producers = originFacts.producers) ->
                   (0 k : KernelSource) -> (0 ord : KernelOrder) ->
                   (0 claim : (ContractionDesc, Bits32, UOpId, UOpId)) ->
                   (0 claimed : productClaim k = Just (Right claim)) ->
                   (0 exact : checked.mod = kernelModule (sourceGraph k) []) ->
                   (0 nonEmpty : isNil facts.producers = False) ->
                   Admission world ProgramImage checked facts

  export
  0 admissionProducers : Admission world image checked facts -> facts.producers = producerKeys world
  admissionProducers (Issued _ _ fromWorld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) = fromWorld
  admissionProducers (KernelIssued _ fromWorld _ _ _ _ _ _ _) = fromWorld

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

  checkLibraryContract : ImageKind -> List1 FnGraph -> Either AdmitError ()
  checkLibraryContract ProgramImage _ = Right ()
  checkLibraryContract (LibraryImage contract) entryFns =
    case decodeRelease contract of
      Left err => Left (ErrDuplicateLabel (show err))
      Right (ops, _) => case verifyExportOrder ops (forget entryFns) of
        Left err => Left (ErrDuplicateLabel (show err))
        Right () => Right ()

  ||| Sealed admission constructor verifying worker reservation bounds, dense
  ||| numbering, distinct linker labels, ordered roots, and (for libraries)
  ||| IDRC export table order & arity.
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
                     Either FrontErr (SourceGraph hw imports)
  admitTranslation imports world intent image path owner localRoot worker source others workers plan targets start wrappers bodies raw made selected listed exact =
    if not (within start (bodyGraph worker).fnId)
      then Left (ErrInternal path (Unadmitted (ErrAdmitVerify (ErrUnissuedFunction (bodyGraph worker).fnId))))
      else case numbered raw of
        Left err => Left (ErrInternal path (Misbuilt (show err)))
        Right (m, place) => admitNumbered m place Refl
    where
      admitSites : (m : UIRModule) -> (linked : LinkedProof PhPreDefunc imports m) ->
                   (place : FnId -> Either WireError FnId) ->
                   (0 numbering : numbered raw = Right (m, place)) ->
                   (0 labels : distinctLabels m.fns = Right ()) ->
                   (root : FnGraph) ->
                   (0 entry : imageEntry image m.entry Prelude.Basics.id (find (\f => f.fnId == m.entry) m.fns) = Right root) ->
                   Either FrontErr (SourceGraph hw imports)
      admitSites m linked place numbering labels root entry with (placements place bodies) proof sites
        _ | Left err = Left (ErrInternal path (Misbuilt (show err)))
        _ | Right uses =
              Right (Translated {world} intent image path (MkVerifiedModule m linked)
                (Interpreted (producerKeys world) uses)
                (Issued owner localRoot Refl worker source others workers plan targets start wrappers raw
                        made selected bodies listed exact place numbering labels root entry sites))

      admitNumbered : (m : UIRModule) -> (place : FnId -> Either WireError FnId) ->
                      (0 numbering : numbered raw = Right (m, place)) ->
                      Either FrontErr (SourceGraph hw imports)
      admitNumbered m place numbering with (checkLinked PhPreDefunc imports m)
        _ | Left err = Left (ErrInternal path (Unadmitted (ErrAdmitVerify err)))
        _ | Right linked with (distinctLabels m.fns) proof labels
          _ | Left err = Left (ErrInternal path (Unadmitted err))
          _ | Right () with (imageEntries image m.roots Prelude.Basics.id (\fn => find (\f => f.fnId == fn) m.fns))
            _ | Left err = Left (ErrInternal path (Unadmitted err))
            _ | Right entryFns =
              case checkLibraryContract image entryFns of
                Left err => Left (ErrInternal path (Unadmitted err))
                Right () => admitEntry m linked place numbering labels
        where
          admitEntry : (m : UIRModule) -> (linked : LinkedProof PhPreDefunc imports m) ->
                       (place : FnId -> Either WireError FnId) ->
                       (0 numbering : numbered raw = Right (m, place)) ->
                       (0 labels : distinctLabels m.fns = Right ()) ->
                       Either FrontErr (SourceGraph hw imports)
          admitEntry m linked place numbering labels with (imageEntry image m.entry Prelude.Basics.id (find (\f => f.fnId == m.entry) m.fns)) proof entry
            _ | Left err = Left (ErrInternal path (Unadmitted err))
            _ | Right root = admitSites m linked place numbering labels root entry

  ||| Product-indexed kernel admission derived from a real checked generating
  ||| computation. General `Incoming` graphs cannot satisfy `productClaim`.
  export
  admitKernel : {0 originHw : HwTarget} -> {0 originImports : RustRegistry} ->
                (origin : SourceGraph originHw originImports) ->
                (k : KernelSource) -> (ord : KernelOrder) ->
                (intent : Execution (kernelHardware ord) UOp.ExtSym.noImports) ->
                (0 intentEq : intent.artifact = EmitKernel k ord) ->
                (path : String) ->
                Either FrontErr (SourceGraph (kernelHardware ord) UOp.ExtSym.noImports)
  admitKernel (Translated {world} _ _ _ _ originFacts originIssued) k ord intent _ path =
    case productClaim k of
      Nothing => Left (ErrInternal path (Unadmitted (ErrAdmitVerify (ErrMissingEntryFn (idAt 0)))))
      Just (Left _) => Left (ErrInternal path (Unadmitted (ErrAdmitVerify (ErrMissingEntryFn (idAt 0)))))
      Just (Right claim) =>
        let m = kernelModule (sourceGraph k) []
        in with (originFacts.producers) proof prodEq
          _ | [] = Left (ErrInternal path (Unadmitted (ErrAdmitVerify (ErrMissingEntryFn (idAt 0)))))
          _ | (p :: ps) = case checkLinked PhPreDefunc UOp.ExtSym.noImports m of
            Left err => Left (ErrInternal path (Unadmitted (ErrAdmitVerify err)))
            Right linked =>
              Right (Translated {world} intent ProgramImage path
                (MkVerifiedModule m linked)
                (Interpreted (p :: ps) [])
                (KernelIssued originIssued (trans (sym prodEq) (admissionProducers originIssued)) (sym prodEq) k ord claim Refl Refl Refl))
