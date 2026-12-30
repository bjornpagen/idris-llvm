-- SPDX-License-Identifier: BSD-3-Clause AND MIT
-- Adapted from elaboration-zoo (GluedEval.hs) and smalltt (CoreTypes.hs).
-- Copyright (c) 2016, 2020, 2021, 2026 András Kovács, Edwin Brady, Bjorn Pagen
module Core.Value

import Core.Env
import public Core.Evaluation
import Core.Name.Naturals
import Core.TT

import Data.IORef
import Libraries.Data.IntMap
import Libraries.Data.List.SizeOf
import Libraries.Data.NatSet

%default total

export
defaultOpts : Evaluation
defaultOpts = MkEvaluation ByVisibility RunsAllPrimitives RemovesAs

export
withHoles : Evaluation
withHoles = MkEvaluation ByVisibility ReducesOnlyEveryHole KeepsAs

export
withAll : Evaluation
withAll = MkEvaluation Unrestricted RunsAllPrimitives RemovesAs

export
withArgHoles : Evaluation
withArgHoles = MkEvaluation ByVisibility ReducesOnlyRelevantHoles KeepsAs

export
tcOnly : Evaluation
tcOnly = MkEvaluation ByVisibility InlinesForTotalityRelevantHoles KeepsAs

public export
data Outer : (free, ext : Scope) -> Type where
  Whole : Outer free free
  Leaf  : Outer free Scope.empty
  Tail  : {0 pref : Scope} -> (shift : SizeOf pref) -> (0 same : pref ++ ext = free) ->
          Outer free ext

public export
data AskedOf = OfTheRun | OfEvaluation Evaluation

public export
data Asked = AName Name | ALiteral Name Integer | AnUnknown Int

public export
data TableKind = CoercionsOnly | SharedOnly | EveryPrimitive

public export
data Wait : Type where
  OnRef        : Asked -> Wait
  OnLocalLet   : Wait
  OnAsPattern  : Wait
  OnPrimitives : TableKind -> Wait

public export
data Blocker : Type where
  Rigid        : Blocker
  UnderApplied : (more : Nat) -> Blocker
  Waiting      : AskedOf -> Wait -> Blocker

public export
data RefKind = BoundName | StuckOn Blocker

public export
nameTypeOf : RefKind -> NameType
nameTypeOf BoundName = Bound
nameTypeOf (StuckOn _) = Func

||| Erased `0` scope witness for an `NF` de Bruijn level (`W3.3a`):
||| `FreeLvl` originates from `vars` (`0 <= lvl < length vars`); `BoundLvl`
||| opens an `NBind` at `depth >= length vars` without allocating `MN` names.
public export
data LvlScope : Lvl -> Scope -> Type where
  FreeLvl  : LvlScope lvl vars
  BoundLvl : (0 binder : Name) -> LvlScope lvl vars

mutual
  public export
  data LocalEnv : Scope -> Scope -> Type where
    EmptyL : LocalEnv free []
    ConsL  : Closure free -> LocalEnv free vs -> LocalEnv free (x :: vs)

  public export
  data Closure : Scoped where
    MkClosure       : {0 vars : Scope} -> {0 ext : Scope} ->
                      (o : Outer free ext) ->
                      (opts : Evaluation) ->
                      LocalEnv free vars ->
                      Env Term free ->
                      Term (Scope.addInner ext vars) -> Closure free
    MkNFClosure     : Evaluation -> Env Term free -> NF free -> Closure free
    MkNatClosure    : NaturalMaker -> Integer -> Closure free
    MkReadClosure   : (applied : Closure free) -> Evaluation -> Env Term free -> (value : NF free) -> Closure free
    MkSharedClosure : (variable : Closure free) -> (value : Closure free) -> Closure free
    MkMarkedClosure : (mark : Int) -> (value : Closure free) -> Closure free

  public export
  data ScopeClosure : Scoped where
    Evaluating : {0 x : Name} -> {0 vars : Scope} -> {0 ext : Scope} ->
                 (o : Outer free ext) ->
                 (opts : Evaluation) ->
                 Env Term free -> LocalEnv free vars ->
                 Term (x :: Scope.addInner ext vars) -> List (FC, Closure free) -> ScopeClosure free
    Applied    : (opts : Evaluation) -> Env Term free -> ScopeClosure free -> List (FC, Closure free) -> ScopeClosure free
    Sharing    : (value : Closure free) -> ScopeClosure free -> ScopeClosure free

  public export
  data NHead : Scoped where
    NLocal : Maybe Bool -> (lvl : Lvl) -> (0 w : LvlScope lvl vars) -> NHead vars
    NRef   : RefKind -> Name -> NHead vars
    NMeta  : Name -> Int -> List (Closure vars) -> NHead vars

  ||| Delayable unfolding head (`VGlue`), unifying reducible top-level
  ||| definitions (`UHTopVar`) and solved metavariables (`UHSolved`),
  ||| after `smalltt`'s `UnfoldHead` and `elaboration-zoo/GluedEval.hs`.
  public export
  data UnfoldHead : Scoped where
    UHTopVar : Name -> UnfoldHead vars
    UHSolved : Name -> (mid : Int) -> (margs : List (Closure vars)) -> UnfoldHead vars

  ||| Strictly DAG-acyclic memoization cell for `VGlue`:
  ||| - `Unforced`: 2-field first-order data (0 heap lambda-closure alloc;
  |||   never points back to its own `IORef`, so 0 mutable cycles).
  ||| - `Forced`: cached single-step unfolded `NF`, stamped with `(key : Int)`
  |||   (`evalKey`) and `(epoch : Int)` (`MetaStore.metaEpoch`) so mode switches,
  |||   mid-conversion solves, and undo rollbacks never read stale WHNFs.
  public export
  data GlueCache : Scoped where
    Unforced : Evaluation -> Env Term vars -> GlueCache vars
    Forced   : (key : Int) -> (epoch : Int) ->
               Evaluation -> Env Term vars -> NF vars -> GlueCache vars

  public export
  data NF : Scoped where
    NBind    : FC -> (x : Name) -> Binder (Closure vars) -> ScopeClosure vars -> NF vars
    NApp     : FC -> NHead vars -> List (FC, Closure vars) -> NF vars
    VGlue    : FC -> UnfoldHead vars -> List (FC, Closure vars) ->
               IORef (GlueCache vars) -> NF vars
    NDCon    : FC -> Name -> (tag : Int) -> (arity : Nat) -> List (FC, Closure vars) -> NF vars
    NTCon    : FC -> Name -> (arity : Nat) -> List (FC, Closure vars) -> NF vars
    NAs      : FC -> UseSide -> NF vars -> NF vars -> NF vars
    NDelayed : FC -> LazyReason -> NF vars -> NF vars
    NDelay   : FC -> Delaying -> Closure vars -> Closure vars -> NF vars
    NForce   : FC -> LazyReason -> NF vars -> List (FC, Closure vars) -> NF vars
    NPrimVal : FC -> Constant -> NF vars
    NErased  : FC -> WhyErased (NF vars) -> NF vars
    NType    : FC -> Name -> NF vars

%name LocalEnv lenv
%name Closure cl
%name ScopeClosure sc
%name NHead hd
%name NF nf

public export
ClosedClosure : Type
ClosedClosure = Closure []

public export
ClosedNF : Type
ClosedNF = NF []

public export %inline
freshLvlNF : {0 free : Scope} -> (0 binder : Name) -> FC -> Lvl -> NF free
freshLvlNF binder fc lvl = NApp fc (NLocal (Just False) lvl (BoundLvl binder)) []

public export %inline
freshLvlClosure : {0 free : Scope} -> (0 binder : Name) -> FC -> Env Term free -> Lvl -> Closure free
freshLvlClosure binder fc env lvl = MkNFClosure defaultOpts env (freshLvlNF binder fc lvl)

public export
origOfCache : GlueCache vars -> (Evaluation, Env Term vars)
origOfCache (Unforced ev env) = (ev, env)
origOfCache (Forced _ _ ev env _) = (ev, env)

namespace LocalEnv
  public export
  empty : LocalEnv free Scope.empty
  empty = EmptyL

  public export
  sizeOf : LocalEnv free vs -> SizeOf vs
  sizeOf EmptyL = zero
  sizeOf (ConsL _ locs) = suc (sizeOf locs)

public export
data FieldView : Scoped where
  HeldField : (count : Integer) -> FieldView free
  OpenField : Closure free -> FieldView free

public export
fieldView : Closure free -> FieldView free
fieldView (MkNatClosure _ i) = HeldField (i - 1)
fieldView cl = OpenField cl

public export
openFields : List (Closure free) -> List (Closure free)
openFields [] = []
openFields (cl :: cls) = case fieldView cl of
  HeldField _ => openFields cls
  OpenField o => o :: openFields cls

public export
ntCon : FC -> Name -> Nat -> List (FC, Closure vars) -> NF vars
ntCon fc n Z [] = case knownRoot n of
  Just KType => NType fc (MN (known Ktop) 0)
  _ => case isConstantType n of
         Just c  => NPrimVal fc (PrT c)
         Nothing => NTCon fc n Z []
ntCon fc n arity args = NTCon fc n arity args

export
getLoc : NF vars -> FC
getLoc (NBind fc _ _ _) = fc
getLoc (NApp fc _ _) = fc
getLoc (VGlue fc _ _ _) = fc
getLoc (NDCon fc _ _ _ _) = fc
getLoc (NTCon fc _ _ _) = fc
getLoc (NAs fc _ _ _) = fc
getLoc (NDelayed fc _ _) = fc
getLoc (NDelay fc _ _ _) = fc
getLoc (NForce fc _ _ _) = fc
getLoc (NPrimVal fc _) = fc
getLoc (NErased fc _) = fc
getLoc (NType fc _) = fc

------------------------------------------------------------------------------
-- Cycle-free `NfSeeds` (W3.1a + W3.2b `PATCH_PLAN.md` §4): separates `MetaId`
-- (`0..nextMeta-1`) from global `DefId` (`0..nextEntry-1`) and inspects
-- `VGlue` neutral head + spine without forcing `GlueCache`.
------------------------------------------------------------------------------

public export
record NfSeeds where
  constructor MkNfSeeds
  metaIds : IntMap ()
  defIds  : IntMap ()

public export
emptyNfSeeds : NfSeeds
emptyNfSeeds = MkNfSeeds IntMap.empty IntMap.empty

export
termMetas : IntMap () -> Term vs -> IntMap ()
termMetas = foldMetas (\_, i => IntMap.insert i ())

askedSeed : Maybe (Name -> Maybe Int) -> NfSeeds -> Asked -> NfSeeds
askedSeed _ acc (AnUnknown i) = { metaIds $= IntMap.insert i () } acc
askedSeed Nothing acc _ = acc
askedSeed (Just resolveDef) acc (AName n) =
  maybe acc (\i => { defIds $= IntMap.insert i () } acc) (resolveDef n)
askedSeed (Just resolveDef) acc (ALiteral n _) =
  maybe acc (\i => { defIds $= IntMap.insert i () } acc) (resolveDef n)

mutual
  closListMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> List (Closure vs) -> (IntMap (), NfSeeds)
  closListMetas _ st [] = st
  closListMetas mres st (c :: cs) = closListMetas mres (closureMetasSeen mres st c) cs

  stackMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> List (FC, Closure vs) -> (IntMap (), NfSeeds)
  stackMetas _ st [] = st
  stackMetas mres st ((_, c) :: cs) = stackMetas mres (closureMetasSeen mres st c) cs

  piClosMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> PiInfo (Closure vs) -> (IntMap (), NfSeeds)
  piClosMetas mres st (DefImplicit c) = closureMetasSeen mres st c
  piClosMetas _ st _ = st

  binderClosMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> Binder (Closure vs) -> (IntMap (), NfSeeds)
  binderClosMetas mres st (Lam _ _ p ty) = closureMetasSeen mres (piClosMetas mres st p) ty
  binderClosMetas mres st (Let _ _ v ty) = closureMetasSeen mres (closureMetasSeen mres st v) ty
  binderClosMetas mres st (Pi _ _ p ty) = closureMetasSeen mres (piClosMetas mres st p) ty
  binderClosMetas mres st (PVar _ _ p ty) = closureMetasSeen mres (piClosMetas mres st p) ty
  binderClosMetas mres st (PLet _ _ v ty) = closureMetasSeen mres (closureMetasSeen mres st v) ty
  binderClosMetas mres st (PVTy _ _ ty) = closureMetasSeen mres st ty

  localEnvMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> LocalEnv free vs ->
                  Int -> NatSet -> (IntMap (), NfSeeds)
  localEnvMetas _ st EmptyL _ _ = st
  localEnvMetas mres st (ConsL c cs) i slots =
    let st' = if NatSet.elemInt i slots then closureMetasSeen mres st c else st
    in localEnvMetas mres st' cs (i + 1) slots

  captured : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> LocalEnv free vs ->
             Int -> Term scope -> (IntMap (), NfSeeds)
  captured _ (seen, acc) EmptyL _ tm = (seen, { metaIds $= (`termMetas` tm) } acc)
  captured mres (seen, acc) locs depth tm =
    let (found, slots) = foldDependencies (\_, i => mapFst (IntMap.insert i ()))
                                          (\i => mapSnd (NatSet.insertInt i))
                                          depth (acc.metaIds, NatSet.empty) tm
    in localEnvMetas mres (seen, { metaIds := found } acc) locs 0 slots

  headMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> NHead vs -> (IntMap (), NfSeeds)
  headMetas mres (seen, acc) (NMeta _ i args) =
    closListMetas mres (seen, { metaIds $= IntMap.insert i () } acc) args
  headMetas mres (seen, acc) (NRef (StuckOn (Waiting _ (OnRef a))) _) =
    (seen, askedSeed mres acc a)
  headMetas _ st _ = st

  unfoldHeadMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> UnfoldHead vs -> (IntMap (), NfSeeds)
  unfoldHeadMetas mres (seen, acc) (UHTopVar n) = (seen, askedSeed mres acc (AName n))
  unfoldHeadMetas mres (seen, acc) (UHSolved _ mid margs) =
    closListMetas mres (seen, { metaIds $= IntMap.insert mid () } acc) margs

  scopeMetas : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> ScopeClosure vs -> (IntMap (), NfSeeds)
  scopeMetas mres st (Evaluating _ _ _ locs sc stk) =
    stackMetas mres (captured mres st locs 1 sc) stk
  scopeMetas mres st (Applied _ _ sc stk) = stackMetas mres (scopeMetas mres st sc) stk
  scopeMetas mres st (Sharing val sc) = scopeMetas mres (closureMetasSeen mres st val) sc

  nfMetasSeen : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> NF vs -> (IntMap (), NfSeeds)
  nfMetasSeen mres st (NBind _ _ b sc) = scopeMetas mres (binderClosMetas mres st b) sc
  nfMetasSeen mres st (NApp _ hd args) = stackMetas mres (headMetas mres st hd) args
  nfMetasSeen mres st (VGlue _ hd args _) = stackMetas mres (unfoldHeadMetas mres st hd) args
  nfMetasSeen mres st (NDCon _ _ _ _ args) = stackMetas mres st args
  nfMetasSeen mres st (NTCon _ _ _ args) = stackMetas mres st args
  nfMetasSeen mres st (NAs _ _ a p) = nfMetasSeen mres (nfMetasSeen mres st a) p
  nfMetasSeen mres st (NDelayed _ _ t) = nfMetasSeen mres st t
  nfMetasSeen mres st (NDelay _ _ ty a) = closureMetasSeen mres (closureMetasSeen mres st ty) a
  nfMetasSeen mres st (NForce _ _ t args) = stackMetas mres (nfMetasSeen mres st t) args
  nfMetasSeen mres st (NErased _ (Dotted t)) = nfMetasSeen mres st t
  nfMetasSeen _ st _ = st

  closureMetasSeen : Maybe (Name -> Maybe Int) -> (IntMap (), NfSeeds) -> Closure vs -> (IntMap (), NfSeeds)
  closureMetasSeen mres st (MkClosure _ _ locs _ tm) = captured mres st locs 0 tm
  closureMetasSeen mres st (MkNFClosure _ _ nf) = nfMetasSeen mres st nf
  closureMetasSeen _ st (MkNatClosure _ _) = st
  closureMetasSeen mres st (MkReadClosure applied _ _ nf) = nfMetasSeen mres (closureMetasSeen mres st applied) nf
  closureMetasSeen mres st (MkSharedClosure var val) = closureMetasSeen mres (closureMetasSeen mres st var) val
  closureMetasSeen mres (seen, acc) (MkMarkedClosure mark val) =
    if isJust (IntMap.lookup mark seen) then (seen, acc)
    else closureMetasSeen mres (IntMap.insert mark () seen, acc) val

export
nfSeeds : Maybe (Name -> Maybe Int) -> NfSeeds -> NF vs -> NfSeeds
nfSeeds mres acc nf = snd (nfMetasSeen mres (IntMap.empty, acc) nf)

export
closureSeeds : Maybe (Name -> Maybe Int) -> NfSeeds -> Closure vs -> NfSeeds
closureSeeds mres acc cl = snd (closureMetasSeen mres (IntMap.empty, acc) cl)

export
closureMetas : IntMap () -> Closure vs -> IntMap ()
closureMetas acc cl = (closureSeeds Nothing (MkNfSeeds acc IntMap.empty) cl).metaIds

export
nfMetas : IntMap () -> NF vs -> IntMap ()
nfMetas acc nf = (nfSeeds Nothing (MkNfSeeds acc IntMap.empty) nf).metaIds
