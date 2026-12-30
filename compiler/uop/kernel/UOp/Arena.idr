-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Checked program linkage, revisions, and admission of executable and library roots.
module UOp.Arena

import Concurrent.Parallel
import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.SortedSet as SS
import Decidable.Equality
import public UOp.Arena.Graph
import public UOp.Arena.Builder
import public UOp.Arena.Error
import public UOp.Arena.Index
import public UOp.Arena.Declare
import public UOp.Arena.Scope
import public UOp.Arena.Phase
import public UOp.Arena.Typing
import public UOp.Arena.Body
import public UOp.Arena.Edit
import UOp.ExtSym
import UOp.HashName
import UOp.Id.Numbered
import UOp.Module
import UOp.Op
import UOp.Types

%default total

public export
record BodyRevision (0 before : List FnGraph) where
  constructor Revised
  bodies  : List FnGraph
  pending : List FnGraph
  delta   : DeltaRow before bodies

public export
revisedModule : (m : UIRModule) -> BodyRevision m.fns -> UIRModule
revisedModule m r = MkUIRModule m.roots m.nextFn m.sums m.closures r.bodies

firstDuplicateLabel : List FnGraph -> Maybe FnGraph
firstDuplicateLabel = go smEmpty
  where
    go : StrMap () -> List FnGraph -> Maybe FnGraph
    go _ [] = Nothing
    go seen (f :: fs) = case smLookup f.fnName seen of
      Just () => Just f
      Nothing => go (smInsert f.fnName () seen) fs

export
data LinkedProof : (0 ph : Phase) -> (0 imports : RustRegistry) -> (0 m : UIRModule) -> Type where
  MkLinkedProof : (ds : Declarations) -> (callees : Callees) ->
                  (indexed : ById FnId (CheckedBody ph ds)) ->
                  (ordered : List (CheckedBody ph ds)) ->
                  (0 orderedEq : map UOp.Arena.Body.checkedGraph ordered = m.fns) ->
                  (0 orderedOk : All (checkBodyOk ph ds) ordered) ->
                  (0 declared : declare ph imports m.sums m.closures = Right ds) ->
                  (0 named : calleesFor m.roots m.nextFn (map UOp.Arena.Graph.graphSignature m.fns) = Right callees) ->
                  (0 checks : firstResult (checkDefinition ph ds callees) m.fns = Right ()) ->
                  (0 labelsOk : firstDuplicateLabel m.fns = Nothing) ->
                  LinkedProof ph imports m

||| The table used by ownership is the one used for linked admission.
export
linkedSignatures : LinkedProof ph imports m -> Callees
linkedSignatures (MkLinkedProof _ callees _ _ _ _ _ _ _ _) = callees

||| The declaration index built once at linked admission (carries precomputed
||| per-sum `ImmutableResult` facts for downstream consumers such as `Inline.Caf`).
export
linkedDeclarations : LinkedProof ph imports m -> Declarations
linkedDeclarations (MkLinkedProof ds _ _ _ _ _ _ _ _ _) = ds

||| Look up the sealed dense `CheckedBody` for one function in the verified module.
export
linkedBody : (lp : LinkedProof ph imports m) -> FnId -> Maybe (CheckedBody ph (linkedDeclarations lp))
linkedBody (MkLinkedProof _ _ indexed _ _ _ _ _ _ _) fn = atId fn indexed

||| All sealed dense `CheckedBody`s retained in the verified module, in exact `m.fns` order.
export
linkedBodies : (lp : LinkedProof ph imports m) -> List (CheckedBody ph (linkedDeclarations lp))
linkedBodies (MkLinkedProof _ _ _ ordered _ _ _ _ _ _) = ordered

export
0 linkedBodiesGraphs : (lp : LinkedProof ph imports m) ->
                       map UOp.Arena.Body.checkedGraph (linkedBodies lp) = m.fns
linkedBodiesGraphs (MkLinkedProof _ _ _ _ orderedEq _ _ _ _ _) = orderedEq

export
0 linkedDeclaredSums : (lp : LinkedProof ph imports m) -> declaredSums (linkedDeclarations lp) = m.sums
linkedDeclaredSums (MkLinkedProof ds _ _ _ _ _ declared _ _ _) = declaredSumsEq _ _ _ _ ds declared

sealLinked : {0 ph : Phase} -> {0 imports : RustRegistry} ->
             (m : UIRModule) -> (ds : Declarations) -> (callees : Callees) ->
             (cbs : List (CheckedBody ph ds)) ->
             (0 cbsEq : map UOp.Arena.Body.checkedGraph cbs = m.fns) ->
             (0 cbsOk : All (checkBodyOk ph ds) cbs) ->
             (0 declared : declare ph imports m.sums m.closures = Right ds) ->
             (0 named : calleesFor m.roots m.nextFn (map UOp.Arena.Graph.graphSignature m.fns) = Right callees) ->
             (0 checks : firstResult (checkDefinition ph ds callees) m.fns = Right ()) ->
             Either VerifyError (LinkedProof ph imports m)
sealLinked m ds callees cbs cbsEq cbsOk declared named checks with (firstDuplicateLabel m.fns) proof dupEq
  _ | Just dup = Left (ErrInFunction dup.fnName ErrDuplicateFnLabel)
  _ | Nothing  =
        let indexed = byIdFromKeyed (\cb => (checkedGraph cb).fnId) cbs
        in Right (MkLinkedProof ds callees indexed cbs cbsEq cbsOk declared named checks dupEq)

maybeEq : Dec (x = y) -> Maybe (x = y)
maybeEq (Yes prf) = Just prf
maybeEq (No _)    = Nothing

eqList : ((x, y : a) -> Maybe (x = y)) -> (xs, ys : List a) -> Maybe (xs = ys)
eqList _ [] [] = Just Refl
eqList eq (x :: xs) (y :: ys) = case (eq x y, eqList eq xs ys) of
  (Just Refl, Just Refl) => Just Refl
  _ => Nothing
eqList _ _ _ = Nothing

eqList1 : ((x, y : a) -> Maybe (x = y)) -> (xs, ys : List1 a) -> Maybe (xs = ys)
eqList1 eq (x ::: xs) (y ::: ys) = case (eq x y, eqList eq xs ys) of
  (Just Refl, Just Refl) => Just Refl
  _ => Nothing

eqBound : (a, b : Bound space) -> Maybe (a = b)
eqBound a b = case decNat a.size b.size of
  Yes eq => Just (trans (sym (boundAtSize a)) (trans (cong boundAt eq) (boundAtSize b)))
  No _   => Nothing

public export
decEqList : ((x, y : a) -> Dec (x = y)) -> (xs, ys : List a) -> Dec (xs = ys)
decEqList _ [] [] = Yes Refl
decEqList _ [] (_ :: _) = No (\case Refl impossible)
decEqList _ (_ :: _) [] = No (\case Refl impossible)
decEqList dec (x :: xs) (y :: ys) =
  case dec x y of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEqList dec xs ys of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => Yes Refl

public export
decEqMode : (a, b : OwnershipMode) -> Dec (a = b)
decEqMode = decEq

public export
decEqParam : (a, b : (Ty, OwnershipMode)) -> Dec (a = b)
decEqParam (t1, m1) (t2, m2) =
  case decEqTy t1 t2 of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEqMode m1 m2 of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => Yes Refl

public export
decEqParamList : (xs, ys : List (Ty, OwnershipMode)) -> Dec (xs = ys)
decEqParamList = decEqList decEqParam

public export
decEqFnSig : (a, b : FnSig) -> Dec (a = b)
decEqFnSig (MkFnSig i1 p1 r1) (MkFnSig i2 p2 r2) =
  case decEq i1 i2 of
    No bad => No (\case Refl => bad Refl)
    Yes Refl => case decEqParamList p1 p2 of
      No bad => No (\case Refl => bad Refl)
      Yes Refl => case decEqTy r1 r2 of
        No bad => No (\case Refl => bad Refl)
        Yes Refl => Yes Refl

eqSumRow : (a, b : (Nat, List (List Ty))) -> Maybe (a = b)
eqSumRow (i1, c1) (i2, c2) = case (decNat i1 i2, eqList (\x, y => maybeEq (decEqTyList x y)) c1 c2) of
  (Yes Refl, Just Refl) => Just Refl
  _ => Nothing

eqClosSig : (a, b : ClosSig) -> Maybe (a = b)
eqClosSig (MkClosSig p1 r1) (MkClosSig p2 r2) = case (decEqParamList p1 p2, decEqTy r1 r2) of
  (Yes Refl, Yes Refl) => Just Refl
  _ => Nothing

record EqWitness (0 p : Type) where
  constructor MkEqWitness
  0 witness : p

resolveCallees :
  (oldRoots, afterRoots : List1 FnId) ->
  (oldNext, afterNext : Bound Functions) ->
  (oldSigs, afterSigs : List FnSig) ->
  (oldCallees : Callees) ->
  (0 oldNamed : calleesFor oldRoots oldNext oldSigs = Right oldCallees) ->
  Either VerifyError (newCallees : Callees **
    (EqWitness (calleesFor afterRoots afterNext afterSigs = Right newCallees),
     CallCheck oldCallees newCallees))
resolveCallees oldRoots afterRoots oldNext afterNext oldSigs afterSigs oldCallees oldNamed =
  case eqList (\x, y => maybeEq (decEqFnSig x y)) afterSigs oldSigs of
    Just sigsEq =>
      case (eqBound afterNext oldNext, eqList1 (\x, y => maybeEq (decEq x y)) afterRoots oldRoots) of
        (Just nextEq, Just rootsEq) =>
          Right (oldCallees **
            (MkEqWitness (rewrite rootsEq in rewrite nextEq in rewrite sigsEq in oldNamed),
             KeepCalls Refl))
        _ => rebuild (Just (MkEqWitness sigsEq))
    Nothing => rebuild Nothing
  where
    finishRebuild : Maybe (EqWitness (afterSigs = oldSigs)) ->
                    (res : Either VerifyError Callees) ->
                    (0 named : calleesFor afterRoots afterNext afterSigs = res) ->
                    Either VerifyError (newCallees : Callees **
                      (EqWitness (calleesFor afterRoots afterNext afterSigs = Right newCallees),
                       CallCheck oldCallees newCallees))
    finishRebuild _ (Left err) _ = Left err
    finishRebuild mSigs (Right newCallees) named =
      let sameC : CallCheck oldCallees newCallees
          sameC = case mSigs of
            Nothing => RecheckCalls
            Just (MkEqWitness sigsEq) =>
              KeepCalls (calleesForSame afterRoots oldRoots afterNext oldNext oldSigs
                (replace {p = \ss => calleesFor afterRoots afterNext ss = Right newCallees} sigsEq named)
                oldNamed)
      in Right (newCallees ** (MkEqWitness named, sameC))

    rebuild : Maybe (EqWitness (afterSigs = oldSigs)) ->
              Either VerifyError (newCallees : Callees **
                (EqWitness (calleesFor afterRoots afterNext afterSigs = Right newCallees),
                 CallCheck oldCallees newCallees))
    rebuild mSigs = finishRebuild mSigs (calleesFor afterRoots afterNext afterSigs) Refl

checkModuleDeltaWith :
  {0 ph0 : Phase} -> {ph1 : Phase} -> (tr : DeltaTransition ph0 ph1) ->
  (0 imports : RustRegistry) -> (m : UIRModule) ->
  LinkedProof ph0 imports m ->
  (afterRoots : List1 FnId) -> (afterNext : Bound Functions) ->
  (afterFns : List FnGraph) -> (delta : DeltaRow m.fns afterFns) ->
  Either VerifyError (LinkedProof ph1 imports (MkUIRModule afterRoots afterNext m.sums m.closures afterFns))
checkModuleDeltaWith tr imports (MkUIRModule oldRoots oldNext oldSums oldClosures oldFns)
  (MkLinkedProof ds oldCallees _ oldOrdered oldEq oldOk declared oldNamed oldChecks _)
  afterRoots afterNext afterFns delta =
  go (map graphSignature afterFns) Refl
  where
    go : (afterSigs : List FnSig) -> (0 sigsDef : afterSigs = map UOp.Arena.Graph.graphSignature afterFns) ->
         Either VerifyError (LinkedProof ph1 imports (MkUIRModule afterRoots afterNext oldSums oldClosures afterFns))
    go afterSigs sigsDef =
      case resolveCallees oldRoots afterRoots oldNext afterNext (map graphSignature oldFns) afterSigs oldCallees oldNamed of
        Left err => Left err
        Right (newCallees ** (MkEqWitness named, sameC)) =>
          case verifyDeltaWith tr ds oldCallees newCallees sameC afterFns delta oldOrdered oldEq oldOk oldChecks of
            Left err => Left err
            Right (Element cbs cbsPrf) =>
              sealLinked (MkUIRModule afterRoots afterNext oldSums oldClosures afterFns) ds newCallees cbs
                (fst cbsPrf) (fst (snd cbsPrf)) (transitionDeclares tr declared)
                (replace {p = \ss => calleesFor afterRoots afterNext ss = Right newCallees} sigsDef named)
                (snd (snd cbsPrf))

||| Incremental module linkage verifier over a `DeltaRow` (kept, replaced,
||| dropped, or added functions). Reuses `oldCallees` directly when roots,
||| function bound, and signatures match; skips BOTH `checkBody` and
||| `checkCall` on `DeltaKeep` rows whenever signatures are unchanged, and
||| always re-checks `checkCall` on `DeltaKeep` rows when signatures change.
export
checkModuleDelta : {0 ph0 : Phase} -> {ph1 : Phase} -> (up : PhaseUpgrade ph0 ph1) ->
                   (0 imports : RustRegistry) -> (m : UIRModule) ->
                   LinkedProof ph0 imports m ->
                   (afterRoots : List1 FnId) -> (afterNext : Bound Functions) ->
                   (afterFns : List FnGraph) -> (delta : DeltaRow m.fns afterFns) ->
                   Either VerifyError (LinkedProof ph1 imports (MkUIRModule afterRoots afterNext m.sums m.closures afterFns))
checkModuleDelta up = checkModuleDeltaWith (upgradeTransition up)

export
checkSameSpaceDelta : {0 ph0 : Phase} -> {ph1 : Phase} -> (up : PhaseUpgrade ph0 ph1) ->
                      (0 imports : RustRegistry) -> (m : UIRModule) ->
                      LinkedProof ph0 imports m ->
                      (afterFns : List FnGraph) -> (delta : DeltaRow m.fns afterFns) ->
                      Either VerifyError (LinkedProof ph1 imports (MkUIRModule m.roots m.nextFn m.sums m.closures afterFns))
checkSameSpaceDelta up imports m lp afterFns delta =
  checkModuleDelta up imports m lp m.roots m.nextFn afterFns delta

||| Incremental `PhPostArrays -> PhPostMemory` module linkage verifier over a
||| `DeltaRow`. Shares `verifyDeltaWith` / `checkModuleDeltaWith` with
||| `checkModuleDelta`. Untouched functions (`DeltaKeep`) that are memo-free
||| (`allMemoFreeNodes = True`) reuse their `CheckedBody` without re-running
||| `checkBody` (and skip `checkCall` too when signatures match); any
||| function with residual `OpMemoDelay`/`OpMemoForce` falls through to
||| `checkChecked PhPostMemory` and is rejected with `ErrPhaseViolation`.
export
checkMemoryDelta :
  (0 imports : RustRegistry) -> (m : UIRModule) ->
  LinkedProof PhPostArrays imports m ->
  (afterFns : List FnGraph) -> (delta : DeltaRow m.fns afterFns) ->
  Either VerifyError (LinkedProof PhPostMemory imports (MkUIRModule m.roots m.nextFn m.sums m.closures afterFns))
checkMemoryDelta imports m lp afterFns delta =
  checkModuleDeltaWith memoryTransition imports m lp m.roots m.nextFn afterFns delta

||| Transport one same-phase revision through `checkSameSpaceDelta` without
||| rebuilding declarations or unchanged `CheckedBody`s.
export
checkRevision : (ph : Phase) -> (0 imports : RustRegistry) -> (m : UIRModule) ->
                LinkedProof ph imports m -> (r : BodyRevision m.fns) ->
                Either VerifyError (LinkedProof ph imports (revisedModule m r))
checkRevision ph imports m lp (Revised bodies _ delta) =
  checkSameSpaceDelta (UpgradeRefl ph) imports m lp bodies delta

||| Equal root lists, function bounds, and function signatures yield the
||| identical `Callees` table across any two `LinkedProof`s.
export
0 linkedSignaturesEq : {0 ph1, ph2 : Phase} -> {0 imports1, imports2 : RustRegistry} ->
                       {0 m1, m2 : UIRModule} ->
                       (0 rEq : m2.roots = m1.roots) ->
                       (0 nEq : m2.nextFn = m1.nextFn) ->
                       (0 sEq : map UOp.Arena.Graph.graphSignature m2.fns = map UOp.Arena.Graph.graphSignature m1.fns) ->
                       (0 lp1 : LinkedProof ph1 imports1 m1) ->
                       (0 lp2 : LinkedProof ph2 imports2 m2) ->
                       linkedSignatures lp2 = linkedSignatures lp1
linkedSignaturesEq {m1 = MkUIRModule r1 n1 _ _ fs1} {m2 = MkUIRModule r2 n2 _ _ fs2}
  _ _ sEq (MkLinkedProof _ c1 _ _ _ _ _ named1 _ _) (MkLinkedProof _ c2 _ _ _ _ _ named2 _ _) =
  calleesForSame r2 r1 n2 n1 (map graphSignature fs1)
    (replace {p = \ss => calleesFor r2 n2 ss = Right c2} sEq named2)
    named1

||| A module whose functions keep their checks from one round to the next.
public export
record Program (0 ph : Phase) (0 imports : RustRegistry) where
  constructor MkProgram
  roots : List1 FnId
  nextFn : Bound Functions
  sums : SumRows
  closures : ClosEnv
  declared : Declarations
  0 holds : declare ph imports sums closures = Right declared
  bodies : List (Function ph declared)

export
programModule : Program ph imports -> UIRModule
programModule p = MkUIRModule p.roots p.nextFn p.sums p.closures (map (.graph) p.bodies)

export
0 programRoots : (p : Program ph imports) -> (programModule p).roots = p.roots
programRoots _ = Refl

||| The same declarations around other functions. Those kept keep their checks.
public export
withBodies : (p : Program ph imports) -> Bound Functions -> List (Function ph p.declared) -> Program ph imports
withBodies p next fs = MkProgram p.roots next p.sums p.closures p.declared p.holds fs

export
openProgram : (ph : Phase) -> (imports : RustRegistry) -> UIRModule -> Either VerifyError (Program ph imports)
openProgram ph imports m with (declare ph imports m.sums m.closures) proof holds
  _ | Left err = Left err
  _ | Right ds = Right (MkProgram m.roots m.nextFn m.sums m.closures ds holds (map fresh m.fns))

export
0 openedGraph : (ph : Phase) -> (imports : RustRegistry) -> (m : UIRModule) ->
                {0 p : Program ph imports} -> openProgram ph imports m = Right p -> programModule p = m
openedGraph ph imports (MkUIRModule e n ss cs fs) eq with (declare ph imports ss cs) proof declared
  openedGraph ph imports (MkUIRModule e n ss cs fs) Refl | Left _ impossible
  openedGraph ph imports (MkUIRModule e n ss cs fs) Refl | Right ds =
    cong (MkUIRModule e n ss cs) (graphsOf ph ds fs)

linkBodies : (m : UIRModule) -> (ds : Declarations) -> (0 declared : declare ph imports m.sums m.closures = Right ds) ->
             (fs : List (Function ph ds)) -> (0 same : map (.graph) fs = m.fns) -> Either VerifyError (LinkedProof ph imports m)
linkBodies m ds declared fs same with (calleesFor m.roots m.nextFn (map graphSignature m.fns)) proof named
  _ | Left err = Left err
  _ | Right callees with (checkFunctions callees fs)
    _ | Left err = Left err
    _ | Right (Element cbs ok) =
        sealLinked m ds callees cbs (trans (fst ok) same) (fst (snd ok)) declared named
          (rewrite sym same in snd (snd ok))

||| Every call is compared with the functions of this module. A body is
||| checked only if no earlier module has asked it.
export
linkProgram : (p : Program ph imports) -> Either VerifyError (LinkedProof ph imports (programModule p))
linkProgram p = linkBodies (programModule p) p.declared p.holds p.bodies Refl

export
checkLinked : (ph : Phase) -> (imports : RustRegistry) -> (m : UIRModule) ->
              Either VerifyError (LinkedProof ph imports m)
checkLinked ph imports m with (declare ph imports m.sums m.closures) proof declared
  _ | Left err = Left err
  _ | Right ds with (calleesFor m.roots m.nextFn (map graphSignature m.fns)) proof named
    _ | Left err = Left err
    _ | Right callees with (checkGraphs ph ds callees m.fns)
      _ | Left err = Left err
      _ | Right (Element cbs ok) =
          sealLinked m ds callees cbs (fst ok) (fst (snd ok)) declared named (snd (snd ok))

||| Verify a transition that may update `sums` or `closures`: reuses
||| `checkModuleDelta` (skipping untouched bodies and calls) whenever
||| `sums` and `closures` are unchanged, and re-checks against the new
||| `Declarations` otherwise.
export
checkDeclarationsExtension :
  {0 ph0 : Phase} -> {ph1 : Phase} -> (up : PhaseUpgrade ph0 ph1) ->
  (imports : RustRegistry) -> (m : UIRModule) ->
  LinkedProof ph0 imports m ->
  (afterRoots : List1 FnId) -> (afterNext : Bound Functions) ->
  (afterSums : SumRows) -> (afterClosures : ClosEnv) ->
  (afterFns : List FnGraph) -> (delta : DeltaRow m.fns afterFns) ->
  Either VerifyError (LinkedProof ph1 imports (MkUIRModule afterRoots afterNext afterSums afterClosures afterFns))
checkDeclarationsExtension up imports (MkUIRModule oldRoots oldNext oldSums oldClosures oldFns) lp
  afterRoots afterNext afterSums afterClosures afterFns delta =
  case (eqList eqSumRow afterSums oldSums, eqList eqClosSig afterClosures oldClosures) of
    (Just Refl, Just Refl) =>
      checkModuleDelta up imports (MkUIRModule oldRoots oldNext afterSums afterClosures oldFns) lp
        afterRoots afterNext afterFns delta
    _ => checkLinked ph1 imports (MkUIRModule afterRoots afterNext afterSums afterClosures afterFns)

checkDeclaredSignatures : Declarations -> List FnSig -> Either VerifyError ()
checkDeclaredSignatures ds = traverse_ (\sig => traverse_ (declaredTy ds) (sig.retTy :: map Builtin.fst sig.params))

||| Without the provider registry, only direct import callers need to wait
||| for body checking. Their signatures and phase are already decidable.
export
inspectPreDefunc : (m : UIRModule) -> Either VerifyError (Maybe (LinkedProof PhPreDefunc UOp.ExtSym.noImports m))
inspectPreDefunc m =
  if any needsImports m.fns then do
    case firstDuplicateLabel m.fns of
      Just dup => Left (ErrInFunction dup.fnName ErrDuplicateFnLabel)
      Nothing  => Right ()
    ds <- declare PhPreDefunc noImports m.sums m.closures
    let sigs = map graphSignature m.fns
    callees <- calleesFor m.roots m.nextFn sigs
    checkDeclaredSignatures ds sigs
    traverse_ (inspect ds callees) m.fns
    Right Nothing
  else Just <$> checkLinked PhPreDefunc noImports m
  where
    needsImports : FnGraph -> Bool
    needsImports f = any (\n => case n.instr of InstExtCall (RustCall _) => True; _ => False) f.nodes

    inspect : Declarations -> Callees -> FnGraph -> Either VerifyError ()
    inspect ds callees f =
      if needsImports f
        then mapFst (ErrInFunction f.fnName) (traverse_ (checkNodePhase PhPreDefunc) f.nodes)
        else checkDefinition PhPreDefunc ds callees f

||| One function against declarations and signatures given by hand.
export
verifyFn : (ph : Phase) -> (tenv : TypeEnv) -> (closures : ClosEnv) -> (sigs : List FnSig) ->
           FnGraph -> Either VerifyError ()
verifyFn ph tenv closures sigs fg = do
  ds <- declare ph noImports (map (\sm => (sm.sumId, sm.ctors)) tenv.sums) closures
  callees <- buildSigs (spanning (.fnId) emptyBound sigs) sigs
  checkDeclaredSignatures ds sigs
  unless (maybe True (== graphSignature fg) (lookupCallee fg.fnId callees)) (Left (ErrDuplicateFunction fg.fnId))
  checkDefinition ph ds callees fg

||| Linkage certifies the exact signatures and graph list. Entry selection
||| is specific to an executable or library and belongs to lowering.
public export
record VerifiedModule (0 ph : Phase) (0 imports : RustRegistry) where
  constructor MkVerifiedModule
  mod : UIRModule
  0 linked : LinkedProof ph imports mod

export
verifyModule : (ph : Phase) -> (imports : RustRegistry) -> UIRModule -> Either VerifyError (VerifiedModule ph imports)
verifyModule ph imports m = do
  ok <- checkLinked ph imports m
  Right (MkVerifiedModule m ok)

public export
data ImageKind = ProgramImage | LibraryImage (List Bits8)

||| Only programs enter through a nullary call. Libraries keep the parameter
||| and result types of the first export, checked against the ABI at emission.
export
imageEntry : ImageKind -> FnId -> (a -> FnGraph) -> Maybe a -> Either AdmitError a
imageEntry _ entry _ Nothing = Left (ErrAdmitVerify (ErrMissingEntryFn entry))
imageEntry ProgramImage _ graph (Just fn) =
  if null (graph fn).params then Right fn else Left (ErrProgramEntryNeedsNoArgs (graph fn).fnName)
imageEntry (LibraryImage _) _ _ (Just fn) = Right fn

||| Admit every ordered root of an image, rejecting duplicate/missing roots and
||| multi-root program images.
export
imageEntries : ImageKind -> List1 FnId -> (a -> FnGraph) -> (FnId -> Maybe a) -> Either AdmitError (List1 a)
imageEntries ProgramImage (r ::: []) graph lookup = map (::: []) (imageEntry ProgramImage r graph (lookup r))
imageEntries ProgramImage (_ ::: (dup :: _)) _ _ = Left (ErrAdmitVerify (ErrDuplicateFunction dup))
imageEntries (LibraryImage _) (r ::: rs) graph lookup = do
  first <- imageEntry (LibraryImage []) r graph (lookup r)
  rest <- go (SS.singleton r) rs
  Right (first ::: rest)
  where
    go : SS.SortedSet FnId -> List FnId -> Either AdmitError (List a)
    go _ [] = Right []
    go seen (fn :: more) =
      if SS.contains fn seen then Left (ErrAdmitVerify (ErrDuplicateFunction fn))
      else do
        item <- imageEntry (LibraryImage []) fn graph (lookup fn)
        map (item ::) (go (SS.insert fn seen) more)

||| Two functions with one label would become one symbol for the linker.
export
distinctLabels : List FnGraph -> Either AdmitError ()
distinctLabels fs = maybe (Right ()) (Left . ErrDuplicateLabel . (.fnName)) (firstDuplicateLabel fs)

||| Erase redundant `distinctLabels m.fns` scans for downstream emitters
||| already holding a `LinkedProof`.
export
0 linkedDistinctLabels : (lp : LinkedProof ph imports m) -> distinctLabels m.fns = Right ()
linkedDistinctLabels (MkLinkedProof _ _ _ _ _ _ _ _ _ labelsOk) =
  rewrite labelsOk in Refl
