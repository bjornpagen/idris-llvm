-- SPDX-License-Identifier: 0BSD
-- Copyright (c) 2026 Bjorn Pagen
||| Scoped hash-consing flat-arena UOp builder.
|||
||| Scalar recipes share within a lexical scope. Reads, guards and calls
||| bind their result in order. A child inherits the parent's bindings and
||| recipes together, unless it runs in isolation.
module Front.Builder

import Algebra
import Core.Binary.Prims
import Core.Case.CaseTree
import Core.Context
import Core.Core
import Core.FC
import Core.Name
import Core.Name.Ident
import Core.Name.Namespace
import Core.Name.Scoped
import Core.Normalise.Run
import Core.TT
import Core.TT.Binder
import Core.TT.Primitive
import Core.TT.Stored
import Core.TT.Term
import Core.TT.Term.Subst
import Core.TTC
import Data.Buffer
import Data.DPair
import Data.IORef
import Data.List
import Data.List1
import Data.List.Elem
import Data.List.HasLength
import Data.List.Quantifiers
import Data.Maybe
import Data.String
import Decidable.Equality
import Front.Diag
import Front.Lower.Env
import public Front.Lower.Premise
import Front.Lower.Unify
import Front.Prims.Types
import Hash.KT128
import Hash.KT128.Raw
import Idris.Snapshot
import Libraries.Data.List.SizeOf
import Libraries.Data.NameMap
import Libraries.Data.NatSet
import Libraries.Utils.Binary
import Data.SortedMap
import Libraries.Data.IntMap
import UOp.Arena
import UOp.Bits
import public UOp.ExtSym
import UOp.Module
import UOp.Op
import UOp.Proofs.Alu
import UOp.Pass.Rewrite.Pure
import UOp.Typed
import UOp.Types
import UOp.Wire

%default total

||| Each application consumes one source argument. Only a runtime
||| binder contributes an operand to the closure calling convention.
public export
data ClosBinder = ErasedBinder | RuntimeBinder Ty OwnershipMode

public export
Eq ClosBinder where
  ErasedBinder == ErasedBinder = True
  RuntimeBinder t m == RuntimeBinder u n = t == u && m == n
  _ == _ = False

public export
decEqClosBinder : (a, b : ClosBinder) -> Dec (a = b)
decEqClosBinder ErasedBinder ErasedBinder = Yes Refl
decEqClosBinder (RuntimeBinder t m) (RuntimeBinder u n) = case (decEqTy t u, decEq m n) of
  (Yes Refl, Yes Refl) => Yes Refl
  (No neq, _)          => No (\case Refl => neq Refl)
  (_, No neq)          => No (\case Refl => neq Refl)
decEqClosBinder ErasedBinder (RuntimeBinder {}) = No (\Refl impossible)
decEqClosBinder (RuntimeBinder {}) ErasedBinder = No (\Refl impossible)

Ord ClosBinder where
  compare ErasedBinder ErasedBinder = EQ
  compare ErasedBinder (RuntimeBinder {}) = LT
  compare (RuntimeBinder {}) ErasedBinder = GT
  compare (RuntimeBinder t m) (RuntimeBinder u n) = cmpTy t u <+> compare (ownershipCode m) (ownershipCode n)

record ClosSigKey where
  constructor MkClosSigKey
  sigBinder : ClosBinder
  sigRet    : Ty

Eq ClosSigKey where
  a == b = a.sigBinder == b.sigBinder && a.sigRet == b.sigRet

Ord ClosSigKey where
  compare a b = compare a.sigBinder b.sigBinder <+> cmpTy a.sigRet b.sigRet

||| Only the registry can pair a family ID with its signature.
export
data ClosHandle : Type where
  MkClosHandle : Nat -> ClosSigKey -> ClosHandle

export
(.closId) : ClosHandle -> Nat
(.closId) (MkClosHandle cid _) = cid

export
(.closBinder) : ClosHandle -> ClosBinder
(.closBinder) (MkClosHandle _ k) = k.sigBinder

export
(.argParams) : ClosHandle -> List (Ty, OwnershipMode)
(.argParams) h = case h.closBinder of
  ErasedBinder => []
  RuntimeBinder t m => [(t, m)]

export
(.retTy) : ClosHandle -> Ty
(.retTy) (MkClosHandle _ k) = k.sigRet

export
Eq ClosHandle where
  MkClosHandle i a == MkClosHandle j b = i == j && a == b

||| Sealed bidirectional closure-family registry guaranteeing every `ClosHandle`
||| corresponds to a unique registered `(argParams, retTy)` signature.
export
record ClosTable where
  constructor MkClosTable
  nextClos  : Nat
  closIdMap : SortedMap ClosSigKey ClosHandle
  closSigs  : IntMap ClosHandle

export
emptyClosTable : ClosTable
emptyClosTable = MkClosTable 0 SortedMap.empty IntMap.empty

export
mintClosHandle : ClosBinder -> Ty -> ClosTable -> (ClosHandle, ClosTable)
mintClosHandle arg retTy tbl =
  let key = MkClosSigKey arg retTy in
  case SortedMap.lookup key tbl.closIdMap of
    Just h  => (h, tbl)
    Nothing =>
      let h = MkClosHandle tbl.nextClos key
      in (h, { nextClos  := S h.closId
             , closIdMap $= SortedMap.insert key h
             , closSigs  $= IntMap.insert (cast h.closId) h } tbl)

export
lookupClosHandle : Nat -> ClosTable -> Maybe ClosHandle
lookupClosHandle cid tbl = IntMap.lookup (cast cid) tbl.closSigs

||| Proof-carrying `Either` boundary helper.
public export
checkE : (x : Either e a) -> Either e (Subset a (\v => x = Right v))
checkE (Left err) = Left err
checkE (Right v)  = Right (Element v Refl)

||| Sealed IEEE-754 bit encoding witness for `Double` literals.
||| Primitive trust boundary: host `Data.Buffer.{setDouble,getBits64}` defines
||| the exact bit pattern for `+0.0`, `-0.0`, `+Inf`, `-Inf`, and `NaN`.
export
data DoubleBits : Double -> Bits64 -> Type where
  MkDoubleBits : (0 d : Double) -> (0 bits : Bits64) -> DoubleBits d bits

export
encodeDoubleBits : HasIO io => Buffer -> (d : Double) -> io (Subset Bits64 (DoubleBits d))
encodeDoubleBits buf d = do
  setDouble buf 0 d
  bits <- getBits64 buf 0
  pure (Element bits (MkDoubleBits d bits))

||| Emit each registered family once, in ascending family ID order.
export
closureSignatures : ClosTable -> Maybe ClosEnv
closureSignatures tbl = collect 0 (IntMap.values tbl.closSigs) []
  where
    collect : Nat -> List ClosHandle -> ClosEnv -> Maybe ClosEnv
    collect next [] acc = if next == tbl.nextClos then Just (reverse acc) else Nothing
    collect next (h :: hs) acc =
      if h.closId == next
         then collect (S next) hs (MkClosSig h.argParams h.retTy :: acc)
         else Nothing

||| Authenticated constructor layout record. Constructor `MkCtorInfo` is private
||| to `Front.Builder`; all nominal, union, and poly constructors are issued solely
||| by `SumRegistry` operations.
export
data CtorInfo : Type where
  MkCtorInfo : Nat -> Name -> Nat -> Nat -> List Bool -> List Ty -> Bool -> CtorInfo

export
(.ctorSum) : CtorInfo -> Nat
(.ctorSum) (MkCtorInfo s _ _ _ _ _ _) = s

export
(.ctorName) : CtorInfo -> Name
(.ctorName) (MkCtorInfo _ n _ _ _ _ _) = n

export
(.ctorId) : CtorInfo -> Nat
(.ctorId) (MkCtorInfo _ _ i _ _ _ _) = i

export
(.arity) : CtorInfo -> Nat
(.arity) (MkCtorInfo _ _ _ a _ _ _) = a

export
(.erasedPos) : CtorInfo -> List Bool
(.erasedPos) (MkCtorInfo _ _ _ _ e _ _) = e

export
(.fieldTys) : CtorInfo -> List Ty
(.fieldTys) (MkCtorInfo _ _ _ _ _ f _) = f

export
(.isImpossible) : CtorInfo -> Bool
(.isImpossible) (MkCtorInfo _ _ _ _ _ _ imp) = imp

public export
record FnInfo where
  constructor MkFnInfo
  fnId        : FnId
  mangledName : String
  paramTys    : List (Ty, OwnershipMode)
  retTy       : Ty

public export
decEqParam : (a, b : (Ty, OwnershipMode)) -> Dec (a = b)
decEqParam (t1, m1) (t2, m2) = case (decEqTy t1 t2, decEq m1 m2) of
  (Yes Refl, Yes Refl) => Yes Refl
  (No neq, _)          => No (\eq => neq (cong fst eq))
  (_, No neq)          => No (\eq => neq (cong snd eq))

public export
decEqParams : (xs, ys : List (Ty, OwnershipMode)) -> Dec (xs = ys)
decEqParams [] [] = Yes Refl
decEqParams (x :: xs) (y :: ys) = case (decEqParam x y, decEqParams xs ys) of
  (Yes Refl, Yes Refl) => Yes Refl
  (No neq, _)          => No (\Refl => neq Refl)
  (_, No neq)          => No (\Refl => neq Refl)
decEqParams [] (_ :: _) = No (\Refl impossible)
decEqParams (_ :: _) [] = No (\Refl impossible)

public export
decEqFnInfo : (a, b : FnInfo) -> Dec (a = b)
decEqFnInfo (MkFnInfo i1 n1 p1 r1) (MkFnInfo i2 n2 p2 r2) =
  case (decEq i1 i2, decEq n1 n2, decEqParams p1 p2, decEqTy r1 r2) of
    (Yes Refl, Yes Refl, Yes Refl, Yes Refl) => Yes Refl
    (No neq, _, _, _) => No (\eq => neq (cong (.fnId) eq))
    (_, No neq, _, _) => No (\eq => neq (cong (.mangledName) eq))
    (_, _, No neq, _) => No (\eq => neq (cong (.paramTys) eq))
    (_, _, _, No neq) => No (\eq => neq (cong (.retTy) eq))



||| Structural region nesting / terminator / apply-arity error returned instead
||| of silently corrupting the graph.
public export
data RegionError
  = ErrCloseAtRoot
  | ErrFinishWithOpenSub RegionId
  | ErrMissingValue UOpId
  | ErrSignature String (List Ty) (List Ty)
  | ErrBinding String

public export
Show RegionError where
  show ErrCloseAtRoot = "finishSubRegion called at root region (unbalanced open/close)"
  show (ErrFinishWithOpenSub rid) = "finishRoot called with unclosed sub-region r" ++ show rid
  show (ErrMissingValue uid) = "value v" ++ show uid ++ " is not in scope"
  show (ErrSignature name want got) = name ++ " expected " ++ show want ++ ", got " ++ show got
  show (ErrBinding msg) = msg

data LocalDef = Input RegionId BlockArg | Defined UOpNode

bindingId : LocalDef -> UOpId
bindingId (Input _ arg) = arg.argId
bindingId (Defined nd) = nd.nodeId

bindingTy : LocalDef -> Ty
bindingTy (Input _ arg) = arg.argTy
bindingTy (Defined nd) = nd.ty

record OpenRegion where
  constructor MkOpenRegion
  rgnId     : RegionId
  result    : Ty
  args      : List BlockArg
  stepsRev  : List UOpId
  stepCount : Nat
  bindings  : SortedMap UOpId LocalDef
  recipes   : SortedMap PureKey UOpId

public export
record ScopeFrontier where
  constructor MkScopeFrontier
  sfFnName    : String
  sfRegionId  : RegionId
  sfStepCount : Nat
  sfTopStep   : Maybe UOpId

public export
Eq ScopeFrontier where
  a == b = a.sfFnName == b.sfFnName && a.sfRegionId == b.sfRegionId
        && a.sfStepCount == b.sfStepCount && a.sfTopStep == b.sfTopStep

-- Inserting the erased length never exchanges the two live fields.
public export
data ConsOrder : Nat -> Type where
  ListOrder : ConsOrder 3
  BeforeType : ConsOrder 4
  BeforeHead : ConsOrder 4
  BeforeTail : ConsOrder 4

public export
record ConsShape (arity : Nat) where
  constructor MkConsShape
  ctorName : Name
  order : ConsOrder arity

public export
record CarrierInfo where
  constructor MkCarrierInfo
  carrierNil : Name
  carrierCons : ConsShape 3

||| Sealed layout metadata for a certified indexed-sequence realization.
||| Constructor `Realization` is private to `Front.Builder`.
export
data SequenceLayout : Type where
  Realization : (familyKey : Digest) -> (eliminator : Name) -> (sourceNil : Name) ->
                (sourceCons : ConsShape 4) -> (carrier : CarrierInfo) -> SequenceLayout

export
(.familyKey) : SequenceLayout -> Digest
(.familyKey) (Realization k _ _ _ _) = k

export
(.eliminator) : SequenceLayout -> Name
(.eliminator) (Realization _ e _ _ _) = e

export
(.sourceNil) : SequenceLayout -> Name
(.sourceNil) (Realization _ _ z _ _) = z

export
(.sourceCons) : SequenceLayout -> ConsShape 4
(.sourceCons) (Realization _ _ _ s _) = s

export
(.carrier) : SequenceLayout -> CarrierInfo
(.carrier) (Realization _ _ _ _ c) = c

public export
data BoundaryDirection = ToCarrier | FromCarrier

public export
operandIndex : BoundaryDirection -> Nat
operandIndex ToCarrier = 2
operandIndex FromCarrier = 1

public export
data CallDest = DestExpr | DestTail

export
slots : ConsOrder ar -> (Nat, Nat)
slots ListOrder  = (1,2)
slots BeforeType = (2,3)
slots BeforeHead = (2,3)
slots BeforeTail = (1,3)

export
fields : ConsOrder ar -> List a -> Maybe (a, a)
fields order args = do
  let (h,t) = slots order
  guard (length args == S t)
  [| MkPair (getAt h args) (getAt t args) |]

-- Conversion and elimination require the same two distinct arms.
export
matchTwoCtorCase : {auto c : Ref Ctxt Defs} -> {0 pmArgs : Scope} ->
                   Body pmArgs -> Nat -> Name -> ConsShape ar -> e ->
                   ({0 vs : Scope} -> Nat -> Term vs -> Either e ()) ->
                   ({0 vs : Scope} -> Nat -> Nat -> Nat -> Term vs -> Either e ()) -> Core (Either e ())
matchTwoCtorCase body scrutPos nilCon shape wrong checkNil checkCons =
  walkTree body $ \leaf, tree => case tree of
    Case idx _ _ [a1, a2] => do
      True <- pure (idx == scrutPos) | False => pure (Left wrong)
      Right r1 <- checkAlt leaf a1 | Left err => pure (Left err)
      Right r2 <- checkAlt leaf a2 | Left err => pure (Left err)
      pure (if r1 /= r2 then Right () else Left wrong)
    _ => pure (Left wrong)
  where
    checkAlt : {0 t : Scoped} -> {0 vs : Scope} -> Leaves t -> CaseAlt' t vs -> Core (Either e Int)
    checkAlt leaf (ConCase cn tag cargs (STerm _ rhs)) = do
      fullC <- toFullNames cn
      rtm <- leafTerm leaf rhs >>= toFullNames
      let nCargs = length cargs
      pure $ map (const tag) $
        if fullC == nilCon && tag == 0 && nCargs == 1 then checkNil nCargs rtm
        else if fullC == shape.ctorName && tag == 1 then
          let (h,t) = slots shape.order in if nCargs == S t then checkCons nCargs h t rtm else Left wrong
        else Left wrong
    checkAlt _ _ = pure (Left wrong)

-- Only the body of the resolved declaration can license dropping this call.
export
data Crossing : (0 w : CheckedWorld) -> (0 gd : GlobalDef) -> (0 args : List (Term vs)) -> Type where
  Structural : Declaration w gd -> Name -> Name -> SequenceLayout -> (dir : BoundaryDirection) ->
               (x : Term vs) -> (0 chosen : getAt (operandIndex dir) args = Just x) -> Crossing w gd args

export
isLocalIdx : Nat -> Term vs -> Bool
isLocalIdx want tm = case stripWrap tm of Local _ _ i _ => i == want; _ => False

public export
data ElimStepKind = OneLayerCase | InductiveStrict | InductiveDelayed

public export
data RepReject
  = RejNotOwnerScoped Name
  | RejUntrustedFamily Name
  | RejBadCtorTag Name Int Int
  | RejRetainedIndex Name
  | RejBadCtorTelescope Name
  | RejOwnershipMismatch Name
  | RejNonErasedMotive Name
  | RejBadElimBody Name
  | RejStrictnessMismatch Name
  | RejNonDescendingRec Name
  | RejAmbiguousRealization Name Name
  | RejMissingCarrier Name
  | RejPartialFamily Name Nat

public export
Show RepReject where
  show (RejNotOwnerScoped n) = "family " ++ show n ++ " lacks a module-owned declaration"
  show (RejUntrustedFamily n) = "declaration " ++ show n ++ " failed transitive totality/positivity audit"
  show (RejBadCtorTag n got exp) = "constructor " ++ show n ++ " has tag " ++ show got ++ ", required " ++ show exp
  show (RejRetainedIndex n) = "constructor " ++ show n ++ " retains runtime Nat index"
  show (RejBadCtorTelescope n) = "constructor " ++ show n ++ " requires runtime head then tail"
  show (RejOwnershipMismatch n) = show n ++ " requires an unrestricted runtime operand for the carrier"
  show (RejNonErasedMotive n) = "eliminator " ++ show n ++ " does not erase its motive"
  show (RejBadElimBody n) = "eliminator " ++ show n ++ " must match the family directly and implement its base and step methods"
  show (RejStrictnessMismatch n) = "eliminator " ++ show n ++ " delays its self-call where its step does not, or the reverse"
  show (RejNonDescendingRec n) = "eliminator " ++ show n ++ " fails strict structural descent"
  show (RejAmbiguousRealization a b) = "ambiguous sequence realizations: " ++ show a ++ " and " ++ show b
  show (RejMissingCarrier n) = "verified List carrier unavailable for " ++ show n
  show (RejPartialFamily n got) = "sequence family " ++ show n ++ " requires exact saturation (2 args), got " ++ show got

export total
refuseSequenceRep : FC -> RepReject -> FrontErr
refuseSequenceRep fc rej =
  refuse RefType fc ("invalid custom sequence representation: " ++ show rej)
    "satisfy the indexed-sequence representation contract or remove the malformed eliminator"

||| Resolve a data constructor to its certified `CertifiedSequence` and role when
||| its owning family lowers to `List`. Refuses malformed contracted families.
export
data CtorProjection : (0 source : Name) -> Type where
  Project : {0 w : CheckedWorld} -> {0 fam : DeclHandle w} -> {0 source : Name} ->
            (0 rep : CertifiedSequence w fam) -> Name -> Nat -> List Bool -> CtorProjection source

||| A certified source must fit exactly the tag and payload of the selected sum.
export total
placeCtor : SumInfo -> (src : Name) -> Maybe (CtorProjection src) -> Maybe (CtorInfo, Name, List Bool)
placeCtor info src Nothing = do
  ci <- find (\c => c.ctorName == src) info.ctors
  Just (ci, src, ci.erasedPos)
placeCtor info src (Just (Project _ name tag mask)) = do
  guard (isExactListName info.tyName)
  ci <- getAt tag info.ctors
  let layout = if tag == 0 then [True] else [True, False, False]
  guard (ci.ctorName == name && ci.ctorId == tag && ci.ctorSum == info.sumId &&
         ci.arity == length layout && ci.erasedPos == layout && S (length ci.fieldTys) == ci.arity)
  Just (ci, src, mask)

export
seqListN : Name
seqListN = NS basicsNS (knownUN KList)

export
carrierShapeOf : {0 ws : Scope} -> Nat -> Term ws -> Maybe (Name, BoundaryDirection, Nat)
carrierShapeOf ar = go 0 Nothing Nothing
  where
    go : {0 us : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Term us -> Maybe (Name, BoundaryDirection, Nat)
    go d a n (Bind _ _ (Pi _ rig _ dom) sc) =
      if isErased rig && isSeqTypeTerm dom && isNothing a then go (S d) (Just d) n sc
      else if isErased rig && isSeqNatTy dom && isNothing n then go (S d) a (Just d) sc
      else do
        guard (not (isErased rig || isLinear rig) && S d == ar)
        i <- a
        case n of
          Just j => do
            (Ref _ (TyCon _) f, _) <- pure (unwindApp (stripWrap dom)) | _ => Nothing
            toMaybe (isSeqFamilyApp f d i j dom && isSeqUnaryTyApp seqListN ar i sc) (f, ToCarrier, i)
          Nothing => do
            (Ref _ (TyCon _) f, [t, _]) <- pure (unwindApp (stripWrap sc)) | _ => Nothing
            toMaybe (isSeqUnaryTyApp seqListN d i dom && isSeqLocalPos ar i t) (f, FromCarrier, i)
    go _ _ _ _ = Nothing

export
isSeqTypeTerm : Term vs -> Bool
isSeqTypeTerm tm = case stripWrap tm of TType _ _ => True; _ => False

export
isSeqNatTy : Term vs -> Bool
isSeqNatTy tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, []) => classifyTyConName tn == Just STNat
  _ => False

isSeqZeroTerm : Term vs -> Bool
isSeqZeroTerm tm = case stripWrap tm of
  Ref _ (DataCon 0 0) zn => classifyDataCon zn == Just DCZ
  PrimVal _ (BI 0) => True
  _ => False

export
isSeqLocalPos : Nat -> Nat -> Term vs -> Bool
isSeqLocalPos depth targetPos tm = targetPos < depth && isLocalIdx (minus depth (S targetPos)) tm

isSeqSuccOf : Nat -> Nat -> Term vs -> Bool
isSeqSuccOf depth targetPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (DataCon 1 1) sn, [arg]) => classifyDataCon sn == Just DCS && isSeqLocalPos depth targetPos arg
  _ => False

isEtaLocalIdxSeq : Nat -> Term vs -> Bool
isEtaLocalIdxSeq want = peel 0
  where
    checkArgs : {0 ws : Scope} -> Nat -> List (Term ws) -> Bool
    checkArgs Z     []        = True
    checkArgs (S k) (a :: as) = isLocalIdx k a && checkArgs k as
    checkArgs _     _         = False

    peel : {0 ws : Scope} -> Nat -> Term ws -> Bool
    peel d (As _ _ _ p)           = peel d p
    peel d (Bind _ _ (Lam {}) sc) = peel (S d) sc
    peel d tm = let (h, args) = unwindApp tm in isLocalIdx (want + d) h && checkArgs d args

export
isSeqFamilyApp : Name -> Nat -> Nat -> Nat -> Term vs -> Bool
isSeqFamilyApp fam depth aPos idxPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [argA, argN]) => tn == fam && isSeqLocalPos depth aPos argA && isSeqLocalPos depth idxPos argN
  _ => False

export
isSeqUnaryTyApp : Name -> Nat -> Nat -> Term vs -> Bool
isSeqUnaryTyApp tyCon depth aPos tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [argA]) => tn == tyCon && isSeqLocalPos depth aPos argA
  _ => False

export
isSeqMotiveApp : Nat -> Nat -> (Term vs -> Bool) -> (Term vs -> Bool) -> Term vs -> Bool
isSeqMotiveApp depth pPos checkK checkX tm = case unwindApp (stripWrap tm) of
  (h, [argK, argX]) => isSeqLocalPos depth pPos h && checkK argK && checkX argX
  _ => False

export
isSeqMotiveType : Bool -> Name -> Nat -> Nat -> Term vs -> Bool
isSeqMotiveType reqErasedK fam depth aPos (Bind _ _ (Pi _ rigK _ domK) (Bind _ _ (Pi _ _ _ domX) ret)) =
  (not reqErasedK || isErased rigK) && isSeqNatTy domK && isSeqFamilyApp fam (S depth) aPos depth domX && isSeqTypeTerm ret
isSeqMotiveType _ _ _ _ _ = False

seqEmptyCase : Name -> ClosedTerm -> Bool
seqEmptyCase f (Bind _ _ (Pi _ q _ a) t) = case unwindApp (stripWrap t) of
  (Ref _ (TyCon _) n, [x, z]) => isErased q && isSeqTypeTerm a && n == f && isSeqLocalPos 1 0 x && isSeqZeroTerm z
  _ => False
seqEmptyCase _ _ = False

seqStepCase : Name -> Name -> NatSet -> ClosedTerm -> Maybe (Either RepReject (ConsShape 4))
seqStepCase f n erased = go 0 Nothing Nothing Nothing Nothing Nothing
  where
    go : {0 vs : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat ->
         Maybe RepReject -> Term vs -> Maybe (Either RepReject (ConsShape 4))
    go d a k h t err (Bind _ _ (Pi _ q _ dom) sc) =
      let field = if isLinear q then Just (RejOwnershipMismatch n) else err in
      if isSeqTypeTerm dom && isErased q && isNothing a then go (S d) (Just d) k h t err sc
      else if isSeqNatTy dom && isNothing k then go (S d) a (Just d) h t (if isErased q then err else Just (RejRetainedIndex n)) sc
      else do
        i <- a
        guard (not (isErased q))
        if isSeqLocalPos d i dom && isNothing h then go (S d) a k (Just d) t field sc
          else if isNothing t && maybe False (\j => isSeqFamilyApp f d i j dom) k then go (S d) a k h (Just d) field sc
          else Nothing
    go 4 (Just i) (Just j) (Just h) (Just t) err ret = do
      (Ref _ (TyCon _) fam, [x, s]) <- pure (unwindApp (stripWrap ret)) | _ => Nothing
      guard (fam == f && isSeqLocalPos 4 i x && isSeqSuccOf 4 j s)
      Just $ case err of
        Just e => Left e
        Nothing => if NatSet.elem h erased || NatSet.elem t erased then Left (RejBadCtorTelescope n)
          else case (i, j, h, t) of
            (1, 0, 2, 3) => Right (MkConsShape n BeforeType)
            (0, 1, 2, 3) => Right (MkConsShape n BeforeHead)
            (0, 2, 1, 3) => Right (MkConsShape n BeforeTail)
            _ => Left (RejBadCtorTelescope n)
    go _ _ _ _ _ _ _ = Nothing

record SeqElimSig where
  constructor MkSeqElimSig
  elimName : Name
  totalArgs, pPos, zPos, sPos, scrutPos : Nat
  stepMethod : (Nat, ElimStepKind)

seqClassifyConsMethod : Name -> ConsShape 4 -> Nat -> Nat -> Nat -> Term vs -> Maybe (Nat, ElimStepKind)
seqClassifyConsMethod fam consCon depth aPos pPos = go depth Nothing Nothing Nothing Nothing
  where
    isPCons : Nat -> Nat -> Nat -> Nat -> Term ws -> Bool
    isPCons d kP xP xsP = isSeqMotiveApp d pPos (isSeqSuccOf d kP) $ \c => case unwindApp (stripWrap c) of
      (Ref _ (DataCon 1 4) cn, args) =>
        cn == consCon.ctorName && maybe False (\(h, t) => isSeqLocalPos d xP h && isSeqLocalPos d xsP t) (fields consCon.order args)
      _ => False

    go : {0 ws : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe Nat -> Maybe ElimStepKind ->
         Term ws -> Maybe (Nat, ElimStepKind)
    go d k h t ih (Bind _ _ (Pi _ r _ dom) sc) =
      if isErased r then if isNothing k && isSeqNatTy dom then go (S d) (Just d) h t ih sc else Nothing
      else if isLinear r then Nothing
      else if isNothing h && isSeqLocalPos d aPos dom then go (S d) k (Just d) t ih sc
      else do
        i <- k
        if isNothing t && isSeqFamilyApp fam d aPos i dom then go (S d) k h (Just d) ih sc else do
          j <- t
          (kind, ty) <- case stripWrap dom of
                          TDelayed _ LLazy x => Just (InductiveDelayed, x)
                          TDelayed {}        => Nothing
                          _                  => Just (InductiveStrict, dom)
          guard (isNothing ih && isSeqMotiveApp d pPos (isSeqLocalPos d i) (isSeqLocalPos d j) ty)
          go (S d) k h t (Just kind) sc
    go d (Just k) (Just h) (Just t) ih ret =
      toMaybe (isPCons d k h t ret) (minus h depth, fromMaybe OneLayerCase ih)
    go _ _ _ _ _ _ = Nothing

seqClassifyElimTelescope : Name -> Name -> ConsShape 4 -> Name -> ClosedTerm -> Either RepReject SeqElimSig
seqClassifyElimTelescope fam nilCon consCon fnName ty =
  fromMaybe (Left (RejBadElimBody fnName)) (go 0 Nothing Nothing Nothing Nothing Nothing Nothing ty)
  where
    isNilApp : Nat -> Nat -> Term vs -> Bool
    isNilApp d aPos t = case unwindApp (stripWrap t) of
      (Ref _ (DataCon 0 1) cn, [argA]) => cn == nilCon && isSeqLocalPos d aPos argA
      _ => False

    go : {0 vs : Scope} -> Nat -> Maybe Nat -> Maybe Nat -> Maybe (Nat, Bool) ->
         Maybe Nat -> Maybe (Nat, (Nat, ElimStepKind)) -> Maybe Nat -> Term vs -> Maybe (Either RepReject SeqElimSig)
    go d mA mN mP mZ mS mX (Bind _ _ (Pi _ rig _ dom) sc) =
      if isErased rig && isSeqTypeTerm dom && isNothing mA then go (S d) (Just d) mN mP mZ mS mX sc
      else if isErased rig && isSeqNatTy dom && isNothing mN then go (S d) mA (Just d) mP mZ mS mX sc
      else do
        a <- mA
        if isNothing mP && isSeqMotiveType True fam d a dom then go (S d) mA mN (Just (d, isErased rig)) mZ mS mX sc else do
          guard (not (isErased rig || isLinear rig))
          if isNothing mX && maybe False (\n => isSeqFamilyApp fam d a n dom) mN then go (S d) mA mN mP mZ mS (Just d) sc else do
            (p, _) <- mP
            if isNothing mZ && isSeqMotiveApp d p isSeqZeroTerm (isNilApp d a) dom then go (S d) mA mN mP (Just d) mS mX sc else do
              guard (isNothing mS)
              k <- seqClassifyConsMethod fam consCon d a p dom
              go (S d) mA mN mP mZ (Just (d, k)) mX sc
    go d (Just aPos) (Just nPos) (Just (pPos, pErased)) (Just zPos) (Just (sPos, kind)) (Just xPos) ret =
      if not (isSeqMotiveApp d pPos (isSeqLocalPos d nPos) (isSeqLocalPos d xPos) ret) then Nothing
      else if not pErased then Just (Left (RejNonErasedMotive fnName))
      else Just (Right (MkSeqElimSig fnName d pPos zPos sPos xPos kind))
    go _ _ _ _ _ _ _ _ = Nothing

seqVerifyElimBody : {auto c : Ref Ctxt Defs} -> Name -> ConsShape 4 -> SeqElimSig -> GlobalDef -> Core (Either RepReject ())
seqVerifyElimBody z s sig gd = do
  PMDef _ args body <- pure gd.definition | _ => pure (Left bad)
  True <- pure (length args == sig.totalArgs) | False => pure (Left bad)
  matchTwoCtorCase body sig.scrutPos z s bad
    (\n, t => if isLocalIdx (n + sig.zPos) t then Right () else Left bad) step
  where
    bad : RepReject
    bad = RejBadElimBody sig.elimName

    recur : Nat -> Nat -> Term vs -> Either RepReject ()
    recur n t tm = do
      (Ref _ Func fn, args) <- pure (unwindApp (stripWrap tm)) | _ => Left bad
      True <- pure (fn == sig.elimName && length args == sig.totalArgs) | False => Left bad
      True <- pure (maybe False (isLocalIdx t) (getAt sig.scrutPos args)) | False => Left (RejNonDescendingRec fn)
      if all (\i => maybe False (isEtaLocalIdxSeq (n + i)) (getAt i args)) [sig.pPos, sig.zPos, sig.sPos]
        then Right () else Left bad

    step : {0 vs : Scope} -> Nat -> Nat -> Nat -> Term vs -> Either RepReject ()
    step n h t tm = do
      let (f, args) = unwindApp (stripWrap tm)
          (slot, kind) = sig.stepMethod
      (before, x :: after) <- pure (splitAt slot args) | _ => Left bad
      _ :: xs :: rest <- pure (before ++ after) | _ => Left bad
      True <- pure (isLocalIdx (n + sig.sPos) f && isLocalIdx h x && isLocalIdx t xs) | False => Left bad
      case (kind, map stripWrap rest) of
        (OneLayerCase, []) => Right ()
        (InductiveDelayed, [TDelay _ (MkDelaying LLazy _) _ ih]) => recur n t ih
        (InductiveDelayed, [TDelay {}]) => Left (RejStrictnessMismatch sig.elimName)
        (InductiveStrict, [TDelay {}]) => Left (RejStrictnessMismatch sig.elimName)
        (InductiveStrict, [ih]) => recur n t ih
        (InductiveDelayed, [_]) => Left (RejStrictnessMismatch sig.elimName)
        _ => Left bad

verifySeqListCarrier : Name -> GlobalDef -> GlobalDef -> GlobalDef -> Name -> Name -> Name -> Name -> ClosedTerm -> ClosedTerm -> Either RepReject CarrierInfo
verifySeqListCarrier fam lgd lnilGd lconsGd c0 c1 full0 full1 lnilTy lconsTy = do
  let bad : Either RepReject CarrierInfo = Left (RejMissingCarrier fam)
  TCon 1 _ _ fl [] (Just [_, _]) _ <- pure lgd.definition | _ => bad
  False <- pure fl.external | True => bad
  DCon 0 1 _ <- pure lnilGd.definition | _ => bad
  DCon 1 3 _ <- pure lconsGd.definition | _ => bad
  Bind _ _ (Pi _ q _ dom) end <- pure lnilTy | _ => bad
  Bind _ _ (Pi _ rA _ dA) (Bind _ _ (Pi _ rH _ dH) (Bind _ _ (Pi _ rT _ dT) ret)) <- pure lconsTy | _ => bad
  let owned : Nat -> RigCount -> Bool = \i, r => not (isErased r || isLinear r || NatSet.elem i lconsGd.eraseArgs)
  if ((full0 == c0 && full1 == c1) || (full0 == c1 && full1 == c0))
     && isErased q && isSeqTypeTerm dom && isSeqUnaryTyApp seqListN 1 0 end
     && isErased rA && isSeqTypeTerm dA
     && owned 1 rH && isSeqLocalPos 1 0 dH
     && owned 2 rT && isSeqUnaryTyApp seqListN 2 0 dT
     && isSeqUnaryTyApp seqListN 3 0 ret
    then Right (MkCarrierInfo full0 (MkConsShape full1 ListOrder))
    else bad

||| Exact structural check for `Prelude.Basics.List` (never ignores `DN` display names).
public export
isExactListName : Name -> Bool
isExactListName (NS ns (UN (Basic idn))) = ns == basicsNS && identId idn == identId (known KList)
isExactListName _ = False

public export
isListDecl : Declaration w gd -> Bool
isListDecl = isExactListName . declarationName

||| Sealed witness tying a term's `TyCon`/`Func` head and its argument spine
||| to the exact resolved `Declaration w gd` in `CheckedWorld w`.
export
data HeadDecl : (0 w : CheckedWorld) -> (0 tm : ClosedTerm) -> (0 args : List ClosedTerm) ->
                {0 gd : GlobalDef} -> (0 decl : Declaration w gd) -> Type where
  MkHeadDecl : HeadDecl w tm args decl

||| Sealed witness tying a `Name` to the exact resolved `Declaration w gd` in `CheckedWorld w`.
export
data NamedDecl : (0 w : CheckedWorld) -> (0 nm : Name) ->
                 {0 gd : GlobalDef} -> (0 decl : Declaration w gd) -> Type where
  MkNamedDecl : NamedDecl w nm decl

||| Sealed sequence-to-List representation certificate tied to a checked world
||| and exact declaration handle (`DeclHandle w`, never display-name `Eq`).
||| Constructor is private: issued solely by `startSealSequenceRep` / `resumeSealSequenceRep`.
export
data CertifiedSequence : (0 w : CheckedWorld) -> (0 fam : DeclHandle w) -> Type where
  MkCertifiedSequence : (layout : SequenceLayout) -> CertifiedSequence w fam

export
certifiedLayout : CertifiedSequence w fam -> SequenceLayout
certifiedLayout (MkCertifiedSequence l) = l

-- Structurally peel outer `As` and `Let` bindings on a declaration's type
-- telescope (total, zero fuel).
stripPiLets : ClosedTerm -> ClosedTerm
stripPiLets = go []
  where
    go : {0 vs : Scope} -> SubstEnv vs [] -> Term vs -> ClosedTerm
    go sub (As _ _ _ p) = go sub p
    go sub (Bind _ _ (Let _ _ val _) sc) = go (instantiateAll sub val :: sub) sc
    go sub tm = instantiateAll sub tm

seqReturnsMotive : {0 vs : Scope} -> Nat -> Nat -> Term vs -> Bool
seqReturnsMotive d p (Bind _ _ (Pi {}) sc) = seqReturnsMotive (S d) p sc
seqReturnsMotive d p t = isSeqMotiveApp d p (const True) (const True) t

seqClaims : {0 vs : Scope} -> Name -> Nat -> List Nat -> Term vs -> Bool
seqClaims f d as (Bind _ _ (Pi _ _ _ t) sc) =
  (any (\a => isSeqMotiveType False f d a t) as && seqReturnsMotive (S d) d sc) ||
  seqClaims f (S d) (if isSeqTypeTerm t then d :: as else as) sc
seqClaims _ _ _ _ = False

-- Root proofs cannot contain an unresolved or erased term. A declaration's
-- type may contain either, so its signature scan follows their dependencies.
public export
data ClosureGrade = GradeSig | GradeBody

data SlotAudit = SlotTrusted | SlotRejected

||| Structural name equality that NEVER ignores `DN` display names and NEVER
||| treats bare session-local `Resolved` context indices as declaration identity.
public export
exactNameEq : Name -> Name -> Bool
exactNameEq (NS ns1 n1) (NS ns2 n2) = ns1 == ns2 && exactNameEq n1 n2
exactNameEq (UN (Basic i1)) (UN (Basic i2)) = identId i1 == identId i2
exactNameEq (UN (Field i1)) (UN (Field i2)) = identId i1 == identId i2
exactNameEq (UN Underscore) (UN Underscore) = True
exactNameEq (MN i1 k1) (MN i2 k2) = identId i1 == identId i2 && k1 == k2
exactNameEq (PV n1 k1) (PV n2 k2) = k1 == k2 && exactNameEq n1 n2
exactNameEq (DN d1 n1) (DN d2 n2) = identId d1 == identId d2 && exactNameEq n1 n2
exactNameEq (Nested (a1, b1) n1) (Nested (a2, b2) n2) = a1 == a2 && b1 == b2 && exactNameEq n1 n2
exactNameEq (CaseBlock n1 o1) (CaseBlock n2 o2) = o1 == o2 && exactNameEq n1 n2
exactNameEq (WithBlock n1 o1) (WithBlock n2 o2) = o1 == o2 && exactNameEq n1 n2
exactNameEq _ _ = False

exactNameTypeEq : NameType -> NameType -> Bool
exactNameTypeEq Bound Bound = True
exactNameTypeEq Func Func = True
exactNameTypeEq (DataCon t1 a1) (DataCon t2 a2) = t1 == t2 && a1 == a2
exactNameTypeEq (TyCon a1) (TyCon a2) = a1 == a2
exactNameTypeEq _ _ = False

exactUseSideEq : UseSide -> UseSide -> Bool
exactUseSideEq UseLeft UseLeft = True
exactUseSideEq UseRight UseRight = True
exactUseSideEq _ _ = False

mutual
  exactPiInfoEq : {0 vs1, vs2 : Scope} -> PiInfo (Term vs1) -> PiInfo (Term vs2) -> Bool
  exactPiInfoEq Implicit Implicit = True
  exactPiInfoEq Explicit Explicit = True
  exactPiInfoEq AutoImplicit AutoImplicit = True
  exactPiInfoEq (DefImplicit t1) (DefImplicit t2) = exactTermEq t1 t2
  exactPiInfoEq _ _ = False

  exactBinderEq : {0 vs1, vs2 : Scope} -> Binder (Term vs1) -> Binder (Term vs2) -> Bool
  exactBinderEq (Lam _ r1 p1 ty1) (Lam _ r2 p2 ty2) = r1 == r2 && exactPiInfoEq p1 p2 && exactTermEq ty1 ty2
  exactBinderEq (Let _ r1 v1 ty1) (Let _ r2 v2 ty2) = r1 == r2 && exactTermEq v1 v2 && exactTermEq ty1 ty2
  exactBinderEq (Pi _ r1 p1 ty1) (Pi _ r2 p2 ty2) = r1 == r2 && exactPiInfoEq p1 p2 && exactTermEq ty1 ty2
  exactBinderEq (PVar _ r1 p1 ty1) (PVar _ r2 p2 ty2) = r1 == r2 && exactPiInfoEq p1 p2 && exactTermEq ty1 ty2
  exactBinderEq (PLet _ r1 v1 ty1) (PLet _ r2 v2 ty2) = r1 == r2 && exactTermEq v1 v2 && exactTermEq ty1 ty2
  exactBinderEq (PVTy _ r1 ty1) (PVTy _ r2 ty2) = r1 == r2 && exactTermEq ty1 ty2
  exactBinderEq _ _ = False

  exactWhyErasedEq : {0 vs1, vs2 : Scope} -> WhyErased (Term vs1) -> WhyErased (Term vs2) -> Bool
  exactWhyErasedEq Placeholder Placeholder = True
  exactWhyErasedEq Impossible Impossible = True
  exactWhyErasedEq (Dotted t1) (Dotted t2) = exactTermEq t1 t2
  exactWhyErasedEq _ _ = False

  exactTermListEq : {0 vs1, vs2 : Scope} -> List (Term vs1) -> List (Term vs2) -> Bool
  exactTermListEq [] [] = True
  exactTermListEq (x :: xs) (y :: ys) = exactTermEq x y && exactTermListEq xs ys
  exactTermListEq _ _ = False

  export
  exactTermEq : {0 vs1, vs2 : Scope} -> Term vs1 -> Term vs2 -> Bool
  exactTermEq (Local _ _ i1 _) (Local _ _ i2 _) = i1 == i2
  exactTermEq (Ref _ nt1 n1) (Ref _ nt2 n2) = exactNameTypeEq nt1 nt2 && exactNameEq n1 n2
  exactTermEq (Meta _ n1 i1 ts1) (Meta _ n2 i2 ts2) = i1 == i2 && exactNameEq n1 n2 && exactTermListEq ts1 ts2
  exactTermEq (Bind _ _ b1 sc1) (Bind _ _ b2 sc2) = exactBinderEq b1 b2 && exactTermEq sc1 sc2
  exactTermEq (App _ f1 a1) (App _ f2 a2) = exactTermEq f1 f2 && exactTermEq a1 a2
  exactTermEq (As _ s1 a1 p1) (As _ s2 a2 p2) = exactUseSideEq s1 s2 && exactTermEq a1 a2 && exactTermEq p1 p2
  exactTermEq (TDelayed _ r1 t1) (TDelayed _ r2 t2) = r1 == r2 && exactTermEq t1 t2
  exactTermEq (TDelay _ d1 ty1 a1) (TDelay _ d2 ty2 a2) = d1.reason == d2.reason && exactTermEq ty1 ty2 && exactTermEq a1 a2
  exactTermEq (TForce _ r1 t1) (TForce _ r2 t2) = r1 == r2 && exactTermEq t1 t2
  exactTermEq (PrimVal _ c1) (PrimVal _ c2) = c1 == c2
  exactTermEq (Erased _ w1) (Erased _ w2) = exactWhyErasedEq w1 w2
  exactTermEq (TType _ n1) (TType _ n2) = exactNameEq n1 n2
  exactTermEq _ _ = False

exactNameListEq : List Name -> List Name -> Bool
exactNameListEq [] [] = True
exactNameListEq (x :: xs) (y :: ys) = exactNameEq x y && exactNameListEq xs ys
exactNameListEq _ _ = False

exactRefListEq : List (Name, RefUse) -> List (Name, RefUse) -> Bool
exactRefListEq [] [] = True
exactRefListEq ((n1, b1) :: xs) ((n2, b2) :: ys) = b1 == b2 && exactNameEq n1 n2 && exactRefListEq xs ys
exactRefListEq _ _ = False

exactCoveringEq : Covering -> Covering -> Bool
exactCoveringEq IsCovering IsCovering = True
exactCoveringEq (MissingCases cs1) (MissingCases cs2) = exactTermListEq cs1 cs2
exactCoveringEq (NonCoveringCall ns1) (NonCoveringCall ns2) = exactNameListEq ns1 ns2
exactCoveringEq _ _ = False

mutual
  exactAltEq : {auto c : Ref Ctxt Defs} -> {0 t1, t2 : Scoped} -> {0 vs1, vs2 : Scope} ->
               Leaves t1 -> Leaves t2 -> CaseAlt' t1 vs1 -> CaseAlt' t2 vs2 -> Core Bool
  exactAltEq l1 l2 (ConCase cn1 tg1 as1 sc1) (ConCase cn2 tg2 as2 sc2) = do
    f1 <- toFullNames cn1
    f2 <- toFullNames cn2
    if exactNameEq f1 f2 && tg1 == tg2 && length as1 == length as2
      then exactTreeEq l1 l2 sc1 sc2
      else pure False
  exactAltEq l1 l2 (DelayCase _ _ sc1) (DelayCase _ _ sc2) = exactTreeEq l1 l2 sc1 sc2
  exactAltEq l1 l2 (ConstCase c1 sc1) (ConstCase c2 sc2) =
    if c1 == c2 then exactTreeEq l1 l2 sc1 sc2 else pure False
  exactAltEq l1 l2 (DefaultCase sc1) (DefaultCase sc2) = exactTreeEq l1 l2 sc1 sc2
  exactAltEq _ _ _ _ = pure False

  exactAltsEq : {auto c : Ref Ctxt Defs} -> {0 t1, t2 : Scoped} -> {0 vs1, vs2 : Scope} ->
                Leaves t1 -> Leaves t2 -> List (CaseAlt' t1 vs1) -> List (CaseAlt' t2 vs2) -> Core Bool
  exactAltsEq _ _ [] [] = pure True
  exactAltsEq l1 l2 (a :: as) (b :: bs) = do
    okA <- exactAltEq l1 l2 a b
    if okA then exactAltsEq l1 l2 as bs else pure False
  exactAltsEq _ _ _ _ = pure False

  exactTreeEq : {auto c : Ref Ctxt Defs} -> {0 t1, t2 : Scoped} -> {0 vs1, vs2 : Scope} ->
                Leaves t1 -> Leaves t2 -> CaseTree' t1 vs1 -> CaseTree' t2 vs2 -> Core Bool
  exactTreeEq l1 l2 (Case i1 _ ty1 as1) (Case i2 _ ty2 as2) = do
    t1 <- leafTerm l1 ty1 >>= toFullNames
    t2 <- leafTerm l2 ty2 >>= toFullNames
    if i1 == i2 && exactTermEq t1 t2
      then exactAltsEq l1 l2 as1 as2
      else pure False
  exactTreeEq l1 l2 (STerm k1 r1) (STerm k2 r2) = do
    t1 <- leafTerm l1 r1 >>= toFullNames
    t2 <- leafTerm l2 r2 >>= toFullNames
    pure (k1 == k2 && exactTermEq t1 t2)
  exactTreeEq _ _ Unmatched Unmatched = pure True
  exactTreeEq _ _ Impossible Impossible = pure True
  exactTreeEq _ _ _ _ = pure False

exactRefersToEq : {auto c : Ref Ctxt Defs} -> Maybe (List (Name, RefUse)) -> Maybe (List (Name, RefUse)) -> Core Bool
exactRefersToEq Nothing Nothing = pure True
exactRefersToEq (Just xs) (Just ys) = do
  fx <- normRefs xs
  fy <- normRefs ys
  pure (exactRefListEq fx fy)
  where
    normRefs : List (Name, RefUse) -> Core (List (Name, RefUse))
    normRefs = traverse (\(n, b) => (\fn => (fn, b)) <$> toFullNames n)
exactRefersToEq _ _ = pure False

natSetEq : NatSet -> NatSet -> Bool
natSetEq a b = NatSet.toList a == NatSet.toList b

maybeNatSetEq : Maybe NatSet -> Maybe NatSet -> Bool
maybeNatSetEq Nothing Nothing = True
maybeNatSetEq (Just a) (Just b) = natSetEq a b
maybeNatSetEq _ _ = False

sameDefForTotality : {auto c : Ref Ctxt Defs} -> Def -> Def -> Core Bool
sameDefForTotality (PMDef _ args1 body1) (PMDef _ args2 body2) =
  if length args1 /= length args2 then pure False
  else walkTree body1 (\l1, t1 => walkTree body2 (\l2, t2 => exactTreeEq l1 l2 t1 t2))
sameDefForTotality (TCon a1 p1 d1 fl1 m1 dc1 md1) (TCon a2 p2 d2 fl2 m2 dc2 md2) =
  if a1 /= a2 || not (natSetEq p1 p2) || not (natSetEq d1 d2) || fl1.external /= fl2.external || not (maybeNatSetEq md1 md2)
    then pure False
    else do
      fm1 <- traverse toFullNames m1
      fm2 <- traverse toFullNames m2
      case (dc1, dc2) of
        (Nothing, Nothing) => pure (exactNameListEq fm1 fm2)
        (Just c1, Just c2) => do
          fc1 <- traverse toFullNames c1
          fc2 <- traverse toFullNames c2
          pure (exactNameListEq fm1 fm2 && exactNameListEq fc1 fc2)
        _ => pure False
sameDefForTotality (DCon t1 a1 nt1) (DCon t2 a2 nt2) = pure (t1 == t2 && a1 == a2 && nt1 == nt2)
sameDefForTotality _ _ = pure False

sameCheckedDeclForTotality : {auto c : Ref Ctxt Defs} -> {0 w : CheckedWorld} -> {0 sgd : GlobalDef} ->
                             Declaration w sgd -> GlobalDef -> GlobalDef -> Core Bool
sameCheckedDeclForTotality snapDecl snapGd liveGd = do
  sn <- toFullNames (declarationName snapDecl)
  ln <- toFullNames liveGd.fullname
  let modOk = case snapGd.location of
                MkFC (PhysicalIdrSrc m) _ _ => m == producerModule snapDecl
                _ => True
  if not (exactNameEq sn ln && modOk && liveGd.location == snapGd.location &&
          not liveGd.isEscapeHatch && not snapGd.isEscapeHatch &&
          natSetEq liveGd.eraseArgs snapGd.eraseArgs && liveGd.multiplicity == snapGd.multiplicity &&
          exactCoveringEq liveGd.totality.isCovering snapGd.totality.isCovering)
    then pure False
    else do
      sTy <- toFullNames snapGd.type
      lTy <- toFullNames liveGd.type
      if not (exactTermEq sTy lTy)
        then pure False
        else do
          defOk <- sameDefForTotality snapGd.definition liveGd.definition
          if not defOk
            then pure False
            else exactRefersToEq snapGd.refersToM liveGd.refersToM

||| World-indexed settled proof-closure ledger keyed strictly by `DeclHandle w`.
||| Constructor is private: tentative cycle nodes are NEVER committed until every
||| reachable edge succeeds. No mutable `defs.gamma` context indices enter here.
export
data ProofClosureLedger : (0 w : CheckedWorld) -> Type where
  MkClosureLedger : SortedMap (DeclHandle w) SlotAudit -> ProofClosureLedger w

export
emptyClosureLedger : ProofClosureLedger w
emptyClosureLedger = MkClosureLedger SortedMap.empty

||| Sealed witness that every reachable body and signature dependency of `roots`
||| is total, covering, strictly positive, and escape-hatch-free in `w`.
export
data TrustedClosure : (0 w : CheckedWorld) -> (0 roots : List (DeclHandle w)) -> Type where
  MkTrustedClosure : TrustedClosure w roots

||| Suspended proof-closure state awaiting `checkTotal` on one `Unchecked` node,
||| keyed strictly by `DeclHandle w`.
export
data PendingClosure : (0 w : CheckedWorld) -> (0 roots : List (DeclHandle w)) -> Type where
  MkPendingClosure : (ledger : ProofClosureLedger w) ->
                     (targetHandle : DeclHandle w) ->
                     (work : List (DeclHandle w)) ->
                     (trial : SortedMap (DeclHandle w) SlotAudit) ->
                     (rem : Nat) ->
                     PendingClosure w roots

public export
data ClosureStep : (0 w : CheckedWorld) -> (0 roots : List (DeclHandle w)) -> Type where
  ClosureTrusted    : ProofClosureLedger w -> TrustedClosure w roots -> ClosureStep w roots
  ClosureRejected   : ProofClosureLedger w -> Name -> ClosureStep w roots
  ClosureNeedsCheck : (targetFc : FC) -> (targetName : Name) -> PendingClosure w roots -> ClosureStep w roots

mutual
  seqMentionsList : ClosureGrade -> List (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  seqMentionsList _   []        acc = acc
  seqMentionsList src (t :: ts) acc = seqMentionsTerm src t (seqMentionsList src ts acc)

  seqMentionsPiInfo : ClosureGrade -> PiInfo (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  seqMentionsPiInfo src (DefImplicit t) acc = seqMentionsTerm src t acc
  seqMentionsPiInfo _   _               acc = acc

  seqMentionsBinder : ClosureGrade -> Binder (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  seqMentionsBinder src (Lam _ _ pi ty)  acc = seqMentionsPiInfo src pi (seqMentionsTerm src ty acc)
  seqMentionsBinder src (Let _ _ v ty)   acc = seqMentionsTerm src v (seqMentionsTerm src ty acc)
  seqMentionsBinder src (Pi _ _ pi ty)   acc = seqMentionsPiInfo src pi (seqMentionsTerm src ty acc)
  seqMentionsBinder src (PVar _ _ pi ty) acc = seqMentionsPiInfo src pi (seqMentionsTerm src ty acc)
  seqMentionsBinder src (PLet _ _ v ty)  acc = seqMentionsTerm src v (seqMentionsTerm src ty acc)
  seqMentionsBinder src (PVTy _ _ ty)    acc = seqMentionsTerm src ty acc

  seqMentionsErased : ClosureGrade -> WhyErased (Term xs) -> Maybe (NameMap ()) -> Maybe (NameMap ())
  seqMentionsErased src (Dotted t) acc = seqMentionsTerm src t acc
  seqMentionsErased _   _          acc = acc

  seqMentionsTerm : ClosureGrade -> Term xs -> Maybe (NameMap ()) -> Maybe (NameMap ())
  seqMentionsTerm _   (Ref _ _ n)       acc = map (NameMap.insert n ()) acc
  seqMentionsTerm src (Bind _ _ b sc)   acc = seqMentionsBinder src b (seqMentionsTerm src sc acc)
  seqMentionsTerm src (App _ f a)       acc = seqMentionsTerm src f (seqMentionsTerm src a acc)
  seqMentionsTerm src (As _ _ a t)      acc = seqMentionsTerm src a (seqMentionsTerm src t acc)
  seqMentionsTerm src (TDelayed _ _ t)  acc = seqMentionsTerm src t acc
  seqMentionsTerm src (TDelay _ _ ty t) acc = seqMentionsTerm src ty (seqMentionsTerm src t acc)
  seqMentionsTerm src (TForce _ _ t)    acc = seqMentionsTerm src t acc
  seqMentionsTerm src (Meta _ n _ ts)   acc = case src of
    GradeBody => Nothing
    GradeSig  => seqMentionsList src ts (map (NameMap.insert n ()) acc)
  seqMentionsTerm src (Erased _ what)   acc = case src of
    GradeBody => Nothing
    GradeSig  => seqMentionsErased src what acc
  seqMentionsTerm _   (Local {})        acc = acc
  seqMentionsTerm _   (PrimVal {})      acc = acc
  seqMentionsTerm _   (TType {})        acc = acc

seqMentions : ClosureGrade -> Term vs -> Maybe (NameMap ())
seqMentions src tm = seqMentionsTerm src tm (Just NameMap.empty)

-- Three-valued check: `Left True` = needs `checkTotal` (still `Unchecked`);
-- `Left False` = hard refusal; `Right ()` = already trusted.
seqCheckDefStatus : GlobalDef -> Either Bool ()
seqCheckDefStatus gd = case gd.definition of
  PMDef {} => case (gd.totality.isCovering, gd.refersToM) of
    (IsCovering, Just _) => case gd.totality.isTerminating of
      IsTerminating => Right ()
      Unchecked     => Left True
      _             => Left False
    _ => Left False
  TCon {} => case gd.totality.isTerminating of
    IsTerminating => Right ()
    Unchecked     => Left True
    _             => Left False
  DCon {} => if isTrustedTotal gd then Right () else Left False
  Builtin op => if primIsPureTotal op && isTrustedTotal gd then Right () else Left False
  _ => Left False

rejectOnly : ProofClosureLedger w -> DeclHandle w -> ProofClosureLedger w
rejectOnly (MkClosureLedger settled) h = MkClosureLedger (SortedMap.insert h SlotRejected settled)

isForbiddenHatchName : Name -> Bool
isForbiddenHatchName n =
  exactNameEq n (NS builtinNS (knownUN Kassert_total)) ||
  exactNameEq n (NS builtinNS (knownUN Kassert_smaller)) ||
  (case n of
     NS ns (UN (Basic ident)) => ns == builtinNS && ident.text == "assert_linear"
     _ => False)

||| Resolve every dependency name strictly through `CheckedWorld`'s `resolveBinding`,
||| handling BOTH its explicit primitive side and its checked declaration side.
resolveDepsInWorld : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> List Name ->
                     Core (Either Name (List (DeclHandle w)))
resolveDepsInWorld w = go []
  where
    go : List (DeclHandle w) -> List Name -> Core (Either Name (List (DeclHandle w)))
    go acc [] = pure (Right (reverse acc))
    go acc (n :: ns) = do
      fullN <- toFullNames n
      if isForbiddenHatchName fullN then pure (Left fullN) else do
        Just bound <- resolveBinding w fullN | Nothing => pure (Left fullN)
        case bound of
          Left (_ ** prim) =>
            if primIsPureTotal prim then go acc ns else pure (Left fullN)
          Right (_ ** decl) =>
            go (declarationHandle decl :: acc) ns

-- Local admission and proof closure both visit every signature reference,
-- including defaults and dotted terms absent from the runtime call graph.
export
signatureRefs : GlobalDef -> Maybe (List Name)
signatureRefs gd = keys <$> seqMentions GradeSig gd.type

closureDeps : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> Name -> GlobalDef ->
              Core (Either Name (List (DeclHandle w)))
closureDeps w name gd = case signatureRefs gd of
  Nothing => pure (Left name)
  Just types =>
    let tconExtras = case gd.definition of
          TCon _ _ _ _ mut (Just dcs) _ => mut ++ dcs
          TCon _ _ _ _ mut Nothing _    => mut
          _ => []
    in resolveDepsInWorld w (map fst (refersTo gd) ++ tconExtras ++ types)

-- The trial map starts at the settled map and gains one entry per newly
-- visited slot. A back edge skips that entry. Only an empty worklist can
-- commit the trial, so a later rejection invalidates the whole pending cycle.
walkClosure : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> {0 roots : List (DeclHandle w)} ->
              ProofClosureLedger w -> Nat -> List (DeclHandle w) ->
              SortedMap (DeclHandle w) SlotAudit -> Core (ClosureStep w roots)
walkClosure _ _ _ [] trial = pure (ClosureTrusted (MkClosureLedger trial) MkTrustedClosure)
walkClosure w ledger rem (h :: hs) trial = case SortedMap.lookup h trial of
  Just SlotTrusted => walkClosure w ledger rem hs trial
  prior => do
    (gd ** decl ** _) <- resolveHandle w h
    fullN <- toFullNames (declarationName decl)
    Nothing <- pure prior | Just _ => pure (ClosureRejected ledger fullN)
    case rem of
      Z => pure (ClosureRejected ledger fullN)
      S r => do
        False <- pure (gd.isEscapeHatch || any (usesAssertion . snd) (refersTo gd) || isForbiddenHatchName fullN)
          | True => pure (ClosureRejected (rejectOnly ledger h) fullN)
        case seqCheckDefStatus gd of
          Left False => pure (ClosureRejected (rejectOnly ledger h) fullN)
          Left True => pure (ClosureNeedsCheck gd.location fullN (MkPendingClosure ledger h hs trial r))
          Right () => do
            Right deps <- closureDeps w fullN gd
              | Left bad => pure (ClosureRejected (rejectOnly ledger h) bad)
            walkClosure w ledger r (deps ++ hs) (SortedMap.insert h SlotTrusted trial)

||| Extract checked `DeclHandle w` roots from a proof term via `resolveBinding w`.
||| Returns `Nothing` if any referenced name is unresolved, an untrusted primitive,
||| or contains `Meta`/`Erased` in body position.
export
resolveProofTermRoots : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> ClosedTerm ->
                        Core (Maybe (List (DeclHandle w)))
resolveProofTermRoots w tm = case keys <$> seqMentions GradeBody tm of
  Nothing => pure Nothing
  Just ns => do
    Right hs <- resolveDepsInWorld w ns | Left _ => pure Nothing
    pure (Just hs)

||| Start the sole world-indexed, resumable proof-closure audit.
export
startProofClosure : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) ->
                    ProofClosureLedger w -> (roots : List (DeclHandle w)) ->
                    Core (ClosureStep w roots)
startProofClosure w ledger@(MkClosureLedger settled) roots =
  walkClosure w ledger (worldSlotCount w) roots settled

||| Resume a suspended proof-closure audit after the covering caller settled
||| ONLY the named `Unchecked` node. Ties the runtime `defs.gamma` lookup back
||| to the exact `(w, targetHandle, snapDecl, snapGd)` before trusting its verdict,
||| and continues walking `snapGd`'s dependencies strictly in `w`.
export
resumeProofClosure : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) ->
                     {0 roots : List (DeclHandle w)} ->
                     PendingClosure w roots -> Core (ClosureStep w roots)
resumeProofClosure w (MkPendingClosure ledger targetHandle work trial rem) = do
  (snapGd ** snapDecl ** _) <- resolveHandle w targetHandle
  targetName <- toFullNames (declarationName snapDecl)
  defs <- get Ctxt
  Just liveGd <- lookupCtxtExact targetName defs.gamma
    | Nothing => pure (ClosureRejected (rejectOnly ledger targetHandle) targetName)
  False <- pure (liveGd.isEscapeHatch || snapGd.isEscapeHatch ||
                 any (usesAssertion . snd) (refersTo liveGd) || any (usesAssertion . snd) (refersTo snapGd) ||
                 isForbiddenHatchName targetName)
    | True => pure (ClosureRejected (rejectOnly ledger targetHandle) targetName)
  True <- sameCheckedDeclForTotality snapDecl snapGd liveGd
    | False => pure (ClosureRejected (rejectOnly ledger targetHandle) targetName)
  Right () <- pure (seqCheckDefStatus liveGd)
    | Left _ => pure (ClosureRejected (rejectOnly ledger targetHandle) targetName)
  Right deps <- closureDeps w targetName snapGd
    | Left bad => pure (ClosureRejected (rejectOnly ledger targetHandle) bad)
  walkClosure w ledger rem (deps ++ work) (SortedMap.insert targetHandle SlotTrusted trial)

||| Suspended sequence-representation seal awaiting proof-closure resumption.
export
data PendingSeqSeal : (0 w : CheckedWorld) -> (0 fam : DeclHandle w) -> Type where
  MkPendingSeqSeal : {0 roots : List (DeclHandle w)} ->
                     (familyKey : Digest) -> (eliminator : Name) -> (sourceNil : Name) ->
                     (sourceCons : ConsShape 4) -> (carrier : CarrierInfo) ->
                     (famName : Name) ->
                     (pending : PendingClosure w roots) ->
                     PendingSeqSeal w fam

public export
data SeqSealStep : (0 w : CheckedWorld) -> (0 fam : DeclHandle w) -> Type where
  SeqNotApplicable : ProofClosureLedger w -> SeqSealStep w fam
  SeqSealed        : ProofClosureLedger w -> CertifiedSequence w fam -> SeqSealStep w fam
  SeqRejected      : ProofClosureLedger w -> RepReject -> SeqSealStep w fam
  SeqNeedsCheck    : (targetFc : FC) -> (targetName : Name) -> PendingSeqSeal w fam -> SeqSealStep w fam

wrapSeqClosure : {0 w : CheckedWorld} -> {0 fam : DeclHandle w} -> {0 roots : List (DeclHandle w)} ->
                 Digest -> Name -> Name -> ConsShape 4 -> CarrierInfo -> Name ->
                 ClosureStep w roots -> SeqSealStep w fam
wrapSeqClosure fk en z shape carrier _ (ClosureTrusted ledger' _) =
  SeqSealed ledger' (MkCertifiedSequence (Realization fk en z shape carrier))
wrapSeqClosure _ _ _ _ _ f (ClosureRejected ledger' _) =
  SeqRejected ledger' (RejUntrustedFamily f)
wrapSeqClosure fk en z shape carrier f (ClosureNeedsCheck fc nm pend) =
  SeqNeedsCheck fc nm (MkPendingSeqSeal fk en z shape carrier f pend)

||| Sole issuer of `CertifiedSequence`: resolves constructors, ALL owner-module
||| eliminator candidates, `Prelude.Basics.List` carrier, and the shared
||| resumable `ProofClosureLedger` strictly from `(w, tdecl)`. Unrelated
||| ordinary families return `SeqNotApplicable` with 0 proof-closure visits.
export
startSealSequenceRep : {auto c : Ref Ctxt Defs} ->
                       (w : CheckedWorld) -> ProofClosureLedger w ->
                       (tgd : GlobalDef) -> (tdecl : Declaration w tgd) ->
                       Core (SeqSealStep w (declarationHandle tdecl))
startSealSequenceRep w ledger tgd tdecl = do
  f <- toFullNames (declarationName tdecl)
  NS ns (UN (Basic _)) <- pure f | _ => pure (SeqNotApplicable ledger)
  if isExactListName f || isJust (classifyTyConName f) then pure (SeqNotApplicable ledger) else do
    TCon 2 _ _ fl [] (Just [rawC0, rawC1]) _ <- pure tgd.definition | _ => pure (SeqNotApplicable ledger)
    if fl.external then pure (SeqNotApplicable ledger) else do
      tTy <- toFullNames (stripPiLets tgd.type)
      Bind _ _ (Pi _ _ _ domA) (Bind _ _ (Pi _ _ _ domN) ret) <- pure tTy | _ => pure (SeqNotApplicable ledger)
      True <- pure (isSeqTypeTerm domA && isSeqNatTy domN && isSeqTypeTerm ret) | False => pure (SeqNotApplicable ledger)
      c0 <- toFullNames rawC0
      c1 <- toFullNames rawC1
      Just (gd0 ** d0) <- resolveDeclaration w c0 | Nothing => pure (SeqRejected ledger (RejUntrustedFamily f))
      Just (gd1 ** d1) <- resolveDeclaration w c1 | Nothing => pure (SeqRejected ledger (RejUntrustedFamily f))
      (DCon _ ar0 _, DCon _ ar1 _) <- pure (gd0.definition, gd1.definition) | _ => pure (SeqNotApplicable ledger)
      let ((zgd ** zdecl), (sgd ** sdecl)) : ((gd : GlobalDef ** Declaration w gd), (gd : GlobalDef ** Declaration w gd)) =
            if ar0 == 1 && ar1 == 4 then ((gd0 ** d0), (gd1 ** d1))
            else if ar1 == 1 && ar0 == 4 then ((gd1 ** d1), (gd0 ** d0))
            else ((gd0 ** d0), (gd1 ** d1))
      (DCon zt 1 _, DCon st 4 _) <- pure (zgd.definition, sgd.definition) | _ => pure (SeqNotApplicable ledger)
      z <- toFullNames (declarationName zdecl)
      s <- toFullNames (declarationName sdecl)
      zTy <- toFullNames (stripPiLets zgd.type)
      sTy <- toFullNames (stripPiLets sgd.type)
      True <- pure (seqEmptyCase f zTy) | False => pure (SeqNotApplicable ledger)
      Just step <- pure (seqStepCase f s sgd.eraseArgs sTy) | Nothing => pure (SeqNotApplicable ledger)
      modDecls <- moduleDeclarations w (producerModule tdecl)
      candidates <- findMethods (producerModule tdecl) f modDecls
      case sortBy (\a, b => contentOrder (fst a) (fst b)) candidates of
        [] => pure (SeqNotApplicable ledger)
        ((n1, _) :: (n2, _) :: _) => pure (SeqRejected ledger (RejAmbiguousRealization n1 n2))
        [(en, (egd ** (edecl, eTy)))] => do
          True <- pure (producerModule edecl == producerModule tdecl) | False => pure (SeqRejected ledger (RejNotOwnerScoped en))
          True <- pure (zt == 0) | False => pure (SeqRejected ledger (RejBadCtorTag z zt 0))
          True <- pure (st == 1) | False => pure (SeqRejected ledger (RejBadCtorTag s st 1))
          Right shape <- pure step | Left err => pure (SeqRejected ledger err)
          Right sig <- pure (seqClassifyElimTelescope f z shape en eTy) | Left err => pure (SeqRejected ledger err)
          Right () <- seqVerifyElimBody z shape sig egd | Left err => pure (SeqRejected ledger err)
          Just (lgd ** ldecl) <- resolveDeclaration w seqListN | Nothing => pure (SeqRejected ledger (RejMissingCarrier f))
          True <- pure (isListDecl ldecl) | False => pure (SeqRejected ledger (RejMissingCarrier f))
          TCon 1 _ _ _ [] (Just [rawLC0, rawLC1]) _ <- pure lgd.definition | _ => pure (SeqRejected ledger (RejMissingCarrier f))
          lc0 <- toFullNames rawLC0
          lc1 <- toFullNames rawLC1
          Just (lgd0 ** ld0) <- resolveDeclaration w lc0 | Nothing => pure (SeqRejected ledger (RejMissingCarrier f))
          Just (lgd1 ** ld1) <- resolveDeclaration w lc1 | Nothing => pure (SeqRejected ledger (RejMissingCarrier f))
          let ((lnilGd ** lnilDecl), (lconsGd ** lconsDecl)) : ((gd : GlobalDef ** Declaration w gd), (gd : GlobalDef ** Declaration w gd)) =
                case (lgd0.definition, lgd1.definition) of
                  (DCon 0 1 _, DCon 1 3 _) => ((lgd0 ** ld0), (lgd1 ** ld1))
                  _ => ((lgd1 ** ld1), (lgd0 ** ld0))
          lnilN <- toFullNames (declarationName lnilDecl)
          lconsN <- toFullNames (declarationName lconsDecl)
          lnilTy <- toFullNames (stripPiLets lnilGd.type)
          lconsTy <- toFullNames (stripPiLets lconsGd.type)
          Right carrier <- pure (verifySeqListCarrier f lgd lnilGd lconsGd lc0 lc1 lnilN lconsN lnilTy lconsTy)
            | Left err => pure (SeqRejected ledger err)
          let roots = [declarationHandle tdecl, declarationHandle zdecl, declarationHandle sdecl,
                       declarationHandle ldecl, declarationHandle lnilDecl, declarationHandle lconsDecl,
                       declarationHandle edecl]
          clStep <- startProofClosure w ledger roots
          pure (wrapSeqClosure (producerKey tdecl) en z shape carrier f clStep)
  where
    findMethods : ModuleIdent -> Name -> List (gd : GlobalDef ** Declaration w gd) ->
                  Core (List (Name, (gd : GlobalDef ** (Declaration w gd, ClosedTerm))))
    findMethods _ _ [] = pure []
    findMethods ownerMod f ((gd ** edecl) :: rest) = do
      en <- toFullNames (declarationName edecl)
      tl <- findMethods ownerMod f rest
      case en of
        NS _ (UN (Basic _)) =>
          if producerModule edecl == ownerMod
            then case (gd.definition, gd.belongsTo) of
              (PMDef {}, OwnDefinition) => do
                eTy <- toFullNames (stripPiLets gd.type)
                pure (if seqClaims f 0 [] eTy then (en, (gd ** (edecl, eTy))) :: tl else tl)
              _ => pure tl
            else pure tl
        _ => pure tl

||| Resume a suspended sequence seal after settling the requested `Unchecked` node.
export
resumeSealSequenceRep : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) ->
                        {0 fam : DeclHandle w} ->
                        PendingSeqSeal w fam -> Core (SeqSealStep w fam)
resumeSealSequenceRep w (MkPendingSeqSeal fk en z shape carrier f pend) = do
  clStep <- resumeProofClosure w pend
  pure (wrapSeqClosure fk en z shape carrier f clStep)

||| Resolve a closed term's `TyCon` head directly to its checked `Declaration w gd`.
export
resolveTyConHead : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> (tm : ClosedTerm) ->
                   Core (Maybe (gd : GlobalDef ** decl : Declaration w gd ** args : List ClosedTerm ** HeadDecl w tm args decl))
resolveTyConHead w tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, args) => do
    full <- toFullNames tn
    Just (gd ** decl) <- resolveDeclaration w full | Nothing => pure Nothing
    pure (Just (gd ** decl ** args ** MkHeadDecl))
  _ => pure Nothing

-- Every actual computation over indices uses this policy.
export
indexOpts : Evaluation
indexOpts = MkEvaluation TotalDefinitions RunsAllPrimitives RemovesAs

-- A declaration may describe a nonpositive carrier without calling it.
-- Such an equation supplies a layout only when its sole leaf is a type
-- constructor spine. No function (including the alias itself) can occur.
export
layoutEquation : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) ->
                 Declaration w gd -> Core (Maybe (ps : Scope ** Body ps))
layoutEquation w decl = do
  let def = declarationDef decl
  PMDef _ ps body <- pure def.definition | _ => pure Nothing
  False <- pure (unfolds !(get Ctxt) indexOpts def) | True => pure (Just (ps ** body))
  MkTotality (NotTerminating (BadCall (n :: ns))) IsCovering <- pure def.totality
    | _ => pure Nothing
  False <- pure (def.isEscapeHatch || isForbiddenHatchName (declarationName decl) ||
                 any (usesAssertion . snd) (refersTo def)) | True => pure Nothing
  True <- pure (typeAt ps def.type) | False => pure Nothing
  True <- allM nominal (n :: ns) | False => pure Nothing
  inert <- walkTree body (\leaf, tree => case tree of
    STerm _ rhs => shape True <$> leafTerm leaf rhs
    _ => pure False)
  pure (toMaybe inert (ps ** body))
  where
    typeAt : Scope -> Term vs -> Bool
    typeAt [] (TType {}) = True
    typeAt (_ :: ps) (Bind _ _ (Pi {}) sc) = typeAt ps sc
    typeAt _ _ = False

    nominal : Name -> Core Bool
    nominal n = do
      Just (d ** _) <- resolveDeclaration w !(toFullNames n) | Nothing => pure False
      pure (case d.definition of TCon {} => not d.isEscapeHatch; _ => False)

    shape : Bool -> Term vs -> Bool
    shape _ (Ref _ (TyCon _) _) = True
    shape _ (App _ f a) = shape True f && shape False a
    shape False (Local {}) = True
    shape False (PrimVal {}) = True
    shape _ _ = False

||| Sealed single-step reduction witness for an applied type alias in `CheckedWorld w`.
||| Only the reducers and argument congruence issue these witnesses.
export
data AliasStep : (0 w : CheckedWorld) -> (0 fDom : ClosedTerm) -> (0 reduced : ClosedTerm) -> Type where
  MkBetaStep     : {0 x : Name} -> {0 sc : Term [x]} -> {0 arg : ClosedTerm} -> {0 args : List ClosedTerm} ->
                   (0 spine : unwindApp (stripWrap fDom) = (Bind fc x (Lam loc rig info dom) sc, arg :: args)) ->
                   AliasStep w fDom (apply EmptyFC (subst arg sc) args)
  MkEtaStep      : {0 x : Name} -> {0 sc : Term [x]} ->
                   (0 head : stripWrap fDom = Bind fc x (Lam loc rig info dom) sc) ->
                   (0 exact : etaDrop sc = Just reduced) -> AliasStep w fDom reduced
  MkAliasStep    : {0 fgd : GlobalDef} -> (0 fdecl : Declaration w fgd) ->
                   (0 args : List ClosedTerm) -> (0 hd : HeadDecl w fDom args fdecl) ->
                   AliasStep w fDom reduced
  MkAliasArgStep : {0 fgd : GlobalDef} -> (0 fdecl : Declaration w fgd) ->
                   (0 args : List ClosedTerm) -> (0 hd : HeadDecl w fDom args fdecl) ->
                   (0 idx : Nat) -> {0 arg, arg' : ClosedTerm} ->
                   (0 atIdx : getAt idx args = Just arg) ->
                   (0 inner : AliasStep w arg arg') ->
                   AliasStep w fDom reduced

-- Replay the key's forwarding-lambda contraction only at the matching
-- nominal argument. Neither a stuck alias nor a different head suffices.
export
stepNominalEta : {0 w : CheckedWorld} -> (raw, target : ClosedTerm) ->
                 Maybe (next : ClosedTerm ** AliasStep w raw next)
stepNominalEta raw target with (stripWrap raw) proof atHead
  _ | Bind _ _ (Lam {}) sc with (etaDrop sc) proof exact
    _ | Just next = if termKey next == termKey target then Just (next ** MkEtaStep atHead exact) else Nothing
    _ | Nothing = Nothing
  _ | _ = Nothing

||| Sealed multi-branch alias expansion witness for an applied type alias in `CheckedWorld w`.
||| Constructor is private: issued solely by `stepAppliedAlias`.
export
data AliasUnion : (0 w : CheckedWorld) -> (0 fDom : ClosedTerm) -> (0 leaves : List ClosedTerm) -> Type where
  MkAliasUnion : {0 fgd : GlobalDef} -> (0 fdecl : Declaration w fgd) ->
                 (0 args : List ClosedTerm) -> (0 hd : HeadDecl w fDom args fdecl) ->
                 AliasUnion w fDom leaves

public export
data AliasStepResult : (0 w : CheckedWorld) -> (0 fDom : ClosedTerm) -> Type where
  AliasNotFunc : AliasStepResult w fDom
  AliasInvalid : String -> AliasStepResult w fDom
  AliasReduced : (h : Either (List KeyNode) (DeclHandle w)) -> (args : List ClosedTerm) ->
                 (reduced : ClosedTerm) -> (step : AliasStep w fDom reduced) ->
                 AliasStepResult w fDom
  AliasBranch  : (h : DeclHandle w) -> (args : List ClosedTerm) ->
                 (leaves : List ClosedTerm) -> (uStep : AliasUnion w fDom leaves) ->
                 AliasStepResult w fDom
  AliasNeedArg : {0 fgd : GlobalDef} -> (fdecl : Declaration w fgd) ->
                 (args : List ClosedTerm) -> (hd : HeadDecl w fDom args fdecl) ->
                 (idx : Nat) -> (arg : ClosedTerm) -> (0 atIdx : getAt idx args = Just arg) ->
                 AliasStepResult w fDom

replaceAtList : Nat -> a -> List a -> List a
replaceAtList _ _ [] = []
replaceAtList Z x (_ :: xs) = x :: xs
replaceAtList (S k) x (y :: xs) = y :: replaceAtList k x xs

||| Lift a single-step reduction of one argument at index `idx` into a reduction
||| of the enclosing applied type alias without losing its checked head or spine.
export
stepAliasArg : {0 w : CheckedWorld} -> (fDom : ClosedTerm) -> {0 fgd : GlobalDef} ->
               (fdecl : Declaration w fgd) -> (args : List ClosedTerm) ->
               (hd : HeadDecl w fDom args fdecl) ->
               (idx : Nat) -> {0 arg : ClosedTerm} -> (arg' : ClosedTerm) ->
               (0 atIdx : getAt idx args = Just arg) ->
               AliasStep w arg arg' ->
               (reduced : ClosedTerm ** AliasStep w fDom reduced)
stepAliasArg fDom fdecl args hd idx arg' atIdx inner =
  let fc = case stripWrap fDom of
             App f _ _ => f
             _ => EmptyFC
      args' = replaceAtList idx arg' args
      reduced = case unwindApp (stripWrap fDom) of
                  (h, _) => apply fc h args'
  in (reduced ** MkAliasArgStep fdecl args hd idx atIdx inner)

toAliasLocalVals : List ClosedTerm -> List LocalVal
toAliasLocalVals [] = []
toAliasLocalVals (Erased _ _ :: rest) = VErased :: toAliasLocalVals rest
toAliasLocalVals (a :: rest) = VStatic a :: toAliasLocalVals rest

data AliasWalkOut = AWLeaves (List ClosedTerm) | AWNeedIdx Nat | AWInvalid String

data AliasScrutMode
  = ASAll
  | ASCon Name Int Nat (List ClosedTerm)
  | ASNamed Name (List LocalVal)
  | ASConst Constant
  | ASDelay ClosedTerm
  | ASDefault String

classifyAliasScrut : {auto c : Ref Ctxt Defs} -> {0 vars : Scope} ->
                     (idx : Nat) -> LocalEnv vars -> (0 p : IsVar nm idx vars) ->
                     Core (Either AliasWalkOut AliasScrutMode)
classifyAliasScrut idx env p = case lookupLocal idx env p of
  VErased => pure (Right ASAll)
  VStatic scrut => do
    scrutF <- toFullNames (stripWrap scrut)
    let (hd, hArgs) = unwindApp scrutF
    case hd of
      Ref _ Func _ => pure (Left (AWNeedIdx idx))
      Bind _ _ (Lam {}) _ => case hArgs of
        [] => pure (Right (ASDefault "unapplied lambda in alias"))
        _ => pure (Left (AWNeedIdx idx))
      Ref _ (DataCon dtag dar) dname => do
        fullD <- toFullNames dname
        pure (Right (ASCon fullD dtag dar hArgs))
      Ref _ (TyCon _) tname => do
        fullT <- toFullNames tname
        pure (Right (ASNamed fullT (toAliasLocalVals hArgs)))
      PrimVal _ cv => pure (Right (ASConst cv))
      TType _ _ => pure (Right (ASNamed (knownUN KType) []))
      TDelayed _ _ inner => pure (Right (ASDelay inner))
      Bind _ _ (Pi _ r info dom) cod =>
        if plainArrow r info
          then pure (Right (ASNamed (knownUN KArrow) [VStatic dom, VStatic (subst (Erased EmptyFC Placeholder) cod)]))
          else pure (Right (ASDefault "non-plain Pi cannot match arrow in alias"))
      _ => pure (Right (ASDefault "stuck alias scrutinee"))
  _ => pure (Left (AWInvalid "non-static alias scrutinee"))

mutual
  walkAliasAlts : {auto c : Ref Ctxt Defs} -> {0 t : Scoped} -> {0 vars : Scope} ->
                  Leaves t -> LocalEnv vars -> List ClosedTerm -> AliasScrutMode -> List (CaseAlt' t vars) ->
                  Core AliasWalkOut
  walkAliasAlts _ _ _ ASAll [] = pure (AWLeaves [])
  walkAliasAlts _ _ _ (ASCon fullD _ _ _) [] = pure (AWInvalid ("no matching constructor arm for " ++ show fullD))
  walkAliasAlts _ _ _ (ASNamed target _) [] = pure (AWInvalid ("no matching arm for " ++ show target))
  walkAliasAlts _ _ _ (ASConst _) [] = pure (AWInvalid "no matching constant arm in alias")
  walkAliasAlts _ _ _ (ASDelay _) [] = pure (AWInvalid "no matching Delay arm in alias")
  walkAliasAlts _ _ _ (ASDefault msg) [] = pure (AWInvalid msg)
  walkAliasAlts leaf env extra ASAll (ConCase _ _ cargs sc :: rest) = do
    hd <- walkAliasTree leaf (prependErased cargs env) extra sc
    case hd of
      AWLeaves ls => do
        tl <- walkAliasAlts leaf env extra ASAll rest
        case tl of
          AWLeaves rs => pure (AWLeaves (ls ++ rs))
          other => pure other
      other => pure other
  walkAliasAlts leaf env extra ASAll (DelayCase _ _ sc :: rest) = do
    hd <- walkAliasTree leaf (LCons VErased (LCons VErased env)) extra sc
    case hd of
      AWLeaves ls => do
        tl <- walkAliasAlts leaf env extra ASAll rest
        case tl of
          AWLeaves rs => pure (AWLeaves (ls ++ rs))
          other => pure other
      other => pure other
  walkAliasAlts leaf env extra ASAll (ConstCase _ sc :: rest) = do
    hd <- walkAliasTree leaf env extra sc
    case hd of
      AWLeaves ls => do
        tl <- walkAliasAlts leaf env extra ASAll rest
        case tl of
          AWLeaves rs => pure (AWLeaves (ls ++ rs))
          other => pure other
      other => pure other
  walkAliasAlts leaf env extra ASAll (DefaultCase sc :: rest) = do
    hd <- walkAliasTree leaf env extra sc
    case hd of
      AWLeaves ls => do
        tl <- walkAliasAlts leaf env extra ASAll rest
        case tl of
          AWLeaves rs => pure (AWLeaves (ls ++ rs))
          other => pure other
      other => pure other
  walkAliasAlts leaf env extra (ASCon fullD dtag dar hArgs) (ConCase cn ctag cargs sc :: rest) = do
    fullC <- toFullNames cn
    if exactNameEq fullD fullC && ctag == dtag && length cargs == dar
      then let vals : List LocalVal = if isNil cargs then [] else toAliasLocalVals hArgs
           in case prependLocalsExact cargs vals env of
                Just env' => walkAliasTree leaf env' extra sc
                Nothing   => pure (AWInvalid ("constructor arity mismatch for " ++ show fullD))
      else walkAliasAlts leaf env extra (ASCon fullD dtag dar hArgs) rest
  walkAliasAlts leaf env extra (ASNamed target vals) (ConCase cn _ cargs sc :: rest) = do
    fullC <- toFullNames cn
    if exactNameEq target fullC
      then let vs : List LocalVal = if isNil cargs then [] else vals
           in case prependLocalsExact cargs vs env of
                Just env' => walkAliasTree leaf env' extra sc
                Nothing   => pure (AWInvalid ("arity mismatch for " ++ show target))
      else walkAliasAlts leaf env extra (ASNamed target vals) rest
  walkAliasAlts leaf env extra (ASConst cv) (ConstCase c' sc :: rest) =
    if cv == c' then walkAliasTree leaf env extra sc else walkAliasAlts leaf env extra (ASConst cv) rest
  walkAliasAlts leaf env extra (ASDelay inner) (DelayCase ty arg sc :: _) =
    walkAliasTree leaf (LCons {x = ty} VErased (LCons {x = arg} (VStatic inner) env)) extra sc
  walkAliasAlts leaf env extra _ (DefaultCase sc :: _) =
    walkAliasTree leaf env extra sc
  walkAliasAlts leaf env extra mode (_ :: rest) =
    walkAliasAlts leaf env extra mode rest

  walkAliasTree : {auto c : Ref Ctxt Defs} -> {0 t : Scoped} -> {0 vars : Scope} ->
                  Leaves t -> LocalEnv vars -> List ClosedTerm -> CaseTree' t vars ->
                  Core AliasWalkOut
  walkAliasTree leaf env extra (STerm _ rhs) = do
    rawRhs <- leafTerm leaf rhs
    rhsTm <- toFullNames (replace {p = Term} (appendNilRightNeutral vars) rawRhs)
    let inst = closeUnderEnv (\_, v => staticValTerm v) env rhsTm
        out = apply EmptyFC inst extra
    pure (AWLeaves [out])
  walkAliasTree _ _ _ Unmatched = pure (AWInvalid "unmatched alias branch")
  walkAliasTree _ _ _ Impossible = pure (AWLeaves [])
  walkAliasTree leaf env extra (Case idx p _ alts) = do
    mMode <- classifyAliasScrut idx env p
    case mMode of
      Left out => pure out
      Right mode => walkAliasAlts leaf env extra mode alts

checkGetAt : (idx : Nat) -> (xs : List a) -> Maybe (Subset a (\v => getAt idx xs = Just v))
checkGetAt idx xs = go (getAt idx xs) Refl
  where
    go : (r : Maybe a) -> (0 eq : getAt idx xs = r) -> Maybe (Subset a (\v => getAt idx xs = Just v))
    go (Just v) eq = Just (Element v eq)
    go Nothing  _  = Nothing

||| Total single-step evaluator for an applied type alias strictly in `CheckedWorld w`.
||| Preserves the full application spine, enforces structural progress, and returns
||| sealed `AliasStep` / `AliasUnion` witnesses (never mints `FieldEvidence` freely).
export
stepAppliedAlias : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> (tm : ClosedTerm) ->
                   Core (AliasStepResult w tm)
stepAppliedAlias w tm with (unwindApp (stripWrap tm)) proof spine
  -- Substituting a dependent field family can expose a lambda rather than
  -- a declaration. Retain its exact binder, argument and residual spine.
  _ | (hd@(Bind _ _ (Lam {}) sc), arg :: args) =
    pure (AliasReduced (Left (termKey hd)) (arg :: args) (apply EmptyFC (subst arg sc) args) (MkBetaStep spine))
  _ | (Ref _ Func fn, args) = do
    full <- toFullNames fn
    Just (gd ** decl) <- resolveDeclaration w full | Nothing => pure (AliasInvalid ("unknown function alias " ++ show full))
    case !(layoutEquation w decl) of
      Just (ps ** body) =>
        if length args < length ps
          then pure (AliasInvalid ("under-applied type alias " ++ show full))
          else
            let (pArgs, extra) = splitAt (length ps) args
            in case prependLocalsExact ps (toAliasLocalVals pArgs) LNil of
                 Nothing => pure (AliasInvalid ("parameter arity mismatch in type alias " ++ show full))
                 Just rawEnv => do
                   let initEnv : LocalEnv ps = replace {p = LocalEnv} (appendNilRightNeutral ps) rawEnv
                   -- The checker reads a counted natural back as its maker
                   -- applied to a literal. Expose only the demanded successor.
                   let literal = case args of
                         [PrimVal _ (BI i)] => if i >= 1 then literalMaker fn (naturalOf gd.flags) else Nothing
                         _ => Nothing
                   out <- case literal of
                     Just m => pure (AWLeaves [presentNatural [m] (stripWrap tm)])
                     Nothing => walkTree body (\leaf, tree => walkAliasTree leaf initEnv extra tree)
                   case out of
                     AWInvalid why => pure (AliasInvalid why)
                     AWNeedIdx idx => case checkGetAt idx args of
                       Just (Element arg atIdx) => pure (AliasNeedArg decl args MkHeadDecl idx arg atIdx)
                       Nothing => pure (AliasInvalid "stuck on non-argument alias scrutinee")
                     AWLeaves [reduced] =>
                       if termKey reduced == termKey tm
                         then pure (AliasInvalid ("non-progressing type alias " ++ show full))
                         else pure (AliasReduced (Right (declarationHandle decl)) args reduced (MkAliasStep decl args MkHeadDecl))
                     AWLeaves leaves =>
                       pure (AliasBranch (declarationHandle decl) args leaves (MkAliasUnion decl args MkHeadDecl))
      Nothing => pure (AliasInvalid ("no checked layout equation for " ++ show full))
  _ | _ = pure AliasNotFunc

||| Resolve a `Name` directly to its checked `Declaration w gd`.
export
resolveNamedDecl : {auto c : Ref Ctxt Defs} -> (w : CheckedWorld) -> (nm : Name) ->
                   Core (Maybe (gd : GlobalDef ** decl : Declaration w gd ** NamedDecl w nm decl))
resolveNamedDecl w nm = do
  full <- toFullNames nm
  Just (gd ** decl) <- resolveDeclaration w full | Nothing => pure Nothing
  pure (Just (gd ** decl ** MkNamedDecl))

export
checkCrossing : {auto c : Ref Ctxt Defs} -> {0 w : CheckedWorld} -> {0 fam : DeclHandle w} ->
                (gd : GlobalDef) -> Declaration w gd ->
                (actuals : List (Term vs)) -> (family : Name) ->
                CertifiedSequence w fam -> BoundaryDirection ->
                Core (Maybe (Crossing w gd actuals))
checkCrossing gd decl actuals family cert dir = do
  let spec = certifiedLayout cert
  PMDef _ xs body <- pure gd.definition | _ => pure Nothing
  let ar = length xs
  True <- pure (ar == S (operandIndex dir) && length actuals == ar) | False => pure Nothing
  fnTy <- toFullNames gd.type
  Just (famFromTy, dirFromTy, aPos) <- pure (carrierShapeOf ar fnTy) | Nothing => pure Nothing
  True <- pure (exactNameEq famFromTy family && dirFromTy == dir) | False => pure Nothing
  fn <- toFullNames (declarationName decl)
  let nonScrutOk : {0 ws : Scope} -> Nat -> (Nat, Term ws) -> Bool
      nonScrutOk nCargs (k, r) =
        if k == operandIndex dir then False
        else NatSet.elem k gd.eraseArgs || isSeqLocalPos (nCargs + ar) k r
      run : {0 src,dst : Nat} -> Name -> ConsShape src -> Name -> ConsShape dst -> Core (Either () ())
      run srcNil srcCons dstNil dstCons = matchTwoCtorCase body (operandIndex dir) srcNil srcCons ()
        (\nCargs, rhs => case unwindApp (stripWrap rhs) of
          (Ref _ (DataCon 0 1) cn, [argA]) =>
            if exactNameEq cn dstNil && (isLocalIdx 0 argA || isSeqLocalPos (nCargs + ar) aPos argA)
              then Right () else Left ()
          _ => Left ())
        (\nCargs, h, t, rhs => do
          (Ref _ (DataCon 1 size) cn, args) <- pure (unwindApp (stripWrap rhs)) | _ => Left ()
          Just (x,rest) <- pure (fields dstCons.order args) | Nothing => Left ()
          (Ref _ Func callee, rec) <- pure (unwindApp (stripWrap rest)) | _ => Left ()
          let recOk = all (\(k, r) => if k == operandIndex dir then isLocalIdx t r
                                      else nonScrutOk nCargs (k, r))
                          (zip [0 .. length rec] rec)
          if exactNameEq cn dstCons.ctorName && size == length args && isLocalIdx h x
             && exactNameEq callee fn && length rec == ar && recOk
            then Right () else Left ())
  Right () <- (case dir of
    ToCarrier => run spec.sourceNil spec.sourceCons spec.carrier.carrierNil spec.carrier.carrierCons
    FromCarrier => run spec.carrier.carrierNil spec.carrier.carrierCons spec.sourceNil spec.sourceCons)
    | Left () => pure Nothing
  select spec fn
  where
    select : SequenceLayout -> Name -> Core (Maybe (Crossing w gd actuals))
    select spec n with (getAt (operandIndex dir) actuals) proof chosen
      _ | Just x = pure (Just (Structural decl n family spec dir x chosen))
      _ | Nothing = pure Nothing

-- Use the checker’s own binder, locale and full-name tables. One arena
-- shares the actuals (including erased ones), refinements and captures.
valueWriter : {auto b : BinCursor} -> {auto sp : Spelling} -> LocalVal -> Freeze (Core ())
valueWriter VErased = pure (tag 4)
valueWriter (VRuntime u ty) = pure (tag 5 >> putNatural u.ordinal >> toBuf (encodeTy ty))
valueWriter (VStatic t) = (\i => tag 6 >> writePos i) <$> freeze t
valueWriter (VRefined u ty t) = (\i => tag 7 >> putNatural u.ordinal >> toBuf (encodeTy ty) >> writePos i) <$> freeze t
valueWriter (VStaticCap t caps) = (\i => tag 8 >> writePos i >> toBuf (encodeList (encodePair encodeId encodeTy) caps)) <$> freeze t

scopeWriter : {auto b : BinCursor} -> {auto sp : Spelling} -> LocalEnv vs -> Freeze (Core ())
scopeWriter LNil = pure (tag 0)
scopeWriter (LIndex x xs) = (\next => do tag 1; putNatural x.varIdx; next) <$> scopeWriter xs
scopeWriter (LWitness pairs xs) = do
  ps <- traverse (\(l,r) => [| MkPair (freeze l) (freeze r) |]) pairs
  next <- scopeWriter xs
  pure $ do tag 2; putNatural (length ps); for_ ps (\(l,r) => writePos l >> writePos r); next
scopeWriter (LTerm t v xs) = [| (\i, here, next => tag 3 >> writePos i >> here >> next) (freeze t) (valueWriter v) (scopeWriter xs) |]
scopeWriter (LCons v xs) = [| (\here, next => here >> next) (valueWriter v) (scopeWriter xs) |]

-- The digest only binds replay to this independently checked application.
-- It can never issue a conversion or select its operand.
application : {auto c : Ref Ctxt Defs} -> Maybe Name -> FC -> List Name ->
              LocalEnv vs -> List (Term vs) -> Core Digest
application owner fc names env args = do
  buf <- initBinaryS 256
  sp <- initSpelling
  toBuf !(traverseOpt toFullNames owner)
  toBuf fc
  toBuf !(traverse toFullNames names)
  let (arena,(roots,writeScope)) = frozenArena [| MkPair (traverse freeze args) (scopeWriter env) |]
  writeArena (!(get Ctxt)).gamma arena
  putNatural (length roots)
  traverse_ writePos roots
  writeScope
  putTables sp
  putSpellings sp
  image <- freezeBinary buf
  Just bytes <- coreLift (slice image.buf 0 image.used) | Nothing => throw (InternalError "invalid application extent")
  coreLift (hashRawSlices [bytes])

||| Distinguishes formal inputs (`Input` in `rgn.args`, not in `fg.nodes`),
||| produced instructions (`nd` in `fg.nodes`), and tail-position exits (`rgn.term`).
public export
data OccurrenceKind
  = OccFormal RegionId UOpId
  | OccNode RegionId UOpId
  | OccTailExit RegionId UOpId

public export
Eq OccurrenceKind where
  OccFormal r1 u1 == OccFormal r2 u2 = r1 == r2 && u1 == u2
  OccNode r1 u1 == OccNode r2 u2 = r1 == r2 && u1 == u2
  OccTailExit r1 u1 == OccTailExit r2 u2 = r1 == r2 && u1 == u2
  _ == _ = False

public export
validOccurrence : FnGraph -> OccurrenceKind -> Bool
validOccurrence fg (OccFormal r u) =
  any (\rgn => rgn.rgnId == r && any (\a => a.argId == u) rgn.args) fg.regions
validOccurrence fg (OccNode r u) =
  any (\nd => nd.nodeId == u && nd.home == r) fg.nodes
validOccurrence fg (OccTailExit r u) =
  any (\rgn => rgn.rgnId == r && rgn.term == u) fg.regions && any (\nd => nd.nodeId == u) fg.nodes

data CarrierUse : Type where
  Elided : RegionId -> (depth : Nat) -> Loc -> (producer,family,substitution : Digest) ->
           ConsOrder 4 -> BoundaryDirection -> Ty -> CallDest -> OccurrenceKind -> {0 actuals : List (Term vs)} ->
           {0 bindings : LocalEnv vs} -> (0 license : Crossing w gd actuals) -> CarrierUse

-- The prefix ends at the reserved ordinal. Its operand starts immediately
-- after it, even when both select the same value or tail terminator.
data UseSpan : (0 lo, hi : Nat) -> Type where
  NoUses : UseSpan i i
  NestedUse : (i : Nat) -> UseSpan lo i -> CarrierUse -> UseSpan start hi ->
              (0 adjacent : start = S i) -> UseSpan lo hi

data Reservations : Type where
  Span : (lo, hi : Nat) -> UseSpan lo hi -> Reservations

export
data CarrierOutcome = Kept FnId Nat CarrierUse

orderedUses : FnId -> UseSpan lo hi -> List CarrierOutcome -> List CarrierOutcome
orderedUses _ NoUses rest = rest
orderedUses f (NestedUse i prior use nested _) rest =
  orderedUses f prior (Kept f i use :: orderedUses f nested rest)

export
carrierKind : CarrierOutcome -> OccurrenceKind
carrierKind (Kept _ _ (Elided _ _ _ _ _ _ _ _ _ _ occ _)) = occ

export
carrierSite : CarrierOutcome -> (FnId, RegionId, Nat, UOpId)
carrierSite (Kept f i (Elided r _ _ _ _ _ _ _ _ _ occ _)) =
  let u = case occ of OccFormal _ x => x; OccNode _ x => x; OccTailExit _ x => x
  in (f,r,i,u)

export
relocateCarrier : FnId -> CarrierOutcome -> CarrierOutcome
relocateCarrier f (Kept _ i u) = Kept f i u

export
carrierBytes : CarrierOutcome -> List Bits8
carrierBytes (Kept f i (Elided r depth loc key family substitution slots dir ty dest occ _)) =
  encodeId f ++ encodeId r ++ encodeNat i ++ encodeNat depth ++ encodeLoc loc ++
  digest key ++ digest family ++ digest substitution ++
  [order slots, cast (operandIndex dir), case dest of DestExpr => 0; DestTail => 1] ++
  encodeTy ty ++ encOcc occ
  where
    encOcc : OccurrenceKind -> List Bits8
    encOcc (OccFormal dr u) = 0 :: encodeId dr ++ encodeId u
    encOcc (OccNode dr u) = 1 :: encodeId dr ++ encodeId u
    encOcc (OccTailExit dr u) = 2 :: encodeId dr ++ encodeId u
    order : ConsOrder 4 -> Bits8
    order BeforeType = 0
    order BeforeHead = 1
    order BeforeTail = 2
    digest : Digest -> List Bits8
    digest d = let (a,b,c,e) = toWordsLE d in concatMap encodeBits64LE [a,b,c,e]

export
carrierBytesAt : FnId -> CarrierOutcome -> List Bits8
carrierBytesAt f = carrierBytes . relocateCarrier f

-- Shared pure `Constant` -> `ConstVal` conversion (reused by `Hooks.Util` and
-- `Lowered.EmitLit`). Only `Db` requires buffer bit conversion.
public export
constToUOp : Constant -> Maybe ConstVal
constToUOp (I n)   = Just (CBits W64 Signed (cast n))
constToUOp (I8 n)  = Just (CBits W8 Signed (cast n))
constToUOp (I16 n) = Just (CBits W16 Signed (cast n))
constToUOp (I32 n) = Just (CBits W32 Signed (cast n))
constToUOp (I64 n) = Just (CBits W64 Signed (cast n))
constToUOp (B8 n)  = Just (CBits W8 Unsigned (cast n))
constToUOp (B16 n) = Just (CBits W16 Unsigned (cast n))
constToUOp (B32 n) = Just (CBits W32 Unsigned (cast n))
constToUOp (B64 n) = Just (CBits W64 Unsigned (cast n))
constToUOp (BI n)  = Just (CBig n)
constToUOp (Ch ch) = Just (CChar ch)
constToUOp (Str s) = Just (CStr s)
constToUOp _       = Nothing

mutual
  public export
  smallerTree : Thin xs ys -> CaseTree ys -> Maybe (CaseTree xs)
  smallerTree th (Case {name} _ p ty alts) = do
    MkNVar slot <- shrinkVar th p
    pure (Case {name} _ slot !(shrink ty th) !(smallerAlts th alts))
  smallerTree th (STerm i t) = STerm i <$> shrink t th
  smallerTree _ Impossible = Just Impossible
  smallerTree _ Unmatched = Just Unmatched

  smallerAlts : Thin xs ys -> List (CaseAlt ys) -> Maybe (List (CaseAlt xs))
  smallerAlts _ [] = Just []
  smallerAlts th (a :: rest) = [| smallerAlt th a :: smallerAlts th rest |]

  smallerAlt : Thin xs ys -> CaseAlt ys -> Maybe (CaseAlt xs)
  smallerAlt th (ConCase n k args sc) = ConCase n k args <$> smallerTree (keeps args th) sc
  smallerAlt th (ConstCase c sc) = ConstCase c <$> smallerTree th sc
  smallerAlt th (DelayCase t a sc) = DelayCase t a <$> smallerTree (Keep (Keep th)) sc
  smallerAlt th (DefaultCase sc) = DefaultCase <$> smallerTree th sc

public export
data ProjectedTree : Thin ys xs -> CaseTree xs -> CaseTree ys -> Type where
  KeepTree    : ProjectedTree Refl tree tree
  ThinnedTree : (0 thinned : smallerTree th raw = Just proj) -> ProjectedTree th raw proj

data RegionBody = Arm | LambdaBody ClosHandle (List UOpId) | MemoBody Ty (List UOpId) | ArrayBody UOpId

bodyKind : RegionBody -> RegionKind
bodyKind Arm = RgnSwitchArm
bodyKind (LambdaBody _ _) = RgnLambda
bodyKind (MemoBody _ _) = RgnMemo
bodyKind (ArrayBody _) = RgnArrayBody

data Parents = AtRoot | InSub RegionBody OpenRegion Parents

export
record FnBuilder where
  constructor MkFnBuilder
  self            : FnInfo
  nextNode        : Bound Definitions
  nextRgn         : Bound Regions
  nodesRev        : List UOpNode
  finishedRgnsRev : List RegionNode
  current         : OpenRegion
  parents         : Parents
  origins         : List (UOpId, Origin)
  uses            : Reservations

-- What the next node to be emitted will be called.
nextId : FnBuilder -> UOpId
nextId b = fst (allot b.nextNode)

export
remember : Origin -> UOpId -> FnBuilder -> FnBuilder
remember site uid = { origins $= ((uid, site) ::) }

export
rememberResult : Origin -> FnBuilder -> FnBuilder
rememberResult site b = remember site (nextId b) b

-- Arguments occupy SSA IDs, never scheduled instructions. Only the current
-- region can gain bindings. Closing it restores the exact parent snapshot.
openRegion : RegionId -> Ty -> List (Ty, OwnershipMode) -> Bound Definitions ->
             SortedMap UOpId LocalDef -> SortedMap PureKey UOpId -> (OpenRegion, Bound Definitions)
openRegion rid result params start outer recipes =
  let (args, next, env) = bindArgs params start outer
  in (MkOpenRegion rid result args [] 0 env recipes, next)
  where
    bindArgs : List (Ty, OwnershipMode) -> Bound Definitions -> SortedMap UOpId LocalDef ->
               (List BlockArg, Bound Definitions, SortedMap UOpId LocalDef)
    bindArgs [] end env = ([], end, env)
    bindArgs ((ty, mode) :: rest) end env =
      let (uid, end') = allot end
          arg = MkBlockArg uid ty mode
          (args, next, env') = bindArgs rest end' (SortedMap.insert uid (Input rid arg) env)
      in (arg :: args, next, env')

export
initFnBuilder : FnInfo -> (List UOpId, FnBuilder)
initFnBuilder info =
  let (rid, rgns) = allot emptyBound
      (root, next) = openRegion rid info.retTy info.paramTys emptyBound SortedMap.empty SortedMap.empty
  in (map argId root.args, MkFnBuilder info next rgns [] [] root AtRoot [] (Span 0 0 NoUses))

binding : FnBuilder -> UOpId -> Maybe LocalDef
binding b uid = SortedMap.lookup uid b.current.bindings

export
tyOfNode : FnBuilder -> UOpId -> Maybe Ty
tyOfNode b uid = bindingTy <$> binding b uid

export
builderFn : FnBuilder -> FnId
builderFn b = b.self.fnId

-- For the text of a fault; `builderFn` says which function it is.
export
builderFnName : FnBuilder -> String
builderFnName b = b.self.mangledName

export
builderRegionId : FnBuilder -> RegionId
builderRegionId b = b.current.rgnId

export
builderFrontier : FnBuilder -> ScopeFrontier
builderFrontier b =
  MkScopeFrontier b.self.mangledName b.current.rgnId b.current.stepCount (head' b.current.stepsRev)

export
builderPrevFrontier : FnBuilder -> Maybe ScopeFrontier
builderPrevFrontier b = case b.current.stepsRev of
  [] => Nothing
  [_] => Just (MkScopeFrontier b.self.mangledName b.current.rgnId 0 Nothing)
  (_ :: prev :: _) => Just (MkScopeFrontier b.self.mangledName b.current.rgnId (pred b.current.stepCount) (Just prev))

export
builderStepsRev : FnBuilder -> List UOpId
builderStepsRev b = b.current.stepsRev

-- A call between a witness and this import could split them into separate
-- continuations. Reuse only an adjacent extent or extent-and-guard pair.
export
establishedPrefix : FnBuilder -> UOpId -> UOpId -> Bool
establishedPrefix b buf n = case b.current.stepsRev of
  [] => False
  last :: older => last == n && bufferPrefix (recent (head' older)) buf n
  where
    recent : Maybe UOpId -> UOpId -> Maybe UOpNode
    recent prior u = do
      guard (n == u || prior == Just u)
      Defined nd <- binding b u | _ => Nothing
      Just nd

operandTypes : FnBuilder -> List UOpId -> Either RegionError (List Ty)
operandTypes b = traverse (\u => maybe (Left (ErrMissingValue u)) Right (tyOfNode b u))

checkOperands : FnBuilder -> List UOpId -> List Ty -> Lazy String -> Either RegionError ()
checkOperands b ids expected label = do
  actual <- operandTypes b ids
  unless (actual == expected) $ Left (ErrSignature label expected actual)

badOperand : Loc -> String -> FrontErr
badOperand loc msg = refuseAt RefType loc msg "check the primitive's operands and their types"

atSite : Loc -> Either RegionError a -> Either FrontErr a
atSite loc = either (Left . badOperand loc . show) Right

enter : RegionBody -> Ty -> List (Ty, OwnershipMode) -> FnBuilder -> (List UOpId, FnBuilder)
enter body ret params b =
  let (env, recipes) = if not (isIsolatedKind (bodyKind body)) then (b.current.bindings, b.current.recipes)
                         else (SortedMap.empty, SortedMap.empty)
      (rid, rgns) = allot b.nextRgn
      (sub, next) = openRegion rid ret params b.nextNode env recipes
  in (map argId sub.args, { nextRgn := rgns, nextNode := next, current := sub
                          , parents := InSub body b.current b.parents } b)

export
enterArm : FnBuilder -> FnBuilder
enterArm b = snd (enter Arm b.current.result [] b)

-- Resolve the environment before entering isolation. The same captures
-- that determine the parameter types will be stored when the body closes.
enterCaptured : Loc -> (List UOpId -> RegionBody) -> Ty -> List (Ty, OwnershipMode) ->
                List (UOpId, Ty) -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
enterCaptured loc body ret params captures b = atSite loc $ do
  let (ids, expected) = unzip captures
  checkOperands b ids expected "captures"
  pure (enter (body ids) ret (params ++ map (\ty => (ty, Owned)) expected) b)

export
enterLambda : Loc -> ClosHandle -> List (UOpId, Ty) -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
enterLambda loc h = enterCaptured loc (LambdaBody h) h.retTy h.argParams

export
enterMemo : Loc -> Ty -> List (UOpId, Ty) -> FnBuilder -> Either FrontErr (List UOpId, FnBuilder)
enterMemo loc ty = enterCaptured loc (MemoBody ty) ty []

-- A tail call carries the reserved signature until the actual result
-- destination and all its arguments can be checked together.
public export
data RegionExit
  = YieldValue UOpId
  | BranchOn UOpId (List (Integer, RegionId)) RegionId
  | TailTo FnInfo (List UOpId)
  | CrashAt CrashCause Loc
  | CrashMessage Loc UOpId

public export
RegionEnd : Type
RegionEnd = (RegionExit, FnBuilder)

public export
CallOut : CallDest -> Type
CallOut DestExpr = (UOpId, FnBuilder)
CallOut DestTail = RegionEnd

public export
liftCallOut : (m : CallDest) -> (UOpId, FnBuilder) -> CallOut m
liftCallOut DestExpr r      = r
liftCallOut DestTail (u, b) = (YieldValue u, b)

selected : {0 args : List (Term vs)} -> Crossing w gd args -> Term vs
selected (Structural _ _ _ _ _ x _) = x

reserve : FnBuilder -> FnBuilder
reserve b = let Span _ i _ = b.uses in { uses := Span (S i) (S i) NoUses } b

discharge : (m : CallDest) -> (args : List (Term vs)) -> Crossing w gd args ->
            FC -> LocalEnv vs -> Ty -> FnBuilder -> Digest -> CallOut m -> Either FrontErr (CallOut m)
discharge m args permit@(Structural decl _ _ rep dir _ _) fc env ty b key result =
  let Span lo i prior = b.uses
      loc = fcToLoc fc
      keep : OccurrenceKind -> FnBuilder -> Either FrontErr FnBuilder
      keep occ out = do
        True <- pure (builderFn b == builderFn out && builderRegionId b == builderRegionId out)
          | False => Left (badOperand loc "carrier left its lexical region")
        let Span start hi nested = out.uses
        Yes adjacent <- pure (decNat start (S i))
          | No _ => Left (badOperand loc "carrier returned a different reservation")
        let site = Elided (builderRegionId b) (envSize env).size loc
                          (producerKey decl) rep.familyKey key rep.sourceCons.order dir ty m occ
                          {actuals=args} {bindings=env} permit
        Right ({ uses := Span lo hi (NestedUse i prior site nested adjacent) } out)
  in case m of
    DestExpr => let (u,out) = result in do
      atSite loc (checkOperands out [u] [ty] "carrier")
      occ <- case binding out u of
               Just (Input defRgn _) => Right (OccFormal defRgn u)
               Just (Defined nd)     => Right (OccNode nd.home u)
               Nothing               => Left (badOperand loc "carrier operand is not bound in its region")
      (u,) <$> keep occ out
    DestTail => let (exit,out) = result in (exit,) <$> keep (OccTailExit (builderRegionId out) (nextId out)) out

public export
data LowerTarget = TargetReturn Ty | TargetIOReturn Ty

public export
targetTy : LowerTarget -> Ty
targetTy (TargetReturn t) = t
targetTy (TargetIOReturn t) = t

||| Action mode tied directly to the function's lowered return type so an
||| ordinary value declaration can never claim `execIO = True`.
public export
data ActionMode : (execIO : Bool) -> (rawRet : Ty) -> (bodyTarget : LowerTarget) -> Type where
  ValueMode  : ActionMode False ty (TargetReturn ty)
  ExecIOMode : (h : ClosHandle) ->
               (0 unitBinder : h.closBinder = RuntimeBinder TUnit Owned) ->
               ActionMode True (TClosure h.closId) (TargetIOReturn h.retTy)

checkedCall : FnBuilder -> FnInfo -> List UOpId -> Ty -> CallKind -> Either RegionError ()
checkedCall b info ids ret kind = do
  ts <- operandTypes b ids
  let sig = MkFnSig info.fnId info.paramTys info.retTy
  either (Left . ErrBinding . show) Right
    (checkSignature (nextId b) sig ts ret kind)

terminal : RegionExit -> FnBuilder -> Either RegionError UOpNode
terminal exit b =
  let uid = nextId b; home = b.current.rgnId in case exit of
    YieldValue u => do
      checkOperands b [u] [b.current.result] "return"
      pure (mkTermNode uid home [u] InstReturn).node
    BranchOn u arms def => do
      [t] <- operandTypes b [u] | _ => Left (ErrMissingValue u)
      unless (isScrutTyBool t) $ Left (ErrBinding ("invalid switch on " ++ show t))
      pure (mkTermNode uid home [u] (InstSwitch arms def)).node
    TailTo info args => do
      checkedCall b info args b.current.result TailCall
      pure (mkTermNode uid home args (InstTailCall info.fnId)).node
    CrashAt cause loc => crash cause loc []
    CrashMessage loc u => crash CrashUserMessage loc [u]
  where
    crash : CrashCause -> Loc -> List UOpId -> Either RegionError UOpNode
    crash cause loc ids = do
      ts <- operandTypes b ids
      unless (crashTypesOk cause ts) $ Left (ErrBinding ("invalid operand for " ++ crashCauseName cause))
      pure (mkTermNode (nextId b) b.current.rgnId ids (InstCrash cause loc)).node

seal : OpenRegion -> Maybe RegionId -> RegionKind -> UOpId -> RegionNode
seal r parent kind term = MkRegionNode r.rgnId parent kind r.args [] (reverse r.stepsRev) term

close : RegionEnd -> Either RegionError (RegionBody, RegionId, FnBuilder)
close (exit, b) = do
  InSub body parent rest <- pure b.parents | AtRoot => Left ErrCloseAtRoot
  nd <- terminal exit b
  let sub = b.current
      sealed = seal sub (Just parent.rgnId) (bodyKind body) nd.nodeId
  Right (body, sub.rgnId, { finishedRgnsRev $= (sealed ::), nodesRev $= (nd ::)
                          , nextNode $= snd . allot, parents := rest, current := parent } b)

export
finishSubRegion : RegionEnd -> Either RegionError (RegionId, FnBuilder)
finishSubRegion term = do
  (Arm, rid, b) <- close term | _ => Left (ErrBinding "expected switch arm")
  pure (rid, b)

-- A nested operand may finish a region, but only a complete function owns
-- the prefix starting at zero. Release the builder's scope tables here.
completeBody : RegionEnd -> Either RegionError (FnGraph, Sites, List CarrierOutcome)
completeBody (exit, b) = do
  AtRoot <- pure b.parents | InSub {} => Left (ErrFinishWithOpenSub b.current.rgnId)
  Span Z _ uses <- pure b.uses | Span (S _) _ _ => Left (ErrBinding "unfinished carrier reservation")
  nd <- terminal exit b
  let root = b.current
      sealed = seal root Nothing RgnFnBody nd.nodeId
      graph = MkFnGraph b.self.fnId b.self.mangledName root.result root.rgnId
                (reverse (nd :: b.nodesRev)) (sealed :: reverse b.finishedRgnsRev)
      sites = foldl (\acc, (u, site) => (graph.fnId, u, site) :: acc) [] b.origins
      outcomes = orderedUses graph.fnId uses []
  Right (graph, sites, outcomes)

export
allValidUses : FnGraph -> List CarrierOutcome -> Bool
allValidUses graph = all (validOccurrence graph . carrierKind)

export
data BuiltBody : Type where
  Finalized : (0 end : RegionEnd) -> (graph : FnGraph) -> (sites : Sites) -> (uses : List CarrierOutcome) ->
              (0 exact : completeBody end = Right (graph, sites, uses)) ->
              (0 validUses : allValidUses graph uses = True) ->
              BuiltBody

export bodyGraph : BuiltBody -> FnGraph
bodyGraph (Finalized _ graph _ _ _ _) = graph
export bodyInfo : BuiltBody -> FnInfo
bodyInfo b = let g = bodyGraph b in MkFnInfo g.fnId g.fnName g.params g.retTy
export 0 bodyId : (b : BuiltBody) -> (bodyGraph b).fnId = (bodyInfo b).fnId
bodyId b = Refl
export bodySites : BuiltBody -> Sites
bodySites (Finalized _ _ sites _ _ _) = sites
export bodyUses : BuiltBody -> List CarrierOutcome
bodyUses (Finalized _ _ _ uses _ _) = uses
export 0 bodyUsesValid : (b : BuiltBody) -> allValidUses (bodyGraph b) (bodyUses b) = True
bodyUsesValid (Finalized _ _ _ _ _ ok) = ok

export
finishRoot : RegionEnd -> Either RegionError BuiltBody
finishRoot end with (completeBody end) proof exact
  _ | Left err = Left err
  _ | Right (graph, sites, outcomes) with (allValidUses graph outcomes) proof ok
    _ | True  = Right (Finalized end graph sites outcomes exact ok)
    _ | False = Left (ErrBinding "carrier occurrence missing from finalized graph")

export
finishRootProof : (end : RegionEnd) -> Either RegionError (Subset BuiltBody (\b => finishRoot end = Right b))
finishRootProof end = go (finishRoot end) Refl
  where
    go : (r : Either RegionError BuiltBody) -> (0 eq : finishRoot end = r) ->
         Either RegionError (Subset BuiltBody (\b => finishRoot end = Right b))
    go (Left err) _ = Left err
    go (Right b) eq = Right (Element b eq)

define : UOpNode -> OpenRegion -> FnBuilder -> (UOpId, FnBuilder)
define nd scope b =
  let here = { bindings $= SortedMap.insert nd.nodeId (Defined nd) } scope
  in (nd.nodeId, { nextNode $= snd . allot, nodesRev $= (nd ::), current := here } b)

emitPure : PureKey -> FnBuilder -> (UOpId, FnBuilder)
emitPure key b =
  case SortedMap.lookup key b.current.recipes of
    Just existing => (existing, b)
    Nothing => define (recipeNode (nextId b) b.current.rgnId key)
                      ({ recipes $= SortedMap.insert key (nextId b) } b.current) b

0 Binding : Type -> Type
Binding r = (ins : Instruction) -> (t : Ty) -> (xs : List UOpId) ->
            {auto 0 arity : Fits ins xs} -> {auto 0 result : Concludes ins t} ->
            {auto 0 bindable : (opRole (instructionOp ins) == RoleTerm) = False} -> FnBuilder -> r

emitStmt : Binding (UOpId, FnBuilder)
emitStmt ins ty srcs b =
  let nd = bindNode (nextId b) ty b.current.rgnId srcs ins
  in define nd ({ stepsRev $= (nd.nodeId ::), stepCount $= S } b.current) b

export
finishBody : Loc -> RegionEnd -> Either FrontErr (UOpId, FnBuilder)
finishBody loc end = do
  (body, rid, b) <- atSite loc (close end)
  case body of
    Arm => Left (badOperand loc "expected a binding body")
    LambdaBody h caps => Right (emitStmt (InstLambda h.closId rid) (TClosure h.closId) caps b)
    MemoBody ty caps => Right (emitStmt (InstMemoDelay False rid) (TMemo ty) caps b)
    ArrayBody extent => Right (emitStmt (InstArrayBuild 1 rid) (TIOArray (snd end).current.result) [extent] b)

-- The initializer is evaluated once outside the array body. Repeating a
-- value requires a retainable element even if this extent happens to be one.
export
emitArrayRepeat : Loc -> Ty -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitArrayRepeat loc el extent value b = do
  atSite loc (checkOperands b [extent] [ti64] "array size")
  unless (slotElementOk RetainSlot el) $ Left (badOperand loc ("cannot repeat array element " ++ show el))
  let (_, body) = enter (ArrayBody extent) el [(ti64, Borrow)] b
  finishBody loc (YieldValue value, body)

export
emitConst : ConstVal -> FnBuilder -> (UOpId, FnBuilder)
emitConst cv = emitPure (PKConst (case cv of CBits w s n => CBits w s (maskBits w n); _ => cv)) -- as the wire spells it

export
emitBuilder : FnBuilder -> (UOpId, FnBuilder)
emitBuilder = emitStmt (InstAlloc AllocBuilder) TBuilder []

resolveOperand : Loc -> FnBuilder -> UOpId -> Either FrontErr LocalDef
resolveOperand loc b uid = case binding b uid of
  Just val => Right val
  Nothing => Left (badOperand loc ("value v" ++ show uid ++ " is not available in " ++ b.self.mangledName))

export
operandTy : Loc -> FnBuilder -> UOpId -> Either FrontErr Ty
operandTy loc b uid = bindingTy <$> resolveOperand loc b uid

data Operands : (0 ids : List UOpId) -> Type where
  Resolved : (vs : List LocalDef) -> (0 same : length (map Front.Builder.bindingTy vs) = length ids) -> Operands ids

operands : Loc -> FnBuilder -> (xs : List UOpId) -> Either FrontErr (Operands xs)
operands _ _ [] = Right (Resolved [] Refl)
operands loc b (x :: xs) = do
  v <- resolveOperand loc b x
  Resolved vs same <- operands loc b xs
  Right (Resolved (v :: vs) (cong S same))

-- A literal or the result of the very same unary check carries its own
-- evidence. No fact is attached to the unchecked source of the guard.
established : GuardKind -> LocalDef -> Bool
established kind (Defined nd) = establishesUnary kind nd
established _ (Input _ _) = False

guardValue : GuardKind -> CrashCause -> Loc -> LocalDef -> List UOpId ->
             FnBuilder -> Either FrontErr (UOpId, FnBuilder)
guardValue kind cause loc v extras b = do
  let ty = bindingTy v
  Resolved vs same <- operands loc b extras
  Just view <- pure (guardTyping kind cause (ty :: map bindingTy vs) ty)
    | Nothing => Left (badOperand loc ("invalid " ++ guardKindName kind ++ " guard on " ++ show (ty :: map bindingTy vs)))
  if established kind v then Right (bindingId v, b)
    else Right (emitStmt (InstGuard kind cause loc) ty (bindingId v :: extras)
                         {arity = trans view.exact (cong S same)} b)

||| The first operand fixes the result type, even for a guard emitted
||| solely to preserve the original crash.
export
emitGuardVal : GuardKind -> CrashCause -> Loc -> UOpId -> List UOpId ->
               FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitGuardVal kind cause loc val extras b = do
  v <- resolveOperand loc b val
  guardValue kind cause loc v extras b

||| Dynamic primitives and clock projections use one typing decision.
||| Only the division alternative needs evidence about its second operand.
export
emitPrimAlu : Loc -> AluOp -> Ty -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitPrimAlu loc op ty ids b = do
  Resolved vals same <- operands loc b ids
  checked vals (map bindingTy vals) same
  where
    checked : List LocalDef -> (ts : List Ty) -> (0 size : length ts = length ids) ->
              Either FrontErr (UOpId, FnBuilder)
    checked vs ts size = case decideAluTyping op ts ty of
      Nothing => Left (badOperand loc ("invalid " ++ aluOpName op ++ " on " ++ show ts ++ " returning " ++ show ty))
      Just (ATDiv law) => case vs of
        [x, y] => do
          (rhs, b1) <- guardValue GuardNonZero CrashDivisionByZero loc y [] b
          Right (emitPure (PKAlu op ty [bindingId x, rhs] {size = typedArity (ATDiv law)}) b1)
        _ => Left (badOperand loc "integer division requires two operands")
      Just law => Right (emitPure (PKAlu op ty ids {size = trans (typedArity law) size}) b)

castValue : Loc -> CastOp -> Ty -> LocalDef -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
castValue loc cop dstTy v b = do
  let srcTy = bindingTy v
  Just _ <- pure (decideCastTyping cop srcTy dstTy)
    | Nothing => Left (badOperand loc ("invalid " ++ show cop ++ " from " ++ show srcTy ++ " to " ++ show dstTy))
  (uid, b1) <- if castNeedsFinite cop
                  then guardValue GuardFinite CrashNonFiniteCast loc v [] b
                  else Right (bindingId v, b)
  Right $ case decideBool (scalarCast cop dstTy) of
    IsTrue scalar => emitPure (PKCast cop dstTy uid {scalar}) b1
    IsFalse _ => emitStmt (InstCast cop) dstTy [uid] b1

export
emitCast : Loc -> CastOp -> Ty -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCast loc cop dstTy src b = do
  False <- pure (case dstTy of TFin _ => True; _ => False) | True => Left (badOperand loc "only emitFinWrap makes a Fin")
  v <- resolveOperand loc b src
  castValue loc cop dstTy v b

||| Use the actual source width and interpretation even for identity casts.
export
emitIntConvert : Loc -> Width -> Signedness -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitIntConvert loc w s src b = do
  v <- resolveOperand loc b src
  let convert = \op => castValue loc op (TInt w s) v b
  case bindingTy v of
    TInt from sign => case compare (widthBits from) (widthBits w) of
      EQ => if sign == s then Right (src, b) else convert CastBitcast
      LT => convert (case sign of Signed => CastSExt; Unsigned => CastZExt)
      GT => convert CastTrunc
    t => Left (badOperand loc ("expected integer input, got " ++ show t))

export
emitWhere : Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitWhere loc c t f b = do
  testTy <- operandTy loc b c
  ty <- operandTy loc b t
  alt <- operandTy loc b f
  if testTy /= TBool || ty /= alt
    then Left (badOperand loc ("invalid selection on " ++ show [testTy, ty, alt]))
    else Right $ case decideBool (isManagedTy ty) of
      IsTrue _ => emitStmt InstWhere ty [c,t,f] b
      IsFalse scalar => emitPure (PKWhere ty c t f {scalar}) b

||| Sealed proof that unsigned operand `raw` is strictly below `below` in
||| builder state `b`. Private constructor prevents forging a tighter bound
||| without a dominating `< below` guard or exact source `TFin`/`TInt Unsigned`.
export
data FinBound : (0 b : FnBuilder) -> (0 raw : UOpId) -> (0 below : Integer) -> Type where
  MkFinBound : FinBound b raw below

||| Unwrapped unsigned scalar bundled with its exact static upper bound proof.
public export
record FinVal where
  constructor MkFinVal
  fvRaw     : UOpId
  fvWidth   : Width
  fvBound   : Integer
  fvBuilder : FnBuilder
  0 fvProof : FinBound fvBuilder fvRaw fvBound

||| Builder-tied nonzero bounded unsigned scalar.
||| Private constructor guarantees `raw`, `w`, `bound`, and `b` ALL originate
||| from the SAME `FnBuilder` after either a dominating `guardFinNonZero` or the
||| nonzero successor branch of `emitFinZeroSuccSwitch`.
||| Prevents combining `FinBound` from one builder/function with a nonzero proof
||| from another builder/function sharing a numeric `UOpId`.
export
data FinNonZeroVal : Type where
  MkFinNonZeroVal : (raw : UOpId) -> (w : Width) -> (bound : Integer) ->
                    (b : FnBuilder) ->
                    (0 bounded : FinBound b raw bound) ->
                    FinNonZeroVal

export
finNonZeroBuilder : FinNonZeroVal -> FnBuilder
finNonZeroBuilder (MkFinNonZeroVal _ _ _ b _) = b

||| Extract unsigned raw bits and exact upper bound (`cast b` for canonical
||| `TFin b`, `pow2Width w` for `TInt w Unsigned`).
export
emitFinUnwrap : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr FinVal
emitFinUnwrap loc u (TFin b) b0 =
  if not (isValidFinBound b)
    then Left (badOperand loc ("non-canonical Fin bound " ++ show b))
    else let w = finBoundWidth b
         in map (\(v, b1) => MkFinVal v w (cast b) b1 MkFinBound)
                (emitCast loc CastBitcast (TInt w Unsigned) u b0)
emitFinUnwrap _ u (TInt w Unsigned) b0 =
  Right (MkFinVal u w (pow2Width w) b0 MkFinBound)
emitFinUnwrap loc _ ty _ =
  Left (refuseAt RefType loc ("expected bounded unsigned Fin scalar, got " ++ show ty) "internal Fin scalar unwrap")

||| Unconditionally emit a dominating unsigned `< bnd` guard and issue `FinBound`.
export
guardFinBelow : Loc -> (raw : UOpId) -> (bnd : Integer) -> (b0 : FnBuilder) ->
                Either FrontErr (b1 : FnBuilder ** FinBound b1 raw bnd)
guardFinBelow loc raw bnd b0 = do
  TInt w Unsigned <- operandTy loc b0 raw | t => Left (badOperand loc ("expected raw Fin bits, got " ++ show t))
  let (lim, b1) = emitConst (CBits w Unsigned bnd) b0
      (one, b2) = emitConst (CBits W8 Unsigned 1) b1
      (zero, b3) = emitConst (CBits W8 Unsigned 0) b2
  (fits, b4) <- emitPrimAlu loc AluULt TBool [raw, lim] b3
  (flag, b5) <- emitWhere loc fits one zero b4
  (_, b6) <- emitGuardVal GuardNonZero CrashPremiseFalse loc flag [] b5
  Right (b6 ** MkFinBound)

||| Narrow a proved `FinBound b0 raw below` to `min below bnd`, omitting the
||| runtime guard ONLY when `below <= bnd`.
export
emitBelow : Loc -> (raw : UOpId) -> (below : Integer) -> (b0 : FnBuilder) ->
            (0 prf : FinBound b0 raw below) -> (bnd : Integer) ->
            Either FrontErr (b1 : FnBuilder ** FinBound b1 raw (min below bnd))
emitBelow loc raw below b0 _ bnd =
  if below <= bnd then Right (b0 ** MkFinBound)
  else do
    (b1 ** _) <- guardFinBelow loc raw bnd b0
    Right (b1 ** MkFinBound)

||| The sole constructor of a bounded `Fin` whose bound LLVM trusts. Requires
||| an unforgeable `FinBound` proof; narrows with a dominating guard whenever
||| `below > dstBnd` and emits zero guard when `below <= dstBnd`.
export
emitFinWrap : Loc -> (raw : UOpId) -> (below : Integer) -> (b0 : FnBuilder) ->
              (0 prf : FinBound b0 raw below) -> (ty : Ty) -> Either FrontErr (UOpId, FnBuilder)
emitFinWrap loc raw below b0 prf ty = do
  Just bnd <- pure (tyFinBound ty) | Nothing => Left (badOperand loc ("expected bounded Fin destination, got " ++ show ty))
  (b1 ** _) <- emitBelow loc raw below b0 prf bnd
  case ty of
    TFin b => do
      (bits, b2) <- emitIntConvert loc (finBoundWidth b) Unsigned raw b1
      v <- resolveOperand loc b2 bits
      castValue loc CastBitcast ty v b2
    TInt v _ => emitIntConvert loc v Unsigned raw b1
    _ => Right (emitConst CUnit b1)

||| Construct `FS` on a bounded `Fin`/`TInt Unsigned`, guarding overflow when
||| `predBound + 1` exceeds the destination width.
export
emitFinSucc : Loc -> (xU : UOpId) -> (predTy : Ty) -> (dstTy : Ty) -> (b0 : FnBuilder) ->
              Either FrontErr (UOpId, FnBuilder)
emitFinSucc loc xU predTy dstTy b0 = do
  fv <- emitFinUnwrap loc xU predTy b0
  let w = case dstTy of TFin b => finBoundWidth b; TInt v _ => v; _ => W64
  (wid, b1) <- emitIntConvert loc w Unsigned fv.fvRaw fv.fvBuilder
  let (one, b2) = emitConst (CBits w Unsigned 1) b1
  (sumU, b3) <- emitPrimAlu loc AluAdd (TInt w Unsigned) [wid, one] b2
  let nextBnd = fv.fvBound + 1
  if nextBnd <= pow2Width w
    then emitFinWrap loc sumU nextBnd b3 MkFinBound dstTy
    else do
      Just dstBnd <- pure (tyFinBound dstTy) | Nothing => Left (badOperand loc ("expected bounded Fin destination, got " ++ show dstTy))
      (b4 ** prf) <- guardFinBelow loc sumU dstBnd b3
      emitFinWrap loc sumU dstBnd b4 prf dstTy

||| Unconditionally emit a dominating unsigned `!= 0` guard on `fv` in its own
||| builder and issue a builder-tied `FinNonZeroVal`.
export
guardFinNonZero : Loc -> (fv : FinVal) -> Either FrontErr FinNonZeroVal
guardFinNonZero loc fv = do
  TInt w Unsigned <- operandTy loc fv.fvBuilder fv.fvRaw
    | t => Left (badOperand loc ("expected raw Fin bits, got " ++ show t))
  let (zU, b1) = emitConst (CBits w Unsigned 0) fv.fvBuilder
      (one, b2) = emitConst (CBits W8 Unsigned 1) b1
      (zero, b3) = emitConst (CBits W8 Unsigned 0) b2
  (nz, b4) <- emitPrimAlu loc AluNe TBool [fv.fvRaw, zU] b3
  (flag, b5) <- emitWhere loc nz one zero b4
  (_, b6) <- emitGuardVal GuardNonZero CrashPremiseFalse loc flag [] b5
  Right (MkFinNonZeroVal fv.fvRaw fv.fvWidth fv.fvBound b6 MkFinBound)

||| Branch on `fv.fvRaw == 0`: grants a builder-tied `FinNonZeroVal` ONLY inside
||| the successor arm (never in the zero arm), reusing the exact same test.
export
emitFinZeroSuccSwitch : Monad m => Loc -> (fv : FinVal) ->
  (onZero : (bZ : FnBuilder) -> m (Either FrontErr RegionEnd)) ->
  (onSucc : (nz : FinNonZeroVal) -> m (Either FrontErr RegionEnd)) ->
  m (Either FrontErr RegionEnd)
emitFinZeroSuccSwitch loc fv onZero onSucc =
  let (zU, b1) = emitConst (CBits fv.fvWidth Unsigned 0) fv.fvBuilder
  in case emitPrimAlu loc AluEq TBool [fv.fvRaw, zU] b1 of
    Left err => pure (Left err)
    Right (isZ, b2) => do
      Right zeroEnd <- onZero (enterArm b2)
        | Left err => pure (Left err)
      case finishSubRegion zeroEnd of
        Left err => pure (Left (ErrInternal (builderFnName (snd zeroEnd)) (Misbuilt (show err))))
        Right (zRgn, b3) => do
          let nz = MkFinNonZeroVal fv.fvRaw fv.fvWidth fv.fvBound (enterArm b3) MkFinBound
          Right succEnd <- onSucc nz
            | Left err => pure (Left err)
          case finishSubRegion succEnd of
            Left err => pure (Left (ErrInternal (builderFnName (snd succEnd)) (Misbuilt (show err))))
            Right (sRgn, b4) => pure (Right (BranchOn isZ [(1, zRgn)] sRgn, b4))

||| Sole predecessor constructor for a proved nonzero `Fin` scalar.
||| Takes a single builder-tied `FinNonZeroVal` (no separate `FinBound` / `raw` / `FnBuilder`
||| arguments to mix across functions), returning `CUnit` when `predTy = TUnit`
||| and rejecting bounds `<= 1`.
export
emitFinPred : Loc -> FinNonZeroVal -> (predTy : Ty) -> Either FrontErr (UOpId, FnBuilder)
emitFinPred _ (MkFinNonZeroVal _ _ _ b0 _) TUnit = Right (emitConst CUnit b0)
emitFinPred loc (MkFinNonZeroVal raw w srcBnd b0 _) predTy =
  if srcBnd <= 1
    then Left (badOperand loc ("Fin predecessor requires bound > 1, got " ++ show srcBnd))
    else do
      let (oneU, b1) = emitConst (CBits w Unsigned 1) b0
      (subU, b2) <- emitPrimAlu loc AluSub (TInt w Unsigned) [raw, oneU] b1
      emitFinWrap loc subU (srcBnd - 1) b2 MkFinBound predTy

checkCell : Loc -> CtorInfo -> UOpId -> FnBuilder -> Either FrontErr ()
checkCell loc ci cell b = do
  ty <- operandTy loc b cell
  unless (ty == TSum ci.ctorSum && not ci.isImpossible) $
    Left (badOperand loc ("cannot project " ++ show ci.ctorName ++ " from " ++ show ty))

export
emitField : Loc -> CtorInfo -> Nat -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitField loc ci i cell b = do
  checkCell loc ci cell b
  t :: _ <- pure (drop i ci.fieldTys)
    | [] => Left (badOperand loc ("missing field " ++ show i ++ " of " ++ show ci.ctorName))
  Right (emitStmt (InstField ci.ctorSum ci.ctorId i) t [cell] b)

fieldStep : CtorInfo -> UOpId -> Nat -> Ty -> (st : FnBuilder) ->
            Subset (UOpId, FnBuilder) (\em => Equal (Builtin.snd em).parents st.parents)
fieldStep ci cell i t st@(MkFnBuilder _ _ _ _ _ _ _ _ _) =
  Element (emitStmt (InstField ci.ctorSum ci.ctorId i) t [cell] st) Refl

goFieldsP : (ci : CtorInfo) -> (cell : UOpId) -> (i : Nat) -> (ts : List Ty) -> (st : FnBuilder) ->
            Subset (List (UOpId, Ty), FnBuilder) (\res => Equal (Builtin.snd res).parents st.parents)
goFieldsP _ _ _ [] st = Element ([], st) Refl
goFieldsP ci cell i (t :: ts) st with (fieldStep ci cell i t st)
  _ | Element (u, st1) p1 with (goFieldsP ci cell (S i) ts st1)
    _ | Element (us, st2) p2 = Element ((u, t) :: us, st2) (trans p2 p1)

emitFieldsFromChk : (ci : CtorInfo) -> (cell : UOpId) -> (b : FnBuilder) ->
                    Either FrontErr () -> Either FrontErr (List (UOpId, Ty), FnBuilder)
emitFieldsFromChk _  _    _ (Left err) = Left err
emitFieldsFromChk ci cell b (Right ()) = Right (goFieldsP ci cell 0 ci.fieldTys b).fst

-- Bulk projection consumes the layout once, including for large closure environments.
export
emitFields : Loc -> CtorInfo -> UOpId -> FnBuilder -> Either FrontErr (List (UOpId, Ty), FnBuilder)
emitFields loc ci cell b = emitFieldsFromChk ci cell b (checkCell loc ci cell b)

0 emitFieldsEq : (loc : Loc) -> (ci : CtorInfo) -> (cell : UOpId) -> (b : FnBuilder) ->
                 (0 res : (List (UOpId, Ty), FnBuilder)) ->
                 (0 sp : Equal (Builtin.snd res).parents b.parents) ->
                 (0 chk : checkCell loc ci cell b = Right ()) ->
                 (0 go : goFieldsP ci cell 0 ci.fieldTys b = Element res sp) ->
                 emitFields loc ci cell b = Right res
emitFieldsEq loc ci cell b res sp chk go = rewrite chk in rewrite go in Refl

export
emitTag : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitTag loc cell b = do
  TSum _ <- operandTy loc b cell | t => Left (badOperand loc ("tag of " ++ show t))
  Right (emitStmt InstTag (TInt W32 Unsigned) [cell] b)

||| Read the owning function identity of a builder state.
public export
builderFnId : FnBuilder -> FnId
builderFnId b = b.self.fnId

||| Select a constructor (guarding the tag when non-sole) and project field `idx`.
export
emitSelectField : Loc -> (isSole : Bool) -> CtorInfo -> Nat -> UOpId -> FnBuilder ->
                  Either FrontErr (UOpId, FnBuilder)
emitSelectField loc isSole ci idx cell b = do
  selected <- if isSole then Right b else do
    (actual, next) <- emitTag loc cell b
    let (expected, lit) = emitConst (CBits W32 Unsigned (cast ci.ctorId)) next
    snd <$> emitGuardVal GuardTag CrashPremiseFalse loc actual [expected] lit
  emitField loc ci idx cell selected

||| Select and project a constructor payload (guarding the tag when non-sole).
export
emitSelectMember : Loc -> (isSole : Bool) -> CtorInfo -> UOpId -> FnBuilder ->
                   Either FrontErr (UOpId, FnBuilder)
emitSelectMember loc isSole ci cell b =
  if isNil ci.fieldTys then do
    selected <- if isSole then Right b else do
      (actual, next) <- emitTag loc cell b
      let (expected, lit) = emitConst (CBits W32 Unsigned (cast ci.ctorId)) next
      snd <$> emitGuardVal GuardTag CrashPremiseFalse loc actual [expected] lit
    Right (emitConst CUnit selected)
  else emitSelectField loc isSole ci 0 cell b

export
emitCon : Loc -> CtorInfo -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCon loc ci fields b = do
  when ci.isImpossible $ Left (badOperand loc ("impossible constructor " ++ show ci.ctorName))
  atSite loc (checkOperands b fields ci.fieldTys (show ci.ctorName))
  Right $ case fields of
    [] => emitConst (CAtom ci.ctorSum ci.ctorId) b
    _  => emitStmt (InstCon ci.ctorSum ci.ctorId FreshCell) (TSum ci.ctorSum) fields b

-- Bind the operand order seen by projection to the real scheduled
-- instructions. The checks refer to the state before each emission.
0 freshPairOrder : (loc : Loc) -> (ci : CtorInfo) -> (x, y : UOpId) -> (b : FnBuilder) ->
  (t, other : Ty) -> ci.isImpossible = False -> ci.fieldTys = [t, other] ->
  atSite loc (checkOperands b [x,y] [t,other] (show ci.ctorName)) = Right () ->
  let (u, mid) = emitStmt (InstCon ci.ctorSum ci.ctorId FreshCell) (TSum ci.ctorSum) [x,y] b
      (v, out) = emitStmt (InstField ci.ctorSum ci.ctorId 0) t [u] mid
  in checkCell loc ci u mid = Right () ->
     (emitCon loc ci [x,y] b = Right (u, mid),
      emitField loc ci 0 u mid = Right (v, out),
      builderStepsRev out = v :: u :: builderStepsRev b,
      fieldAccess (packedField (holeMask FreshCell) 0) [x,y] = FirstInput {xs = [y]} x)
freshPairOrder loc ci x y (MkFnBuilder _ _ _ _ _ (MkOpenRegion _ _ _ _ _ _ _) _ _ _) t other live fields supplied cell =
  (rewrite live in rewrite fields in rewrite supplied in Refl,
   rewrite cell in rewrite fields in Refl, Refl, Refl)

export
emitCall : Loc -> FnInfo -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitCall loc info args b = do
  let ty = info.retTy
  atSite loc (checkedCall b info args ty DirectCall)
  pure (emitStmt (InstCall info.fnId) ty args b)

emitExternal : Loc -> RustRegistry -> External -> Ty -> List UOpId -> FnBuilder ->
               Either FrontErr (UOpId, FnBuilder)
emitExternal loc imports target ret ids b = do
  ts <- atSite loc (operandTypes b ids)
  Right () <- pure (checkExternal imports target ts ret) | Left e => Left (badOperand loc (show e))
  pure (emitStmt (InstExtCall target) ret ids b)

public export
isServiceSym : BuiltinSym -> Bool
isServiceSym SymIoGrant       = True
isServiceSym SymIoJobs        = True
isServiceSym SymKt128Init     = True
isServiceSym SymKt128Update   = True
isServiceSym SymKt128Finalize = True
isServiceSym SymKt128Oneshot  = True
isServiceSym _                = False

public export
record PlainSym where
  constructor MkPlainSym
  rawSym : BuiltinSym
  0 nonService : isServiceSym rawSym = False

public export
Eq PlainSym where
  a == b = a.rawSym == b.rawSym

public export
plainSym : (bs : BuiltinSym) -> {auto 0 nonService : isServiceSym bs = False} -> PlainSym
plainSym bs = MkPlainSym bs nonService

export
emitBuiltin : Loc -> (bs : BuiltinSym) -> {auto 0 nonService : isServiceSym bs = False} ->
              List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitBuiltin loc bs = emitExternal loc noImports (BuiltinCall bs) (builtinExtSym bs).ret

public export
data Provider hook = LibraryHook hook | Service BuiltinSym | ImportLeaf RustLeaf

public export
Eq hook => Eq (Provider hook) where
  LibraryHook a == LibraryHook b = a == b
  Service a     == Service b     = a == b
  ImportLeaf a  == ImportLeaf b  = a == b
  _             == _             = False

public export
data HookPolicy = RefusalHook | TrustedStdlibHook

public export
Eq HookPolicy where
  RefusalHook       == RefusalHook       = True
  TrustedStdlibHook == TrustedStdlibHook = True
  _                 == _                 = False

public export
isCallableDef : Def -> Bool
isCallableDef (PMDef {})     = True
isCallableDef (ForeignDef {}) = True
isCallableDef (ExternDef {}) = True
isCallableDef _              = False

public export
ownNamespace : Declaration w gd -> Bool
ownNamespace decl = case declarationName decl of
  NS ns _ => ns == miAsNamespace (producerModule decl)
  _       => False

-- Pure structural IO ABI check over elaborated primitive declaration types
-- (no normalization required: TTC-stored primitive signatures are concrete).
ioTyOk : PrimType -> Ty -> Term vs -> Bool
ioTyOk word expected tm = case stripWrap tm of
  PrimVal _ (PrT pt) =>
    if expected == ti64 then pt == word
    else expected /= TUnit && primTypeToTy pt == expected
  t => case unwindApp t of
    (Ref _ (TyCon _) n, []) =>
      let cls = classifyTyConName n in
      (expected == TBuffer && cls == Just STBuffer) || (expected == TUnit && cls == Just STUnit)
    _ => False

ioAbiOk : PrimType -> List Ty -> Ty -> ClosedTerm -> Bool
ioAbiOk word = go
  where
    go : {0 vs : Scope} -> List Ty -> Ty -> Term vs -> Bool
    go (t :: ts) ret (Bind _ _ (Pi _ rig Explicit dom) sc) =
      rig == top && ioTyOk word t dom && go ts ret sc
    go [] ret (Bind _ _ (Pi _ rig Explicit dom) sc) =
      case stripWrap dom of
        PrimVal _ (PrT WorldType) => isLinear rig && case unwindApp (stripWrap sc) of
          (Ref _ (TyCon _) io, [inner]) => classifyTyConName io == Just STIORes && ioTyOk word ret inner
          _ => False
        _ => False
    go _ _ _ = False

public export
serviceDeclOk : (w : CheckedWorld) -> BuiltinSym -> Declaration w gd -> Bool
serviceDeclOk w sym decl =
  let abi = builtinExtSym sym in
  case (declarationDef decl).definition of
    ForeignDef ar cs => ar == S (length abi.params) && elem ("idris-llvm:" ++ abi.name) cs &&
                        ioAbiOk IntType (map fst abi.params) abi.ret (declarationSpine w decl)
    _ => False

public export
importDeclOk : (w : CheckedWorld) -> RustLeaf -> Declaration w gd -> Bool
importDeclOk w leaf decl =
  case (declarationDef decl).definition of
    ExternDef ar => ar == S (length leaf.operands) && ioAbiOk Int64Type leaf.operands leaf.result (declarationSpine w decl)
    _ => False

-- The approved image binds the exact checked-world declaration, non-root
-- origin, ABI check, and authorized operation. Resolving the same name in a
-- new image or supplying an unverified hook policy is unrepresentable.
public export
data Permitted : (0 w : CheckedWorld) -> (0 imports : RustRegistry) ->
                 (0 key : (Digest, Name)) -> Provider hook -> Type where
  PermitImport : {0 gd : GlobalDef} -> (0 decl : Declaration w gd) ->
                 (0 keyEq : (producerKey decl, declarationName decl) = key) ->
                 (0 notRoot : (producerModule decl /= worldRoot w) = True) ->
                 (0 resolved : (resolveImport imports leaf.symbol == Just leaf) = True) ->
                 (0 abiOk : importDeclOk w leaf decl = True) ->
                 Permitted w imports key (ImportLeaf leaf)
  PermitService : {0 gd : GlobalDef} -> (0 decl : Declaration w gd) ->
                  (0 keyEq : (producerKey decl, declarationName decl) = key) ->
                  (0 notRoot : (producerModule decl /= worldRoot w) = True) ->
                  (0 allowed : isServiceSym sym = True) ->
                  (0 abiOk : serviceDeclOk w sym decl = True) ->
                  Permitted w imports key (Service sym)
  PermitRefusalHook : {0 gd : GlobalDef} -> (0 decl : Declaration w gd) ->
                      (0 keyEq : (producerKey decl, declarationName decl) = key) ->
                      Permitted w imports key (LibraryHook h)
  PermitStdlibHook : {0 gd : GlobalDef} -> (0 decl : Declaration w gd) ->
                     (0 keyEq : (producerKey decl, declarationName decl) = key) ->
                     (0 notRoot : (producerModule decl /= worldRoot w) = True) ->
                     (0 ownNs : ownNamespace decl = True) ->
                     (0 callable : isCallableDef gd.definition = True) ->
                     Permitted w imports key (LibraryHook h)

public export
record ApprovedEntry (0 hook : Type) (0 w : CheckedWorld) (0 imports : RustRegistry) where
  constructor MkApprovedEntry
  0 entryKey : (Digest, Name)
  entryOp    : Provider hook
  0 entryOk  : Permitted w imports entryKey entryOp

export
record Providers (0 hook : Type) (0 w : CheckedWorld) (0 imports : RustRegistry) where
  constructor ApprovedImages
  approved : SortedMap (Digest, Name) (ApprovedEntry hook w imports)

export 0 Granted : Providers hook w imports -> Declaration w gd -> Provider hook -> Type
Granted {w} {imports} sources decl op =
  (entryKey : (Digest, Name) ** ok : Permitted w imports entryKey op **
    SortedMap.lookup (producerKey decl, declarationName decl) sources.approved = Just (MkApprovedEntry entryKey op ok))

export
provider : (sources : Providers hook w imports) -> (gd : GlobalDef) -> (decl : Declaration w gd) ->
           Maybe (Subset (Provider hook) (Granted sources decl))
provider sources _ decl with (SortedMap.lookup (producerKey decl, declarationName decl) sources.approved) proof hit
  _ | Nothing = Nothing
  _ | Just (MkApprovedEntry k op ok) = Just (Element op (k ** ok ** hit))

public export
record ServiceSpec where
  constructor MkServiceSpec
  serviceMod  : List String
  serviceName : String
  serviceSym  : BuiltinSym
  0 allowed   : isServiceSym serviceSym = True

export
serviceCatalogue : List ServiceSpec
serviceCatalogue =
  [ MkServiceSpec ["Concurrent", "Process"]  "prim__grant"         SymIoGrant       Refl
  , MkServiceSpec ["Concurrent", "Process"]  "prim__jobs"          SymIoJobs        Refl
  , MkServiceSpec ["Hash", "KT128", "Internal"] "prim__kt128Init"     SymKt128Init     Refl
  , MkServiceSpec ["Hash", "KT128", "Internal"] "prim__kt128Update"   SymKt128Update   Refl
  , MkServiceSpec ["Hash", "KT128", "Internal"] "prim__kt128Finalize" SymKt128Finalize Refl
  , MkServiceSpec ["Hash", "KT128", "Internal"] "prim__kt128Oneshot"  SymKt128Oneshot  Refl
  ]

||| Decide a Boolean predicate into an erased equality proof when true.
export
checkTrue : (b : Bool) -> Maybe (b = True)
checkTrue False = Nothing
checkTrue True  = Just Refl

||| Find the first element satisfying `p` with its erased `Elem` proof.
export
findElem : (p : a -> Bool) -> (xs : List a) -> Maybe (x : a ** (Elem x xs, p x = True))
findElem _ [] = Nothing
findElem p (x :: xs) with (p x) proof eq
  _ | True  = Just (x ** (Here, eq))
  _ | False = map (\(y ** (el, ok)) => (y ** (There el, ok))) (findElem p xs)

-- Seal a closed, conflict-free `Providers` catalogue from checked file
-- declarations only: rejects conflicting entries for the same declaration in
-- either insertion order, verifies full IO ABI on Services and Rust imports,
-- and refuses unregistered Rust leaves.
export
sealProviders : {auto c : Ref Ctxt Defs} -> Eq hook =>
                (world : CheckedWorld) ->
                (imports : RustRegistry) ->
                (rustLeaves : List RustLeaf) ->
                (userMods : List ModuleIdent) ->
                (hooks : List (Name, hook, HookPolicy)) ->
                Core (Either FrontErr (Providers hook world imports))
sealProviders world imports rustLeaves userMods hooks = do
  Right m1 <- foldE addHook SortedMap.empty hooks | Left err => pure (Left err)
  Right m2 <- foldE addImport m1 rustLeaves | Left err => pure (Left err)
  Right m3 <- foldE addService m2 serviceCatalogue | Left err => pure (Left err)
  pure (Right (ApprovedImages m3))
  where
    0 ApprovedMap : Type
    ApprovedMap = SortedMap (Digest, Name) (ApprovedEntry hook world imports)

    foldE : (ApprovedMap -> b -> Core (Either FrontErr ApprovedMap)) -> ApprovedMap -> List b ->
            Core (Either FrontErr ApprovedMap)
    foldE _ acc [] = pure (Right acc)
    foldE f acc (x :: xs) = do
      Right acc' <- f acc x | Left err => pure (Left err)
      foldE f acc' xs

    mkName : List String -> String -> Core (ModuleIdent, Name)
    mkName modSegs leafStr = do
      mi <- nsAsModuleIdent . nsOf <$> traverse intern modSegs
      leaf <- intern leafStr
      pure (mi, NS (miAsNamespace mi) (UN (Basic leaf)))

    insertUnique : FC -> Name -> (Digest, Name) -> ApprovedEntry hook world imports ->
                   ApprovedMap -> Either FrontErr ApprovedMap
    insertUnique fc nm key entry acc = case SortedMap.lookup key acc of
      Nothing => Right (SortedMap.insert key entry acc)
      Just prev =>
        if prev.entryOp == entry.entryOp then Right acc
        else Left (refuse RefForeign fc ("conflicting provider entries for " ++ show nm)
                     "ensure each declaration maps to a single unambiguous provider")

    notRootMod : {0 gd : GlobalDef} -> (decl : Declaration world gd) ->
                 Maybe ((producerModule decl /= worldRoot world) = True)
    notRootMod decl = checkTrue (producerModule decl /= worldRoot world)

    addService : ApprovedMap -> ServiceSpec -> Core (Either FrontErr ApprovedMap)
    addService acc spec = do
      (mi, nm) <- mkName spec.serviceMod spec.serviceName
      Just (gd ** decl) <- resolveDeclaration world nm | Nothing => pure (Right acc)
      let False = elem (producerModule decl) userMods | True => pure (Right acc)
      let True  = producerModule decl == mi | False => pure (Right acc)
      Just nr <- pure (notRootMod decl) | Nothing => pure (Right acc)
      let abi = builtinExtSym spec.serviceSym
      let ForeignDef _ _ = gd.definition
        | _ => pure (Left (refuse RefForeign gd.location ("invalid service definition for " ++ show nm) "expected %foreign idris-llvm service"))
      Just abiPrf <- pure (checkTrue (serviceDeclOk world spec.serviceSym decl))
        | Nothing => pure (Left (refuse RefForeign gd.location ("service ABI/signature mismatch for " ++ show nm) ("expected idris-llvm:" ++ abi.name)))
      pure (insertUnique gd.location nm (producerKey decl, declarationName decl)
              (MkApprovedEntry _ (Service spec.serviceSym) (PermitService decl Refl nr spec.allowed abiPrf)) acc)

    parsePrimName : String -> Core (Maybe Name)
    parsePrimName s = do
      let parts = forget (split (== '.') s)
      case reverse parts of
        [] => pure Nothing
        (leafStr :: revMods) => do
          (_, nm) <- mkName (reverse revMods) leafStr
          pure (Just nm)

    addImport : ApprovedMap -> RustLeaf -> Core (Either FrontErr ApprovedMap)
    addImport acc leaf with (resolveImport imports leaf.symbol == Just leaf) proof resOk
      _ | False = pure (Left (refuse RefForeign EmptyFC ("unregistered Rust import leaf " ++ leaf.symbol) "ensure NativeBindings matches RustRegistry"))
      _ | True  = do
        Just nm <- parsePrimName leaf.primitive | Nothing => pure (Right acc)
        Just (gd ** decl) <- resolveDeclaration world nm | Nothing => pure (Right acc)
        let False = elem (producerModule decl) userMods | True => pure (Right acc)
        Just nr <- pure (notRootMod decl) | Nothing => pure (Right acc)
        let ExternDef _ = gd.definition
          | _ => pure (Left (refuse RefForeign gd.location ("invalid Rust import definition for " ++ show nm) "expected %extern declaration"))
        Just abiPrf <- pure (checkTrue (importDeclOk world leaf decl))
          | Nothing => pure (Left (refuse RefForeign gd.location ("Rust import signature mismatch for " ++ show nm) "regenerate bindings matching the Rust package ABI"))
        pure (insertUnique gd.location nm (producerKey decl, declarationName decl)
                (MkApprovedEntry _ (ImportLeaf leaf) (PermitImport decl Refl nr resOk abiPrf)) acc)

    addHook : ApprovedMap -> (Name, hook, HookPolicy) -> Core (Either FrontErr ApprovedMap)
    addHook acc (nm, h, policy) = do
      Just (gd ** decl) <- resolveDeclaration world nm | Nothing => pure (Right acc)
      case policy of
        RefusalHook =>
          pure (insertUnique gd.location nm (producerKey decl, declarationName decl)
                  (MkApprovedEntry _ (LibraryHook h) (PermitRefusalHook decl Refl)) acc)
        TrustedStdlibHook =>
          if elem (producerModule decl) userMods then pure (Right acc)
          else case (notRootMod decl, checkTrue (ownNamespace decl), checkTrue (isCallableDef gd.definition)) of
            (Just nr, Just ownNsPrf, Just callPrf) =>
              pure (insertUnique gd.location nm (producerKey decl, declarationName decl)
                      (MkApprovedEntry _ (LibraryHook h) (PermitStdlibHook decl Refl nr ownNsPrf callPrf)) acc)
            _ => pure (Right acc)

export
emitImport : Loc -> (imports : RustRegistry) -> {0 sources : Providers hook w imports} ->
             {0 decl : Declaration w gd} -> (leaf : RustLeaf) -> (0 allowed : Granted sources decl (ImportLeaf leaf)) ->
             List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitImport loc imports leaf _ = emitExternal loc imports (RustCall leaf.symbol) leaf.result

export
emitService : Loc -> {0 sources : Providers hook w imports} -> {0 decl : Declaration w gd} ->
              (sym : BuiltinSym) -> (0 allowed : Granted sources decl (Service sym)) ->
              List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitService loc sym _ = emitExternal loc noImports (BuiltinCall sym) (builtinExtSym sym).ret

export
emitAllocStmt : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitAllocStmt loc input ty b = case ty of
  TBuffer => allocate AllocBuffer
  TIORef _ => allocate AllocIORef
  _ => Left (badOperand loc ("unsupported allocation of " ++ show ty))
  where
    allocate : (k : AllocKind) -> {auto 0 one : allocArity k = 1} -> Either FrontErr (UOpId, FnBuilder)
    allocate k {one} = do
      ts <- atSite loc (operandTypes b [input])
      unless (allocTypesOk k ts ty) $
        Left (badOperand loc ("invalid allocation operand " ++ show ts ++ " for " ++ show ty))
      pure (emitStmt (InstAlloc k) ty [input] {arity = one} b)

access : Loc -> Binding (Either FrontErr (UOpId, FnBuilder))
access loc op ty ids b = do
  ts <- atSite loc (operandTypes b ids)
  Just _ <- pure (viewBufferAccess op ty (zip ts ids))
    | Nothing => Left (badOperand loc ("invalid " ++ show (instructionOp op) ++ " on " ++ show ts ++ " returning " ++ show ty))
  pure (emitStmt op ty ids b)

export
emitLoadRef : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitLoadRef loc ref b = do
  Just (TIORef ty) <- pure (tyOfNode b ref) | _ => Left (badOperand loc "expected a reference")
  access loc InstLoad ty [ref] b

export
emitExtent : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitExtent loc obj b = do
  unless (maybe False hasStoredExtent (tyOfNode b obj)) $
    Left (badOperand loc "expected a buffer or IO array with a stored extent")
  access loc InstLoad ti64 [obj] b

export
emitLoadBytes : Loc -> Ty -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitLoadBytes loc ty buf off = access loc InstLoad ty [buf, off]

export
emitStoreRef : Loc -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitStoreRef loc ref val = access loc InstStore TUnit [ref, val]

export
emitStoreBytes : Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitStoreBytes loc buf off val = access loc InstStore TUnit [buf, off, val]

||| A checked operation cannot carry its guarded offset into another region
||| or supply a different backing array for a subsequent store.
public export
data ArrayAccess = ReadSlot | WriteSlot UOpId | ExchangeSlot UOpId | SwapSlots UOpId

export
emitArrayAccess : Loc -> UOpId -> UOpId -> ArrayAccess -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitArrayAccess loc arr i op b = do
  Just (TIOArray ty) <- pure (tyOfNode b arr) | _ => Left (badOperand loc "expected an IO array")
  (len, b1) <- emitExtent loc arr b
  let check = \idx => emitGuardVal GuardInBounds CrashIndexOutOfBounds loc idx [len]
      load = \idx => access loc InstLoad ty [arr, idx]
      store = \idx, val => access loc InstStore TUnit [arr, idx, val]
  (x, b2) <- check i b1
  case op of
    ReadSlot => load x b2
    WriteSlot val => store x val b2
    ExchangeSlot val => access loc (InstExchange ScopeDevice CacheDefault) ty [arr, x, val] b2
    SwapSlots j => do
      (y, b3) <- check j b2
      (a, b4) <- load x b3
      (v, b5) <- load y b4
      (_, b6) <- store x v b5
      (_, b7) <- store y a b6
      Right (arr, b7)

export
emitApplyHandle : ClosHandle -> UOpId -> List UOpId -> FnBuilder -> Either RegionError (UOpId, FnBuilder)
emitApplyHandle h clos args b = do
  let ids = clos :: args
      expected = TClosure h.closId :: map Builtin.fst h.argParams
      ty = h.retTy
  checkOperands b ids expected ("closure application #" ++ show h.closId)
  pure (emitStmt InstApply ty ids b)

export
emitMemoForce : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, Ty, FnBuilder)
emitMemoForce loc thunk b = do
  Just (TMemo ty) <- pure (tyOfNode b thunk) | _ => Left (badOperand loc "force expects a delayed value")
  let (u, next) = emitStmt (InstMemoForce loc) ty [thunk] b
  pure (u, ty, next)

||| Whether leaving this region returns from the function. The body of a closure, a
||| thunk or an array yields to its own reader instead.
export
returnsFromFn : FnBuilder -> Bool
returnsFromFn b = go b.parents
  where
    go : Parents -> Bool
    go AtRoot = True
    go (InSub Arm _ outer) = go outer
    go (InSub (LambdaBody _ _) _ _) = False
    go (InSub (MemoBody _ _) _ _) = False
    go (InSub (ArrayBody _) _ _) = False

-- Closed, deterministic recipes for compiler-synthesized helper functions.
-- Moving these pure builders here lets `Accounted.DerivedSynth` verify that
-- the sealed `BuiltBody` was actually produced by its recipe (never an
-- arbitrary sealed graph).
public export
data UnionArmRecipe = UArmZero | UArmBig | UArmChild FnInfo | UArmFin Ty

public export
data SynthRecipe
  = RListToStr Loc CtorInfo CtorInfo
  | RStrUnpack Loc CtorInfo CtorInfo
  | RStrIsPrefixLoop Loc
  | RStrIsPrefix Loc FnInfo
  | RStrCharAt Loc
  | RArrIdx1D Loc CtorInfo Ty
  | RDecEq Loc Ty CtorInfo CtorInfo CtorInfo ClosHandle
  | RFinNarrowBig Loc CrashCause (Maybe Integer) Ty
  | RFinLive Loc Ty
  | RFinCrash Loc Ty
  | RFinStrengthenBound Loc CtorInfo CtorInfo Ty Ty Integer
  | RFinStrengthenDyn Loc CtorInfo CtorInfo Ty
  | RUnionFin Loc (List (CtorInfo, UnionArmRecipe))

||| Total check for `Front.Builder` emitters used by `buildSynthRecipe` and
||| `Accounted.DerivedSynth`.
export
switchArmE : FnBuilder -> (FnBuilder -> Either FrontErr RegionEnd) -> Either FrontErr (RegionId, FnBuilder)
switchArmE b0 f = f (enterArm b0) >>= \end => mapFst (ErrInternal (builderFnName (snd end)) . Misbuilt . show) (finishSubRegion end)

public export
boolToInt64 : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
boolToInt64 loc cond b0 =
  let (c1, b1) = emitConst (CBits W64 Signed 1) b0
      (c0, b2) = emitConst (CBits W64 Signed 0) b1
  in emitWhere loc cond c1 c0 b2

public export
emitIntToChar : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitIntToChar loc x b = emitCast loc CastNumNarrow TChar x b

public export
emitStrPutPart : Loc -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitStrPutPart loc bld val b0 = case tyOfNode b0 val of
  Just TStr  => append SymStrPutS
  Just TChar => append SymStrPutC
  Just TF64  => append SymStrPutD
  Just TBig  => append SymStrPutB
  Just (TInt _ s) => do
    (w64, b1) <- emitIntConvert loc W64 s val b0
    case s of
      Signed   => emitBuiltin loc SymStrPutI [bld, w64] b1
      Unsigned => emitBuiltin loc SymStrPutU [bld, w64] b1
  _ => Left (refuseAt RefType loc ("cannot format v" ++ show val) "supply a string, character or number")
  where
    append : (sym : BuiltinSym) -> {auto 0 nonService : isServiceSym sym = False} -> Either FrontErr (UOpId, FnBuilder)
    append sym {nonService} = emitBuiltin loc sym {nonService} [bld, val] b0

formatToStr : Loc -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
formatToStr loc pieces b0 = do
  let (bld0, b1) = emitBuilder b0
  (bld1, b2) <- foldlM (\(cur, b), u => emitStrPutPart loc cur u b) (bld0, b1) pieces
  emitBuiltin loc SymStrFreeze [bld1] b2

lowerCastPrim : FC -> PrimType -> PrimType -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCastPrim fc fromPt toPt x b =
  let loc = fcToLoc fc in
  case (classifyPrim fromPt, classifyPrim toPt) of
    (PCInt _ _, PCInt w s) => emitIntConvert loc w s x b
    (PCInt _ s, PCF64)     => emitCast loc (case s of Signed => CastSIToFP; Unsigned => CastUIToFP) TF64 x b
    (PCF64, PCInt w s)     => emitCast loc (case s of Signed => CastFPToSI; Unsigned => CastFPToUI) (TInt w s) x b
    (PCInt _ _, PCBig)     => emitCast loc CastNumWiden TBig x b
    (PCBig, PCInt w s)     => emitCast loc CastNumNarrow (TInt w s) x b
    (PCInt _ _, PCChar)    => emitIntToChar loc x b
    (PCChar, PCInt w s)    => do
      (u32, b1) <- emitCast loc CastBitcast (TInt W32 Unsigned) x b
      emitIntConvert loc w s u32 b1
    (PCChar, PCBig) => do
      (u32, b1) <- emitCast loc CastBitcast (TInt W32 Unsigned) x b
      emitCast loc CastNumWiden TBig u32 b1
    (PCBig, PCChar) => do
      (i64, b1) <- emitCast loc CastNumNarrow ti64 x b
      emitIntToChar loc i64 b1
    (PCF64, PCBig) => do
      (finX, b1) <- emitGuardVal GuardFinite CrashNonFiniteCast loc x [] b
      emitBuiltin loc SymBigFromDouble [finX] b1
    (PCBig, PCF64)       => emitBuiltin loc SymBigToDouble [x] b
    (PCStr, PCStr)       => Right (x, b)
    (PCInt _ _, PCStr)   => formatToStr loc [x] b
    (PCF64, PCStr)       => formatToStr loc [x] b
    (PCChar, PCStr)      => formatToStr loc [x] b
    (PCBig, PCStr)       => formatToStr loc [x] b
    (PCStr, PCInt w2 s2) => do
      (i64, b1) <- emitBuiltin loc SymStrToInt [x] b
      emitIntConvert loc w2 s2 i64 b1
    (PCStr, PCBig) => emitBuiltin loc SymBigFromStr [x] b
    (PCStr, PCF64) => emitBuiltin loc SymStrToDouble [x] b
    _ => Left (refuse RefPrimitive fc ("unsupported primitive cast from " ++ show fromPt ++ " to " ++ show toPt)
                 "convert through a supported scalar, integer, or string cast")

data CmpDir = CmpEq | CmpLt | CmpLe

pickCmp : AluOp -> AluOp -> AluOp -> CmpDir -> AluOp
pickCmp eq _ _ CmpEq = eq; pickCmp _ lt _ CmpLt = lt; pickCmp _ _ le CmpLe = le

lowerCmpPrim : FC -> CmpDir -> PrimType -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerCmpPrim fc dir pt a bnd b0 =
  let signedOp = pickCmp AluEq AluSLt AluSLe dir
      unsignedOp = pickCmp AluEq AluULt AluULe dir
      cmpZero = \ord, st => let (z, st1) = emitConst (CBits W32 Signed 0) st in cmp signedOp ord z st1 in
  case classifyPrim pt of
    PCInt _ Signed   => cmp signedOp a bnd b0
    PCInt _ Unsigned => cmp unsignedOp a bnd b0
    PCF64            => cmp (pickCmp AluFEq AluFLt AluFLe dir) a bnd b0
    PCChar => case dir of
      CmpEq => cmp AluEq a bnd b0
      _     => do
        (ua, b1) <- emitCast (fcToLoc fc) CastBitcast (TInt W32 Unsigned) a b0
        (ub, b2) <- emitCast (fcToLoc fc) CastBitcast (TInt W32 Unsigned) bnd b1
        cmp unsignedOp ua ub b2
    PCBig   => emitBuiltin (fcToLoc fc) SymBigCmp [a, bnd] b0 >>= uncurry cmpZero
    PCStr   => emitBuiltin (fcToLoc fc) SymStrCmp [a, bnd] b0 >>= uncurry cmpZero
    PCWorld => Left (refuse RefPrimitive fc "cannot compare %World values" "do not compare opaque world tokens")
  where
    cmp : AluOp -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
    cmp op x y b = emitPrimAlu (fcToLoc fc) op TBool [x, y] b >>= uncurry (boolToInt64 (fcToLoc fc))

data PrimSpec
  = PSNumArith PrimType AluOp AluOp (Maybe AluOp) PlainSym
  | PSNumUnary PrimType AluOp (Maybe AluOp) PlainSym
  | PSCmp CmpDir PrimType Bool
  | PSF64Unary AluOp
  | PSF64Bin AluOp
  | PSStr
  | PSCast PrimType PrimType
  | PSEscape Bool

classifyPrimFn : {k : Nat} -> PrimFn k -> PrimSpec
classifyPrimFn (Add pt)      = PSNumArith pt AluAdd AluAdd (Just AluFAdd) (plainSym SymBigAdd)
classifyPrimFn (Sub pt)      = PSNumArith pt AluSub AluSub (Just AluFSub) (plainSym SymBigSub)
classifyPrimFn (Mul pt)      = PSNumArith pt AluMul AluMul (Just AluFMul) (plainSym SymBigMul)
classifyPrimFn (Div pt)      = PSNumArith pt AluEuclidDiv AluUDiv (Just AluFDiv) (plainSym SymBigDiv)
classifyPrimFn (Mod pt)      = PSNumArith pt AluEuclidMod AluURem Nothing (plainSym SymBigMod)
classifyPrimFn (ShiftL pt)   = PSNumArith pt AluShlS AluShlU Nothing (plainSym SymBigShl)
classifyPrimFn (ShiftR pt)   = PSNumArith pt AluShrS AluShrU Nothing (plainSym SymBigShr)
classifyPrimFn (BAnd pt)     = PSNumArith pt AluAnd AluAnd Nothing (plainSym SymBigAnd)
classifyPrimFn (BOr pt)      = PSNumArith pt AluOr AluOr Nothing (plainSym SymBigOr)
classifyPrimFn (BXOr pt)     = PSNumArith pt AluXor AluXor Nothing (plainSym SymBigXor)
classifyPrimFn (Neg pt)      = PSNumUnary pt AluNeg (Just AluFNeg) (plainSym SymBigNeg)
classifyPrimFn (LT pt)       = PSCmp CmpLt pt False; classifyPrimFn (LTE pt) = PSCmp CmpLe pt False
classifyPrimFn (EQ pt)       = PSCmp CmpEq pt False; classifyPrimFn (GT pt)  = PSCmp CmpLt pt True
classifyPrimFn (GTE pt)      = PSCmp CmpLe pt True
classifyPrimFn DoubleExp     = PSF64Unary AluExp;    classifyPrimFn DoubleLog     = PSF64Unary AluLog
classifyPrimFn DoublePow     = PSF64Bin AluFPow;     classifyPrimFn DoubleSin     = PSF64Unary AluSin
classifyPrimFn DoubleCos     = PSF64Unary AluCos;    classifyPrimFn DoubleTan     = PSF64Unary AluTan
classifyPrimFn DoubleASin    = PSF64Unary AluASin;   classifyPrimFn DoubleACos    = PSF64Unary AluACos
classifyPrimFn DoubleATan    = PSF64Unary AluATan;   classifyPrimFn DoubleSqrt    = PSF64Unary AluSqrt
classifyPrimFn DoubleFloor   = PSF64Unary AluFloor;  classifyPrimFn DoubleCeiling = PSF64Unary AluCeil
classifyPrimFn (Cast a b)    = PSCast a b;           classifyPrimFn BelieveMe     = PSEscape True
classifyPrimFn Crash         = PSEscape False;       classifyPrimFn _             = PSStr

public export
primArgTys : {k : Nat} -> PrimFn k -> List Ty
primArgTys StrIndex  = [TStr, ti64];      primArgTys StrCons   = [TChar, TStr]
primArgTys StrAppend = [TStr, TStr];      primArgTys StrSubstr = [ti64, ti64, TStr]
primArgTys pfn = case classifyPrimFn pfn of
  PSNumArith pt _ _ _ _   => let t = primTypeToTy pt in [t, t]
  PSNumUnary pt _ _ _     => [primTypeToTy pt]
  PSCmp _ pt _            => let t = primTypeToTy pt in [t, t]
  PSF64Unary _            => [TF64]
  PSF64Bin _              => [TF64, TF64]
  PSStr                   => [TStr]
  PSCast a _              => [primTypeToTy a]
  PSEscape _              => []

||| Lower a fully-applied Idris `PrimFn` given its runtime UOp operands.
public export
lowerPrimValue : FC -> {arity : Nat} -> PrimFn arity -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
lowerPrimValue fc pfn args st = case (classifyPrimFn pfn, args) of
  (PSNumArith pt sOp uOp mFOp bigSym, [a, b]) => case classifyPrim pt of
    PCInt w s =>
      emitPrimAlu (fcToLoc fc) (case s of Signed => sOp; Unsigned => uOp) (TInt w s) [a, b] st
    PCF64 => maybe (Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use integral types"))
                   (\fop => emitPrimAlu (fcToLoc fc) fop TF64 [a, b] st) mFOp
    PCBig => do
      (d, st1) <- if aluRequiresNonZero sOp then emitGuardVal GuardNonZero CrashDivisionByZero (fcToLoc fc) b [] st
                                            else Right (b, st)
      emitBuiltin (fcToLoc fc) bigSym.rawSym {nonService = bigSym.nonService} [a, d] st1
    _     => Left (refuse RefPrimitive fc ("unsupported " ++ show pfn ++ " on " ++ show pt) "use numeric types")
  (PSNumUnary pt iOp mFOp bigSym, [a]) => case classifyPrim pt of
    PCInt w s => emitPrimAlu (fcToLoc fc) iOp (TInt w s) [a] st
    PCF64     => maybe (Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types"))
                       (\fop => emitPrimAlu (fcToLoc fc) fop TF64 [a] st) mFOp
    PCBig     => emitBuiltin (fcToLoc fc) bigSym.rawSym {nonService = bigSym.nonService} [a] st
    _         => Left (refuse RefPrimitive fc ("unsupported Neg on " ++ show pt) "use numeric types")
  (PSCmp dir pt swap, [a, b]) => if swap then lowerCmpPrim fc dir pt b a st else lowerCmpPrim fc dir pt a b st
  (PSF64Unary aop, [x])       => emitPrimAlu (fcToLoc fc) aop TF64 [x] st
  (PSF64Bin aop, [a, b])      => emitPrimAlu (fcToLoc fc) aop TF64 [a, b] st
  (PSCast a b, [x])           => lowerCastPrim fc a b x st
  (PSEscape True, _)          => Left (refuse RefEscapeHatch fc "prim__believe_me is forbidden in the strict subset"
                                   "remove believe_me and express the conversion with well-typed values")
  (PSEscape False, _)         => Left (refuse RefEscapeHatch fc "prim__crash is forbidden as a value expression"
                                   "use total definitions or trusted library crash wrappers")
  (PSStr, _) => case (pfn, args) of
    (StrLength, [s]) => emitBuiltin (fcToLoc fc) SymStrLength [s] st
    (StrHead, [s])   => do
      (ne, st1) <- emitGuardVal GuardNonEmpty CrashHeadOfEmptyString (fcToLoc fc) s [] st
      emitBuiltin (fcToLoc fc) SymStrHead [ne] st1
    (StrTail, [s])   => do
      (ne, st1) <- emitGuardVal GuardNonEmpty CrashTailOfEmptyString (fcToLoc fc) s [] st
      emitBuiltin (fcToLoc fc) SymStrTail [ne] st1
    (StrIndex, [s, i]) => do
      (len, st1) <- emitBuiltin (fcToLoc fc) SymStrLength [s] st
      (okI, st2) <- emitGuardVal GuardInBounds CrashStringIndexOutOfRange (fcToLoc fc) i [len] st1
      emitBuiltin (fcToLoc fc) SymStrIndex [s, okI] st2
    (StrCons, [c, s])          => formatToStr (fcToLoc fc) [c, s] st
    (StrAppend, [a, b])        => emitBuiltin (fcToLoc fc) SymStrConcat [a, b] st
    (StrReverse, [s])          => emitBuiltin (fcToLoc fc) SymStrReverse [s] st
    (StrSubstr, [off, len, s]) => emitBuiltin (fcToLoc fc) SymStrSubstr [s, off, len] st
    _ => Left (refuse RefPrimitive fc ("primitive " ++ show pfn ++ " received unexpected arity " ++ show (length args))
                 "ensure primitive calls are fully applied")
  _ => Left (refuse RefPrimitive fc ("primitive " ++ show pfn ++ " received unexpected arity " ++ show (length args))
               "ensure primitive calls are fully applied")

||| Closed pure emitter algebra for non-service runtime hooks.
public export
data HookOp
  = OpBuiltin PlainSym
  | OpConst ConstVal
  | OpDirEntryError
  | OpGetChar
  | OpExit
  | OpOsClockValid
  | OpOsClockPart AluOp
  | OpNewArray Ty
  | OpArrayRead
  | OpArrayMut (UOpId -> ArrayAccess)
  | OpArraySwap
  | OpNewIORef Ty
  | OpReadIORef
  | OpWriteIORef
  | OpIsNullHandle
  | OpIdentity
  | OpExtent
  | OpBufNew
  | OpBufGet BufScalarKind
  | OpBufSet BufScalarKind
  | OpBufCopy
  | OpBufSetString
  | OpBufGetString
  | OpBufFileIO PlainSym
  | OpNatCmpZero AluOp
  | OpNatMinus
  | OpNatCmp CtorInfo CtorInfo CtorInfo
  | OpNatDivMod PlainSym

bufCheckRangeB : Loc -> UOpId -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
bufCheckRangeB loc bu off len b0 = do
  (sz, b1) <- emitExtent loc bu b0
  emitGuardVal GuardInRange CrashByteRangeOutsideBuffer loc off [len, sz] b1

bufCheckFixedB : Loc -> UOpId -> UOpId -> Integer -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
bufCheckFixedB loc bu off nBytes b0 =
  let (cnt, b1) = emitConst (CBits W64 Signed nBytes) b0
  in bufCheckRangeB loc bu off cnt b1

natCmpZeroB : Loc -> AluOp -> UOpId -> UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
natCmpZeroB loc op a b s = do
  (ord, s1) <- emitBuiltin loc SymBigCmp [a, b] s
  let (z, s2) = emitConst (CBits W32 Signed 0) s1
  emitPrimAlu loc op TBool [ord, z] s2

export
emitHookOp : Loc -> HookOp -> List UOpId -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitHookOp loc op args b = case (op, args) of
  (OpBuiltin sym, us) => emitBuiltin loc sym.rawSym {nonService = sym.nonService} us b
  (OpConst cv, _) => Right (emitConst cv b)
  (OpDirEntryError, [_]) => emitBuiltin loc SymIoErrno [] b
  (OpGetChar, []) => emitBuiltin loc SymIoGetByte [] b >>= uncurry (emitIntToChar loc)
  (OpExit, [code]) => do
    (okC, b1) <- emitGuardVal GuardFitsByte CrashExitStatusOutOfRange loc code [] b
    (u8, b2) <- emitCast loc CastTrunc (TInt W8 Unsigned) okC b1
    emitBuiltin loc SymExit [u8] b2
  (OpOsClockValid, [clk]) => do
    let (z, ba) = emitConst (CBits W64 Signed 0) b
    (ge, bb) <- emitPrimAlu loc AluSLe TBool [z, clk] ba
    boolToInt64 loc ge bb
  (OpOsClockPart alu, [clk]) => do
    let (bil, ba) = emitConst (CBits W64 Signed 1000000000) b
    (v, bb) <- emitPrimAlu loc alu ti64 [clk, bil] ba
    emitIntConvert loc W64 Unsigned v bb
  (OpNewArray elTy, [len, def]) => emitArrayRepeat loc elTy len def b
  (OpArrayRead, [arr, idx]) => emitArrayAccess loc arr idx ReadSlot b
  (OpArrayMut mk, [arr, idx, val]) => emitArrayAccess loc arr idx (mk val) b
  (OpArraySwap, [arr, i, j]) => emitArrayAccess loc arr i (SwapSlots j) b
  (OpNewIORef elTy, [val]) => emitAllocStmt loc val (TIORef elTy) b
  (OpReadIORef, [ref]) => emitLoadRef loc ref b
  (OpWriteIORef, [ref, val]) => emitStoreRef loc ref val b
  (OpIsNullHandle, [h]) => do
    let (nh, b1) = emitConst (CBits W64 Signed (-1)) b
    (eq, b2) <- emitPrimAlu loc AluEq TBool [h, nh] b1
    boolToInt64 loc eq b2
  (OpIdentity, [x]) => Right (x, b)
  (OpExtent, [bu]) => emitExtent loc bu b
  (OpBufNew, [s]) => emitAllocStmt loc s TBuffer b
  (OpBufGet k, [bu, off]) => do
    let rawTy = case k of BSByte => TInt W8 Unsigned; _ => bufScalarTy k
    (okO, ba) <- bufCheckFixedB loc bu off (cast (bufScalarBytes k)) b
    (val, bb) <- emitLoadBytes loc rawTy bu okO ba
    case k of BSByte => emitIntConvert loc W64 Signed val bb; _ => Right (val, bb)
  (OpBufSet k, [bu, off, vu]) => do
    (okO, ba) <- bufCheckFixedB loc bu off (cast (bufScalarBytes k)) b
    (stV, bb) <- case k of BSByte => emitIntConvert loc W8 Unsigned vu ba; _ => Right (vu, ba)
    emitStoreBytes loc bu okO stV bb
  (OpBufCopy, [su, so, ln, du, dOff]) => do
    (okSo, ba) <- bufCheckRangeB loc su so ln b
    (okDo, bb) <- bufCheckRangeB loc du dOff ln ba
    emitBuiltin loc SymIoBufferCopy [su, okSo, ln, du, okDo] bb
  (OpBufSetString, [bu, off, su]) => do
    (blen, ba) <- emitBuiltin loc SymStrBytesLength [su] b
    (okO, bb) <- bufCheckRangeB loc bu off blen ba
    emitBuiltin loc SymIoBufferSetString [bu, okO, su] bb
  (OpBufGetString, [bu, off, ln]) => do
    (okO, ba) <- bufCheckRangeB loc bu off ln b
    emitBuiltin loc SymIoBufferGetString [bu, okO, ln] ba
  (OpBufFileIO sym, [hu, bu, off, mu]) => do
    (okO, ba) <- bufCheckRangeB loc bu off mu b
    emitBuiltin loc sym.rawSym {nonService = sym.nonService} [hu, bu, okO, mu] ba
  (OpNatCmpZero alu, [x, y]) => natCmpZeroB loc alu x y b
  (OpNatMinus, [x, y]) => do
    (d, b1) <- emitBuiltin loc SymBigSub [x, y] b
    emitBuiltin loc SymNatFromBig [d] b1
  (OpNatCmp cLT cEQ cGT, [x, y]) => do
    (ord, s1) <- emitBuiltin loc SymBigCmp [x, y] b
    let (z32, s2) = emitConst (CBits W32 Signed 0) s1
    (isLt, s3) <- emitPrimAlu loc AluSLt TBool [ord, z32] s2
    (isEq, s4) <- emitPrimAlu loc AluEq TBool [ord, z32] s3
    (ltU, s5) <- emitCon loc cLT [] s4
    (eqU, s6) <- emitCon loc cEQ [] s5
    (gtU, s7) <- emitCon loc cGT [] s6
    (eg, s8) <- emitWhere loc isEq eqU gtU s7
    emitWhere loc isLt ltU eg s8
  (OpNatDivMod sym, [x, y]) => do
    (d, s1) <- emitGuardVal GuardNonZero CrashPremiseFalse loc y [] b
    emitBuiltin loc sym.rawSym {nonService = sym.nonService} [x, d] s1
  _ => Left (badOperand loc "hook op operand mismatch")

lowBitsB : Loc -> UOpId -> FnBuilder -> Either FrontErr (UOpId, UOpId, FnBuilder)
lowBitsB loc x b0 = do
  let (mask, b1) = emitConst (CBits W64 Unsigned (pow2Width W64 `div` 4 - 1)) b0
  (raw, b2) <- emitCast loc CastNumNarrow (TInt W64 Unsigned) x b1
  (low, b3) <- emitPrimAlu loc AluAnd (TInt W64 Unsigned) [raw, mask] b2
  (back, b4) <- emitCast loc CastNumWiden TBig low b3
  (whole, b5) <- natCmpZeroB loc AluEq x back b4
  Right (low, whole, b5)

export
emitFinToI64 : Loc -> UOpId -> Ty -> FnBuilder -> Either FrontErr (UOpId, FnBuilder)
emitFinToI64 _   _ TUnit b0 = Right (emitConst (CBits W64 Signed 0) b0)
emitFinToI64 loc u TBig  b0 = do
  (low, whole, b1) <- lowBitsB loc u b0
  (raw, b2) <- emitCast loc CastBitcast ti64 low b1
  uncurry (emitWhere loc whole raw) (emitConst (CBits W64 Signed (pow2Width W64 `div` 4)) b2)
emitFinToI64 loc u ty    b0 = do
  fv <- emitFinUnwrap loc u ty b0
  emitCast loc (if fv.fvWidth == W64 then CastBitcast else CastZExt) ti64 fv.fvRaw fv.fvBuilder

FinChoiceB : Type
FinChoiceB = Either FrontErr (UOpId, FnBuilder -> Either FrontErr (UOpId, FnBuilder), FnBuilder)

narrowBelowB : Loc -> UOpId -> Maybe Integer -> Ty -> FnBuilder -> FinChoiceB
narrowBelowB loc x Nothing ty b0 = do
  (ok, b1) <- uncurry (\zero => natCmpZeroB loc AluSLe zero x) (emitConst (CBig 0) b0)
  Right (ok, \b => Right (if ty == TUnit then emitConst CUnit b else (x, b)), b1)
narrowBelowB loc x (Just below) ty b0 = do
  (raw, natural, under, b1) <- if below <= pow2Width W64 `div` 4
    then do
      (low, whole, b1) <- lowBitsB loc x b0
      (under, b2) <- uncurry (\lim => emitPrimAlu loc AluULt TBool [low, lim]) (emitConst (CBits W64 Unsigned below) b1)
      Right (low, whole, under, b2)
    else do
      (natural, b1) <- uncurry (\zero => natCmpZeroB loc AluSLe zero x) (emitConst (CBig 0) b0)
      (under, b2) <- uncurry (natCmpZeroB loc AluSLt x) (emitConst (CBig below) b1)
      (raw, b3) <- emitCast loc CastNumNarrow (TInt W64 Unsigned) x b2
      Right (raw, natural, under, b3)
  (fits, b2) <- emitWhere loc natural under natural b1
  Right (fits, \b => case ty of TBig => Right (x, b); TUnit => Right (emitConst CUnit b); _ => emitFinWrap loc raw below b MkFinBound ty, b2)

liveBelowB : Loc -> UOpId -> UOpId -> Ty -> FnBuilder -> FinChoiceB
liveBelowB loc n x ty b = do
  (under, b1) <- natCmpZeroB loc AluSLt x n b
  (fits, value, b2) <- narrowBelowB loc x (tyFinBound ty) ty b1
  (both, b3) <- emitWhere loc under fits under b2
  Right (both, value, b3)

branchGuardB : Loc -> CrashCause -> FinChoiceB -> Either FrontErr RegionEnd
branchGuardB loc cause choice = do
  (okB, onOk, b0) <- choice
  (okA, b1)  <- switchArmE b0 (\ba => map (\(u, bb) => (YieldValue u, bb)) (onOk ba))
  (badA, b2) <- switchArmE b1 (\bb => Right (CrashAt cause loc, bb))
  Right (BranchOn okB [(1, okA)] badA, b2)

branchMaybeB : Loc -> CtorInfo -> CtorInfo -> UOpId ->
               (FnBuilder -> Either FrontErr (UOpId, FnBuilder)) -> FnBuilder -> Either FrontErr RegionEnd
branchMaybeB loc cNothing cJust cond onJust b0 = do
  (yesA, b1) <- switchArmE b0 (\ba => onJust ba >>= \(v, ba1) => map (\(u, b2) => (YieldValue u, b2)) (emitCon loc cJust [v] ba1))
  (noA, b2)  <- switchArmE b1 (\bb => map (\(u, b3) => (YieldValue u, b3)) (emitCon loc cNothing [] bb))
  Right (BranchOn cond [(1, yesA)] noA, b2)

yieldB : Either FrontErr (UOpId, FnBuilder) -> Either FrontErr RegionEnd
yieldB = map (\(u, b) => (YieldValue u, b))

||| Pure total builder for every deterministic compiler-synthesized helper.
||| `Accounted.DerivedSynth` requires equality with `buildSynthRecipe`, so an
||| unrelated sealed body can never impersonate a synthesized helper.
export
buildSynthRecipe : SynthRecipe -> FnInfo -> Either FrontErr RegionEnd
buildSynthRecipe recipe info =
  let (pIds, b0) = initFnBuilder info in
  case (recipe, pIds) of
    (RListToStr loc _ cCons, [curL, curB]) => do
      (tagU, b1) <- emitTag loc curL b0
      (nilA, b2)  <- switchArmE b1 (yieldB . emitBuiltin loc SymStrFreeze [curB])
      (consA, b3) <- switchArmE b2 (\bb => do
        (hd, bb1) <- emitField loc cCons 0 curL bb
        (tl, bb2) <- emitField loc cCons 1 curL bb1
        (cb', bb3) <- emitStrPutPart loc curB hd bb2
        Right (TailTo info [tl, cb'], bb3))
      (defA, b4)  <- switchArmE b3 (\bc => Right (CrashAt CrashNoClauseMatched loc, bc))
      Right (BranchOn tagU [(0, nilA), (1, consA)] defA, b4)
    (RStrUnpack loc cNil cCons, [sP, oP, nP]) => do
      (done, b1) <- emitPrimAlu loc AluSLe TBool [nP, oP] b0
      (doneA, b2) <- switchArmE b1 (yieldB . emitCon loc cNil [])
      (stepA, b3) <- switchArmE b2 (\bb => do
        (ch, bb1) <- emitBuiltin loc SymStrScalarAt [sP, oP] bb
        (st, bb2) <- emitBuiltin loc SymStrScalarBytes [ch] bb1
        (no, bb3) <- emitPrimAlu loc AluAdd ti64 [oP, st] bb2
        (tl, bb4) <- emitCall loc info [sP, no, nP] bb3
        yieldB (emitCon loc cCons [ch, tl] bb4))
      Right (BranchOn done [(1, doneA)] stepA, b3)
    (RStrIsPrefixLoop loc, [pP, sP, oP, nP]) => do
      (done, b1) <- emitPrimAlu loc AluSLe TBool [nP, oP] b0
      (doneA, b2) <- switchArmE b1 (\ba => let (tU, ba1) = emitConst (CBool True) ba in Right (YieldValue tU, ba1))
      (stepA, b3) <- switchArmE b2 (\bb => do
        (cp, bb1) <- emitBuiltin loc SymStrScalarAt [pP, oP] bb
        (cs, bb2) <- emitBuiltin loc SymStrScalarAt [sP, oP] bb1
        (eq, bb3) <- emitPrimAlu loc AluEq TBool [cp, cs] bb2
        (neA, bb4) <- switchArmE bb3 (\bc => let (fU, bc1) = emitConst (CBool False) bc in Right (YieldValue fU, bc1))
        (eqA, bb5) <- switchArmE bb4 (\bd => do
          (st, bd1) <- emitBuiltin loc SymStrScalarBytes [cp] bd
          (no, bd2) <- emitPrimAlu loc AluAdd ti64 [oP, st] bd1
          Right (TailTo info [pP, sP, no, nP], bd2))
        Right (BranchOn eq [(1, eqA)] neA, bb5))
      Right (BranchOn done [(1, doneA)] stepA, b3)
    (RStrIsPrefix loc loopInfo, [pP, sP]) => do
      (pLen, b1) <- emitBuiltin loc SymStrBytesLength [pP] b0
      (sLen, b2) <- emitBuiltin loc SymStrBytesLength [sP] b1
      (fits, b3) <- emitPrimAlu loc AluSLe TBool [pLen, sLen] b2
      (okA, b4) <- switchArmE b3 (\ba => let (z0, ba1) = emitConst (CBits W64 Signed 0) ba in Right (TailTo loopInfo [pP, sP, z0, pLen], ba1))
      (noA, b5) <- switchArmE b4 (\bb => let (fU, bb1) = emitConst (CBool False) bb in Right (YieldValue fU, bb1))
      Right (BranchOn fits [(1, okA)] noA, b5)
    (RStrCharAt loc, [sP, iP]) => do
      (nU, b1)  <- emitBuiltin loc SymStrLength [sP] b0
      (iu, b2)  <- emitCast loc CastBitcast (TInt W64 Unsigned) iP b1
      (nu, b3)  <- emitCast loc CastBitcast (TInt W64 Unsigned) nU b2
      (okB, b4) <- emitPrimAlu loc AluULt TBool [iu, nu] b3
      (okA, b5) <- switchArmE b4 (yieldB . emitBuiltin loc SymStrIndex [sP, iP])
      (noA, b6) <- switchArmE b5 (\ba => let (nul, ba1) = emitConst (CChar '\0') ba in Right (YieldValue nul, ba1))
      Right (BranchOn okB [(1, okA)] noA, b6)
    (RArrIdx1D loc cSto jTy, [arrP, jP]) => do
      (tg, b1) <- emitTag loc arrP b0
      (stoA, b2) <- switchArmE b1 (\ba => do
        (sl, ba1) <- emitField loc cSto 1 arrP ba
        (off, ba2) <- emitFinToI64 loc jP jTy ba1
        (v, ba3) <- emitArrayAccess loc sl off ReadSlot ba2
        Right (YieldValue v, ba3))
      (empA, b3) <- switchArmE b2 (\bb => Right (CrashAt CrashPremiseFalse loc, bb))
      Right (BranchOn tg [(1, stoA)] empA, b3)
    (RDecEq loc argTy cEq cYes cNo noH, [aP, bP]) =>
      let mkYes : FnBuilder -> Either FrontErr (UOpId, FnBuilder)
          mkYes ba = do (r, ba1) <- emitCon loc cEq [] ba; emitCon loc cYes [r] ba1
      in case argTy of
        TUnit => yieldB (mkYes b0)
        _ => do
          (isEq, b1) <- if argTy == TBig then natCmpZeroB loc AluEq aP bP b0 else emitPrimAlu loc AluEq TBool [aP, bP] b0
          (yesA, b2) <- switchArmE b1 (yieldB . mkYes)
          (noA, b3)  <- switchArmE b2 (\bb => do
            (_, bl0) <- enterLambda loc noH [] bb
            (nl, bb2) <- finishBody loc (CrashAt CrashPremiseFalse loc, bl0)
            yieldB (emitCon loc cNo [nl] bb2))
          Right (BranchOn isEq [(1, yesA)] noA, b3)
    (RFinNarrowBig loc cause bound dstTy, [xP]) =>
      if maybe False (<= 0) bound then Right (CrashAt cause loc, b0)
      else branchGuardB loc cause (narrowBelowB loc xP bound dstTy b0)
    (RFinLive loc ty, [lim, val]) =>
      branchGuardB loc CrashPremiseFalse (liveBelowB loc lim val ty b0)
    (RFinCrash loc _, []) => Right (CrashAt CrashPremiseFalse loc, b0)
    (RFinStrengthenBound loc cNothing cJust srcTy dstTy bnd, [xP]) =>
      if bnd <= 0 then yieldB (emitCon loc cNothing [] b0)
      else let lim = maybe bnd (min bnd) (tyFinBound dstTy) in case srcTy of
        TBig => narrowBelowB loc xP (Just lim) dstTy b0 >>= \(okB, value, b1) => branchMaybeB loc cNothing cJust okB value b1
        _ => do
          fv <- emitFinUnwrap loc xP srcTy b0
          let (bndU, b2) = emitConst (CBits fv.fvWidth Unsigned lim) fv.fvBuilder
          (okB, b3) <- emitPrimAlu loc AluULt TBool [fv.fvRaw, bndU] b2
          branchMaybeB loc cNothing cJust okB (if dstTy == TBig then emitCast loc CastNumWiden TBig fv.fvRaw else \b => emitFinWrap loc fv.fvRaw lim b MkFinBound dstTy) b3
    (RFinStrengthenDyn loc cNothing cJust dstTy, [nP, xP]) =>
      liveBelowB loc nP xP dstTy b0 >>= \(fits, value, b1) => branchMaybeB loc cNothing cJust fits value b1
    (RUnionFin loc armSpecs, [cell]) => do
      (tag, b1) <- emitTag loc cell b0
      (arms, b2) <- buildUnionArms loc cell armSpecs b1
      (defA, b3) <- switchArmE b2 (\bc => Right (CrashAt CrashPremiseFalse loc, bc))
      Right (BranchOn tag arms defA, b3)
    _ => Left (ErrInternal info.mangledName Misfit)
  where
    buildUnionArms : Loc -> UOpId -> List (CtorInfo, UnionArmRecipe) -> FnBuilder ->
                     Either FrontErr (List (Integer, RegionId), FnBuilder)
    buildUnionArms _ _ [] b = Right ([], b)
    buildUnionArms loc cell ((ci, kind) :: rest) b = do
      (armR, b1) <- switchArmE b $ \ba => case kind of
        UArmZero => let (z, ba1) = emitConst (CBig 0) ba in Right (YieldValue z, ba1)
        UArmBig => map (\(u, ba1) => (YieldValue u, ba1)) (emitField loc ci 0 cell ba)
        UArmChild childFn => map (\(u, ba1) => (TailTo childFn [u], ba1)) (emitField loc ci 0 cell ba)
        UArmFin ty => do
          (u, ba1) <- emitField loc ci 0 cell ba
          fv <- emitFinUnwrap loc u ty ba1
          yieldB (emitCast loc CastNumWiden TBig fv.fvRaw fv.fvBuilder)
      (more, b2) <- buildUnionArms loc cell rest b1
      Right ((cast ci.ctorId, armR) :: more, b2)

-- One binding plan supplies both the ABI and the lexical environment.
-- Unbound slots must have been removed by projection before binding.
public export
data ParamClass
  = PStatic ClosedTerm
  | PUnbound
  | PStaticCap ClosedTerm (List Ty)
  | PErased
  | PRuntime Ty OwnershipMode (Maybe ClosedTerm)

public export
runtimeParams : List ParamClass -> List (Ty, OwnershipMode)
runtimeParams = concatMap (\case PRuntime t m _ => [(t, m)]; PStaticCap _ ts => map (, Owned) ts; _ => [])

takeExact : (ts : List Ty) -> List UOpId -> Maybe (List (UOpId, Ty), List UOpId)
takeExact [] us = Just ([], us)
takeExact (t :: ts) (u :: us) = mapFst ((u, t) ::) <$> takeExact ts us
takeExact (_ :: _) [] = Nothing

public export
bindFormals : List ParamClass -> List UOpId -> Maybe (List LocalVal)
bindFormals [] [] = Just []
bindFormals (PRuntime ty _ Nothing :: bs) (u :: us) = (VRuntime u ty ::) <$> bindFormals bs us
bindFormals (PRuntime ty _ (Just sh) :: bs) (u :: us) = (VRefined u ty sh ::) <$> bindFormals bs us
bindFormals (PStatic tm :: bs) us = (VStatic tm ::) <$> bindFormals bs us
bindFormals (PStaticCap tm cs :: bs) us = do
  (pairs, rest) <- takeExact cs us
  (VStaticCap tm pairs ::) <$> bindFormals bs rest
bindFormals (PErased :: bs) us = (VErased ::) <$> bindFormals bs us
bindFormals _ _ = Nothing

||| Convert an erased-position mask and projected `(UOpId, Ty)` pairs into
||| exact `LocalVal` bindings (`Nothing` on length/mask mismatch).
public export
maskToLocalVals : List Bool -> List (UOpId, Ty) -> Maybe (List LocalVal)
maskToLocalVals [] [] = Just []
maskToLocalVals (True :: es) ps = (VErased ::) <$> maskToLocalVals es ps
maskToLocalVals (False :: es) ((u, t) :: ps) = (VRuntime u t ::) <$> maskToLocalVals es ps
maskToLocalVals _ _ = Nothing

||| Witness tying `VStaticCap` lambda-peeling to the exact captured term and
||| runtime capture list (zero free `extEnv`/`bodyTm`).
public export
record PeeledOut where
  constructor MkPeeled
  0 pScope : Scope
  pEnv     : LocalEnv pScope
  pBody    : Term pScope
  pArgs    : List (Term pScope)

weakenTerm : {0 x : Name} -> {0 vs : Scope} -> Term vs -> Term (x :: vs)
weakenTerm = weaken

public export
data PeeledCaps : {0 vs : Scope} -> LocalEnv vs -> Term vs -> List (UOpId, Ty) -> List (Term vs) ->
                  PeeledOut -> Type where
  PeelNil  : PeeledCaps {vs} env body [] args (MkPeeled vs env body args)
  PeelCons : {0 vs : Scope} -> {0 x : Name} -> {0 env : LocalEnv vs} -> {0 sc : Term (x :: vs)} ->
             {0 fc, lfc : FC} -> {0 r : RigCount} -> {0 info : PiInfo (Term vs)} -> {0 dom : Term vs} ->
             {0 rest : List (UOpId, Ty)} -> {0 args : List (Term vs)} -> {0 u : UOpId} -> {0 t : Ty} -> {0 out : PeeledOut} ->
             PeeledCaps {vs = x :: vs} (LCons {x} (VRuntime u t) env) sc rest (map (weakenTerm {x} {vs}) args) out ->
             PeeledCaps {vs} env (Bind fc x (Lam lfc r info dom) sc) ((u, t) :: rest) args out

||| Peel captured lambdas with an erased `PeeledCaps` certificate. Refuses
||| non-empty `caps` against a non-`Lam` body so captures can never be dropped.
export
peelCapLamsProof : {0 vars : Scope} -> (lenv : LocalEnv vars) -> (tm : Term vars) ->
                   (caps : List (UOpId, Ty)) -> (args : List (Term vars)) ->
                   Maybe (out : PeeledOut ** PeeledCaps lenv tm caps args out)
peelCapLamsProof lenv tm [] args = Just (MkPeeled vars lenv tm args ** PeelNil)
peelCapLamsProof lenv (Bind _ x (Lam {}) sc) ((u, t) :: rest) args = do
  (out ** prf) <- peelCapLamsProof (LCons {x} (VRuntime u t) lenv) sc rest (map (weakenTerm {x} {vs=vars}) args)
  Just (out ** PeelCons prf)
peelCapLamsProof _ _ (_ :: _) _ = Nothing

||| One captured member of a polymorphic function family (single source of
||| truth shared by `Builder.PolyArm`, `State`, `Expr`, and `Lower`).
public export
record PolyMember where
  constructor MkPolyMember
  pmCtor   : CtorInfo
  pmCapTm  : ClosedTerm
  pmCapKey : List KeyNode
  pmFc     : FC

||| Exact parameter ABI for a polymorphic dispatch worker.
public export
polyParamTys : Nat -> Either ClosedTerm (Ty, OwnershipMode) -> List (Ty, OwnershipMode)
polyParamTys sid (Left _)         = [(TSum sid, Owned)]
polyParamTys sid (Right (dom, m)) = [(TSum sid, Owned), (dom, m)]

||| Sealed witness tying a sum-transport worker `FnInfo` to its exact checked
||| world, source sum ID, and destination sum ID. Constructible ONLY via
||| `sealSumTransport`.
export
data SumTransportFn : (0 w : CheckedWorld) -> (0 srcSid, dstSid : Nat) -> (0 info : FnInfo) -> Type where
  MkSumTransportFn : SumTransportFn w srcSid dstSid info

||| Shared member-indexed arm spine for polymorphic dispatch and sum transport.
||| `ArmsNil` matches ONLY the empty member/constructor list.
public export
data ArmSpine : (a -> FnBuilder -> FnBuilder -> (Integer, RegionId) -> Type) ->
                List a -> FnBuilder -> FnBuilder -> List (Integer, RegionId) -> Type where
  ArmsNil  : ArmSpine armP [] b b []
  ArmsCons : {0 b1, b2 : FnBuilder} ->
             (0 hd : armP x b b1 arm) ->
             (0 tl : ArmSpine armP xs b1 b2 rest) ->
             ArmSpine armP (x :: xs) b b2 (arm :: rest)

||| Sealed witness tying a reserved worker `FnInfo` to its exact checked
||| declaration, mode, parameter binding plan, and allocated `FnId`.
||| Constructible ONLY via `reserveWorker` or from a sealed `Specialized`.
export
data SpecializedRef : (0 w : CheckedWorld) -> {0 gd : GlobalDef} ->
                      (0 decl : Declaration w gd) -> (0 execIO : Bool) ->
                      (0 binds : List ParamClass) -> (0 info : FnInfo) -> Type where
  MkSpecRef : SpecializedRef w decl execIO binds info

public export
ReservedWorker : {0 w : CheckedWorld} -> {0 gd : GlobalDef} ->
                 Declaration w gd -> Bool -> List ParamClass -> Ty -> Type
ReservedWorker {w} decl io ps ret =
  Subset FnInfo (\i => (SpecializedRef w decl io ps i, i.retTy = ret, i.paramTys = runtimeParams ps))

hexDigit : Nat -> Char
hexDigit 0  = '0'
hexDigit 1  = '1'
hexDigit 2  = '2'
hexDigit 3  = '3'
hexDigit 4  = '4'
hexDigit 5  = '5'
hexDigit 6  = '6'
hexDigit 7  = '7'
hexDigit 8  = '8'
hexDigit 9  = '9'
hexDigit 10 = 'a'
hexDigit 11 = 'b'
hexDigit 12 = 'c'
hexDigit 13 = 'd'
hexDigit 14 = 'e'
hexDigit _  = 'f'

hexByte : Nat -> String
hexByte b = pack [hexDigit (divNatNZ b 16 SIsNonZero), hexDigit (modNatNZ b 16 SIsNonZero)]

hexCodePoint : Nat -> String
hexCodePoint n =
  if n < 0x80 then hexByte n
  else if n < 0x800 then
    hexByte (0xC0 + divNatNZ n 64 SIsNonZero) ++ hexByte (0x80 + modNatNZ n 64 SIsNonZero)
  else if n < 0x10000 then
    hexByte (0xE0 + divNatNZ n 4096 SIsNonZero)
      ++ hexByte (0x80 + modNatNZ (divNatNZ n 64 SIsNonZero) 64 SIsNonZero)
      ++ hexByte (0x80 + modNatNZ n 64 SIsNonZero)
  else
    hexByte (0xF0 + divNatNZ n 262144 SIsNonZero)
      ++ hexByte (0x80 + modNatNZ (divNatNZ n 4096 SIsNonZero) 64 SIsNonZero)
      ++ hexByte (0x80 + modNatNZ (divNatNZ n 64 SIsNonZero) 64 SIsNonZero)
      ++ hexByte (0x80 + modNatNZ n 64 SIsNonZero)

mangleIdentChar : Char -> String
mangleIdentChar '_' = "__"
mangleIdentChar c =
  let code = cast {to = Nat} (ord c) in
  if (code >= 48 && code <= 57) || (code >= 65 && code <= 90) || (code >= 97 && code <= 122)
    then singleton c
    else "_x" ++ hexCodePoint code ++ "_"

export
reserveWorker : {0 w : CheckedWorld} -> {0 gd : GlobalDef} ->
                (decl : Declaration w gd) -> (execIO : Bool) ->
                (ps : List ParamClass) -> (retTy : Ty) -> (start : Bound Functions) ->
                (ReservedWorker decl execIO ps retTy, Bound Functions)
reserveWorker decl execIO ps retTy start =
  let (fid, next) = allot start
      mangle = concatMap mangleIdentChar (unpack (show (declarationName decl)))
      name = "idr_" ++ mangle ++ (if execIO then "__io" else "") ++ "__f" ++ show fid
  in (Element (MkFnInfo fid name (runtimeParams ps) retTy) (MkSpecRef, Refl, Refl), next)

export
data CoercedVal : (0 b0 : FnBuilder) -> (0 srcU : UOpId) -> (0 srcTy : Ty) ->
                  (0 dstTy : Ty) -> (0 dstU : UOpId) -> (0 b1 : FnBuilder) -> Type where
  MkCoercedVal : CoercedVal b0 srcU srcTy dstTy dstU b1

export
checkTyEq : (b : FnBuilder) -> (u : UOpId) -> (ty : Ty) -> Maybe (tyOfNode b u = Just ty)
checkTyEq b u ty with (tyOfNode b u)
  _ | Nothing = Nothing
  _ | Just actual = case decEqTy actual ty of Yes Refl => Just Refl; No _ => Nothing

export
checkSameFn : (b1, b0 : FnBuilder) -> Maybe (builderFnId b1 = builderFnId b0)
checkSameFn b1 b0 = maybeEq (builderFnId b1) (builderFnId b0)

emitFieldsInArmGo : (loc : Loc) -> (ci : CtorInfo) -> (cell : UOpId) -> (b : FnBuilder) ->
                    (0 chkEq : checkCell loc ci cell (enterArm b) = Right ()) ->
                    (go : Subset (List (UOpId, Ty), FnBuilder) (\res => Equal (Builtin.snd res).parents (enterArm b).parents)) ->
                    (0 goEq : goFieldsP ci cell 0 ci.fieldTys (enterArm b) = go) ->
                    Either FrontErr (Subset (List (UOpId, Ty), FnBuilder) (\res =>
                      (emitFields loc ci cell (enterArm b) = Right res,
                       builderFnId (Builtin.snd res) = builderFnId b,
                       (Builtin.snd res).parents = (enterArm b).parents)))
emitFieldsInArmGo loc ci cell b chkEq (Element res sameParents) goEq = case checkSameFn (Builtin.snd res) b of
  Just sameFn => Right (Element res (emitFieldsEq loc ci cell (enterArm b) res sameParents chkEq goEq, sameFn, sameParents))
  Nothing => Left (badOperand loc "emitFields changed owning function")

export
ArmParents : FnBuilder -> FnBuilder -> Type
ArmParents child outer = child.parents = (enterArm outer).parents

||| Emit all constructor fields inside an opened arm, returning erased proofs
||| that `emitFields` produced `res` with unchanged function and region parent stack.
export
emitFieldsInArm : (loc : Loc) -> (ci : CtorInfo) -> (cell : UOpId) -> (b : FnBuilder) ->
                  Either FrontErr (Subset (List (UOpId, Ty), FnBuilder) (\res =>
                    (emitFields loc ci cell (enterArm b) = Right res,
                     builderFnId (Builtin.snd res) = builderFnId b,
                     ArmParents (Builtin.snd res) b)))
emitFieldsInArm loc ci cell b = case checkE (checkCell loc ci cell (enterArm b)) of
  Left err => Left err
  Right (Element () chkEq) =>
    emitFieldsInArmGo loc ci cell b chkEq (goFieldsP ci cell 0 ci.fieldTys (enterArm b)) Refl

||| Unwrap `let`/`plet` chains around an elaborator-inserted `Delay` (`ByElaborator`).
||| Explicit source `Delay` (`InSource`) keeps outer `let` bindings eager.
public export
unwrapDelayedLet : Term vars -> Maybe (Term vars)
unwrapDelayedLet (TDelay _ (MkDelaying _ ByElaborator) _ a) = Just a
unwrapDelayedLet (Bind bfc x b@(Let {}) sc)  = Bind bfc x b <$> unwrapDelayedLet sc
unwrapDelayedLet (Bind bfc x b@(PLet {}) sc) = Bind bfc x b <$> unwrapDelayedLet sc
unwrapDelayedLet _                           = Nothing

||| Lower a checked carrier-crossing application directly using a plain
||| operand lowerer — zero detached shadow tree.
export
lowerCrossing : {auto c : Ref Ctxt Defs} -> (m : CallDest) -> (args : List (Term vs)) ->
                Crossing w gd args -> (owner : Maybe Name) -> (fc : FC) -> (env : LocalEnv vs) -> (tgtTy : Ty) ->
                (b : FnBuilder) -> (Term vs -> FnBuilder -> Core (Either FrontErr (CallOut m))) ->
                Core (Either FrontErr (CallOut m))
lowerCrossing m args law owner fc env tgtTy b lower = do
  key <- application owner fc (symbols law) env args
  Right result <- lower (selected law) (reserve b)
    | Left err => pure (Left err)
  pure (discharge m args law fc env tgtTy b key result)
  where
    symbols : Crossing w gd args -> List Name
    symbols (Structural _ fn fam rep _ _ _) =
      [fn,fam,rep.eliminator,rep.sourceNil,rep.sourceCons.ctorName,rep.carrier.carrierNil,rep.carrier.carrierCons.ctorName]

-- Unified closed natural-number evaluator shared by `Builder` and `Lower`
-- (structurally recursive, zero fuel, zero downstream deps).
public export
evalClosedNat : Term vs -> Maybe Integer
evalClosedNat (Ref _ (DataCon _ _) dn) = case classifyDataCon dn of
  Just DCZ  => Just 0
  Just DCFZ => Just 0
  _         => Nothing
evalClosedNat (App _ (Ref _ (DataCon _ _) dn) x) = case classifyDataCon dn of
  Just DCS  => (+ 1) <$> evalClosedNat x
  Just DCFZ => Just 0
  _         => Nothing
evalClosedNat (App _ (App _ (Ref _ (DataCon _ _) dn) _) x) =
  if classifyDataCon dn == Just DCFS then (+ 1) <$> evalClosedNat x else Nothing
evalClosedNat (App _ (Ref _ Func fn) x) =
  case naturalOperationNamed fn of
    Just OfInteger => evalClosedNat x
    _              => Nothing
evalClosedNat (PrimVal _ (BI n)) = if n >= 0 then Just n else Nothing
evalClosedNat (As _ _ _ p)       = evalClosedNat p
evalClosedNat _                  = Nothing

public export
closedNatVal : ClosedTerm -> Maybe Nat
closedNatVal tm = cast <$> evalClosedNat tm

-- Pure, total constructor-specialization helpers local to `Builder`
-- (zero fuel, zero `Core.Normalise`, zero caller-chosen layout evidence).

||| Extract the positional erased-binder mask directly from a constructor's
||| `Pi` telescope (`isErased rig` for each `Pi` binder in source order).
public export
ctorErasedMask : Term vs -> List Bool
ctorErasedMask (Bind _ _ (Pi _ rig _ _) sc) = isErased rig :: ctorErasedMask sc
ctorErasedMask _ = []

||| Extract the rigid head descriptor of an application spine (`TyCon` or `DataCon`).
spineHeadDesc : Term vs -> Maybe (Either (Name, Nat) (Name, Int, Nat))
spineHeadDesc (As _ _ _ p)            = spineHeadDesc p
spineHeadDesc (App _ f _)             = spineHeadDesc f
spineHeadDesc (Ref _ (TyCon a) n)     = Just (Left (n, a))
spineHeadDesc (Ref _ (DataCon i a) n) = Just (Right (n, i, a))
spineHeadDesc _                       = Nothing

data Heads = SameHeads | DistinctHeads | OpenHeads

headsOf : Term vs -> Term ws -> Heads
headsOf f g = case (spineHeadDesc f, spineHeadDesc g) of
  (Just p, Just q) => if p == q then SameHeads else DistinctHeads
  _ => OpenHeads

-- Supplying a lambda's arguments preserves a rigid result head. An
-- unknown family, even under a binder, establishes no contradiction.
export
appliedFamily : Term vs -> Maybe Name
appliedFamily (Bind _ _ (Lam {}) sc) = appliedFamily sc
appliedFamily tm = case spineHeadDesc tm of
  Just (Left (n, _)) => Just n
  _ => Nothing

primitiveClash : PrimType -> Term vs -> Bool
primitiveClash c t = case spineHeadDesc t of
  Just (Left (n, _)) => isConstantType n /= Just c
  Just (Right _) => True
  Nothing => False

natLitConflict : Integer -> Term ws -> Bool
natLitConflict n (As _ _ _ p) = natLitConflict n p
natLitConflict n (PrimVal _ (BI m)) = n /= m
natLitConflict n (Ref _ (DataCon _ _) vn) =
  if n < 0 then False
  else case classifyDataCon vn of
    Just DCZ => n /= 0
    Just DCS => True
    _        => False
natLitConflict n (App _ (Ref _ (DataCon _ _) vn) vArg) =
  if n < 0 then False
  else case classifyDataCon vn of
    Just DCS => if n == 0 then True else natLitConflict (n - 1) vArg
    _        => False
natLitConflict _ _ = False

-- A syntactic clash can require a layout reduction without proving a GADT
-- arm dead. Only matching rigid heads license decomposition for exclusion.
data ClashUse = RequireReplay | ExcludeConstructor

clash : ClashUse -> Term vs -> Term ws -> Bool
clash d (As _ _ _ p) val = clash d p val
clash d pat (As _ _ _ v) = clash d pat v
clash _ (Erased _ _) _ = False
clash _ _ (Erased _ _) = False
clash d (TDelayed _ r a) (TDelayed _ s b) = r == s && clash d a b
clash d (Bind _ _ (Pi _ _ _ a) b) (Bind _ _ (Pi _ _ _ c) e) = clash d a c || clash d b e
clash _ (Bind _ _ (Pi {}) _) (Ref _ (DataCon _ _) _) = True
clash _ (Bind _ _ (Pi {}) _) (PrimVal {}) = True
clash _ (Bind _ _ (Pi {}) _) (TType {}) = True
clash RequireReplay (Bind _ _ (Lam {}) _) (Ref _ (TyCon _) _) = True
clash ExcludeConstructor (Bind _ _ (Lam {}) sc) (Ref _ (TyCon _) n) = maybe False (/= n) (appliedFamily sc)
clash ExcludeConstructor (Ref _ (TyCon _) n) (Bind _ _ (Lam {}) sc) = maybe False (/= n) (appliedFamily sc)
clash _ (Bind _ _ (Lam {}) _) (PrimVal {}) = True
clash d (App _ f a) (App _ g b) = case headsOf f g of
  DistinctHeads => True
  OpenHeads => case d of
    ExcludeConstructor => False
    RequireReplay => clash d f g || clash d a b
  SameHeads => clash d f g || clash d a b
clash d (App _ (Ref _ (DataCon _ _) pn) pArg) (PrimVal _ (BI n)) =
  if n < 0 then False
  else case classifyDataCon pn of
    Just DCS => if n == 0 then True else clash {ws = []} d pArg (PrimVal EmptyFC (BI (n - 1)))
    _        => False
clash _ (PrimVal _ (BI n)) val = natLitConflict n val
clash _ (PrimVal _ (Db _)) (PrimVal _ (Db _)) = False
clash _ (PrimVal _ c1) (PrimVal _ c2) = c1 /= c2
clash _ (Ref _ (DataCon _ _) _) (Bind _ _ (Pi {}) _) = True
clash _ (TType {}) (PrimVal _ (PrT _)) = True
clash _ (PrimVal _ (PrT _)) (TType {}) = True
clash _ (PrimVal _ (PrT c)) t = primitiveClash c t
clash _ t (PrimVal _ (PrT c)) = primitiveClash c t
clash _ (Ref _ (TyCon _) _) (PrimVal {}) = True
clash _ (PrimVal {}) (Ref _ (TyCon _) _) = True
clash _ (TType {}) (Ref _ (DataCon _ _) _) = True
clash _ (Ref _ (DataCon _ _) _) (TType {}) = True
clash _ p v = case headsOf p v of DistinctHeads => True; _ => False

public export
rigidConflict : Term vs -> Term ws -> Bool
rigidConflict = clash ExcludeConstructor

export
nominalConflict : Term vs -> Term ws -> Bool
nominalConflict = clash RequireReplay

||| Structurally total index binder matching between a constructor's `Pi`
||| telescope result spine and the specialized type arguments. Returns `Nothing`
||| ONLY on a genuine rigid conflict or inconsistent repeated binding.
public export
bindCtorIndices : ClosedTerm -> List ClosedTerm -> Maybe (IntMap ClosedTerm)
bindCtorIndices ctorTy tyArgs = peel 0 ctorTy
  where
    bindSlot : Int -> ClosedTerm -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)
    bindSlot key tm acc = case IntMap.lookup key acc of
      Nothing  => Just (IntMap.insert key tm acc)
      Just old => if termKey old == termKey tm then Just acc
                  else if rigidConflict old tm then Nothing
                  else Just (IntMap.insert key (Erased EmptyFC Placeholder) acc)

    meet : Nat -> Term vs -> ClosedTerm -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)
    meet _ _ (Erased _ _) acc = Just acc
    meet d (As _ _ _ p) val acc = meet d p val acc
    meet d pat (As _ _ _ v) acc = meet d pat v acc
    meet d (Local _ _ i _) val acc = maybe (Just acc) (\bp => bindSlot (cast bp) val acc) (binderPos d i)
    meet d (TDelayed _ r a) (TDelayed _ s b) acc = if r == s then meet d a b acc else Nothing
    meet d (App _ f a) (App _ g b) acc = case headsOf f g of
      DistinctHeads => Nothing
      SameHeads => meet d f g acc >>= meet d a b
      OpenHeads => Just acc
    meet d (App _ (Ref _ (DataCon _ _) pn) pArg) (PrimVal _ (BI n)) acc =
      if n < 0 then Just acc
      else case classifyDataCon pn of
        Just DCS => if n == 0 then Nothing else meet d pArg (PrimVal EmptyFC (BI (n - 1))) acc
        _        => Just acc
    meet _ pat val acc = if rigidConflict pat val then Nothing else Just acc

    matchSpine : Nat -> Term vs -> List ClosedTerm -> IntMap ClosedTerm -> Maybe (IntMap ClosedTerm)
    matchSpine d (As _ _ _ p) vs acc = matchSpine d p vs acc
    matchSpine d (App _ f a) (v :: vs) acc = matchSpine d f vs acc >>= meet d a v
    matchSpine _ (App _ _ _) []        _   = Nothing
    matchSpine _ (Ref _ (TyCon _) _) [] acc = Just acc
    matchSpine _ (Ref _ (TyCon _) _) _  _   = Nothing
    matchSpine _ _           []        acc = Just acc
    matchSpine _ _           _         _   = Nothing

    peel : Nat -> Term vs -> Maybe (IntMap ClosedTerm)
    peel d (Bind _ _ (Pi {}) sc) = peel (S d) sc
    peel d tm = matchSpine d tm (reverse tyArgs) IntMap.empty

||| Both the layout producer and its field evidence check arity even for phantom handle arguments.
public export
fixedDomainTy : SpecialTyCon -> Nat -> List ClosedTerm -> Maybe Ty
fixedDomainTy STUnit    0 []  = Just TUnit
fixedDomainTy STBool    0 []  = Just TBool
fixedDomainTy STNat     0 []  = Just TBig
fixedDomainTy STBuffer  0 []  = Just TBuffer
fixedDomainTy STOSClock 0 []  = Just (TInt W64 Signed)
fixedDomainTy STHandle  0 []  = Just (TInt W64 Signed)
fixedDomainTy STHandle  1 [_] = Just (TInt W64 Signed)
fixedDomainTy _ _ _           = Nothing

public export
domainPrimTy : ClosedTerm -> Maybe Ty
domainPrimTy tm = case unwindApp (stripWrap tm) of
  (PrimVal _ (PrT pt), []) => Just (primTypeToTy pt)
  (Ref _ (TyCon arity) tn, args) => case classifyTyConName tn of
    Just con => fixedDomainTy con arity args
    Nothing => case (arity, args) of
      (0, []) => primTypeToTy <$> isConstantType tn
      _ => Nothing
  _ => Nothing

public export
isFinLikeTy : Ty -> Bool
isFinLikeTy TUnit             = True
isFinLikeTy (TFin b)          = isValidFinBound b
isFinLikeTy (TInt _ Unsigned) = True
isFinLikeTy TBig              = True
isFinLikeTy _                 = False

public export
finStorage : Ty -> Bool
finStorage = isFinLikeTy

-- Check the mathematical value before converting it to the payload width.
public export
finLiteral : Ty -> Maybe Integer -> Integer -> Maybe ConstVal
finLiteral ty bound k = do
  guard (k >= 0 && maybe True (k <) bound && maybe True (k <) (tyFinBound ty))
  case ty of
    TUnit => Just CUnit
    TFin b => Just (CFin b (cast k))
    TInt w Unsigned => Just (CBits w Unsigned k)
    TBig => Just (CBig k)
    _ => Nothing

public export
isFinDomain : ClosedTerm -> Maybe (Maybe Integer)
isFinDomain tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [nTm]) =>
    if classifyTyConName tn == Just STFin then Just (cast <$> closedNatVal nTm) else Nothing
  _ => Nothing

public export
tyConHead : ClosedTerm -> Maybe (Name, List ClosedTerm)
tyConHead tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, args) => Just (tn, args)
  _ => Nothing

public export
containerHead : ClosedTerm -> Maybe (Bool, ClosedTerm)
containerHead tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [inner]) => case classifyTyConName tn of
    Just STArrayData => Just (False, inner)
    Just STMut       => Just (True, inner)
    _                => Nothing
  _ => Nothing

public export
ioHead : ClosedTerm -> Maybe ClosedTerm
ioHead tm = case unwindApp (stripWrap tm) of
  (Ref _ (TyCon _) tn, [inner]) => if classifyTyConName tn == Just STIO then Just inner else Nothing
  _ => Nothing

public export
isPiTerm : {0 vs : Scope} -> Term vs -> Bool
isPiTerm (Bind _ _ (Pi {}) _) = True
isPiTerm _ = False

public export
isTTypeTerm : ClosedTerm -> Bool
isTTypeTerm (TType _ _) = True
isTTypeTerm _ = False

public export
isNonErasedBound : IntMap ClosedTerm -> Nat -> Bool
isNonErasedBound bMap pos = case IntMap.lookup (cast pos) bMap of
  Just (Erased _ _) => False
  Just _            => True
  Nothing           => False

public export
isSingleCtorTCon : Def -> Maybe Name
isSingleCtorTCon (TCon _ _ _ fl _ (Just [dc]) _) = if fl.external then Nothing else Just dc
isSingleCtorTCon _ = Nothing

||| Return the instantiated domain of the `i`-th `Pi` binder in a constructor telescope.
public export
nthLiveFieldDomain : ClosedTerm -> List ClosedTerm -> Nat -> Maybe ClosedTerm
nthLiveFieldDomain cTy args target = go [] 0 cTy
  where
    go : SubstEnv vs [] -> Nat -> Term vs -> Maybe ClosedTerm
    go sub pos (Bind _ _ (Pi _ rig _ dom) sc) =
      if pos == target
        then if isErased rig then Nothing else Just (instantiateAll sub dom)
        else let v = fromMaybe (Erased EmptyFC Placeholder) (getAt pos args)
             in go (v :: sub) (S pos) sc
    go _ _ _ = Nothing

||| Extract `Equal lhs rhs` field types structurally from a constructor's `Pi`
||| telescope, closing earlier binder references via `bMap`.
public export
instCtorEqWitnesses : IntMap ClosedTerm -> ClosedTerm -> List (ClosedTerm, ClosedTerm)
instCtorEqWitnesses bMap = go 0 []
  where
    witness : SubstEnv vs [] -> Term vs -> Maybe (ClosedTerm, ClosedTerm)
    witness sub (App _ (App _ h lhs) rhs) = do
      (Ref _ nt (NS ns n), args) <- pure (unwindApp h) | _ => Nothing
      guard (ns == builtinNS && elem n [knownUN KEqual, knownUN KHomoEq, knownUN KHeteroEq])
      guard (case nt of TyCon _ => True; Func => True; _ => False)
      guard (case args of [_] => True; [_, _] => True; _ => False)
      Just (instantiateAll sub lhs, instantiateAll sub rhs)
    witness _ _ = Nothing

    go : Nat -> SubstEnv vs [] -> Term vs -> List (ClosedTerm, ClosedTerm)
    go pos sub (Bind _ _ (Pi _ rig _ dom) sc) =
      let v = fromMaybe (Erased EmptyFC Placeholder) (IntMap.lookup (cast pos) bMap)
          rest = go (S pos) (v :: sub) sc
      in if isErased rig then rest else maybe rest (:: rest) (witness sub dom)
    go _ _ _ = []

||| Single authenticated closed sum layout for a checked world, sum ID, type name,
||| specialized type arguments, and exact sequential constructor list.
||| Private constructor prevents caller-fabricated tags, duplicates, or permutations.
export
data SumLayout : (0 w : CheckedWorld) -> (0 sid : Nat) -> (0 tyName : Name) ->
                 (0 tyArgs : List ClosedTerm) -> (0 ctors : List CtorInfo) -> Type where
  MkSumLayout : SumLayout w sid tyName tyArgs ctors

||| Pairwise distinctness check for declaration constructor names.
public export
distinctNames : List Name -> Bool
distinctNames [] = True
distinctNames (n :: ns) = not (elem n ns) && distinctNames ns

data SumRegKind : (0 w : CheckedWorld) -> (0 sid : Nat) -> (0 tyName : Name) ->
                  (0 ctors : List CtorInfo) -> Type where
  NominalPending : (tyArgs : List ClosedTerm) -> SumRegKind w sid tyName []
  NominalSealed  : (tyArgs : List ClosedTerm) -> (0 layout : SumLayout w sid tyName tyArgs ctors) ->
                   SumRegKind w sid tyName ctors
  UnionSealed    : (arms : List CtorInfo) -> SumRegKind w sid tyName ctors
  PolyOpen       : (sigKey : ClosedTerm) -> SumRegKind w sid tyName ctors
  PolySealed     : (sigKey : ClosedTerm) -> SumRegKind w sid tyName ctors

public export
data PolySiteState
  = SiteUnbuilt FnInfo
  | SiteBuiltAt Nat FnInfo
  | SiteSealed FnInfo

record SumRegEntry (0 w : CheckedWorld) where
  constructor MkSumRegEntry
  entrySid   : Nat
  entryName  : Name
  entryCtors : List CtorInfo
  entryKind  : SumRegKind w entrySid entryName entryCtors

cmpTyList : List Ty -> List Ty -> Ordering
cmpTyList [] [] = EQ
cmpTyList [] (_ :: _) = LT
cmpTyList (_ :: _) [] = GT
cmpTyList (x :: xs) (y :: ys) = case cmpTy x y of EQ => cmpTyList xs ys; ord => ord

record UnionKey where
  constructor MkUnionKey
  ukName    : Name
  ukUniq    : List Ty
  ukNumeric : List Ty

Eq UnionKey where
  a == b = a.ukName == b.ukName && a.ukUniq == b.ukUniq && a.ukNumeric == b.ukNumeric

Ord UnionKey where
  compare a b = case compare a.ukName b.ukName of
    EQ => case cmpTyList a.ukUniq b.ukUniq of
      EQ => cmpTyList a.ukNumeric b.ukNumeric
      ord => ord
    ord => ord

||| Single authoritative sum-layout registry indexed by `CheckedWorld`.
||| Constructor `MkSumRegistry` is private: every nominal, union, and poly sum
||| ID and every `CtorInfo` is allocated and sealed exclusively here.
export
record SumRegistry (0 w : CheckedWorld) where
  constructor MkSumRegistry
  srNext    : Nat
  srNominal : SortedMap (Name, List (List KeyNode)) Nat
  srUnion   : SortedMap UnionKey Nat
  srPoly    : SortedMap (List KeyNode) Nat
  srEntries : IntMap (SumRegEntry w)

export
emptySumRegistry : SumRegistry w
emptySumRegistry = MkSumRegistry 0 SortedMap.empty SortedMap.empty SortedMap.empty IntMap.empty

export
registryNextSum : SumRegistry w -> Nat
registryNextSum = (.srNext)

||| A union keeps the actual arms that carry numbers, including child
||| unions. Their tags were assigned when this layout was made.
public export
data SumOrigin = Nominal (List ClosedTerm) | Union (List CtorInfo) | Functions ClosedTerm

||| Read-only sum metadata projected strictly from `SumRegistry`.
||| Constructor `MkSumInfo` is private to `Front.Builder`.
export
data SumInfo : Type where
  MkSumInfo : Nat -> Name -> List CtorInfo -> SumOrigin -> SumInfo

export
(.sumId) : SumInfo -> Nat
(.sumId) (MkSumInfo s _ _ _) = s

export
(.tyName) : SumInfo -> Name
(.tyName) (MkSumInfo _ n _ _) = n

export
(.ctors) : SumInfo -> List CtorInfo
(.ctors) (MkSumInfo _ _ c _) = c

export
(.origin) : SumInfo -> SumOrigin
(.origin) (MkSumInfo _ _ _ o) = o

export
(.isUnion) : SumInfo -> Bool
info.isUnion = case info.origin of Union _ => True; Nominal _ => False; Functions _ => False

export
numbers : SumInfo -> List CtorInfo
numbers (MkSumInfo _ _ _ (Union arms)) = arms
numbers _ = []

entryToSumInfo : SumRegEntry w -> SumInfo
entryToSumInfo (MkSumRegEntry sid nm []    (NominalPending tyArgs))  = MkSumInfo sid nm []    (Nominal tyArgs)
entryToSumInfo (MkSumRegEntry sid nm ctors (NominalSealed tyArgs _)) = MkSumInfo sid nm ctors (Nominal tyArgs)
entryToSumInfo (MkSumRegEntry sid nm ctors (UnionSealed arms))       = MkSumInfo sid nm ctors (Union arms)
entryToSumInfo (MkSumRegEntry sid nm ctors (PolyOpen sigKey))        = MkSumInfo sid nm ctors (Functions sigKey)
entryToSumInfo (MkSumRegEntry sid nm ctors (PolySealed sigKey))      = MkSumInfo sid nm ctors (Functions sigKey)

export
lookupSumInfoReg : Nat -> SumRegistry w -> Maybe SumInfo
lookupSumInfoReg sid reg = entryToSumInfo <$> IntMap.lookup (cast sid) reg.srEntries

export
sumInfosMap : SumRegistry w -> IntMap SumInfo
sumInfosMap reg = IntMap.fromList (map (\(k, e) => (k, entryToSumInfo e)) (IntMap.toList reg.srEntries))

export
lookupSumCtors : Nat -> SumRegistry w -> Maybe (List CtorInfo)
lookupSumCtors sid reg = (.entryCtors) <$> IntMap.lookup (cast sid) reg.srEntries

export
requireCtorReg : Loc -> SumRegistry w -> Nat -> Nat -> Either FrontErr CtorInfo
requireCtorReg loc reg sid cid =
  case lookupSumCtors sid reg >>= Data.List.find (\ci => ci.ctorId == cid) of
    Just ci => Right ci
    Nothing => Left (refuseAt RefType loc ("missing constructor " ++ show cid ++ " of sum#" ++ show sid)
                       "check the generated constructor layout")

||| Sealed proof that `info` was built from `recipe` via `buildSynthRecipe`
||| and sealed via `finishRoot` in `CheckedWorld` `w`. Constructible ONLY via
||| `sealSynthRecipeFn`.
export
data SynthFn : (0 w : CheckedWorld) -> (0 recipe : SynthRecipe) -> (0 info : FnInfo) -> Type where
  MkSynthFn : SynthFn w recipe info

public export
checkEqLoc : (a, b : Loc) -> Maybe (a = b)
checkEqLoc (MkLoc f1 l1 c1) (MkLoc f2 l2 c2) =
  case (decEq f1 f2, decEq l1 l2, decEq c1 c2) of
    (Yes Refl, Yes Refl, Yes Refl) => Just Refl
    _ => Nothing

public export
checkEqCrashCause : (a, b : CrashCause) -> Maybe (a = b)
checkEqCrashCause CrashDivisionByZero         CrashDivisionByZero         = Just Refl
checkEqCrashCause CrashIndexOutOfBounds       CrashIndexOutOfBounds       = Just Refl
checkEqCrashCause CrashStringIndexOutOfRange  CrashStringIndexOutOfRange  = Just Refl
checkEqCrashCause CrashHeadOfEmptyString      CrashHeadOfEmptyString      = Just Refl
checkEqCrashCause CrashTailOfEmptyString      CrashTailOfEmptyString      = Just Refl
checkEqCrashCause CrashByteRangeOutsideBuffer CrashByteRangeOutsideBuffer = Just Refl
checkEqCrashCause CrashNonFiniteCast          CrashNonFiniteCast          = Just Refl
checkEqCrashCause CrashNotAString             CrashNotAString             = Just Refl
checkEqCrashCause CrashNoClauseMatched        CrashNoClauseMatched        = Just Refl
checkEqCrashCause CrashSuspensionForcedItself CrashSuspensionForcedItself = Just Refl
checkEqCrashCause CrashExitStatusOutOfRange   CrashExitStatusOutOfRange   = Just Refl
checkEqCrashCause CrashPremiseFalse           CrashPremiseFalse           = Just Refl
checkEqCrashCause CrashUserMessage            CrashUserMessage            = Just Refl
checkEqCrashCause _                           _                           = Nothing

public export
checkEqFinRecipe : (a, b : SynthRecipe) -> Maybe (a = b)
checkEqFinRecipe (RFinNarrowBig l1 c1 m1 t1) (RFinNarrowBig l2 c2 m2 t2) = do
  Refl <- checkEqLoc l1 l2
  Refl <- checkEqCrashCause c1 c2
  Refl <- maybeEq m1 m2
  Yes Refl <- pure (decEqTy t1 t2) | No _ => Nothing
  Just Refl
checkEqFinRecipe (RFinCrash l1 t1) (RFinCrash l2 t2) = do
  Refl <- checkEqLoc l1 l2
  Yes Refl <- pure (decEqTy t1 t2) | No _ => Nothing
  Just Refl
checkEqFinRecipe (RFinLive l1 t1) (RFinLive l2 t2) = do
  Refl <- checkEqLoc l1 l2
  Yes Refl <- pure (decEqTy t1 t2) | No _ => Nothing
  Just Refl
checkEqFinRecipe _ _ = Nothing

public export
data DirectFin = FCKeep | FCUnitZeroLit ConstVal | FCFinBounded Integer

public export
data RecipeFin = FCBigGuard | FCBigToFin Integer | FCImpossibleCrash

||| The choice of emitter determines which operations it can receive.
public export
data FinCoercePlan = InlineFin DirectFin | InvokeFin RecipeFin

public export
planFinCoerce : Maybe Integer -> Ty -> Ty -> Maybe FinCoercePlan
planFinCoerce _         TBig  TBig  = Just (InvokeFin FCBigGuard)
planFinCoerce mDstBound TUnit expTy = case finLiteral expTy mDstBound 0 of
  Just CUnit => Just (InlineFin FCKeep)
  Just cv    => Just (InlineFin (FCUnitZeroLit cv))
  Nothing    => if finStorage expTy then Just (InvokeFin FCImpossibleCrash) else Nothing
planFinCoerce mDstBound TBig  expTy = case tyFinBound expTy of
  Just tyBnd => Just (InvokeFin (FCBigToFin (maybe tyBnd (min tyBnd) mDstBound)))
  Nothing    => Nothing
planFinCoerce mDstBound actTy expTy = case tyFinBound actTy of
  Nothing => Nothing
  Just srcBnd => case (if expTy == TBig then Just srcBnd else tyFinBound expTy) of
    Nothing => Nothing
    Just tyBnd =>
      let bnd = maybe tyBnd (min tyBnd) mDstBound in
      if bnd <= 0 then Just (InvokeFin FCImpossibleCrash)
      else if actTy == expTy && srcBnd <= bnd then Just (InlineFin FCKeep)
      else Just (InlineFin (FCFinBounded bnd))

public export
finCoerceRecipe : Loc -> CrashCause -> Maybe Integer -> Ty -> RecipeFin ->
                  (SynthRecipe, List (Ty, OwnershipMode), Ty)
finCoerceRecipe loc cause mDstBound _     FCBigGuard        = (RFinNarrowBig loc cause mDstBound TUnit, [(TBig, Borrow)], TUnit)
finCoerceRecipe loc cause _         expTy (FCBigToFin bnd)  = (RFinNarrowBig loc cause (Just bnd) expTy, [(TBig, Borrow)], expTy)
finCoerceRecipe loc _     _         expTy FCImpossibleCrash = (RFinCrash loc expTy, [], expTy)

export
coerceFinDirect : (loc : Loc) -> (mDstBound : Maybe Integer) -> (u : UOpId) ->
                  (actTy, expTy : Ty) -> (plan : DirectFin) -> (b0 : FnBuilder) ->
                  (0 srcOk : tyOfNode b0 u = Just actTy) ->
                  (0 planned : planFinCoerce mDstBound actTy expTy = Just (InlineFin plan)) ->
                  Either FrontErr (res : (UOpId, FnBuilder) ** CoercedVal b0 u actTy expTy (Builtin.fst res) (Builtin.snd res))
coerceFinDirect _   _ u _     _     FCKeep             b0 _ _ = Right ((u, b0) ** MkCoercedVal)
coerceFinDirect _   _ _ _     _     (FCUnitZeroLit cv) b0 _ _ = Right (emitConst cv b0 ** MkCoercedVal)
coerceFinDirect loc _ u actTy expTy (FCFinBounded bnd) b0 _ _ = do
  fv <- emitFinUnwrap loc u actTy b0
  (b2 ** prf) <- emitBelow loc fv.fvRaw fv.fvBound fv.fvBuilder fv.fvProof bnd
  res <- if expTy == TBig
         then emitCast loc CastNumWiden TBig fv.fvRaw b2
         else emitFinWrap loc fv.fvRaw (min fv.fvBound bnd) b2 prf expTy
  Right (res ** MkCoercedVal)

export
coerceFinRecipe : {0 w : CheckedWorld} -> {0 recipe : SynthRecipe} ->
                  {0 reqParams : List (Ty, OwnershipMode)} -> {0 reqRet : Ty} ->
                  (loc : Loc) -> (cause : CrashCause) -> (mDstBound : Maybe Integer) ->
                  (u : UOpId) -> (actTy, expTy : Ty) -> (plan : RecipeFin) ->
                  (info : FnInfo) -> (b0 : FnBuilder) ->
                  (0 srcOk : tyOfNode b0 u = Just actTy) ->
                  (0 planned : planFinCoerce mDstBound actTy expTy = Just (InvokeFin plan)) ->
                  (0 recOk : finCoerceRecipe loc cause mDstBound expTy plan = (recipe, reqParams, reqRet)) ->
                  (0 sf : SynthFn w recipe info) ->
                  (0 paramsOk : info.paramTys = reqParams) ->
                  (0 retOk : info.retTy = reqRet) ->
                  Either FrontErr (res : (UOpId, FnBuilder) ** CoercedVal b0 u actTy expTy (Builtin.fst res) (Builtin.snd res))
coerceFinRecipe loc _ _ u _ _ FCBigGuard        info b0 _ _ _     _ _ _ = map (\(_, b1) => ((u, b1) ** MkCoercedVal)) (emitCall loc info [u] b0)
coerceFinRecipe loc _ _ u _ _ (FCBigToFin _)    info b0 _ _ _     _ _ _ = map (\r => (r ** MkCoercedVal)) (emitCall loc info [u] b0)
coerceFinRecipe loc _ _ _ _ _ FCImpossibleCrash info b0 _ _ _     _ _ _ = map (\r => (r ** MkCoercedVal)) (emitCall loc info [] b0)

export
coerceFinLive : {0 w : CheckedWorld} ->
                (loc : Loc) -> (n, x : UOpId) -> (dstTy : Ty) -> (info : FnInfo) -> (b0 : FnBuilder) ->
                (0 limOk : tyOfNode b0 n = Just TBig) ->
                (0 valOk : tyOfNode b0 x = Just TBig) ->
                (0 dstOk : finStorage dstTy = True) ->
                (0 sf : SynthFn w (RFinLive loc dstTy) info) ->
                (0 paramsOk : info.paramTys = [(TBig, Borrow), (TBig, Owned)]) ->
                (0 retOk : info.retTy = dstTy) ->
                Either FrontErr (res : (UOpId, FnBuilder) ** CoercedVal b0 x TBig dstTy (Builtin.fst res) (Builtin.snd res))
coerceFinLive loc n x _ info b0 _ _ _ _ _ _ = map (\r => (r ** MkCoercedVal)) (emitCall loc info [n, x] b0)

public export
isPendingAt : SumRegistry w -> Nat -> Name -> List ClosedTerm -> Bool
isPendingAt reg sid tyName keyArgs = case IntMap.lookup (cast sid) reg.srEntries of
  Just (MkSumRegEntry esid nm _ (NominalPending pArgs)) =>
    esid == sid && nm == tyName && map termKey pArgs == map termKey keyArgs
  _ => False

export
nominalMatches : SumRegistry w -> Nat -> Name -> List ClosedTerm -> Bool
nominalMatches reg sid tn args = case IntMap.lookup (cast sid) reg.srEntries of
  Just (MkSumRegEntry _ nm _ (NominalPending ks)) => nm == tn && matches args ks
  Just (MkSumRegEntry _ nm _ (NominalSealed ks _)) => nm == tn && matches args ks
  _ => False
  where
    matches : List ClosedTerm -> List ClosedTerm -> Bool
    matches [] [] = True
    matches (a :: as) (k :: ks) = not (nominalConflict a k) && matches as ks
    matches _ _ = False

export
isPolySumIn : SumRegistry w -> Nat -> Bool
isPolySumIn reg sid = case IntMap.lookup (cast sid) reg.srEntries of
  Just (MkSumRegEntry _ _ _ (PolyOpen _))   => True
  Just (MkSumRegEntry _ _ _ (PolySealed _)) => True
  _ => False

export
unionMatches : SumRegistry w -> Nat -> Name -> List Ty -> Bool
unionMatches reg sid fName unionTys = case IntMap.lookup (cast sid) reg.srEntries of
  Just (MkSumRegEntry _ nm ctors (UnionSealed _)) =>
    exactNameEq nm fName && map (\ci => case ci.fieldTys of [t] => t; _ => TUnit) ctors == unionTys
  _ => False

public export
isCallableTy : SumRegistry w -> Ty -> Bool
isCallableTy _   (TClosure _) = True
isCallableTy reg (TSum sid)   = isPolySumIn reg sid
isCallableTy _   _            = False

-- An open argument must expose *every* case of the function, never a
-- default case chosen from an application containing an unknown variable.
public export
closedPatArg : Term vs -> ClosedTerm
closedPatArg tm = if NatSet.isEmpty (freeIndicesSet 0 tm) then close tm else Erased EmptyFC Placeholder
  where
    close : Term xs -> ClosedTerm
    close (Ref fc nt n) = Ref fc nt n
    close (PrimVal fc c) = PrimVal fc c
    close (TType fc u) = TType fc u
    close (App fc f a) = App fc (close f) (close a)
    close (As _ _ _ p) = close p
    close _ = Erased EmptyFC Placeholder

-- Keep the position of each result argument fixed relative to the
-- specialization. Non-function heads cannot justify an alias split.
public export
ctorAliasPairs : Term vs -> List ClosedTerm -> List (ClosedTerm, ClosedTerm)
ctorAliasPairs (Bind _ _ (Pi {}) sc) keys = ctorAliasPairs sc keys
ctorAliasPairs tm keys = zip (map project (snd (unwindApp (stripWrap tm)))) keys
  where
    project : Term xs -> ClosedTerm
    project pat = case unwindApp (stripWrap pat) of
      (Ref fc Func n, args) => apply fc (Ref fc Func n) (map closedPatArg args)
      _ => Erased EmptyFC Placeholder

||| Uninhabited for live constructors: genuine rigid conflict from `bindCtorIndices`,
||| instantiated `Equal` witness conflict, or rigid conflict on every syntactic leaf
||| of a declared pattern-matching function in `w`.
public export
data CtorConflict : (0 w : CheckedWorld) -> (0 cTy : ClosedTerm) -> (0 tyArgs : List ClosedTerm) -> Type where
  ConflictIndices   : {0 w : CheckedWorld} -> {0 cTy : ClosedTerm} -> {0 tyArgs : List ClosedTerm} ->
                      (0 clash : bindCtorIndices cTy tyArgs = Nothing) ->
                      CtorConflict w cTy tyArgs
  ConflictEqWitness : {0 w : CheckedWorld} -> {0 cTy : ClosedTerm} -> {0 tyArgs : List ClosedTerm} ->
                      {0 bMap : IntMap ClosedTerm} -> {0 lhs, rhs : ClosedTerm} ->
                      (0 boundOk : bindCtorIndices cTy tyArgs = Just bMap) ->
                      (0 hasEq : Elem (lhs, rhs) (instCtorEqWitnesses bMap cTy)) ->
                      (0 clash : rigidConflict lhs rhs = True) ->
                      CtorConflict w cTy tyArgs
  ConflictBranches : {0 lhs, rhs, first : ClosedTerm} -> {0 rest : List ClosedTerm} ->
                     (0 aligned : Elem (lhs, rhs) (ctorAliasPairs cTy tyArgs)) ->
                     (0 split : AliasUnion w lhs (first :: rest)) ->
                     (0 clash : all (\leaf => rigidConflict leaf rhs) (first :: rest) = True) ->
                     CtorConflict w cTy tyArgs

||| Proof-carrying nested sequence-to-`List` canonicalization. Every sequence
||| step demands a real `CertifiedSequence w (declarationHandle tdecl)`.
public export
data SeqCanon : (0 w : CheckedWorld) -> (0 raw : ClosedTerm) -> (0 canon : ClosedTerm) -> Type where
  SeqCanonId   : SeqCanon w t t
  SeqCanonSeq  : {0 fc : FC} -> {0 a, n, inner : ClosedTerm} -> {0 listTy : Name} ->
                 {0 tgd : GlobalDef} -> {0 tdecl : Declaration w tgd} ->
                 (0 hd : HeadDecl w raw [a, n] tdecl) ->
                 (0 seqRep : CertifiedSequence w (declarationHandle tdecl)) ->
                 (0 listOk : isExactListName listTy = True) ->
                 (0 nested : SeqCanon w a inner) ->
                 SeqCanon w raw (App fc (Ref fc (TyCon 1) listTy) inner)
  SeqCanonList : {0 fc : FC} -> {0 a, inner : ClosedTerm} ->
                 {0 lgd : GlobalDef} -> {0 ldecl : Declaration w lgd} ->
                 (0 hd : HeadDecl w raw [a] ldecl) ->
                 (0 isList : isListDecl ldecl = True) ->
                 (0 nested : SeqCanon w a inner) ->
                 SeqCanon w raw (App fc (Ref fc (TyCon 1) (declarationName ldecl)) inner)

||| Exact per-field type evidence binding a lowered UOp `Ty` directly to the
||| instantiated `Pi` binder domain of the checked constructor declaration.
||| Prevents swapped same-arity fields (`[TStr, TBig]` vs `[TBig, TStr]`).
public export
data FieldEvidence : (0 w : CheckedWorld) -> (0 reg : SumRegistry w) ->
                     (0 bMap : IntMap ClosedTerm) -> (0 pos : Nat) ->
                     (0 fDom : ClosedTerm) -> (0 fTy : Ty) -> Type where
  FieldPrim      : (0 ok : domainPrimTy fDom = Just fTy) ->
                   FieldEvidence w reg bMap pos fDom fTy
  FieldFin       : {0 mBound : Maybe Integer} ->
                   (0 isFin : isFinDomain fDom = Just mBound) ->
                   (0 ok : maybe (isFinLikeTy fTy) (\b => fTy == finTyForBound b) mBound = True) ->
                   FieldEvidence w reg bMap pos fDom fTy
  FieldSum       : {0 tn : Name} -> {0 args : List ClosedTerm} -> {0 sid : Nat} -> {0 canon : ClosedTerm} ->
                   (0 projected : SeqCanon w fDom canon) ->
                   (0 headOk : tyConHead canon = Just (tn, args)) ->
                   (0 regOk : nominalMatches reg sid tn args = True) ->
                   FieldEvidence w reg bMap pos fDom (TSum sid)
  FieldDelayed   : {0 dfc : FC} -> {0 r : LazyReason} -> {0 inner : ClosedTerm} -> {0 innerTy : Ty} ->
                   (0 isDel : stripWrap fDom = TDelayed dfc r inner) ->
                   (0 nested : FieldEvidence w reg bMap pos inner innerTy) ->
                   FieldEvidence w reg bMap pos fDom (TMemo innerTy)
  FieldContainer : {0 isRef : Bool} -> {0 inner : ClosedTerm} -> {0 innerTy : Ty} ->
                   (0 isCont : containerHead fDom = Just (isRef, inner)) ->
                   (0 nested : FieldEvidence w reg bMap pos inner innerTy) ->
                   FieldEvidence w reg bMap pos fDom (if isRef then TIORef innerTy else TIOArray innerTy)
  FieldIO        : {0 inner : ClosedTerm} -> {0 cid : Nat} -> {0 h : ClosHandle} -> {0 tbl : ClosTable} ->
                   (0 isIO : ioHead fDom = Just inner) ->
                   (0 clos : lookupClosHandle cid tbl = Just h) ->
                   (0 binderOk : h.closBinder = RuntimeBinder TUnit Owned) ->
                   (0 nested : FieldEvidence w reg bMap pos inner h.retTy) ->
                   FieldEvidence w reg bMap pos fDom (TClosure cid)
  FieldPi        : (0 isPi : isPiTerm (stripWrap fDom) = True) ->
                   (0 isCall : isCallableTy reg fTy = True) ->
                   FieldEvidence w reg bMap pos fDom fTy
  FieldType      : (0 isT : isTTypeTerm (stripWrap fDom) = True) ->
                   (0 bound : isNonErasedBound bMap pos = True) ->
                   FieldEvidence w reg bMap pos fDom TUnit
  FieldFuncAlias  : {0 reduced : ClosedTerm} ->
                    (0 step : AliasStep w fDom reduced) ->
                    (0 nested : FieldEvidence w reg bMap pos reduced fTy) ->
                    FieldEvidence w reg bMap pos fDom fTy
  FieldFuncCommon : {0 leaves : List ClosedTerm} ->
                    (0 uStep : AliasUnion w fDom leaves) ->
                    (0 nonEmpty : NonEmpty leaves) ->
                    (0 checks : All (\leaf => FieldEvidence w reg bMap pos leaf fTy) leaves) ->
                    FieldEvidence w reg bMap pos fDom fTy
  FieldFuncUnion  : {0 sid : Nat} -> {0 fName : Name} ->
                    {0 leaves : List ClosedTerm} -> {0 unionTys : List Ty} ->
                    (0 uStep : AliasUnion w fDom leaves) ->
                    (0 regOk : unionMatches reg sid fName unionTys = True) ->
                    (0 checks : All (\leaf => (t : Ty ** (Elem t unionTys, FieldEvidence w reg bMap pos leaf t))) leaves) ->
                    FieldEvidence w reg bMap pos fDom (TSum sid)
  FieldWrapper   : {0 dcon : Name} -> {0 args : List ClosedTerm} ->
                   {0 tgd, dgd : GlobalDef} -> {0 slot : Nat} -> {0 unwrapped : ClosedTerm} ->
                   (0 tdecl : Declaration w tgd) ->
                   (0 hd : HeadDecl w fDom args tdecl) ->
                   (0 single : isSingleCtorTCon tgd.definition = Just dcon) ->
                   (0 ddecl : Declaration w dgd) ->
                   (0 dcOk : NamedDecl w dcon ddecl) ->
                   (0 slotOk : nthLiveFieldDomain dgd.type args slot = Just unwrapped) ->
                   (0 nested : FieldEvidence w reg bMap pos unwrapped fTy) ->
                   FieldEvidence w reg bMap pos fDom fTy

||| Positional telescope walk matching every non-erased `Pi` binder of a
||| constructor's type to its exact `FieldEvidence` and lowered `Ty`.
public export
data TelescopeFields : (0 w : CheckedWorld) -> (0 reg : SumRegistry w) ->
                       (0 bMap : IntMap ClosedTerm) -> (0 pos : Nat) ->
                       {0 vs : Scope} -> (0 sub : SubstEnv vs []) ->
                       (0 tm : Term vs) -> (0 fTys : List Ty) -> Type where
  TFieldsDone  : (0 noMorePi : isPiTerm tm = False) ->
                 TelescopeFields w reg bMap pos sub tm []
  TFieldsSkip  : {0 x : Name} -> {0 bfc, pfc : FC} -> {0 rig : RigCount} -> {0 info : PiInfo (Term vs)} ->
                 {0 dom : Term vs} -> {0 sc : Term (x :: vs)} -> {0 rest : List Ty} ->
                 (0 erased : isErased rig = True) ->
                 (0 later : TelescopeFields w reg bMap (S pos) (fromMaybe (Erased EmptyFC Placeholder) (IntMap.lookup (cast pos) bMap) :: sub) sc rest) ->
                 TelescopeFields w reg bMap pos sub (Bind bfc x (Pi pfc rig info dom) sc) rest
  TFieldsLive  : {0 x : Name} -> {0 bfc, pfc : FC} -> {0 rig : RigCount} -> {0 info : PiInfo (Term vs)} ->
                 {0 dom : Term vs} -> {0 sc : Term (x :: vs)} -> {0 fTy : Ty} -> {0 rest : List Ty} ->
                 (0 live : isErased rig = False) ->
                 (0 here : FieldEvidence w reg bMap pos (instantiateAll sub dom) fTy) ->
                 (0 later : TelescopeFields w reg bMap (S pos) (fromMaybe (Erased EmptyFC Placeholder) (IntMap.lookup (cast pos) bMap) :: sub) sc rest) ->
                 TelescopeFields w reg bMap pos sub (Bind bfc x (Pi pfc rig info dom) sc) (fTy :: rest)

||| Checked evidence for one constructor of a nominal sum specialization.
||| Constructor erasure mask is derived from the declaration's checked spine; field types
||| are proved positionally by `TelescopeFields`; impossibility requires `CtorConflict`.
public export
data CtorEvidence : (0 w : CheckedWorld) -> (0 reg : SumRegistry w) ->
                    (0 keyArgs : List ClosedTerm) -> Name -> Type where
  CtorEvLive : {0 w : CheckedWorld} -> {0 reg : SumRegistry w} -> {0 keyArgs : List ClosedTerm} ->
               {0 dconName : Name} -> {0 cgd : GlobalDef} ->
               {0 ctag : Int} -> (car : Nat) -> {0 flag : Maybe (Bool, Nat)} ->
               {0 bMap : IntMap ClosedTerm} ->
               (0 cdecl : Declaration w cgd) ->
               (0 dcOk : NamedDecl w dconName cdecl) ->
               (0 isDCon : cgd.definition = DCon ctag car flag) ->
               {0 ty : ClosedTerm} -> (0 spine : declarationSpine w cdecl = ty) ->
               (erasedPos : List Bool) ->
               (0 maskEq : erasedPos = ctorErasedMask ty) ->
               (0 arityOk : length erasedPos = car) ->
               (0 boundOk : bindCtorIndices ty keyArgs = Just bMap) ->
               (fieldTys : List Ty) ->
               (0 fieldsOk : TelescopeFields w reg bMap 0 [] ty fieldTys) ->
               CtorEvidence w reg keyArgs dconName
  CtorEvImpossible : {0 w : CheckedWorld} -> {0 reg : SumRegistry w} -> {0 keyArgs : List ClosedTerm} ->
                     {0 dconName : Name} -> {0 cgd : GlobalDef} ->
                     {0 ctag : Int} -> (car : Nat) -> {0 flag : Maybe (Bool, Nat)} ->
                     (0 cdecl : Declaration w cgd) ->
                     (0 dcOk : NamedDecl w dconName cdecl) ->
                     (0 isDCon : cgd.definition = DCon ctag car flag) ->
                     {0 ty : ClosedTerm} -> (0 spine : declarationSpine w cdecl = ty) ->
                     (0 conflict : CtorConflict w ty keyArgs) ->
                     CtorEvidence w reg keyArgs dconName

||| Pending nominal sum reservation token. Private constructor guarantees
||| `finalizeNominalSum` can ONLY seal a sum reserved by `reserveNominalSum`
||| with monotonic `sid`, matching `world`, `decl`, `keyArgs`, and `dcons`.
export
data PendingNominalSum : (0 w : CheckedWorld) -> (0 sid : Nat) -> {0 gd : GlobalDef} ->
                         (0 decl : Declaration w gd) -> (0 keyArgs : List ClosedTerm) ->
                         (0 dcons : List Name) -> Type where
  MkPendingNominal : (pendId : Nat) -> (pendArgs : List ClosedTerm) -> PendingNominalSum w pendId decl pendArgs dcons

||| Reserve (or reuse) a nominal sum ID in `SumRegistry w`. Caller NEVER picks `sid`.
export
reserveNominalSum : {0 w : CheckedWorld} -> {0 gd : GlobalDef} ->
                    (reg : SumRegistry w) ->
                    (decl : Declaration w gd) ->
                    {0 ar : Nat} -> {0 paramPos, detPos : NatSet} ->
                    {0 flags : TypeFlags} -> {0 mut : List Name} -> {0 dcons : List Name} ->
                    {0 mdet : Maybe NatSet} ->
                    (0 isTCon : gd.definition = TCon ar paramPos detPos flags mut (Just dcons) mdet) ->
                    (0 closed : flags.external = False) ->
                    (0 uniq : distinctNames dcons = True) ->
                    (keyArgs : List ClosedTerm) ->
                    (0 arOk : length keyArgs = ar) ->
                    Either Nat (sid : Nat ** (SumRegistry w, PendingNominalSum w sid decl keyArgs dcons))
reserveNominalSum reg decl _ _ _ keyArgs _ =
  let tyName = declarationName decl
      key = (tyName, map termKey keyArgs) in
  case SortedMap.lookup key reg.srNominal of
    Just existing => Left existing
    Nothing =>
      let sid = reg.srNext
          entry = MkSumRegEntry sid tyName [] (NominalPending keyArgs)
          reg' = MkSumRegistry (S sid) (SortedMap.insert key sid reg.srNominal)
                               reg.srUnion reg.srPoly (IntMap.insert (cast sid) entry reg.srEntries)
      in Right (sid ** (reg', MkPendingNominal sid keyArgs))

buildEvCtors : (sid : Nat) -> (nextTag : Nat) -> {0 w : CheckedWorld} -> {0 reg : SumRegistry w} ->
               {0 keyArgs : List ClosedTerm} ->
               (dcons : List Name) -> All (CtorEvidence w reg keyArgs) dcons -> List CtorInfo
buildEvCtors _ _ [] [] = []
buildEvCtors sid nextTag (dc :: dcs) (CtorEvLive car _ _ _ _ erasedPos _ _ _ fts _ :: rest) =
  MkCtorInfo sid dc nextTag car erasedPos fts False :: buildEvCtors sid (S nextTag) dcs rest
buildEvCtors sid nextTag (dc :: dcs) (CtorEvImpossible car _ _ _ _ _ :: rest) =
  MkCtorInfo sid dc nextTag car [] [] True :: buildEvCtors sid (S nextTag) dcs rest

||| Finalize a reserved nominal sum by verifying every constructor against
||| `CtorEvidence`, deriving sequential tags `0, 1, ...` and `erasedPos`
||| inside `Builder`, and sealing the ONE `SumLayout` into `SumRegistry w`.
||| Requires `isPendingAt reg sid (declarationName decl) keyArgs = True`.
export
finalizeNominalSum : {0 w : CheckedWorld} -> {0 sid : Nat} -> {0 gd : GlobalDef} ->
                     {0 decl : Declaration w gd} -> {0 keyArgs : List ClosedTerm} ->
                     {0 dcons : List Name} ->
                     (reg : SumRegistry w) ->
                     (pend : PendingNominalSum w sid decl keyArgs dcons) ->
                     (decl' : Declaration w gd) ->
                     (0 stillPending : isPendingAt reg sid (declarationName decl') keyArgs = True) ->
                     (dconList : List Name) -> (0 sameDcons : dconList = dcons) ->
                     (specs : All (CtorEvidence w reg keyArgs) dcons) ->
                     (SumRegistry w, (ctors : List CtorInfo ** SumLayout w sid (declarationName decl') keyArgs ctors))
finalizeNominalSum reg (MkPendingNominal pid pArgs) decl' _ dconList sameDcons specs =
  let tyName = declarationName decl'
      cInfos = buildEvCtors pid 0 dconList (rewrite sameDcons in specs)
      entry = MkSumRegEntry pid tyName cInfos (NominalSealed pArgs MkSumLayout)
      reg' = MkSumRegistry reg.srNext reg.srNominal reg.srUnion reg.srPoly
                           (IntMap.insert (cast pid) entry reg.srEntries)
  in (reg', (cInfos ** MkSumLayout))

||| Allocate (or reuse) a closed union sum in `SumRegistry w`, constructing all
||| union arm `CtorInfo`s strictly inside `Front.Builder`.
export
registerUnionSum : SumRegistry w -> (tyName : Name) -> (uniq : List Ty) -> (numeric : List Ty) ->
                   (Nat, List CtorInfo, List CtorInfo, SumRegistry w)
registerUnionSum reg tyName uniq numeric =
  let key = MkUnionKey tyName uniq numeric in
  case SortedMap.lookup key reg.srUnion of
    Just sid =>
      let ctors = fromMaybe [] (lookupSumCtors sid reg)
          arms = case IntMap.lookup (cast sid) reg.srEntries of
            Just (MkSumRegEntry _ _ _ (UnionSealed as)) => as
            _ => []
      in (sid, ctors, arms, reg)
    Nothing =>
      let sid = reg.srNext
          mkC : Nat -> Ty -> CtorInfo
          mkC cid t = if t == TUnit then MkCtorInfo sid tyName cid 0 [] [] False
                      else MkCtorInfo sid tyName cid 1 [False] [t] False
          cInfos = zipWith mkC [0 .. length uniq] uniq
          arms = mapMaybe (\(t, ci) => toMaybe (elem t numeric) ci) (zip uniq cInfos)
          entry = MkSumRegEntry sid tyName cInfos (UnionSealed arms)
          reg' = MkSumRegistry (S sid) reg.srNominal (SortedMap.insert key sid reg.srUnion)
                               reg.srPoly (IntMap.insert (cast sid) entry reg.srEntries)
      in (sid, cInfos, arms, reg')

||| Allocate (or reuse) a polymorphic function sum in `SumRegistry w`.
export
registerPolySum : SumRegistry w -> (masked : ClosedTerm) -> (mkName : Nat -> Name) ->
                  (Either Nat (Nat, Name, SumRegistry w))
registerPolySum reg masked mkName =
  let key = termKey masked in
  case SortedMap.lookup key reg.srPoly of
    Just sid => Left sid
    Nothing =>
      let sid = reg.srNext
          nm = mkName sid
          entry = MkSumRegEntry sid nm [] (PolyOpen masked)
          reg' = { srNext    := S sid
                 , srPoly    $= SortedMap.insert key sid
                 , srEntries $= IntMap.insert (cast sid) entry } reg
      in Right (sid, nm, reg')

||| Append one sequential closure-capture constructor to a registered `PolyOpen`
||| sum inside `SumRegistry w` (no external `MkCtorInfo` construction).
export
addPolyMemberCtor : SumRegistry w -> (sid : Nat) -> (ctorName : Name) -> (capTys : List Ty) ->
                    Maybe (CtorInfo, List CtorInfo, SumRegistry w)
addPolyMemberCtor reg sid ctorName capTys = case IntMap.lookup (cast sid) reg.srEntries of
  Just (MkSumRegEntry esid nm ctors (PolyOpen masked)) =>
    let cid = length ctors
        newCtor = MkCtorInfo esid ctorName cid (length capTys) (replicate (length capTys) False) capTys False
        ctors' = ctors ++ [newCtor]
        entry' = MkSumRegEntry esid nm ctors' (PolyOpen masked)
        reg' = { srEntries $= IntMap.insert (cast esid) entry' } reg
    in Just (newCtor, ctors', reg')
  _ => Nothing

||| Seal a registered `PolyOpen` sum once all polymorphic dispatch sites are built.
export
sealPolySum : SumRegistry w -> (sid : Nat) -> Maybe (SumRegistry w)
sealPolySum reg sid = case IntMap.lookup (cast sid) reg.srEntries of
  Just (MkSumRegEntry esid nm ctors (PolyOpen masked)) =>
    let entry' = MkSumRegEntry esid nm ctors (PolySealed masked)
    in Just ({ srEntries $= IntMap.insert (cast esid) entry' } reg)
  Just (MkSumRegEntry _ _ _ (PolySealed _)) => Just reg
  _ => Nothing

public export
constSwitchKey : Constant -> Maybe Integer
constSwitchKey (I n)   = Just (cast n)
constSwitchKey (I8 n)  = Just (cast n)
constSwitchKey (I16 n) = Just (cast n)
constSwitchKey (I32 n) = Just (cast n)
constSwitchKey (I64 n) = Just (cast n)
constSwitchKey (B8 n)  = Just (cast n)
constSwitchKey (B16 n) = Just (cast n)
constSwitchKey (B32 n) = Just (cast n)
constSwitchKey (B64 n) = Just (cast n)
constSwitchKey (Ch c)  = Just (cast (ord c))
constSwitchKey _       = Nothing

||| Field-by-field transport proof tied directly to `emitField` and destination
||| operand type (zero shadow `CoercionStep` tree).
public export
data TransportFields : (0 loc : Loc) -> FnBuilder -> FnBuilder -> CtorInfo -> UOpId -> Nat -> List Ty -> List UOpId -> Type where
  TFieldsNil  : {0 loc : Loc} -> {0 b : FnBuilder} -> {0 sCtor : CtorInfo} -> {0 srcP : UOpId} -> {0 i : Nat} ->
                TransportFields loc b b sCtor srcP i [] []
  TFieldsCons : {0 loc : Loc} -> {0 b, b1, b2, b3 : FnBuilder} -> {0 sCtor : CtorInfo} -> {0 srcP : UOpId} ->
                {0 i : Nat} -> {0 dTy : Ty} -> {0 dTys : List Ty} -> {0 fU, fU' : UOpId} -> {0 fs : List UOpId} ->
                (0 fld : emitField loc sCtor i srcP b = Right (fU, b1)) ->
                (0 typed : tyOfNode b2 fU' = Just dTy) ->
                (0 sameFn : builderFnId b2 = builderFnId b1) ->
                (0 rest : TransportFields loc b2 b3 sCtor srcP (S i) dTys fs) ->
                TransportFields loc b b3 sCtor srcP i (dTy :: dTys) (fU' :: fs)

||| Predicate checking whether `dstCtors` has no live arity-matching image for `sCtor`.
public export
noLiveTransportDst : CtorInfo -> List CtorInfo -> Bool
noLiveTransportDst sCtor =
  all (\dc => not (dc.ctorName == sCtor.ctorName && not dc.isImpossible && length dc.fieldTys == length sCtor.fieldTys))

-- The storage key can omit an index that rules out a tag at this particular
-- endpoint. Only a rigid contradiction in the declared result excludes it.
public export
excludesTag : Term vs -> ClosedTerm -> Bool
excludesTag (Bind _ _ (Pi {}) sc) end = excludesTag sc end
excludesTag ret end = case (unwindApp ret, unwindApp end) of
  ((Ref _ (TyCon _) n, ps), (Ref _ (TyCon _) m, xs)) =>
    n == m && length ps == length xs && any (\(x, p) => rigidConflict (bare x) p) (zip xs ps)
  _ => False

public export
data ExcludedAt : (0 w : CheckedWorld) -> (0 endpoint : ClosedTerm) -> (0 ct : CtorInfo) -> Type where
  ExcludedBy : {0 gd : GlobalDef} -> (0 decl : Declaration w gd) ->
               (0 named : NamedDecl w ct.ctorName decl) ->
               (0 clash : excludesTag (declarationSpine w decl) endpoint = True) -> ExcludedAt w endpoint ct

public export
data TransportBlock : (0 w : CheckedWorld) -> (0 originTy, targetForm : ClosedTerm) ->
                      (0 ct : CtorInfo) -> (0 targets : List CtorInfo) -> Type where
  ImpossibleSource : (0 _ : ct.isImpossible = True) -> TransportBlock w originTy targetForm ct targets
  NoDestination : (0 _ : noLiveTransportDst ct targets = True) -> TransportBlock w originTy targetForm ct targets
  OutsideSource : (0 _ : ExcludedAt w originTy ct) -> TransportBlock w originTy targetForm ct targets
  OutsideTarget : {0 dc : CtorInfo} -> (0 _ : Elem dc targets) ->
                  (0 _ : (dc.ctorName == ct.ctorName) = True) ->
                  (0 _ : ExcludedAt w targetForm dc) -> TransportBlock w originTy targetForm ct targets

||| Exact per-constructor sum transport arm tied to `srcSid`, `dstSid`, `dstCtors`,
||| `srcP`, and the exact source constructor `sCtor`.
public export
data SumTransportArm : (0 w : CheckedWorld) -> (0 originTy, targetForm : ClosedTerm) ->
                       (0 loc : Loc) -> Nat -> Nat -> List CtorInfo -> UOpId -> CtorInfo ->
                       FnBuilder -> FnBuilder -> (Integer, RegionId) -> Type where
  TransportDead : {0 loc : Loc} -> {0 srcSid, dstSid : Nat} -> {0 dstCtors : List CtorInfo} ->
                  {0 srcP : UOpId} -> {0 sCtor : CtorInfo} -> {0 b, b2 : FnBuilder} ->
                  {0 armKey : Integer} -> {0 rgnId : RegionId} ->
                  (0 inSrc : sCtor.ctorSum = srcSid) ->
                  (0 keyEq : cast sCtor.ctorId = armKey) ->
                  (0 deadOk : TransportBlock w originTy targetForm sCtor dstCtors) ->
                  (0 closed : finishSubRegion (CrashAt CrashPremiseFalse loc, enterArm b) = Right (rgnId, b2)) ->
                  SumTransportArm w originTy targetForm loc srcSid dstSid dstCtors srcP sCtor b b2 (armKey, rgnId)
  TransportCon  : {0 loc : Loc} -> {0 srcSid, dstSid : Nat} -> {0 dstCtors : List CtorInfo} ->
                  {0 srcP : UOpId} -> {0 sCtor, dCtor : CtorInfo} -> {0 b, b1, b2, b3 : FnBuilder} ->
                  {0 armKey : Integer} -> {0 rgnId : RegionId} -> {0 u : UOpId} -> {0 fUids : List UOpId} ->
                  (0 inSrc : sCtor.ctorSum = srcSid) ->
                  (0 liveSrc : sCtor.isImpossible = False) ->
                  (0 inDst : Elem dCtor dstCtors) ->
                  (0 dstSum : dCtor.ctorSum = dstSid) ->
                  (0 liveDst : dCtor.isImpossible = False) ->
                  (0 sameName : (dCtor.ctorName == sCtor.ctorName) = True) ->
                  (0 sameArity : length dCtor.fieldTys = length sCtor.fieldTys) ->
                  (0 keyEq : cast sCtor.ctorId = armKey) ->
                  (0 flds : TransportFields loc (enterArm b) b1 sCtor srcP 0 dCtor.fieldTys fUids) ->
                  (0 built : emitCon loc dCtor fUids b1 = Right (u, b2)) ->
                  (0 closed : finishSubRegion (YieldValue u, b2) = Right (rgnId, b3)) ->
                  SumTransportArm w originTy targetForm loc srcSid dstSid dstCtors srcP sCtor b b3 (armKey, rgnId)

-- Non-source helpers are determined by a recipe or a complete transport.
public export
data SupportBody : (0 w : CheckedWorld) -> (0 b : BuiltBody) -> Type where
  DerivedSynth         : {0 w : CheckedWorld} -> {0 b : BuiltBody} -> {0 endpoint : RegionEnd} ->
                         (0 recipe : SynthRecipe) ->
                         (0 built : buildSynthRecipe recipe (bodyInfo b) = Right endpoint) ->
                         (0 sealed : finishRoot endpoint = Right b) ->
                         SupportBody w b
  DerivedSumTransport  : {0 w : CheckedWorld} -> {0 b : BuiltBody} -> {0 loc : Loc} ->
                         {0 originTy, targetForm : ClosedTerm} ->
                         {0 srcP, tagU : UOpId} -> {0 b0, b1, bDef0, bEnd : FnBuilder} ->
                         {0 srcCtors, dstCtors : List CtorInfo} -> {0 arms : List (Integer, RegionId)} ->
                         {0 defR : RegionId} ->
                         (0 srcSid, dstSid : Nat) ->
                         (0 paramOk : (bodyInfo b).paramTys = [(TSum srcSid, Owned)]) ->
                         (0 retOk : (bodyInfo b).retTy = TSum dstSid) ->
                         (0 init : initFnBuilder (bodyInfo b) = ([srcP], b0)) ->
                         (0 tagged : emitTag loc srcP b0 = Right (tagU, b1)) ->
                         (0 armsOk : ArmSpine (SumTransportArm w originTy targetForm loc srcSid dstSid dstCtors srcP) srcCtors b1 bDef0 arms) ->
                         (0 defOk : finishSubRegion (CrashAt CrashPremiseFalse loc, enterArm bDef0) = Right (defR, bEnd)) ->
                         (0 sealed : finishRoot (BranchOn tagU arms defR, bEnd) = Right b) ->
                         SupportBody w b

export
0 sealSumTransport : {0 w : CheckedWorld} -> {0 body : BuiltBody} -> {0 loc : Loc} ->
                     {0 originTy, targetForm : ClosedTerm} ->
                     {0 srcP, tagU : UOpId} -> {0 b0, b1, bDef0, bEnd : FnBuilder} ->
                     {0 srcCtors, dstCtors : List CtorInfo} -> {0 arms : List (Integer, RegionId)} ->
                     {0 defR : RegionId} ->
                     (0 srcSid, dstSid : Nat) ->
                     (0 paramOk : (bodyInfo body).paramTys = [(TSum srcSid, Owned)]) ->
                     (0 retOk : (bodyInfo body).retTy = TSum dstSid) ->
                     (0 init : initFnBuilder (bodyInfo body) = ([srcP], b0)) ->
                     (0 tagged : emitTag loc srcP b0 = Right (tagU, b1)) ->
                     (0 armsOk : ArmSpine (SumTransportArm w originTy targetForm loc srcSid dstSid dstCtors srcP) srcCtors b1 bDef0 arms) ->
                     (0 defOk : finishSubRegion (CrashAt CrashPremiseFalse loc, enterArm bDef0) = Right (defR, bEnd)) ->
                     (0 sealed : finishRoot (BranchOn tagU arms defR, bEnd) = Right body) ->
                     (SumTransportFn w srcSid dstSid (bodyInfo body), SupportBody w body)
sealSumTransport srcSid dstSid paramOk retOk init tagged armsOk defOk sealed =
  (MkSumTransportFn, DerivedSumTransport srcSid dstSid paramOk retOk init tagged armsOk defOk sealed)

||| Only a sealed `DerivedSynth` derivation whose `buildSynthRecipe` and
||| `finishRoot` match `body` can issue a `SynthFn`.
export
0 sealSynthRecipeFn : {0 w : CheckedWorld} -> {0 end : RegionEnd} ->
                      (recipe : SynthRecipe) -> (body : BuiltBody) ->
                      (0 built : buildSynthRecipe recipe (bodyInfo body) = Right end) ->
                      (0 sealed : finishRoot end = Right body) ->
                      (SynthFn w recipe (bodyInfo body), SupportBody w body)
sealSynthRecipeFn recipe _ built sealed = (MkSynthFn, DerivedSynth recipe built sealed)
